import OMAReductions.R_opg_nearly_spanning_regular_subgraphs_R1
open Bool renaming false_eq_true → 𝕍,eq_false_iff → Ā,and_eq_true → ā
open Finset renaming mem_filter → 𝒜,univ → 𝒝,sum_congr → 𝒞,mem_univ → 𝒠,sum_le_sum → 𝒢,ne_of_mem_erase → 𝒤,sum_le_sum_of_subset_of_nonneg → 𝒥,sum_const → 𝒦,mul_sum → 𝒧,range → 𝒨,sum_filter → 𝒩,add_sum_erase → 𝒪,sum_eq_zero → 𝒭,mem_singleton → 𝒯,sum_comm → 𝒰,mem_insert → 𝒱,disjoint_left → 𝒲,mem_biUnion → 𝒳,sum_nonneg → 𝒴,card_insert_of_notMem → 𝒶,sum_add_distrib → 𝒷,card_filter → 𝒸,mem_image → 𝒹,mul_prod_erase → 𝒺,card_univ → 𝒻,subset_univ → 𝒽,card_bij → 𝒿,mem_sigma → 𝓀,prod_congr → 𝓁,mem_of_mem_erase → 𝓂,sum_mul → 𝓄,mem_union → 𝓅,mem_erase → 𝓆,mem_powersetCard → 𝓉,eq_empty_iff_forall_notMem → 𝓊,mem_map → 𝓋,card_pos → 𝓌,prod_eq_one → 𝓍,mem_product → 𝓎,sum_div → 𝓐,mem_coe → 𝓑,card_le_card → 𝓒,card_biUnion → 𝓓,Icc → 𝓖,filter_mem_eq_inter → 𝓗,filter_subset → 𝓘,card_eq_zero → 𝓚,mem_inter → 𝓛,card_union_of_disjoint → 𝓜,card_le_card_of_injOn → 𝓠,mem_insert_of_mem → 𝓥,card_powersetCard → 𝓦,exists_max_image → 𝓧,sum_bij → 𝓩,sum_sub_distrib → 𝓪,sum_range_succ → 𝓮,card_pair → 𝓯,sum_eq_single → 𝓱,nonempty_iff_ne_empty → 𝓲,sum_le_sum_of_subset → 𝓴,univ_inter → 𝓹,sum_lt_sum → 𝓺,prod_const → 𝓻,card_range → 𝓼,card_erase_of_mem → 𝓾,sum_range_succ' → 𝔀,mem_insert_self → 𝔁,card_biUnion_le → 𝔂,prod_le_prod → 𝔄,prod_eq_zero → 𝔅,mem_powerset → 𝔆,erase_subset → 𝔇,prod_nonneg → 𝔊,card_sigma → 𝔋,card_empty → 𝔌,not_nonempty_iff_eq_empty → 𝔍,sum_sigma → 𝔏,mem_range → 𝔐,union_sdiff_cancel_left → 𝔑,subset_biUnion_of_mem → 𝔗,mem_Icc → 𝔛,card_image_of_injOn → 𝔜,card_erase_add_one → 𝔟,prod_mul_distrib → 𝔣,not_disjoint_iff → 𝔤,sum_eq_zero_iff → 𝔧,prod_range_succ → 𝔨,sum_range_zero → 𝔪,sum_const_zero → 𝔫,disjoint_sdiff → 𝔬,biUnion_subset → 𝔭,sum_singleton → 𝔮,sum_coe_sort → 𝔳,notMem_erase → 𝔴,notMem_empty → 𝔵,induction_on → 𝔶,erase_insert → 𝔷,empty_subset → 𝔸,sum_ite_eq' → 𝔾,sum_biUnion → 𝔿,prod_insert → 𝕀,sum_nonpos → 𝕃,sum_ite_eq → 𝕄,sum_insert → 𝕅,range_zero → 𝕆,sum_union → 𝕉,sum_empty → 𝕊,sum_boole → 𝕌,card_map → 𝕐,univ_nonempty → 𝕪,union_subset → 𝕫,union_sdiff_of_subset → 𝕬,sum_union_inter → 𝕭,sum_subset → 𝕮,sum_product → 𝕯,sum_map → 𝕰,subset_union_left → 𝕱,subset_inter_iff → 𝕲,sdiff_subset_sdiff → 𝕳,sdiff_subset → 𝕴,prod_univ_sum → 𝕵,prod_singleton → 𝕶,prod_pow → 𝕷,prod_pos → 𝕸,prod_pair → 𝕹,prod_ite → 𝕺,prod_coe_sort → 𝕻,mem_sdiff → 𝕼,inter_eq_left → 𝕽,insert_erase → 𝕾,filter_true → 𝕿,filter_subset_filter → 𝖀,filter_filter → 𝖁,erase_subset_erase → 𝖂,eq_of_subset_of_card_le → 𝖃,empty_mem_powerset → 𝖄,disjoint_right → 𝖅,card_singleton → 𝖆,card_sdiff_add_card_eq_card → 𝖇,card_sdiff → 𝖈,card_powerset → 𝖉,card_le_univ → 𝖊,card_le_one → 𝖋,card_image_le → 𝖌,card_filter_le → 𝖍,card_filter_add_card_filter_not → 𝖎,card_eq_one → 𝖏,card → 𝖐,biUnion_insert → 𝖑,all_card_le_biUnion_card_iff_exists_injective → 𝖒
open Finset.Subset renaming trans → 𝔝,rfl → 𝔡
open Fintype renaming card → 𝒣,card_coe → 𝓔,card_fin → 𝓢,sum_sigma → 𝓨,prod_sum → 𝓭,sum_prod_type → 𝔃,card_pos → 𝔎,equivFinOfCardEq → 𝔞,mem_piFinset → 𝔩,sum_option → 𝔲,sum_bool → 𝕁,equivFin → 𝕂,sum_sum_type → 𝕤,prod_subtype_mul_prod_subtype → 𝕥,piFinset → 𝕦,card_sum → 𝕧
open Function renaming update_of_ne → 𝒾,Injective → 𝓃,update_self → 𝓰,update → 𝕢,hfunext → 𝕣
open Function.Embedding renaming subtype → 𝓫,coeFn_mk → 𝕔
open Nat renaming cast_nonneg → 𝒬,cast_ne_zero → 𝒵,cast_pos → 𝓙,cast_zero → 𝓡,cast_sub → 𝓬,add_eq_zero_iff → 𝓵,floor → 𝓶,pos_of_ne_zero → 𝓷,add_sub_cancel → 𝓸,le_succ → 𝔈,lt_floor_add_one → 𝔉,le_floor → 𝔒,floor_le → 𝔓,cast_sum → 𝔔,cast_mul → 𝔕,le_of_lt_succ → 𝔖,lt_succ_self → 𝔘,le_add_right → 𝔙,cast_le → 𝔚,ceil → 𝔢,le_of_mul_le_mul_left → 𝔦,cast_one → 𝔯,eq_zero_of_le_zero → 𝔰,div_div_eq_div_mul → 𝔱,sub_eq_zero_of_le → 𝔺,mul_le_mul_left → 𝕇,ceil_lt_add_one → 𝕈,one_le_two_pow → 𝕎,factorial_zero → 𝕏,le_of_succ_le → 𝕑,factorial_two → 𝕒,factorial_one → 𝕓,succ_sub_one → 𝕗,choose_pos → 𝕘,cast_ofNat → 𝕙,succ_pos → 𝕜,cast_add → 𝕝,le_zero → 𝕞,le_ceil → 𝕟,card → 𝕡
open Option renaming eq_none_or_eq_some → 𝓣,isSome_iff_exists → 𝓽,isSome_none → 𝔹,isSome_some → 𝕩
open Real renaming exp → 𝒡,sqrt → 𝒼,add_one_le_exp → 𝓇,exp_pos → 𝓈,exp_add → 𝓏,exp_nat_mul → 𝓿,one_le_exp → 𝕕,exp_le_exp → 𝕖,sq_sqrt → 𝕚,exp_neg → 𝕛,sum_le_exp_of_nonneg → 𝖕,sqrt_sq → 𝖖,sqrt_pos → 𝖗,sqrt_le_sqrt → 𝖘,mul_self_sqrt → 𝖙,exp_zero → 𝖚,exp_sum → 𝖛,exp_sub → 𝖜,exp_lt_one_iff → 𝖝,exp_le_one_iff → 𝖞,exp_bound → 𝖟
open ZMod renaming natCast_eq_zero_iff → 𝔥,val_lt → 𝖔


open scoped BigOperators Classical
open Finset

namespace OMA.P_opg_nearly_spanning_regular_subgraphs

/-! ### Section 1: Elementary Graph Primitives, Min-Degree Core, König & Hall -/

private lemma degree_eq_natCard {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = 𝕡 {w : V // G.Adj v w} := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.card_neighborSet_eq_degree]
  rfl

private lemma bipartite_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (side : V → Bool) (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B ≤ G ∧ (∀ u v, B.Adj u v → side u ≠ side v) ∧ ∀ v, G.degree v ≤ 2 * B.degree v := by
  classical
  let cutScore : (V → Bool) → ℕ := fun side =>
    ∑ v : V, ((G.neighborFinset v).filter (fun w => side w ≠ side v)).card
  have hne : (𝒝 : Finset (V → Bool)).Nonempty := ⟨fun _ => false, 𝒠 _⟩
  obtain ⟨side, _, hmax⟩ := 𝓧 (𝒝 : Finset (V → Bool)) cutScore hne
  let B : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ side u ≠ side v
      symm := ⟨fun _ _ ⟨h, hs⟩ => ⟨(G.adj_comm _ _).mp h, hs.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  let _ : DecidableRel B.Adj := inferInstance
  refine ⟨side, B, inferInstance, fun _ _ h => h.1, fun _ _ h => h.2, fun u => ?_⟩
  let side' : V → Bool := 𝕢 side u (!side u)
  have hle : cutScore side' ≤ cutScore side := hmax side' (𝒠 _)
  let diffU : Finset V := (G.neighborFinset u).filter (fun w => side w ≠ side u)
  let sameU : Finset V := (G.neighborFinset u).filter (fun w => side w = side u)
  have hBdeg : B.degree u = diffU.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp [B, diffU, SimpleGraph.mem_neighborFinset, ne_comm]
  have hpart : diffU.card + sameU.card = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← 𝓜]
    · congr 1; ext w; simp only [diffU, sameU, 𝓅, 𝒜]; tauto
    · rw [𝒲]; intro w h1 h2
      simp only [diffU, sameU, 𝒜] at h1 h2; exact h1.2 h2.2
  have hdiff_eq : ∀ v : V,
      ((G.neighborFinset v).filter (fun w => side' w ≠ side' v)).card +
      (if v = u then diffU.card else if G.Adj v u ∧ side v ≠ side u then 1 else 0) =
      ((G.neighborFinset v).filter (fun w => side w ≠ side v)).card +
      (if v = u then sameU.card else if G.Adj v u ∧ side v = side u then 1 else 0) := by
    intro v
    by_cases hvu : v = u
    · subst hvu
      have h1 : (G.neighborFinset v).filter (fun w => side' w ≠ side' v) = sameU := by
        ext w; simp only [𝒜, sameU, side', SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hadj, hne'⟩
          have hwu : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hadj)
          rw [𝒾 hwu, 𝓰] at hne'
          refine ⟨hadj, ?_⟩
          cases h1 : side w <;> cases h2 : side v <;> simp_all
        · rintro ⟨hadj, heq⟩
          have hwu : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hadj)
          rw [𝒾 hwu, 𝓰]
          refine ⟨hadj, ?_⟩
          cases h1 : side w <;> cases h2 : side v <;> simp_all
      rw [h1, if_pos rfl, if_pos rfl]
      change sameU.card + diffU.card = diffU.card + sameU.card
      omega
    · rw [if_neg hvu, if_neg hvu]
      by_cases hadj : G.Adj v u
      · by_cases hside : side v = side u
        · rw [if_neg (fun h => h.2 hside), if_pos ⟨hadj, hside⟩, add_zero]
          have hset : (G.neighborFinset v).filter (fun w => side' w ≠ side' v) =
              insert u ((G.neighborFinset v).filter (fun w => side w ≠ side v)) := by
            ext w; simp only [𝒜, 𝒱, SimpleGraph.mem_neighborFinset]
            by_cases hwu : w = u
            · subst hwu
              simp only [side', 𝓰, 𝒾 hvu, hadj, true_and]
              cases h1 : side v <;> simp_all
            · simp only [side', 𝒾 hwu, 𝒾 hvu, hwu, false_or]
          have hnotmem : u ∉ (G.neighborFinset v).filter (fun w => side w ≠ side v) := by
            simp [hside]
          rw [hset, 𝒶 hnotmem]
        · rw [if_pos ⟨hadj, hside⟩, if_neg (fun h => hside h.2), add_zero]
          have hset : (G.neighborFinset v).filter (fun w => side w ≠ side v) =
              insert u ((G.neighborFinset v).filter (fun w => side' w ≠ side' v)) := by
            ext w; simp only [𝒜, 𝒱, SimpleGraph.mem_neighborFinset]
            by_cases hwu : w = u
            · subst hwu
              simp only [hadj, true_and, true_or, iff_true]
              exact Ne.symm hside
            · simp only [side', 𝒾 hwu, 𝒾 hvu, hwu, false_or]
          have hnotmem : u ∉ (G.neighborFinset v).filter (fun w => side' w ≠ side' v) := by
            simp only [𝒜, side', 𝓰, 𝒾 hvu, not_and, not_not]
            intro _
            cases h1 : side v <;> cases h2 : side u <;> simp_all
          rw [hset, 𝒶 hnotmem]
      · rw [if_neg (fun h => hadj h.1), if_neg (fun h => hadj h.1), add_zero, add_zero]
        congr 1; ext w
        simp only [𝒜, SimpleGraph.mem_neighborFinset]
        by_cases hwu : w = u
        · subst hwu; simp [hadj]
        · simp [side', 𝒾 hwu, 𝒾 hvu]
  have hsum := 𝒞 (s₁ := (𝒝 : Finset V)) rfl (fun v _ => hdiff_eq v)
  simp only [𝒷] at hsum
  have hsum_diff : ∑ v : V, (if v = u then diffU.card else if G.Adj v u ∧ side v ≠ side u then 1 else 0) =
      2 * diffU.card := by
    rw [← 𝒪 _ _ (𝒠 u), if_pos rfl]
    have hrest : ∑ v ∈ 𝒝.erase u,
        (if v = u then diffU.card else if G.Adj v u ∧ side v ≠ side u then 1 else 0) = diffU.card := by
      have h1 : ∀ v ∈ 𝒝.erase u,
          (if v = u then diffU.card else if G.Adj v u ∧ side v ≠ side u then 1 else 0) =
          if v ∈ diffU then 1 else 0 := by
        intro v hv
        rw [if_neg (𝒤 hv)]
        simp only [diffU, 𝒜, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [𝒞 rfl h1, ← 𝒸]
      congr 1; ext v; simp only [𝒜, 𝓆, 𝒠, and_true, diffU,
        SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun hvu => G.loopless.irrefl u (hvu ▸ h.1), h⟩
    omega
  have hsum_same : ∑ v : V, (if v = u then sameU.card else if G.Adj v u ∧ side v = side u then 1 else 0) =
      2 * sameU.card := by
    rw [← 𝒪 _ _ (𝒠 u), if_pos rfl]
    have hrest : ∑ v ∈ 𝒝.erase u,
        (if v = u then sameU.card else if G.Adj v u ∧ side v = side u then 1 else 0) = sameU.card := by
      have h1 : ∀ v ∈ 𝒝.erase u,
          (if v = u then sameU.card else if G.Adj v u ∧ side v = side u then 1 else 0) =
          if v ∈ sameU then 1 else 0 := by
        intro v hv
        rw [if_neg (𝒤 hv)]
        simp only [sameU, 𝒜, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [𝒞 rfl h1, ← 𝒸]
      congr 1; ext v; simp only [𝒜, 𝓆, 𝒠, and_true, sameU,
        SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun hvu => G.loopless.irrefl u (hvu ▸ h.1), h⟩
    omega
  rw [hsum_diff, hsum_same] at hsum
  dsimp only [cutScore] at hle
  omega

private lemma minDegree_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Nonempty V)
    (d : ℝ) (hd : 0 < d) (havg : d * (𝒣 V : ℝ) ≤ ∑ v : V, (G.degree v : ℝ)) :
    ∃ W : Finset V, W.Nonempty ∧ ∀ v ∈ W, d / 4 ≤ ((G.neighborFinset v ∩ W).card : ℝ) := by
  classical
  let degIn : Finset V → V → ℕ := fun S v => (G.neighborFinset v ∩ S).card
  let score : Finset V → ℝ := fun S => (∑ v ∈ S, (degIn S v : ℝ)) - (d / 2) * (S.card : ℝ)
  have hne_fam : (𝒝 : Finset (Finset V)).Nonempty := ⟨∅, 𝒠 _⟩
  obtain ⟨W, _, hmax⟩ := 𝓧 (𝒝 : Finset (Finset V)) score hne_fam
  have hscore_univ : 0 < score 𝒝 := by
    have hVpos : (0 : ℝ) < (𝒣 V : ℝ) := 𝓙.mpr 𝔎
    have hsum_eq : ∑ v ∈ (𝒝 : Finset V), (degIn 𝒝 v : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
      refine 𝒞 rfl fun v _ => ?_
      simp [degIn, SimpleGraph.card_neighborFinset_eq_degree]
    dsimp only [score]
    rw [hsum_eq, 𝒻]
    linarith [mul_pos hd hVpos]
  have hscore_pos : 0 < score W := lt_of_lt_of_le hscore_univ (hmax 𝒝 (𝒠 _))
  have hW_ne : W.Nonempty := by
    by_contra h
    rw [𝔍] at h
    subst h
    simp [score] at hscore_pos
  refine ⟨W, hW_ne, fun u hu => ?_⟩
  have hle : score (W.erase u) ≤ score W := hmax (W.erase u) (𝒠 _)
  have hdeg_step : ∑ v ∈ W, degIn W v = ∑ v ∈ W.erase u, degIn (W.erase u) v + 2 * degIn W u := by
    rw [← 𝒪 _ _ hu]
    have hterm : ∀ v ∈ W.erase u, degIn W v = degIn (W.erase u) v + (if G.Adj v u then 1 else 0) := by
      intro v hv
      by_cases hadj : G.Adj v u
      · rw [if_pos hadj]
        have hset : G.neighborFinset v ∩ W = insert u (G.neighborFinset v ∩ W.erase u) := by
          ext w; simp only [𝓛, 𝒱, 𝓆, SimpleGraph.mem_neighborFinset]
          by_cases hwu : w = u
          · subst hwu; simp [hadj, hu]
          · simp [hwu]
        have hnot : u ∉ G.neighborFinset v ∩ W.erase u := by simp
        dsimp only [degIn]; rw [hset, 𝒶 hnot]
      · rw [if_neg hadj, add_zero]
        dsimp only [degIn]; congr 1; ext w
        simp only [𝓛, 𝓆, SimpleGraph.mem_neighborFinset]
        by_cases hwu : w = u
        · subst hwu; simp [hadj]
        · simp [hwu]
    rw [𝒞 rfl hterm, 𝒷]
    have hcnt : ∑ v ∈ W.erase u, (if G.Adj v u then 1 else 0) = degIn W u := by
      rw [← 𝒸]
      dsimp only [degIn]; congr 1; ext v
      simp only [𝒜, 𝓆, 𝓛, SimpleGraph.mem_neighborFinset,
        SimpleGraph.adj_comm]
      constructor
      · rintro ⟨⟨_, hvW⟩, hadj⟩; exact ⟨hadj, hvW⟩
      · rintro ⟨hadj, hvW⟩; exact ⟨⟨fun hvu => G.loopless.irrefl u (hvu ▸ hadj), hvW⟩, hadj⟩
    omega
  have hdeg_step_r : (∑ v ∈ W, (degIn W v : ℝ)) =
      (∑ v ∈ W.erase u, (degIn (W.erase u) v : ℝ)) + 2 * (degIn W u : ℝ) := by
    exact_mod_cast hdeg_step
  have hcard_r : ((W.erase u).card : ℝ) = (W.card : ℝ) - 1 := by
    have h1 : (W.erase u).card + 1 = W.card := 𝔟 hu
    have h2 : ((W.erase u).card : ℝ) + 1 = (W.card : ℝ) := by exact_mod_cast h1
    linarith
  dsimp only [score] at hle
  rw [hdeg_step_r, hcard_r] at hle
  linarith

private lemma regular_matrix_exists_perm {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → α → ℕ) (D : ℕ) (hD : 1 ≤ D)
    (hrow : ∀ i, ∑ j, M i j = D) (hcol : ∀ j, ∑ i, M i j = D) :
    ∃ σ : α ≃ α, ∀ i, 1 ≤ M i (σ i) := by
  classical
  let t : α → Finset α := fun i => 𝒝.filter (fun j => 1 ≤ M i j)
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : D * s.card ≤ D * (s.biUnion t).card := by
      calc D * s.card = ∑ _i ∈ s, D := by rw [𝒦, smul_eq_mul, mul_comm]
        _ = ∑ i ∈ s, ∑ j : α, M i j := 𝒞 rfl fun i _ => (hrow i).symm
        _ = ∑ i ∈ s, ∑ j ∈ t i, M i j := by
            refine 𝒞 rfl fun i _ => ?_
            symm; refine 𝕮 (𝒽 _) fun j _ hnot => ?_
            simp only [t, 𝒜, 𝒠, true_and, not_le] at hnot; omega
        _ ≤ ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j := 𝒢 fun i hi => 𝓴 (𝔗 t hi)
        _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j := 𝒰
        _ ≤ ∑ j ∈ s.biUnion t, ∑ i : α, M i j := 𝒢 fun j _ => 𝓴 (𝒽 s)
        _ = ∑ _j ∈ s.biUnion t, D := 𝒞 rfl fun j _ => hcol j
        _ = D * (s.biUnion t).card := by rw [𝒦, smul_eq_mul, mul_comm]
    exact 𝔦 h1 (by omega)
  obtain ⟨f, hinj, hf⟩ := (𝖒 t).mp hhall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun i => ?_⟩
  exact (𝒜.mp (hf i)).2

private lemma regular_matrix_decompose {α : Type*} [Fintype α] [DecidableEq α]
    (D : ℕ) (M : α → α → ℕ)
    (hrow : ∀ i, ∑ j, M i j = D) (hcol : ∀ j, ∑ i, M i j = D) :
    ∃ σ : Fin D → (α ≃ α), ∀ i j, M i j = (𝒝.filter fun t : Fin D => σ t i = j).card := by
  classical
  induction D generalizing M with
  | zero =>
    refine ⟨fun t => Fin.elim0 t, fun i j => ?_⟩
    have h0 : ∑ j', M i j' = 0 := hrow i
    have hM0 : M i j = 0 := 𝔧.mp h0 j (𝒠 j)
    simp [hM0]
  | succ D ih =>
    obtain ⟨σ0, hσ0⟩ := regular_matrix_exists_perm M (D + 1) (𝕜 D) hrow hcol
    let M' : α → α → ℕ := fun i j => if σ0 i = j then M i j - 1 else M i j
    have hrow' : ∀ i, ∑ j, M' i j = D := by
      intro i
      have h1 : ∑ j : α, M i j = M i (σ0 i) + ∑ j ∈ 𝒝.erase (σ0 i), M i j :=
        (𝒪 _ _ (𝒠 (σ0 i))).symm
      have h2 : ∑ j : α, M' i j = M' i (σ0 i) + ∑ j ∈ 𝒝.erase (σ0 i), M' i j :=
        (𝒪 _ _ (𝒠 (σ0 i))).symm
      have h3 : ∑ j ∈ 𝒝.erase (σ0 i), M' i j = ∑ j ∈ 𝒝.erase (σ0 i), M i j := 𝒞 rfl fun j hj => if_neg (𝒤 hj).symm
      have h4 : M' i (σ0 i) = M i (σ0 i) - 1 := if_pos rfl
      have h5 := hσ0 i
      have h6 := hrow i
      omega
    have hcol' : ∀ j, ∑ i, M' i j = D := by
      intro j
      let i0 : α := σ0.symm j
      have hi0 : σ0 i0 = j := σ0.apply_symm_apply j
      have h1 : ∑ i : α, M i j = M i0 j + ∑ i ∈ 𝒝.erase i0, M i j :=
        (𝒪 _ _ (𝒠 i0)).symm
      have h2 : ∑ i : α, M' i j = M' i0 j + ∑ i ∈ 𝒝.erase i0, M' i j :=
        (𝒪 _ _ (𝒠 i0)).symm
      have h3 : ∑ i ∈ 𝒝.erase i0, M' i j = ∑ i ∈ 𝒝.erase i0, M i j := 𝒞 rfl fun i hi => by
          have hne : σ0 i ≠ j := fun heq => 𝒤 hi (σ0.injective (heq.trans hi0.symm))
          exact if_neg hne
      have h4 : M' i0 j = M i0 j - 1 := if_pos hi0
      have h5 : 1 ≤ M i0 j := hi0 ▸ hσ0 i0
      have h6 := hcol j
      omega
    obtain ⟨σ', hσ'⟩ := ih M' hrow' hcol'
    refine ⟨@Fin.cons _ (fun _ => α ≃ α) σ0 σ', fun i j => ?_⟩
    have hcard : (𝒝.filter fun t : Fin (D + 1) => (@Fin.cons _ (fun _ => α ≃ α) σ0 σ' t) i = j).card =
        (if σ0 i = j then 1 else 0) + (𝒝.filter fun t : Fin D => σ' t i = j).card := by
      rw [𝒸, 𝒸, Fin.sum_univ_succ]
      simp
    rw [hcard, ← hσ' i j]
    dsimp only [M']
    split_ifs with h
    · have := hσ0 i; subst h; omega
    · omega

private lemma pad_matrix_regular {m : ℕ} (D : ℕ) (M0 : Fin m → Fin m → ℕ)
    (hrow : ∀ i, ∑ j, M0 i j ≤ D) (hcol : ∀ j, ∑ i, M0 i j ≤ D) :
    ∃ M : Fin m → Fin m → ℕ, (∀ i j, M0 i j ≤ M i j) ∧
      (∀ i, ∑ j, M i j = D) ∧ (∀ j, ∑ i, M i j = D) := by
  classical
  let defic : (Fin m → Fin m → ℕ) → ℕ := fun M => m * D - ∑ i : Fin m, ∑ j : Fin m, M i j
  suffices h : ∀ d : ℕ, ∀ M : Fin m → Fin m → ℕ,
      (∀ i, ∑ j, M i j ≤ D) → (∀ j, ∑ i, M i j ≤ D) → defic M = d →
      ∃ M' : Fin m → Fin m → ℕ, (∀ i j, M i j ≤ M' i j) ∧
        (∀ i, ∑ j, M' i j = D) ∧ (∀ j, ∑ i, M' i j = D) by
    exact h (defic M0) M0 hrow hcol rfl
  intro d
  induction d with
  | zero =>
    intro M hr hc hdef
    have hsum_le : ∑ i : Fin m, ∑ j : Fin m, M i j ≤ m * D := by
      calc ∑ i : Fin m, ∑ j : Fin m, M i j ≤ ∑ _i : Fin m, D := 𝒢 fun i _ => hr i
        _ = m * D := by simp
    have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, M i j = m * D := by dsimp only [defic] at hdef; omega
    have hrow_eq : ∀ i, ∑ j, M i j = D := by
      intro i; by_contra hne
      have hlt : ∑ j, M i j < D := lt_of_le_of_ne (hr i) hne
      have hstrict : ∑ i' : Fin m, ∑ j : Fin m, M i' j < ∑ _i' : Fin m, D := 𝓺 (fun i' _ => hr i') ⟨i, 𝒠 i, hlt⟩
      simp at hstrict; omega
    have hcol_eq : ∀ j, ∑ i, M i j = D := by
      intro j; by_contra hne
      have hlt : ∑ i, M i j < D := lt_of_le_of_ne (hc j) hne
      have hstrict : ∑ j' : Fin m, ∑ i : Fin m, M i j' < ∑ _j' : Fin m, D := 𝓺 (fun j' _ => hc j') ⟨j, 𝒠 j, hlt⟩
      rw [𝒰] at hstrict; simp at hstrict; omega
    exact ⟨M, fun _ _ => le_rfl, hrow_eq, hcol_eq⟩
  | succ d ih =>
    intro M hr hc hdef
    have hsum_lt : ∑ i : Fin m, ∑ j : Fin m, M i j < m * D := by dsimp only [defic] at hdef; omega
    have hex_row : ∃ i : Fin m, ∑ j, M i j < D := by
      by_contra hall; push Not at hall
      have : m * D ≤ ∑ i : Fin m, ∑ j : Fin m, M i j := by
        calc m * D = ∑ _i : Fin m, D := by simp
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, M i j := 𝒢 fun i _ => hall i
      omega
    have hex_col : ∃ j : Fin m, ∑ i, M i j < D := by
      by_contra hall; push Not at hall
      have : m * D ≤ ∑ i : Fin m, ∑ j : Fin m, M i j := by
        rw [𝒰]
        calc m * D = ∑ _j : Fin m, D := by simp
          _ ≤ ∑ j : Fin m, ∑ i : Fin m, M i j := 𝒢 fun j _ => hall j
      omega
    obtain ⟨i0, hi0⟩ := hex_row
    obtain ⟨j0, hj0⟩ := hex_col
    let M1 : Fin m → Fin m → ℕ := fun i j => if i = i0 ∧ j = j0 then M i j + 1 else M i j
    have hrow1 : ∀ i, ∑ j, M1 i j ≤ D := by
      intro i
      by_cases hi : i = i0
      · subst hi
        have h1 : ∑ j : Fin m, M1 i j = (∑ j : Fin m, M i j) + 1 := by
          rw [← 𝒪 _ _ (𝒠 j0),
            ← 𝒪 𝒝 (fun j => M i j) (𝒠 j0)]
          have heq : ∑ j ∈ 𝒝.erase j0, M1 i j = ∑ j ∈ 𝒝.erase j0, M i j := 𝒞 rfl fun j hj => if_neg (fun h => 𝒤 hj h.2)
          rw [heq]; dsimp only [M1]; rw [if_pos ⟨rfl, rfl⟩]; omega
        omega
      · have h1 : ∑ j : Fin m, M1 i j = ∑ j : Fin m, M i j := 𝒞 rfl fun j _ => if_neg (fun h => hi h.1)
        rw [h1]; exact hr i
    have hcol1 : ∀ j, ∑ i, M1 i j ≤ D := by
      intro j
      by_cases hj : j = j0
      · subst hj
        have h1 : ∑ i : Fin m, M1 i j = (∑ i : Fin m, M i j) + 1 := by
          rw [← 𝒪 _ _ (𝒠 i0),
            ← 𝒪 𝒝 (fun i => M i j) (𝒠 i0)]
          have heq : ∑ i ∈ 𝒝.erase i0, M1 i j = ∑ i ∈ 𝒝.erase i0, M i j := 𝒞 rfl fun i hi => if_neg (fun h => 𝒤 hi h.1)
          rw [heq]; dsimp only [M1]; rw [if_pos ⟨rfl, rfl⟩]; omega
        omega
      · have h1 : ∑ i : Fin m, M1 i j = ∑ i : Fin m, M i j := 𝒞 rfl fun i _ => if_neg (fun h => hj h.2)
        rw [h1]; exact hc j
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, M1 i j = (∑ i : Fin m, ∑ j : Fin m, M i j) + 1 := by
      rw [← 𝒪 _ _ (𝒠 i0),
        ← 𝒪 𝒝 (fun i => ∑ j, M i j) (𝒠 i0)]
      have hrest : ∑ i ∈ 𝒝.erase i0, ∑ j : Fin m, M1 i j =
          ∑ i ∈ 𝒝.erase i0, ∑ j : Fin m, M i j := 𝒞 rfl fun i hi => 𝒞 rfl fun j _ =>
          if_neg (fun h => 𝒤 hi h.1)
      have hrow0 : ∑ j : Fin m, M1 i0 j = (∑ j : Fin m, M i0 j) + 1 := by
        rw [← 𝒪 _ _ (𝒠 j0),
          ← 𝒪 𝒝 (fun j => M i0 j) (𝒠 j0)]
        have heq : ∑ j ∈ 𝒝.erase j0, M1 i0 j = ∑ j ∈ 𝒝.erase j0, M i0 j := 𝒞 rfl fun j hj => if_neg (fun h => 𝒤 hj h.2)
        rw [heq]; dsimp only [M1]; rw [if_pos ⟨rfl, rfl⟩]; omega
      rw [hrest, hrow0]; omega
    have hdef1 : defic M1 = d := by dsimp only [defic] at hdef ⊢; omega
    obtain ⟨M', hle1, hr', hc'⟩ := ih M1 hrow1 hcol1 hdef1
    refine ⟨M', fun i j => le_trans ?_ (hle1 i j), hr', hc'⟩
    dsimp only [M1]; split_ifs <;> omega

private lemma konig_bipartite_edge_partition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v) (D : ℕ) (hΔ : ∀ v, H.degree v ≤ D) :
    ∃ (c : Fin D → SimpleGraph V),
      (∀ t, c t ≤ H) ∧
      (∀ t v, (c t).degree v ≤ 1) ∧
      (∀ u v, H.Adj u v → ∃ t, (c t).Adj u v) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → ∀ u v, ¬ ((c t₁).Adj u v ∧ (c t₂).Adj u v)) := by
  classical
  let L : Finset V := 𝒝.filter (fun v => side v = false)
  let R : Finset V := 𝒝.filter (fun v => side v = true)
  let m : ℕ := max L.card R.card
  let eL : {v : V // v ∈ L} ≃ Fin L.card := 𝔞 (𝓔 L)
  let eR : {v : V // v ∈ R} ≃ Fin R.card := 𝔞 (𝓔 R)
  let fL : {v : V // v ∈ L} → Fin m := fun x => Fin.castLE (le_max_left _ _) (eL x)
  let fR : {v : V // v ∈ R} → Fin m := fun y => Fin.castLE (le_max_right _ _) (eR y)
  have hfL_inj : 𝓃 fL := (Fin.castLE_injective _).comp eL.injective
  have hfR_inj : 𝓃 fR := (Fin.castLE_injective _).comp eR.injective
  let M0 : Fin m → Fin m → ℕ := fun i j =>
    if ∃ (x : {v : V // v ∈ L}) (y : {v : V // v ∈ R}), fL x = i ∧ fR y = j ∧ H.Adj x.1 y.1 then 1 else 0
  have hrow0 : ∀ i : Fin m, ∑ j : Fin m, M0 i j ≤ D := by
    intro i
    by_cases hex : ∃ x : {v : V // v ∈ L}, fL x = i
    · obtain ⟨x, hx⟩ := hex
      have hcard : ∑ j : Fin m, M0 i j ≤ (H.neighborFinset x.1).card := by
        rw [← 𝒸]
        refine 𝓠
          (fun j => if h : ∃ y : {v : V // v ∈ R}, fR y = j then (Classical.choose h).1 else x.1) ?_ ?_
        · intro j hj
          simp only [𝓑, 𝒜, 𝒠, true_and] at hj
          obtain ⟨x', y, hx', hy, hadj⟩ := hj
          have hxx : x' = x := hfL_inj (hx'.trans hx.symm)
          subst hxx
          have hexR : ∃ y' : {v : V // v ∈ R}, fR y' = j := ⟨y, hy⟩
          dsimp only
          rw [dif_pos hexR]
          have hyy : Classical.choose hexR = y := hfR_inj ((Classical.choose_spec hexR).trans hy.symm)
          rw [hyy, 𝓑, SimpleGraph.mem_neighborFinset]
          exact hadj
        · intro j1 hj1 j2 hj2 heq
          simp only [𝓑, 𝒜, 𝒠, true_and] at hj1 hj2
          obtain ⟨_, y1, _, hy1, _⟩ := hj1
          obtain ⟨_, y2, _, hy2, _⟩ := hj2
          have hex1 : ∃ y' : {v : V // v ∈ R}, fR y' = j1 := ⟨y1, hy1⟩
          have hex2 : ∃ y' : {v : V // v ∈ R}, fR y' = j2 := ⟨y2, hy2⟩
          dsimp only at heq
          rw [dif_pos hex1, dif_pos hex2] at heq
          have hy1' : Classical.choose hex1 = y1 := hfR_inj ((Classical.choose_spec hex1).trans hy1.symm)
          have hy2' : Classical.choose hex2 = y2 := hfR_inj ((Classical.choose_spec hex2).trans hy2.symm)
          rw [hy1', hy2'] at heq
          have : y1 = y2 := Subtype.ext heq
          rw [← hy1, ← hy2, this]
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
      exact le_trans hcard (hΔ x.1)
    · have hzero : ∀ j : Fin m, M0 i j = 0 := fun j => by
        dsimp only [M0]; rw [if_neg]; rintro ⟨x, _, hx, _⟩; exact hex ⟨x, hx⟩
      simp [hzero]
  have hcol0 : ∀ j : Fin m, ∑ i : Fin m, M0 i j ≤ D := by
    intro j
    by_cases hex : ∃ y : {v : V // v ∈ R}, fR y = j
    · obtain ⟨y, hy⟩ := hex
      have hcard : ∑ i : Fin m, M0 i j ≤ (H.neighborFinset y.1).card := by
        rw [← 𝒸]
        refine 𝓠
          (fun i => if h : ∃ x : {v : V // v ∈ L}, fL x = i then (Classical.choose h).1 else y.1) ?_ ?_
        · intro i hi
          simp only [𝓑, 𝒜, 𝒠, true_and] at hi
          obtain ⟨x, y', hx, hy', hadj⟩ := hi
          have hyy : y' = y := hfR_inj (hy'.trans hy.symm)
          subst hyy
          have hexL : ∃ x' : {v : V // v ∈ L}, fL x' = i := ⟨x, hx⟩
          dsimp only
          rw [dif_pos hexL]
          have hxx : Classical.choose hexL = x := hfL_inj ((Classical.choose_spec hexL).trans hx.symm)
          rw [hxx, 𝓑, SimpleGraph.mem_neighborFinset]
          exact (H.adj_comm _ _).mp hadj
        · intro i1 hi1 i2 hi2 heq
          simp only [𝓑, 𝒜, 𝒠, true_and] at hi1 hi2
          obtain ⟨x1, _, hx1, _, _⟩ := hi1
          obtain ⟨x2, _, hx2, _, _⟩ := hi2
          have hex1 : ∃ x' : {v : V // v ∈ L}, fL x' = i1 := ⟨x1, hx1⟩
          have hex2 : ∃ x' : {v : V // v ∈ L}, fL x' = i2 := ⟨x2, hx2⟩
          dsimp only at heq
          rw [dif_pos hex1, dif_pos hex2] at heq
          have hx1' : Classical.choose hex1 = x1 := hfL_inj ((Classical.choose_spec hex1).trans hx1.symm)
          have hx2' : Classical.choose hex2 = x2 := hfL_inj ((Classical.choose_spec hex2).trans hx2.symm)
          rw [hx1', hx2'] at heq
          have : x1 = x2 := Subtype.ext heq
          rw [← hx1, ← hx2, this]
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
      exact le_trans hcard (hΔ y.1)
    · have hzero : ∀ i : Fin m, M0 i j = 0 := fun i => by
        dsimp only [M0]; rw [if_neg]; rintro ⟨_, y, _, hy, _⟩; exact hex ⟨y, hy⟩
      simp [hzero]
  obtain ⟨M, hM_ge, hM_row, hM_col⟩ := pad_matrix_regular D M0 hrow0 hcol0
  obtain ⟨σ, hσ⟩ := regular_matrix_decompose D M hM_row hM_col
  -- For each adjacent pair (u, v) with u ∈ L, v ∈ R, there exists t with σ t (fL u) = fR v
  have hex_color : ∀ (x : {v : V // v ∈ L}) (y : {v : V // v ∈ R}), H.Adj x.1 y.1 →
      ∃ t : Fin D, σ t (fL x) = fR y := by
    intro x y hadj
    have hM0_1 : M0 (fL x) (fR y) = 1 := if_pos ⟨x, y, rfl, rfl, hadj⟩
    have hM_pos : 1 ≤ M (fL x) (fR y) := hM0_1 ▸ hM_ge (fL x) (fR y)
    rw [hσ (fL x) (fR y)] at hM_pos
    obtain ⟨t, ht⟩ := 𝓌.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hM_pos)
    exact ⟨t, (𝒜.mp ht).2⟩
  -- Canonical unique color for each edge (u, v) of H
  let edgeColor (u v : V) (h : H.Adj u v) : Fin D :=
    if hu : side u = false then
      have hv : side v = true := by
        have hne := hbip u v h; cases h1 : side v <;> simp_all
      Classical.choose (hex_color ⟨u, 𝒜.mpr ⟨𝒠 u, hu⟩⟩
        ⟨v, 𝒜.mpr ⟨𝒠 v, hv⟩⟩ h)
    else
      have hv : side v = false := by
        have hne := hbip u v h; cases h1 : side u <;> cases h2 : side v <;> simp_all
      have hu' : side u = true := by cases h1 : side u <;> simp_all
      Classical.choose (hex_color ⟨v, 𝒜.mpr ⟨𝒠 v, hv⟩⟩
        ⟨u, 𝒜.mpr ⟨𝒠 u, hu'⟩⟩ ((H.adj_comm _ _).mp h))
  have hedgeColor_symm : ∀ u v (h : H.Adj u v), edgeColor u v h = edgeColor v u ((H.adj_comm _ _).mp h) := by
    intro u v h
    have hne := hbip u v h
    by_cases hu : side u = false
    · have hv : side v = true := by rw [hu] at hne; revert hne; cases side v <;> decide
      have hv' : side v ≠ false := by rw [hv]; decide
      simp only [edgeColor, dif_pos hu, dif_neg hv']
    · have hu_t : side u = true := by revert hu; cases side u <;> decide
      have hv : side v = false := by rw [hu_t] at hne; revert hne; cases side v <;> decide
      simp only [edgeColor, dif_neg hu, dif_pos hv]
  let c : Fin D → SimpleGraph V := fun t =>
    { Adj := fun u v => ∃ h : H.Adj u v, edgeColor u v h = t
      symm := ⟨fun u v ⟨h, hc⟩ => ⟨(H.adj_comm _ _).mp h, (hedgeColor_symm u v h).symm.trans hc⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => H.loopless.irrefl u h⟩ }
  refine ⟨c, fun t _ _ h => h.1, fun t v => ?_, fun u v h => ⟨edgeColor u v h, h, rfl⟩, ?_⟩
  · -- Show (c t).degree v ≤ 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, 𝖋]
    intro w1 hw1 w2 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    obtain ⟨h1, hc1⟩ := hw1
    obtain ⟨h2, hc2⟩ := hw2
    by_cases hv : side v = false
    · have hw1_t : side w1 = true := by have hne := hbip v w1 h1; rw [hv] at hne; revert hne; cases side w1 <;> decide
      have hw2_t : side w2 = true := by have hne := hbip v w2 h2; rw [hv] at hne; revert hne; cases side w2 <;> decide
      let x : {u : V // u ∈ L} := ⟨v, 𝒜.mpr ⟨𝒠 v, hv⟩⟩
      let y1 : {u : V // u ∈ R} := ⟨w1, 𝒜.mpr ⟨𝒠 w1, hw1_t⟩⟩
      let y2 : {u : V // u ∈ R} := ⟨w2, 𝒜.mpr ⟨𝒠 w2, hw2_t⟩⟩
      have hs1 : σ t (fL x) = fR y1 := by
        have hspec := Classical.choose_spec (hex_color x y1 h1)
        have heq : Classical.choose (hex_color x y1 h1) = t := by simpa [edgeColor, dif_pos hv] using hc1
        rwa [heq] at hspec
      have hs2 : σ t (fL x) = fR y2 := by
        have hspec := Classical.choose_spec (hex_color x y2 h2)
        have heq : Classical.choose (hex_color x y2 h2) = t := by simpa [edgeColor, dif_pos hv] using hc2
        rwa [heq] at hspec
      have : y1 = y2 := hfR_inj (hs1.symm.trans hs2)
      exact congrArg Subtype.val this
    · have hv_t : side v = true := by revert hv; cases side v <;> decide
      have hw1_f : side w1 = false := by have hne := hbip v w1 h1; rw [hv_t] at hne; revert hne; cases side w1 <;> decide
      have hw2_f : side w2 = false := by have hne := hbip v w2 h2; rw [hv_t] at hne; revert hne; cases side w2 <;> decide
      let y : {u : V // u ∈ R} := ⟨v, 𝒜.mpr ⟨𝒠 v, hv_t⟩⟩
      let x1 : {u : V // u ∈ L} := ⟨w1, 𝒜.mpr ⟨𝒠 w1, hw1_f⟩⟩
      let x2 : {u : V // u ∈ L} := ⟨w2, 𝒜.mpr ⟨𝒠 w2, hw2_f⟩⟩
      have hs1 : σ t (fL x1) = fR y := by
        have hspec := Classical.choose_spec (hex_color x1 y ((H.adj_comm _ _).mp h1))
        have heq : Classical.choose (hex_color x1 y ((H.adj_comm _ _).mp h1)) = t := by simpa [edgeColor, dif_neg hv] using hc1
        rwa [heq] at hspec
      have hs2 : σ t (fL x2) = fR y := by
        have hspec := Classical.choose_spec (hex_color x2 y ((H.adj_comm _ _).mp h2))
        have heq : Classical.choose (hex_color x2 y ((H.adj_comm _ _).mp h2)) = t := by simpa [edgeColor, dif_neg hv] using hc2
        rwa [heq] at hspec
      have : x1 = x2 := hfL_inj ((σ t).injective (hs1.trans hs2.symm))
      exact congrArg Subtype.val this
  · intro t1 t2 hne u v ⟨⟨h1, hc1⟩, ⟨_, hc2⟩⟩
    exact hne (hc1.symm.trans hc2)

private lemma bipartite_regular_subgraph_of_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v) (s k : ℕ)
    (hreg : ∀ v, H.degree v = s) (hks : k ≤ s) :
    ∃ J : SimpleGraph V, J ≤ H ∧ ∀ v, J.degree v = k := by
  classical
  obtain ⟨c, hcle, hcdeg, hccov, hcdisj⟩ := konig_bipartite_edge_partition H side hbip s (fun v => (hreg v).le)
  -- Since ∑_{t < s} (c t).degree v = H.degree v = s and each (c t).degree v ≤ 1, EVERY c t is 1-regular!
  have hc_one : ∀ t : Fin s, ∀ v : V, (c t).degree v = 1 := by
    have hsum : ∀ v : V, ∑ t : Fin s, (c t).degree v = s := by
      intro v
      calc ∑ t : Fin s, (c t).degree v
          = ∑ t : Fin s, ((c t).neighborFinset v).card := 𝒞 rfl fun t _ => ((c t).card_neighborFinset_eq_degree (v := v)).symm
        _ = ((𝒝 : Finset (Fin s)).biUnion (fun t => (c t).neighborFinset v)).card := by
            rw [𝓓]
            intro t1 _ t2 _ hne
            change Disjoint _ _
            rw [𝒲]
            intro w hw1 hw2
            rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
            exact hcdisj t1 t2 hne v w ⟨hw1, hw2⟩
        _ = (H.neighborFinset v).card := by
            congr 1; ext w
            simp only [𝒳, 𝒠, true_and, SimpleGraph.mem_neighborFinset]
            exact ⟨fun ⟨t, ht⟩ => hcle t ht, fun hw => hccov v w hw⟩
        _ = H.degree v := H.card_neighborFinset_eq_degree (v := v)
        _ = s := hreg v
    intro t v
    by_contra hne
    have hlt : (c t).degree v < 1 := lt_of_le_of_ne (hcdeg t v) hne
    have hstrict : ∑ t' : Fin s, (c t').degree v < ∑ _t' : Fin s, 1 := 𝓺 (fun t' _ => hcdeg t' v) ⟨t, 𝒠 t, hlt⟩
    rw [hsum v] at hstrict; simp at hstrict
  let J : SimpleGraph V :=
    { Adj := fun u v => ∃ t : Fin s, t.val < k ∧ (c t).Adj u v
      symm := ⟨fun _ _ ⟨t, ht, h⟩ => ⟨t, ht, ((c t).adj_comm _ _).mp h⟩⟩
      loopless := ⟨fun u ⟨t, _, h⟩ => (c t).loopless.irrefl u h⟩ }
  refine ⟨J, fun _ _ ⟨t, _, h⟩ => hcle t h, fun v => ?_⟩
  have hdeg : (J.neighborFinset v).card = k := by
    let idx : Finset (Fin s) := 𝒝.filter (fun t : Fin s => t.val < k)
    have hnb : J.neighborFinset v = idx.biUnion (fun t => (c t).neighborFinset v) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, 𝒳, idx, 𝒜, 𝒠, true_and, J]
    rw [hnb, 𝓓]
    · simp_rw [SimpleGraph.card_neighborFinset_eq_degree, hc_one]
      rw [𝒦, smul_eq_mul, mul_one]
      have hcard : idx.card = k := by
        rw [← 𝓢 k]
        refine 𝒿 (fun (t : Fin s) ht => (⟨t.val, (𝒜.mp ht).2⟩ : Fin k)) ?_ ?_ ?_
        · intro _ _; exact 𝒠 _
        · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := k)) h)
        · intro b _; exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hks⟩,
            𝒜.mpr ⟨𝒠 _, b.isLt⟩, rfl⟩
      exact hcard
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [𝒲]
      intro w hw1 hw2
      rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
      exact hcdisj t1 t2 hne v w ⟨hw1, hw2⟩
  convert (J.card_neighborFinset_eq_degree (v := v)).symm.trans hdeg

/-! ### Section 2: Alon–Friedland–Kalai (q = 2^m) via Lucas + ZMod 2 Parity -/

private lemma choose_two_pow_mod_two (d j : ℕ) : d.choose (2 ^ j) % 2 = (d / 2 ^ j) % 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := d) (k := 2 ^ (j + 1)) (p := 2)
    have hmod0 : 2 ^ (j + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv2 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
    rw [hmod0, hdiv2, Nat.choose_zero_right, one_mul] at hluc
    change d.choose (2 ^ (j + 1)) % 2 = ((d / 2).choose (2 ^ j)) % 2 at hluc
    rw [hluc, ih (d / 2), 𝔱, ← pow_succ']

private lemma two_pow_dvd_iff_choose_even (m d : ℕ) :
    2 ^ m ∣ d ↔ ∀ j < m, d.choose (2 ^ j) % 2 = 0 := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    constructor
    · intro hd j hj
      rw [choose_two_pow_mod_two]
      obtain ⟨q, rfl⟩ := hd
      have hpow : 2 ^ (m + 1) = 2 ^ j * 2 ^ (m + 1 - j) := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, Nat.mul_div_right _ (by positivity)]
      have hge1 : 1 ≤ m + 1 - j := by omega
      have h2dvd : 2 ∣ 2 ^ (m + 1 - j) := dvd_pow_self 2 (by omega)
      obtain ⟨r, hr⟩ := h2dvd
      rw [hr, mul_assoc]; omega
    · intro hall
      have h0 : d % 2 = 0 := by
        have := hall 0 (𝕜 m)
        simpa [choose_two_pow_mod_two] using this
      have hm : 2 ^ m ∣ d / 2 := (ih (d / 2)).mpr fun j hj => by
        have := hall (j + 1) (Nat.succ_lt_succ hj)
        rw [choose_two_pow_mod_two] at this ⊢
        rw [𝔱, ← pow_succ']
        exact this
      obtain ⟨q, hq⟩ := hm
      refine ⟨q, ?_⟩
      rw [pow_succ', mul_assoc, ← hq]
      omega

private lemma alon_friedland_kalai_two_pow {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (_hm : 1 ≤ m) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : ∀ v, H.degree v ≤ 2 * 2 ^ m - 1)
    (he : (2 ^ m - 1) * 𝒣 V < H.edgeFinset.card) :
    ∃ (S : Finset V) (J : SimpleGraph V),
      S.Nonempty ∧ J ≤ H ∧ (∀ u v, J.Adj u v → u ∈ S) ∧ ∀ v ∈ S, J.degree v = 2 ^ m := by
  classical
  let E : Finset (Sym2 V) := H.edgeFinset
  let inc : V → Finset (Sym2 V) := fun v => H.incidenceFinset v
  have hinc_sub : ∀ v, inc v ⊆ E := fun v e he =>
    H.mem_edgeFinset.mpr ((H.mem_incidenceFinset v e).mp he).1
  let fam : V × Fin m → Finset (Finset (Sym2 V)) := fun p =>
    insert ∅ ((inc p.1).powersetCard (2 ^ p.2.val))
  have hfactor : ∀ (T : Finset (Sym2 V)) (p : V × Fin m),
      (∑ A ∈ fam p, if A ⊆ T then (1 : ZMod 2) else 0) =
        1 + (((T ∩ inc p.1).card.choose (2 ^ p.2.val) : ℕ) : ZMod 2) := by
    intro T p
    have hnot : (∅ : Finset (Sym2 V)) ∉ (inc p.1).powersetCard (2 ^ p.2.val) := by
      simp only [𝓉, 𝔌]
      rintro ⟨_, h⟩
      have hpos : 0 < 2 ^ p.2.val := by positivity
      exact hpos.ne h
    rw [𝕅 hnot, if_pos (𝔸 T)]
    congr 1
    rw [𝕌]
    congr 1
    have hfilt : ((inc p.1).powersetCard (2 ^ p.2.val)).filter (fun A => A ⊆ T) =
        (T ∩ inc p.1).powersetCard (2 ^ p.2.val) := by
      ext A
      simp only [𝒜, 𝓉, 𝕲]
      tauto
    rw [hfilt, 𝓦]
  -- Sum over all T ∈ E.powerset of ∏ p, ∑ A ∈ fam p, [A ⊆ T] is 0 in ZMod 2
  have hsum_zero :
      (∑ T ∈ E.powerset, ∏ p : V × Fin m,
        (1 + (((T ∩ inc p.1).card.choose (2 ^ p.2.val) : ℕ) : ZMod 2))) = (0 : ZMod 2) := by
    simp_rw [← hfactor]
    have hexpand : ∀ T ∈ E.powerset,
        (∏ p : V × Fin m, ∑ A ∈ fam p, if A ⊆ T then (1 : ZMod 2) else 0) =
        ∑ α ∈ 𝕦 fam, if (𝒝.biUnion α) ⊆ T then (1 : ZMod 2) else 0 := by
      intro T _
      rw [𝕵]
      refine 𝒞 rfl fun α _ => ?_
      by_cases hsub : (𝒝.biUnion α) ⊆ T
      · rw [if_pos hsub]
        refine 𝓍 fun p _ => if_pos ?_
        exact (𝔗 α (𝒠 p)).trans hsub
      · rw [if_neg hsub]
        have hex : ∃ p : V × Fin m, ¬ (α p ⊆ T) := by
          by_contra hall; push Not at hall
          exact hsub (𝔭.mpr fun p _ => hall p)
        obtain ⟨p0, hp0⟩ := hex
        exact 𝔅 (𝒠 p0) (if_neg hp0)
    rw [𝒞 rfl hexpand, 𝒰]
    refine 𝒭 fun α hα => ?_
    let U : Finset (Sym2 V) := 𝒝.biUnion α
    have hU_card : U.card < E.card := by
      have hle : U.card ≤ ∑ p : V × Fin m, (α p).card := 𝔂
      have hterm : ∀ p : V × Fin m, (α p).card ≤ 2 ^ p.2.val := fun p => by
        have hmem := 𝔩.mp hα p
        simp only [fam, 𝒱, 𝓉] at hmem
        rcases hmem with h0 | ⟨_, hc⟩
        · rw [h0]; simp
        · exact hc.le
      have hsum_le : ∑ p : V × Fin m, (α p).card ≤ (2 ^ m - 1) * 𝒣 V := by
        calc ∑ p : V × Fin m, (α p).card
            ≤ ∑ p : V × Fin m, 2 ^ p.2.val := 𝒢 fun p _ => hterm p
          _ = ∑ _v : V, ∑ j : Fin m, 2 ^ j.val := 𝔃 _
          _ = 𝒣 V * ∑ j ∈ 𝒨 m, 2 ^ j := by
              rw [𝒦, 𝒻, smul_eq_mul, Fin.sum_univ_eq_sum_range]
          _ = (2 ^ m - 1) * 𝒣 V := by
              have hgeom : ∀ n : ℕ, ∑ j ∈ 𝒨 n, 2 ^ j = 2 ^ n - 1 := by
                intro n; induction n with
                | zero => simp
                | succ n ihn =>
                  rw [𝓮, ihn, pow_succ]
                  have : 1 ≤ 2 ^ n := 𝕎
                  omega
              rw [hgeom m, mul_comm]
      exact lt_of_le_of_lt (le_trans hle hsum_le) he
    have hU_sub : U ⊆ E := by
      refine 𝔭.mpr fun p _ => ?_
      have hmem := 𝔩.mp hα p
      simp only [fam, 𝒱, 𝓉] at hmem
      rcases hmem with h0 | ⟨hsub, _⟩
      · rw [h0]; exact 𝔸 _
      · exact hsub.trans (hinc_sub p.1)
    have hcount : (E.powerset.filter (fun T => U ⊆ T)).card = 2 ^ (E \ U).card := by
      have hbij : E.powerset.filter (fun T => U ⊆ T) = (E \ U).powerset.image (fun A => U ∪ A) := by
        ext T
        simp only [𝒜, 𝔆, 𝒹]
        constructor
        · rintro ⟨hTE, hUT⟩
          refine ⟨T \ U, 𝕳 hTE le_rfl, 𝕬 hUT⟩
        · rintro ⟨A, hAE, rfl⟩
          exact ⟨𝕫 hU_sub (hAE.trans 𝕴), 𝕱⟩
      rw [hbij, 𝔜, 𝖉]
      intro A1 hA1 A2 hA2 heq
      rw [𝓑, 𝔆] at hA1 hA2
      have hd1 : Disjoint U A1 := 𝔬.mono_right hA1
      have hd2 : Disjoint U A2 := 𝔬.mono_right hA2
      have h1 : (U ∪ A1) \ U = A1 := 𝔑 hd1
      have h2 : (U ∪ A2) \ U = A2 := 𝔑 hd2
      dsimp only at heq
      rw [← h1, ← h2, heq]
    rw [𝕌, hcount]
    have hpos : 1 ≤ (E \ U).card := by
      rw [𝖈, 𝕽.mpr hU_sub]; omega
    have heven : 2 ∣ 2 ^ (E \ U).card := dvd_pow_self 2 (by omega)
    exact (𝔥 _ 2).mpr heven
  -- Empty subset T = ∅ contributes 1 to the sum, so there exists T ≠ ∅ with nonzero product!
  have hval_empty : (∏ p : V × Fin m,
      (1 + (((∅ ∩ inc p.1).card.choose (2 ^ p.2.val) : ℕ) : ZMod 2))) = (1 : ZMod 2) := by
    refine 𝓍 fun p _ => ?_
    have hpos : 0 < 2 ^ p.2.val := by positivity
    simp [Nat.choose_eq_zero_of_lt hpos]
  have hex_T : ∃ T ∈ E.powerset, T ≠ ∅ ∧
      (∏ p : V × Fin m, (1 + (((T ∩ inc p.1).card.choose (2 ^ p.2.val) : ℕ) : ZMod 2))) ≠ 0 := by
    by_contra hall; push Not at hall
    rw [← 𝒪 _ _ (𝖄 E), hval_empty] at hsum_zero
    have hrest : ∑ T ∈ E.powerset.erase ∅,
        ∏ p : V × Fin m, (1 + (((T ∩ inc p.1).card.choose (2 ^ p.2.val) : ℕ) : ZMod 2)) = 0 := 𝒭 fun T hT =>
        hall T (𝓂 hT) (𝓲.mpr (𝒤 hT))
    rw [hrest, add_zero] at hsum_zero
    exact one_ne_zero hsum_zero
  obtain ⟨T, hTE, hT_ne, hT_prod⟩ := hex_T
  rw [𝔆] at hTE
  have hdvd : ∀ v : V, 2 ^ m ∣ (T ∩ inc v).card := by
    intro v
    rw [two_pow_dvd_iff_choose_even]
    intro j hj
    have hne : (1 + (((T ∩ inc v).card.choose (2 ^ j) : ℕ) : ZMod 2)) ≠ 0 := fun h0 =>
      hT_prod (𝔅 (𝒠 (v, ⟨j, hj⟩)) h0)
    have hcast0 : (((T ∩ inc v).card.choose (2 ^ j) : ℕ) : ZMod 2) = 0 := by
      rcases 𝖔 (((T ∩ inc v).card.choose (2 ^ j) : ℕ) : ZMod 2) with hlt
      have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hcases (((T ∩ inc v).card.choose (2 ^ j) : ℕ) : ZMod 2) with hz | hz
      · exact hz
      · exfalso; apply hne; rw [hz]; decide
    exact Nat.dvd_iff_mod_eq_zero.mp ((𝔥 _ 2).mp hcast0)
  -- Build subgraph J from edge subset T
  let J : SimpleGraph V :=
    { Adj := fun u v => s(u, v) ∈ T
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => H.loopless.irrefl u (H.mem_edgeFinset.mp (hTE h))⟩ }
  have hJ_le : J ≤ H := fun u v h => H.mem_edgeFinset.mp (hTE h)
  have hJ_deg : ∀ v : V, J.degree v = (T ∩ inc v).card := by
    intro v
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1; ext e
    simp only [SimpleGraph.mem_incidenceFinset, 𝓛, inc]
    constructor
    · rintro ⟨heJ, hv⟩
      have heT : e ∈ T := by
        induction e using Sym2.ind with | _ a b => exact heJ
      exact ⟨heT, SimpleGraph.edgeSet_mono hJ_le heJ, hv⟩
    · rintro ⟨heT, _, hv⟩
      refine ⟨?_, hv⟩
      induction e using Sym2.ind with | _ a b => exact heT
  let S : Finset V := 𝒝.filter (fun v => J.degree v = 2 ^ m)
  have hdeg_cases : ∀ v : V, J.degree v = 0 ∨ J.degree v = 2 ^ m := by
    intro v
    have hle1 : J.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le hJ_le
    have hle2 : J.degree v ≤ 2 * 2 ^ m - 1 := le_trans hle1 (hΔ v)
    obtain ⟨q, hq⟩ := hJ_deg v ▸ hdvd v
    have hq_lt : q < 2 := by
      by_contra hge; push Not at hge
      have h1 : 2 ^ m * 2 ≤ 2 ^ m * q := 𝕇 _ hge
      have hpos : 1 ≤ 2 ^ m := 𝕎
      omega
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left; simpa using hq
    · right; simpa using hq
  have hS_ne : S.Nonempty := by
    obtain ⟨e, heT⟩ := 𝓲.mpr hT_ne
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : J.Adj u v := heT
      have hpos : 0 < J.degree u := by
        rw [← J.card_neighborFinset_eq_degree (v := u)]
        exact 𝓌.mpr ⟨v, (J.mem_neighborFinset u v).mpr hadj⟩
      rcases hdeg_cases u with h0 | hreg
      · omega
      · exact ⟨u, 𝒜.mpr ⟨𝒠 u, hreg⟩⟩
  refine ⟨S, J, hS_ne, hJ_le, fun u v huv => ?_, fun v hv => ?_⟩
  · have hpos : 0 < J.degree u := by
      rw [← J.card_neighborFinset_eq_degree (v := u)]
      exact 𝓌.mpr ⟨v, (J.mem_neighborFinset u v).mpr huv⟩
    rcases hdeg_cases u with h0 | hreg
    · omega
    · exact 𝒜.mpr ⟨𝒠 u, hreg⟩
  · convert (𝒜.mp hv).2

private lemma bipartite_nearly_regular_has_k_regular {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v) (hV : Nonempty V)
    (k : ℕ) (hk : 1 ≤ k) (gap : ℕ) (d' : ℝ)
    (havg : d' * (𝒣 V : ℝ) ≤ ∑ v : V, (H.degree v : ℝ))
    (hΔ : ∀ v, (H.degree v : ℝ) ≤ d' + (gap : ℝ))
    (hd'_big : 2 * ((2 ^ k : ℕ) : ℝ) * ((gap : ℝ) + 1) < d') :
    ∃ (S : Finset V) (J : SimpleGraph V),
      S.Nonempty ∧ J ≤ H ∧ (∀ u v, J.Adj u v → u ∈ S) ∧ ∀ v ∈ S, J.degree v = k := by
  classical
  let q : ℕ := 2 ^ k
  have hq_ge : k ≤ q := Nat.le_of_lt Nat.lt_two_pow_self
  have hq_ge2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simpa [q] using this
  have hd'_pos : 0 < d' := lt_trans (by positivity) hd'_big
  let D : ℕ := 𝓶 d' + gap
  have hΔ_nat : ∀ v, H.degree v ≤ D := fun v => by
    have h1 := hΔ v
    have h2 : (H.degree v : ℝ) < (𝓶 d' : ℝ) + 1 + (gap : ℝ) := by
      linarith [𝔉 d']
    have h3 : H.degree v < 𝓶 d' + gap + 1 := by
      exact_mod_cast (by push_cast; linarith : (H.degree v : ℝ) < ((𝓶 d' + gap + 1 : ℕ) : ℝ))
    omega
  have hD_le : (D : ℝ) ≤ d' + (gap : ℝ) := by
    dsimp only [D]; push_cast
    linarith [𝔓 hd'_pos.le]
  have hD_ge_2q : 2 * q - 1 ≤ D := by
    have h1 : (2 * q - 1 : ℝ) < d' := by
      have hgap1 : (1 : ℝ) ≤ (gap : ℝ) + 1 := by linarith [𝒬 (α := ℝ) gap]
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      nlinarith
    have h2 : (2 * q - 1 : ℕ) ≤ 𝓶 d' := by
      have : ((2 * q - 1 : ℕ) : ℝ) ≤ d' := by
        rw [𝓬 (by omega)]; push_cast; linarith
      exact 𝔒 this
    dsimp only [D]; omega
  obtain ⟨c, hcle, hcdeg, hccov, hcdisj⟩ := konig_bipartite_edge_partition H side hbip D hΔ_nat
  -- Average over all (2q - 1)-subsets of Fin D
  let r_sz : ℕ := 2 * q - 1
  have hr_pos : 1 ≤ r_sz := by omega
  have hr_le : r_sz ≤ D := hD_ge_2q
  let subs : Finset (Finset (Fin D)) := (𝒝 : Finset (Fin D)).powersetCard r_sz
  have hsubs_ne : subs.Nonempty := by
    rw [← 𝓌, 𝓦, 𝒻, 𝓢]
    exact 𝕘 hr_le
  -- Sum of edge counts over all c t equals H.edgeFinset.card
  have hsum_edges : ∑ t : Fin D, (c t).edgeFinset.card = H.edgeFinset.card := by
    rw [← 𝓓]
    · congr 1; ext e
      simp only [𝒳, 𝒠, true_and, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        constructor
        · rintro ⟨t, ht⟩; exact hcle t ht
        · exact fun h => hccov u v h
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [𝒲]
      intro e he1 he2
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with
      | _ u v => exact hcdisj t1 t2 hne u v ⟨he1, he2⟩
  -- Double count ∑_{A ∈ subs} ∑_{t ∈ A} |(c t).edgeFinset| = C(D-1, r_sz-1) * |E(H)|
  have hdouble : ∑ A ∈ subs, ∑ t ∈ A, (c t).edgeFinset.card =
      (D - 1).choose (r_sz - 1) * H.edgeFinset.card := by
    rw [← hsum_edges, 𝒧]
    have hswap : ∑ A ∈ subs, ∑ t ∈ A, (c t).edgeFinset.card =
        ∑ t : Fin D, (subs.filter (fun A => t ∈ A)).card * (c t).edgeFinset.card := by
      calc ∑ A ∈ subs, ∑ t ∈ A, (c t).edgeFinset.card
          = ∑ A ∈ subs, ∑ t : Fin D, if t ∈ A then (c t).edgeFinset.card else 0 := 𝒞 rfl fun A _ => by
              rw [← 𝒩, 𝓗, 𝓹]
        _ = ∑ t : Fin D, ∑ A ∈ subs, if t ∈ A then (c t).edgeFinset.card else 0 := 𝒰
        _ = ∑ t : Fin D, (subs.filter (fun A => t ∈ A)).card * (c t).edgeFinset.card := 𝒞 rfl fun t _ => by rw [← 𝒩, 𝒦, smul_eq_mul]
    rw [hswap]
    refine 𝒞 rfl fun t _ => ?_
    congr 1
    have hbij : subs.filter (fun A => t ∈ A) =
        (((𝒝 : Finset (Fin D)).erase t).powersetCard (r_sz - 1)).image (insert t) := by
      ext A
      simp only [subs, 𝒜, 𝓉, 𝒹, 𝒽, true_and]
      constructor
      · rintro ⟨hcard, htA⟩
        refine ⟨A.erase t, ⟨𝖂 t (𝒽 A), ?_⟩, 𝕾 htA⟩
        rw [𝓾 htA, hcard]
      · rintro ⟨B, ⟨hBsub, hBcard⟩, rfl⟩
        have htB : t ∉ B := fun h => (𝓆.mp (hBsub h)).1 rfl
        refine ⟨?_, 𝔁 t B⟩
        rw [𝒶 htB, hBcard]; omega
    rw [hbij, 𝔜, 𝓦, 𝓾 (𝒠 t), 𝒻, 𝓢]
    intro B1 hB1 B2 hB2 heq
    rw [𝓑, 𝓉] at hB1 hB2
    have ht1 : t ∉ B1 := fun h => (𝓆.mp (hB1.1 h)).1 rfl
    have ht2 : t ∉ B2 := fun h => (𝓆.mp (hB2.1 h)).1 rfl
    have h1 := congrArg (fun S => S.erase t) heq
    simpa [𝔷 ht1, 𝔷 ht2] using h1
  -- Pick A ∈ subs maximizing ∑_{t ∈ A} |(c t).edgeFinset|
  obtain ⟨A, hA_mem, hA_max⟩ := 𝓧 subs (fun A => ∑ t ∈ A, (c t).edgeFinset.card) hsubs_ne
  have hA_card : A.card = r_sz := (𝓉.mp hA_mem).2
  have hA_ge : D * (∑ t ∈ A, (c t).edgeFinset.card) ≥ r_sz * H.edgeFinset.card := by
    have h1 : subs.card * (∑ t ∈ A, (c t).edgeFinset.card) ≥ (D - 1).choose (r_sz - 1) * H.edgeFinset.card := by
      rw [← hdouble]
      calc ∑ B ∈ subs, ∑ t ∈ B, (c t).edgeFinset.card
          ≤ ∑ _B ∈ subs, ∑ t ∈ A, (c t).edgeFinset.card := 𝒢 fun B hB => hA_max B hB
        _ = subs.card * (∑ t ∈ A, (c t).edgeFinset.card) := by rw [𝒦, smul_eq_mul]
    have hsubs_card : subs.card = D.choose r_sz := by
      simp [subs, 𝓦]
    have hchoose_id : r_sz * D.choose r_sz = D * (D - 1).choose (r_sz - 1) := by
      have h1' := Nat.add_one_mul_choose_eq (D - 1) (r_sz - 1)
      have hD1 : D - 1 + 1 = D := by omega
      have hr1 : r_sz - 1 + 1 = r_sz := by omega
      rw [hD1, hr1] at h1'
      linarith
    have hpos_ch : 0 < (D - 1).choose (r_sz - 1) := 𝕘 (by omega)
    rw [hsubs_card] at h1
    have hmul : (D - 1).choose (r_sz - 1) * (r_sz * H.edgeFinset.card) ≤
        (D - 1).choose (r_sz - 1) * (D * ∑ t ∈ A, (c t).edgeFinset.card) := by
      calc (D - 1).choose (r_sz - 1) * (r_sz * H.edgeFinset.card)
          = r_sz * ((D - 1).choose (r_sz - 1) * H.edgeFinset.card) := by ring
        _ ≤ r_sz * (D.choose r_sz * ∑ t ∈ A, (c t).edgeFinset.card) := 𝕇 r_sz h1
        _ = (r_sz * D.choose r_sz) * ∑ t ∈ A, (c t).edgeFinset.card := by ring
        _ = (D * (D - 1).choose (r_sz - 1)) * ∑ t ∈ A, (c t).edgeFinset.card := by rw [hchoose_id]
        _ = (D - 1).choose (r_sz - 1) * (D * ∑ t ∈ A, (c t).edgeFinset.card) := by ring
    exact 𝔦 hmul hpos_ch
  -- Form H0 = union of c t for t ∈ A
  let H0 : SimpleGraph V :=
    { Adj := fun u v => ∃ t ∈ A, (c t).Adj u v
      symm := ⟨fun _ _ ⟨t, ht, h⟩ => ⟨t, ht, ((c t).adj_comm _ _).mp h⟩⟩
      loopless := ⟨fun u ⟨t, _, h⟩ => (c t).loopless.irrefl u h⟩ }
  have hH0_le : H0 ≤ H := fun _ _ ⟨t, _, h⟩ => hcle t h
  have hH0_Δ : ∀ v, H0.degree v ≤ 2 * 2 ^ k - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : H0.neighborFinset v = A.biUnion (fun t => (c t).neighborFinset v) := by
      ext w; simp [H0, SimpleGraph.mem_neighborFinset]
    rw [hnb]
    calc (A.biUnion fun t => (c t).neighborFinset v).card
        ≤ ∑ t ∈ A, ((c t).neighborFinset v).card := 𝔂
      _ ≤ ∑ _t ∈ A, 1 := 𝒢 fun t _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hcdeg t v
      _ = A.card := by simp
      _ = 2 * 2 ^ k - 1 := hA_card
  have hH0_edges : H0.edgeFinset.card = ∑ t ∈ A, (c t).edgeFinset.card := by
    rw [← 𝓓]
    · congr 1; ext e
      simp only [𝒳, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with | _ u v => rfl
    · intro t1 _ t2 _ hne
      change Disjoint _ _
      rw [𝒲]; intro e he1 he2
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with | _ u v => exact hcdisj t1 t2 hne u v ⟨he1, he2⟩
  have hH0_dense : (2 ^ k - 1) * 𝒣 V < H0.edgeFinset.card := by
    rw [hH0_edges]
    have hVpos : (0 : ℝ) < (𝒣 V : ℝ) := 𝓙.mpr 𝔎
    have hH_edges_r : d' * (𝒣 V : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) := by
      have h2 := H.sum_degrees_eq_twice_card_edges
      have h2r : (∑ v : V, (H.degree v : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast h2
      linarith
    have hA_ge_r : (r_sz : ℝ) * (H.edgeFinset.card : ℝ) ≤ (D : ℝ) * ((∑ t ∈ A, (c t).edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hA_ge
    have hr_val : (r_sz : ℝ) = 2 * (q : ℝ) - 1 := by
      dsimp only [r_sz]; rw [𝓬 (by omega)]; push_cast; ring
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      have : 1 ≤ D := le_trans hr_pos hr_le
      exact_mod_cast this
    have hstrict : (D : ℝ) * (((2 ^ k - 1) * 𝒣 V : ℕ) : ℝ) <
        (D : ℝ) * ((∑ t ∈ A, (c t).edgeFinset.card : ℕ) : ℝ) := by
      have h1 : (((2 ^ k - 1) * 𝒣 V : ℕ) : ℝ) = ((q : ℝ) - 1) * (𝒣 V : ℝ) := by
        rw [𝔕, 𝓬 (by omega)]; dsimp only [q]; push_cast; ring
      rw [h1]
      -- Need: 2 * D * (q - 1) < (2q - 1) * d', since 2 * D * (q - 1) ≤ 2 * (d' + gap) * (q - 1)
      -- and (2q - 1) * d' - 2 * (d' + gap) * (q - 1) = d' - 2 * (q - 1) * gap > 0!
      have hkey : 2 * (D : ℝ) * ((q : ℝ) - 1) < (2 * (q : ℝ) - 1) * d' := by
        have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
          linarith
        nlinarith [hD_le, hd'_big, 𝒬 (α := ℝ) gap]
      have h2 := mul_lt_mul_of_pos_right hkey hVpos
      nlinarith [hH_edges_r, hA_ge_r, hr_val]
    have hlt_r : (((2 ^ k - 1) * 𝒣 V : ℕ) : ℝ) < ((∑ t ∈ A, (c t).edgeFinset.card : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_left hstrict hD_pos.le
    exact_mod_cast hlt_r
  obtain ⟨S, Hq, hS_ne, hHq_le, hHq_supp, hHq_deg⟩ :=
    alon_friedland_kalai_two_pow k hk H0 hH0_Δ hH0_dense
  -- Restrict Hq to the induced subtype S, apply Hall's regular bipartite k-factor, lift back to V
  let HS : SimpleGraph {v : V // v ∈ S} :=
    { Adj := fun u v => Hq.Adj u.1 v.1
      symm := ⟨fun _ _ h => (Hq.adj_comm _ _).mp h⟩
      loopless := ⟨fun u h => Hq.loopless.irrefl u.1 h⟩ }
  have hHS_bip : ∀ u v : {v : V // v ∈ S}, HS.Adj u v → side u.1 ≠ side v.1 :=
    fun u v h => hbip u.1 v.1 (hH0_le (hHq_le h))
  have hHS_deg : ∀ v : {v : V // v ∈ S}, HS.degree v = q := by
    intro v
    dsimp only [q]
    rw [← HS.card_neighborFinset_eq_degree (v := v), ← hHq_deg v.1 v.2,
      ← Hq.card_neighborFinset_eq_degree (v := v.1)]
    refine 𝒿 (fun (w : {x : V // x ∈ S}) _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, hHq_supp w v.1 ((Hq.adj_comm _ _).mp hw)⟩, (HS.mem_neighborFinset v _).mpr hw, rfl⟩
  obtain ⟨JS, hJS_le, hJS_deg⟩ :=
    bipartite_regular_subgraph_of_le HS (fun v => side v.1) hHS_bip q k hHS_deg hq_ge
  let J : SimpleGraph V :=
    { Adj := fun u v => ∃ (hu : u ∈ S) (hv : v ∈ S), JS.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, (JS.adj_comm _ _).mp h⟩⟩
      loopless := ⟨fun u ⟨hu, _, h⟩ => JS.loopless.irrefl ⟨u, hu⟩ h⟩ }
  refine ⟨S, J, hS_ne, fun u v ⟨hu, hv, h⟩ => hH0_le (hHq_le (hJS_le h)),
    fun u _ ⟨hu, _, _⟩ => hu, fun v hv => ?_⟩
  have hdegJ : (J.neighborFinset v).card = k := by
    rw [← hJS_deg ⟨v, hv⟩, ← JS.card_neighborFinset_eq_degree (v := ⟨v, hv⟩)]
    refine 𝒿 (fun w hw => ⟨w, by
        rw [SimpleGraph.mem_neighborFinset] at hw; exact hw.2.1⟩) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      obtain ⟨_, _, hadj⟩ := hw; exact hadj
    · intro w1 _ w2 _ h; exact congrArg Subtype.val h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨w.1, (J.mem_neighborFinset v w.1).mpr ⟨hv, w.2, hw⟩, Subtype.ext rfl⟩
  convert (J.card_neighborFinset_eq_degree (v := v)).symm.trans hdegJ

/-! ### Section 3: Finite Bernoulli PMF, Product MGF Chernoff & CJMM Near-Regularization -/

private lemma exp_le_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    𝒡 x ≤ 1 + x + (3 / 4 : ℝ) * x ^ 2 := by
  have hb := 𝖟 hx (n := 2) (by norm_num)
  simp only [𝓮, 𝔪, pow_zero, 𝕏, 𝔯, div_one, pow_one, 𝕓, zero_add, Nat.succ_eq_add_one, 𝕒, 𝕙] at hb
  have habs : 𝒡 x - (1 + x) ≤ |x| ^ 2 * ((3 : ℝ) / (2 * 2)) :=
    le_trans (le_abs_self _) (by simpa [sq_abs] using hb)
  rw [sq_abs] at habs
  linarith

private lemma cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ 𝒡 x := by
  have h := 𝖕 hx 4
  simp only [𝓮, 𝔪, zero_add, pow_zero, pow_one, 𝕏, 𝕓, 𝕒,
    show Nat.factorial 3 = 6 by decide, 𝔯, 𝕙, div_one] at h
  have h1 : 0 ≤ (1 : ℝ) + x + x ^ 2 / 2 := by positivity
  linarith

private noncomputable def bernPMF {I : Type*} [Fintype I] (p : I → ℝ) (ω : I → Bool) : ℝ :=
  ∏ i : I, if ω i then p i else 1 - p i

private lemma bernPMF_nonneg {I : Type*} [Fintype I] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : I → Bool) : 0 ≤ bernPMF p ω := 𝔊 fun i _ => by
    split_ifs
    · exact (hp i).1
    · linarith [(hp i).2]

private lemma sum_prod_bool {I : Type*} [Fintype I] [DecidableEq I] (g : I → Bool → ℝ) :
    ∑ ω : I → Bool, ∏ i : I, g i (ω i) = ∏ i : I, (g i true + g i false) := by
  rw [← 𝓭]
  refine 𝓁 rfl fun i _ => ?_
  rw [𝕁]

private lemma sum_bernPMF {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    ∑ ω : I → Bool, bernPMF p ω = 1 := by
  unfold bernPMF
  rw [sum_prod_bool (fun i b => if b then p i else 1 - p i)]
  refine 𝓍 fun i _ => by simp

private lemma sum_bernPMF_single {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (i0 : I) :
    ∑ ω : I → Bool, bernPMF p ω * (if ω i0 then (1 : ℝ) else 0) = p i0 := by
  have hterm : ∀ ω : I → Bool,
      bernPMF p ω * (if ω i0 then (1 : ℝ) else 0) =
      ∏ i : I, (if i = i0 then (if ω i then p i else 0) else (if ω i then p i else 1 - p i)) := by
    intro ω
    unfold bernPMF
    rw [← 𝒺 _ _ (𝒠 i0),
      ← 𝒺 𝒝
        (fun i => if i = i0 then (if ω i then p i else 0) else (if ω i then p i else 1 - p i))
        (𝒠 i0)]
    have hrest : ∏ i ∈ 𝒝.erase i0,
        (if i = i0 then (if ω i then p i else 0) else (if ω i then p i else 1 - p i)) =
        ∏ i ∈ 𝒝.erase i0, (if ω i then p i else 1 - p i) := 𝓁 rfl fun i hi => if_neg (𝒤 hi)
    rw [hrest, if_pos rfl]
    cases ω i0 <;> simp [mul_comm]
  simp_rw [hterm]
  rw [sum_prod_bool (fun i b => if i = i0 then (if b then p i else 0) else (if b then p i else 1 - p i))]
  rw [← 𝒺 _ _ (𝒠 i0)]
  have hrest : ∏ i ∈ 𝒝.erase i0,
      ((if i = i0 then (if true then p i else 0) else (if true then p i else 1 - p i)) +
       (if i = i0 then (if false then p i else 0) else (if false then p i else 1 - p i))) = 1 := 𝓍 fun i hi => by simp [𝒤 hi]
  rw [hrest, mul_one]; simp

private lemma bernPMF_peel_block {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (B : Finset I) (c : ℝ) (G : (I → Bool) → ℝ)
    (hG : ∀ ω₁ ω₂ : I → Bool, (∀ i, i ∉ B → ω₁ i = ω₂ i) → G ω₁ = G ω₂) :
    ∑ ω : I → Bool, bernPMF p ω * G ω * (if ∀ i ∈ B, ω i = true then c else 1) =
      (1 - (∏ i ∈ B, p i) + (∏ i ∈ B, p i) * c) * ∑ ω : I → Bool, bernPMF p ω * G ω := by
  let P : I → Prop := fun i => i ∈ B
  let e : (I → Bool) ≃ (({i : I // P i} → Bool) × ({i : I // ¬ P i} → Bool)) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let wIn : ({i : I // P i} → Bool) → ℝ := fun ω1 => ∏ i : {i : I // P i}, if ω1 i then p i.1 else 1 - p i.1
  let wOut : ({i : I // ¬ P i} → Bool) → ℝ := fun ω2 => ∏ i : {i : I // ¬ P i}, if ω2 i then p i.1 else 1 - p i.1
  let Gout : ({i : I // ¬ P i} → Bool) → ℝ := fun ω2 => G (e.symm (fun _ => true, ω2))
  have hGeq : ∀ ω1 ω2, G (e.symm (ω1, ω2)) = Gout ω2 := fun ω1 ω2 => by
    apply hG
    intro i hi
    have hni : ¬ P i := hi
    have h1 : e.symm (ω1, ω2) i = ω2 ⟨i, hni⟩ := by simp [e, Equiv.piEquivPiSubtypeProd, hni]
    have h2 : e.symm (fun _ => true, ω2) i = ω2 ⟨i, hni⟩ := by simp [e, Equiv.piEquivPiSubtypeProd, hni]
    rw [h1, h2]
  have hpmf : ∀ ω1 ω2, bernPMF p (e.symm (ω1, ω2)) = wIn ω1 * wOut ω2 := fun ω1 ω2 => by
    unfold bernPMF
    rw [← 𝕥 P]
    dsimp only [wIn, wOut]
    congr 1
    · refine 𝓁 (by ext x; simp) fun i _ => by
        simp [e, Equiv.piEquivPiSubtypeProd, i.2]
    · refine 𝓁 (by ext x; simp) fun i _ => by
        simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  have hall_iff : ∀ ω1 ω2, (∀ i ∈ B, e.symm (ω1, ω2) i = true) ↔ (ω1 = fun _ => true) := fun ω1 ω2 => by
    constructor
    · intro h; ext ⟨i, hi⟩
      have h1 := h i hi
      simpa [e, Equiv.piEquivPiSubtypeProd, hi] using h1
    · intro h i hi
      have hPi : P i := hi
      rw [h]; simp [e, Equiv.piEquivPiSubtypeProd, hPi]
  have hwIn_sum : ∑ ω1 : {i : I // P i} → Bool, wIn ω1 = 1 :=
    sum_bernPMF (fun i : {i : I // P i} => p i.1)
  have hprod_B : ∏ i : {i : I // P i}, p i.1 = ∏ i ∈ B, p i := 𝕻 B p
  have hwIn_c : ∑ ω1 : {i : I // P i} → Bool, wIn ω1 * (if ω1 = fun _ => true then c else 1) =
      1 - (∏ i ∈ B, p i) + (∏ i ∈ B, p i) * c := by
    let allT : {i : I // P i} → Bool := fun _ => true
    have h1 := 𝒪 𝒝 (fun ω1 => wIn ω1 * (if ω1 = allT then c else 1)) (𝒠 allT)
    have h2 := 𝒪 𝒝 wIn (𝒠 allT)
    have hrest : ∑ ω1 ∈ 𝒝.erase allT, wIn ω1 * (if ω1 = allT then c else 1) =
        ∑ ω1 ∈ 𝒝.erase allT, wIn ω1 := 𝒞 rfl fun ω1 hω => by rw [if_neg (𝒤 hω), mul_one]
    have hallT_val : wIn allT = ∏ i ∈ B, p i := by simp [wIn, allT, hprod_B]
    rw [← h1, if_pos rfl, hrest, hallT_val]
    rw [hwIn_sum, hallT_val] at h2
    linarith
  have hLHS : ∑ ω : I → Bool, bernPMF p ω * G ω * (if ∀ i ∈ B, ω i = true then c else 1) =
      (∑ ω1 : {i : I // P i} → Bool, wIn ω1 * (if ω1 = fun _ => true then c else 1)) *
      (∑ ω2 : {i : I // ¬ P i} → Bool, wOut ω2 * Gout ω2) := by
    rw [← Equiv.sum_comp e.symm, 𝔃]
    simp_rw [hpmf, hGeq, hall_iff]
    rw [𝓄]
    refine 𝒞 rfl fun ω1 _ => ?_
    rw [𝒧]
    refine 𝒞 rfl fun ω2 _ => by ring
  have hRHS : ∑ ω : I → Bool, bernPMF p ω * G ω =
      (∑ ω1 : {i : I // P i} → Bool, wIn ω1) *
      (∑ ω2 : {i : I // ¬ P i} → Bool, wOut ω2 * Gout ω2) := by
    rw [← Equiv.sum_comp e.symm, 𝔃]
    simp_rw [hpmf, hGeq]
    rw [𝓄]
    refine 𝒞 rfl fun ω1 _ => ?_
    rw [𝒧]
    refine 𝒞 rfl fun ω2 _ => by ring
  rw [hLHS, hRHS, hwIn_sum, one_mul, hwIn_c]

private lemma bernPMF_disjoint_blocks_mgf {I R : Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    (p : I → ℝ) (B : R → Finset I) (S : Finset R)
    (hdisj : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 → Disjoint (B r1) (B r2))
    (G : (I → Bool) → ℝ)
    (hG : ∀ ω₁ ω₂ : I → Bool, (∀ i, i ∉ S.biUnion B → ω₁ i = ω₂ i) → G ω₁ = G ω₂)
    (t : ℝ) :
    ∑ ω : I → Bool, bernPMF p ω * G ω * 𝒡 (t * ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) =
      (∏ r ∈ S, (1 - (∏ i ∈ B r, p i) + (∏ i ∈ B r, p i) * 𝒡 t)) *
        ∑ ω : I → Bool, bernPMF p ω * G ω := by
  have hexp_prod : ∀ (T : Finset R) (ω : I → Bool), 𝒡 (t * ((T.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) =
      ∏ r ∈ T, if ∀ i ∈ B r, ω i = true then 𝒡 t else 1 := by
    intro T ω
    rw [𝒸, 𝔔, 𝒧, 𝖛]
    refine 𝓁 rfl fun r _ => by
      split_ifs <;> simp
  simp_rw [hexp_prod]
  induction S using 𝔶 with
  | empty => simp
  | @insert r0 S hr0 ih =>
    have hdisjS : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 → Disjoint (B r1) (B r2) :=
      fun r1 h1 r2 h2 => hdisj r1 (𝓥 h1) r2 (𝓥 h2)
    have hGS : ∀ ω₁ ω₂ : I → Bool, (∀ i, i ∉ S.biUnion B → ω₁ i = ω₂ i) → G ω₁ = G ω₂ := by
      intro ω₁ ω₂ heq
      -- Need peel on B r0 FIRST, where the remaining factor G * ∏_{r ∈ S} doesn't depend on B r0!
      exact hG ω₁ ω₂ fun i hi => heq i fun hiS =>
        hi (𝒳.mpr (let ⟨r, hr, hir⟩ := 𝒳.mp hiS; ⟨r, 𝓥 hr, hir⟩))
    have hterm_split : ∀ ω : I → Bool,
        bernPMF p ω * G ω * (∏ r ∈ insert r0 S, if ∀ i ∈ B r, ω i = true then 𝒡 t else 1) =
        bernPMF p ω * (G ω * ∏ r ∈ S, if ∀ i ∈ B r, ω i = true then 𝒡 t else 1) *
          (if ∀ i ∈ B r0, ω i = true then 𝒡 t else 1) := fun ω => by
      rw [𝕀 hr0]; ring
    simp_rw [hterm_split]
    have hGprod : ∀ ω₁ ω₂ : I → Bool, (∀ i, i ∉ B r0 → ω₁ i = ω₂ i) →
        G ω₁ * (∏ r ∈ S, if ∀ i ∈ B r, ω₁ i = true then 𝒡 t else 1) =
        G ω₂ * (∏ r ∈ S, if ∀ i ∈ B r, ω₂ i = true then 𝒡 t else 1) := by
      intro ω₁ ω₂ heq
      have h1 : G ω₁ = G ω₂ := hG ω₁ ω₂ fun i hi => heq i fun hir0 =>
        hi (𝒳.mpr ⟨r0, 𝔁 r0 S, hir0⟩)
      have h2 : (∏ r ∈ S, if ∀ i ∈ B r, ω₁ i = true then 𝒡 t else 1) =
          ∏ r ∈ S, if ∀ i ∈ B r, ω₂ i = true then 𝒡 t else 1 := by
        refine 𝓁 rfl fun r hr => ?_
        have hdj : Disjoint (B r0) (B r) :=
          hdisj r0 (𝔁 r0 S) r (𝓥 hr) (fun h => hr0 (h ▸ hr))
        have hiff : (∀ i ∈ B r, ω₁ i = true) ↔ (∀ i ∈ B r, ω₂ i = true) :=
          forall₂_congr fun i hi => by
            rw [heq i (𝖅.mp hdj hi)]
        simp [hiff]
      rw [h1, h2]
    rw [bernPMF_peel_block p (B r0) (𝒡 t) _ hGprod]
    have hsum_eq : ∑ ω : I → Bool, bernPMF p ω * (G ω * ∏ r ∈ S, if ∀ i ∈ B r, ω i = true then 𝒡 t else 1) =
        ∑ ω : I → Bool, bernPMF p ω * G ω * ∏ r ∈ S, if ∀ i ∈ B r, ω i = true then 𝒡 t else 1 := 𝒞 rfl fun ω _ => by ring
    rw [hsum_eq, ih hdisjS hGS, 𝕀 hr0, mul_assoc]

private lemma bernPMF_disjoint_blocks_fail_mgf {I R : Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    (p : I → ℝ) (B : R → Finset I) (S : Finset R)
    (hdisj : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 → Disjoint (B r1) (B r2))
    (G : (I → Bool) → ℝ)
    (hG : ∀ ω₁ ω₂ : I → Bool, (∀ i, i ∉ S.biUnion B → ω₁ i = ω₂ i) → G ω₁ = G ω₂)
    (t : ℝ) :
    ∑ ω : I → Bool, bernPMF p ω * G ω * 𝒡 (t * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ))) =
      (∏ r ∈ S, (1 - (1 - ∏ i ∈ B r, p i) + (1 - ∏ i ∈ B r, p i) * 𝒡 t)) *
        ∑ ω : I → Bool, bernPMF p ω * G ω := by
  have hrew : ∀ ω : I → Bool,
      bernPMF p ω * G ω * 𝒡 (t * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ))) = 𝒡 (t * (S.card : ℝ)) *
        (bernPMF p ω * G ω * 𝒡 ((-t) * ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ))) := fun ω => by
    rw [mul_sub, 𝖜, div_eq_mul_inv, ← 𝕛, ← neg_mul]; ring
  simp_rw [hrew]
  rw [← 𝒧, bernPMF_disjoint_blocks_mgf p B S hdisj G hG (-t), ← mul_assoc]
  congr 1
  have hexp_card : 𝒡 (t * (S.card : ℝ)) = ∏ _r ∈ S, 𝒡 t := by
    rw [𝓻, ← 𝓿, mul_comm]
  rw [hexp_card, ← 𝔣]
  refine 𝓁 rfl fun r _ => ?_
  have hcancel : 𝒡 t * 𝒡 (-t) = 1 := by rw [← 𝓏, add_neg_cancel, 𝖚]
  calc 𝒡 t * (1 - (∏ i ∈ B r, p i) + (∏ i ∈ B r, p i) * 𝒡 (-t))
      = 𝒡 t * (1 - ∏ i ∈ B r, p i) + (∏ i ∈ B r, p i) * (𝒡 t * 𝒡 (-t)) := by ring
    _ = 1 - (1 - ∏ i ∈ B r, p i) + (1 - ∏ i ∈ B r, p i) * 𝒡 t := by rw [hcancel]; ring

private lemma bernPMF_fail_lower_tail {I R : Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (B : R → Finset I) (S : Finset R)
    (hdisj : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 → Disjoint (B r1) (B r2))
    (q : ℝ) (hq : ∀ r ∈ S, ∏ i ∈ B r, p i = q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a s : ℝ) (hs : 0 < s) :
    ∑ ω : I → Bool, bernPMF p ω *
        (if ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) < a then (1 : ℝ) else 0) ≤ 𝒡 (s * a + (S.card : ℝ) * (1 - q) * (𝒡 (-s) - 1)) := by
  have hpt : ∀ ω : I → Bool,
      bernPMF p ω * (if ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) < a then (1 : ℝ) else 0) ≤ 𝒡 (s * a) * (bernPMF p ω * 1 * 𝒡 ((-s) * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)))) := by
    intro ω
    have hpmf := bernPMF_nonneg hp ω
    split_ifs with hlt
    · rw [mul_one]
      have harg : 0 ≤ s * a + (-s) * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) := by
        nlinarith
      have h1 : 𝒡 (s * a) * (bernPMF p ω * 𝒡 ((-s) * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)))) =
          bernPMF p ω * 𝒡 (s * a + (-s) * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ))) := by
        rw [𝓏]; ring
      rw [h1]
      exact le_mul_of_one_le_right hpmf (𝕕 harg)
    · rw [mul_zero]; positivity
  calc ∑ ω : I → Bool, bernPMF p ω *
          (if ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) < a then (1 : ℝ) else 0)
      ≤ ∑ ω : I → Bool, 𝒡 (s * a) * (bernPMF p ω * 1 * 𝒡 ((-s) * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)))) := 𝒢 fun ω _ => hpt ω
    _ = 𝒡 (s * a) * (∏ r ∈ S, (1 - (1 - ∏ i ∈ B r, p i) + (1 - ∏ i ∈ B r, p i) * 𝒡 (-s))) *
          ∑ ω : I → Bool, bernPMF p ω * 1 := by
        rw [← 𝒧, bernPMF_disjoint_blocks_fail_mgf p B S hdisj (fun _ => 1) (fun _ _ _ => rfl) (-s), mul_assoc]
    _ = 𝒡 (s * a) * (∏ _r ∈ S, (1 + (1 - q) * (𝒡 (-s) - 1))) := by
        have hsum1 : ∑ ω : I → Bool, bernPMF p ω * 1 = 1 := by simp_rw [mul_one]; exact sum_bernPMF p
        rw [hsum1, mul_one]
        congr 1; refine 𝓁 rfl fun r hr => by rw [hq r hr]; ring
    _ ≤ 𝒡 (s * a) * (∏ _r ∈ S, 𝒡 ((1 - q) * (𝒡 (-s) - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (𝓈 _).le
        refine 𝔄 (fun _ _ => ?_) (fun _ _ => ?_)
        · have : 1 + (1 - q) * (𝒡 (-s) - 1) = q + (1 - q) * 𝒡 (-s) := by ring
          rw [this]; positivity
        · linarith [𝓇 ((1 - q) * (𝒡 (-s) - 1))]
    _ = 𝒡 (s * a + (S.card : ℝ) * (1 - q) * (𝒡 (-s) - 1)) := by
        rw [𝓻, ← 𝓿, ← 𝓏]; ring_nf

private lemma bernPMF_fail_upper_tail_cond {I R : Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (B : R → Finset I) (S : Finset R)
    (hdisj : ∀ r1 ∈ S, ∀ r2 ∈ S, r1 ≠ r2 → Disjoint (B r1) (B r2))
    (G : (I → Bool) → ℝ) (hG_nn : ∀ ω, 0 ≤ G ω)
    (hG : ∀ ω₁ ω₂ : I → Bool, (∀ i, i ∉ S.biUnion B → ω₁ i = ω₂ i) → G ω₁ = G ω₂)
    (q : ℝ) (hq : ∀ r ∈ S, ∏ i ∈ B r, p i = q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a s : ℝ) (hs : 0 < s) :
    ∑ ω : I → Bool, bernPMF p ω * G ω *
        (if a ≤ ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) then (1 : ℝ) else 0) ≤ 𝒡 (-s * a + (S.card : ℝ) * (1 - q) * (𝒡 s - 1)) * ∑ ω : I → Bool, bernPMF p ω * G ω := by
  have hpt : ∀ ω : I → Bool,
      bernPMF p ω * G ω *
        (if a ≤ ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) then (1 : ℝ) else 0) ≤ 𝒡 (-s * a) * (bernPMF p ω * G ω * 𝒡 (s * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)))) := by
    intro ω
    have hnn : 0 ≤ bernPMF p ω * G ω := mul_nonneg (bernPMF_nonneg hp ω) (hG_nn ω)
    split_ifs with hge
    · rw [mul_one]
      have harg : 0 ≤ -s * a + s * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) := by
        nlinarith
      have h1 : 𝒡 (-s * a) * (bernPMF p ω * G ω * 𝒡 (s * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)))) =
          (bernPMF p ω * G ω) * 𝒡 (-s * a + s * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ))) := by
        rw [𝓏]; ring
      rw [h1]
      exact le_mul_of_one_le_right hnn (𝕕 harg)
    · rw [mul_zero]; positivity
  have hGsum_nn : 0 ≤ ∑ ω : I → Bool, bernPMF p ω * G ω := 𝒴 fun ω _ => mul_nonneg (bernPMF_nonneg hp ω) (hG_nn ω)
  calc ∑ ω : I → Bool, bernPMF p ω * G ω *
          (if a ≤ ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)) then (1 : ℝ) else 0)
      ≤ ∑ ω : I → Bool, 𝒡 (-s * a) * (bernPMF p ω * G ω * 𝒡 (s * ((S.card : ℝ) - ((S.filter (fun r => ∀ i ∈ B r, ω i = true)).card : ℝ)))) := 𝒢 fun ω _ => hpt ω
    _ = 𝒡 (-s * a) * (∏ r ∈ S, (1 - (1 - ∏ i ∈ B r, p i) + (1 - ∏ i ∈ B r, p i) * 𝒡 s)) *
          ∑ ω : I → Bool, bernPMF p ω * G ω := by
        rw [← 𝒧, bernPMF_disjoint_blocks_fail_mgf p B S hdisj G hG s, mul_assoc]
    _ = 𝒡 (-s * a) * (∏ _r ∈ S, (1 + (1 - q) * (𝒡 s - 1))) *
          ∑ ω : I → Bool, bernPMF p ω * G ω := by
        congr 2; refine 𝓁 rfl fun r hr => by rw [hq r hr]; ring
    _ ≤ 𝒡 (-s * a) * (∏ _r ∈ S, 𝒡 ((1 - q) * (𝒡 s - 1))) *
          ∑ ω : I → Bool, bernPMF p ω * G ω := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (𝓈 _).le) hGsum_nn
        refine 𝔄 (fun _ _ => ?_) (fun _ _ => ?_)
        · have : 1 + (1 - q) * (𝒡 s - 1) = q + (1 - q) * 𝒡 s := by ring
          rw [this]; positivity
        · linarith [𝓇 ((1 - q) * (𝒡 s - 1))]
    _ = 𝒡 (-s * a + (S.card : ℝ) * (1 - q) * (𝒡 s - 1)) *
          ∑ ω : I → Bool, bernPMF p ω * G ω := by
        rw [𝓻, ← 𝓿, ← 𝓏]; ring_nf

private lemma cap_max_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (B : ℕ) :
    ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj), H' ≤ H ∧ (∀ v, H'.degree v ≤ B) ∧
      ∑ v : V, (H.degree v - H'.degree v) ≤ 2 * ∑ v : V, (H.degree v - B) := by
  suffices h : ∀ e : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj], (∑ v : V, (K.degree v - B)) ≤ e →
      ∃ (K' : SimpleGraph V) (_ : DecidableRel K'.Adj), K' ≤ K ∧ (∀ v, K'.degree v ≤ B) ∧
        ∑ v : V, (K.degree v - K'.degree v) ≤ 2 * ∑ v : V, (K.degree v - B) by
    exact h (∑ v : V, (H.degree v - B)) H le_rfl
  intro e
  induction e with
  | zero =>
    intro K _ he
    have h0 : ∑ v : V, (K.degree v - B) = 0 := 𝔰 he
    have hdeg : ∀ v, K.degree v ≤ B := fun v => by
      have := 𝔧.mp h0 v (𝒠 v)
      omega
    exact ⟨K, inferInstance, le_rfl, hdeg, by simp⟩
  | succ e ih =>
    intro K _ he
    by_cases hall : ∀ v, K.degree v ≤ B
    · exact ⟨K, inferInstance, le_rfl, hall, by simp⟩
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hpos : 0 < K.degree u := by omega
      rw [← K.card_neighborFinset_eq_degree (v := u)] at hpos
      obtain ⟨w, hw⟩ := 𝓌.mp hpos
      rw [SimpleGraph.mem_neighborFinset] at hw
      have huw_ne : u ≠ w := K.ne_of_adj hw
      let K1 : SimpleGraph V :=
        { Adj := fun a b => K.Adj a b ∧ s(a, b) ≠ s(u, w)
          symm := ⟨fun a b ⟨h, hne⟩ => ⟨(K.adj_comm a b).mp h, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun a ⟨h, _⟩ => K.loopless.irrefl a h⟩ }
      let _ : DecidableRel K1.Adj := fun a b => inferInstanceAs (Decidable (K.Adj a b ∧ s(a, b) ≠ s(u, w)))
      have hK1_le : K1 ≤ K := fun _ _ h => h.1
      have hdeg_u : K1.degree u + 1 = K.degree u := by
        have h1 : K.neighborFinset u = insert w (K1.neighborFinset u) := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, 𝒱, K1]
          constructor
          · intro hx
            by_cases hxw : x = w
            · left; exact hxw
            · right; refine ⟨hx, fun heq => hxw ?_⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exact absurd h1 huw_ne
          · rintro (rfl | ⟨hx, _⟩); exact hw; exact hx
        have hnot : w ∉ K1.neighborFinset u := by simp [SimpleGraph.mem_neighborFinset, K1]
        rw [← K.card_neighborFinset_eq_degree (v := u), ← K1.card_neighborFinset_eq_degree (v := u),
          h1, 𝒶 hnot]
      have hdeg_w : K1.degree w + 1 = K.degree w := by
        have h1 : K.neighborFinset w = insert u (K1.neighborFinset w) := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, 𝒱, K1]
          constructor
          · intro hx
            by_cases hxu : x = u
            · left; exact hxu
            · right; refine ⟨hx, fun heq => hxu ?_⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm huw_ne
              · exact h2
          · rintro (hxu | ⟨hx, _⟩)
            · subst hxu; exact (K.adj_comm _ _).mp hw
            · exact hx
        have hnot : u ∉ K1.neighborFinset w := by
          simp [SimpleGraph.mem_neighborFinset, K1, Sym2.eq_swap]
        rw [← K.card_neighborFinset_eq_degree (v := w), ← K1.card_neighborFinset_eq_degree (v := w),
          h1, 𝒶 hnot]
      have hdeg_other : ∀ v : V, v ≠ u → v ≠ w → K1.degree v = K.degree v := by
        intro v hvu hvw
        rw [← K.card_neighborFinset_eq_degree (v := v), ← K1.card_neighborFinset_eq_degree (v := v)]
        congr 1; ext x; simp only [SimpleGraph.mem_neighborFinset, K1, and_iff_left_iff_imp]
        intro _ heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hvu h1; exact hvw h1
      have hexc_drop : (∑ v : V, (K1.degree v - B)) + 1 ≤ ∑ v : V, (K.degree v - B) := by
        have hterm : ∀ v : V, (K1.degree v - B) + (if v = u then 1 else 0) ≤ K.degree v - B := by
          intro v
          by_cases hvu : v = u
          · subst hvu; rw [if_pos rfl]; omega
          · rw [if_neg hvu, add_zero]
            have := SimpleGraph.degree_le_of_le (v := v) hK1_le
            omega
        have hsum := 𝒢 (s := (𝒝 : Finset V)) fun v _ => hterm v
        rw [𝒷, 𝔾, if_pos (𝒠 u)] at hsum
        exact hsum
      obtain ⟨K', hdecK', hK'_le, hK'_deg, hK'_sum⟩ := ih K1 (by omega)
      refine ⟨K', hdecK', hK'_le.trans hK1_le, hK'_deg, ?_⟩
      have hsplit : ∑ v : V, (K.degree v - K'.degree v) =
          (∑ v : V, (K.degree v - K1.degree v)) + ∑ v : V, (K1.degree v - K'.degree v) := by
        rw [← 𝒷]
        refine 𝒞 rfl fun v _ => ?_
        have h1 : K1.degree v ≤ K.degree v := SimpleGraph.degree_le_of_le hK1_le
        have h2 : K'.degree v ≤ K1.degree v := SimpleGraph.degree_le_of_le hK'_le
        omega
      have hstep2 : ∑ v : V, (K.degree v - K1.degree v) = 2 := by
        rw [← 𝒪 _ _ (𝒠 u)]
        have hw_mem : w ∈ 𝒝.erase u := 𝓆.mpr ⟨huw_ne.symm, 𝒠 w⟩
        rw [← 𝒪 _ _ hw_mem]
        have hrest : ∑ v ∈ (𝒝.erase u).erase w, (K.degree v - K1.degree v) = 0 := 𝒭 fun v hv => by
            have hvw := 𝒤 hv
            have hvu := 𝒤 (𝓂 hv)
            rw [hdeg_other v hvu hvw, Nat.sub_self]
        rw [hrest]; omega
      rw [hsplit, hstep2]
      calc 2 + ∑ v : V, (K1.degree v - K'.degree v)
          ≤ 2 + 2 * ∑ v : V, (K1.degree v - B) := Nat.add_le_add_left hK'_sum 2
        _ ≤ 2 * ∑ v : V, (K.degree v - B) := by omega

private lemma cjmm_exp_b {ε Δ m : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hΔ_pos : 0 < Δ)
    (hm : (1 - (7 / 4 : ℝ) * ε) * Δ < m) :
    (1 / 16 : ℝ) * ((7 / 4 : ℝ) * ε * Δ) + m * (1 - (1 - ε) ^ 2) * (𝒡 (-(1 / 16 : ℝ)) - 1) ≤
      -(ε * Δ / 500) := by
  have hquad : 𝒡 (-(1 / 16 : ℝ)) - 1 ≤ -(61 / 1024 : ℝ) := by
    have hq := exp_le_quadratic (x := -(1 / 16 : ℝ)) (by norm_num)
    linarith
  have hprod_ge : (15 / 8 : ℝ) * ε * Δ ≤ m * (1 - (1 - ε) ^ 2) := by
    have h2 : (199 / 100 : ℝ) * ε ≤ 1 - (1 - ε) ^ 2 := by nlinarith only [hε_pos, hε_le]
    have h3 : (393 / 400 : ℝ) * Δ ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := by nlinarith only [hε_pos, hε_le, hΔ_pos]
    nlinarith only [hm, h2, h3, hε_pos, hΔ_pos]
  have hmul : m * (1 - (1 - ε) ^ 2) * (𝒡 (-(1 / 16 : ℝ)) - 1) ≤
      ((15 / 8 : ℝ) * ε * Δ) * (-(61 / 1024 : ℝ)) := by
    calc m * (1 - (1 - ε) ^ 2) * (𝒡 (-(1 / 16 : ℝ)) - 1)
        ≤ m * (1 - (1 - ε) ^ 2) * (-(61 / 1024 : ℝ)) :=
          mul_le_mul_of_nonneg_left hquad (by nlinarith only [hprod_ge, hε_pos, hΔ_pos])
      _ ≤ ((15 / 8 : ℝ) * ε * Δ) * (-(61 / 1024 : ℝ)) :=
          mul_le_mul_of_nonpos_right hprod_ge (by norm_num)
  nlinarith only [hmul, hε_pos, hΔ_pos]

private lemma cjmm_exp_ul {ε d m t : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hεd : (10 ^ 6 : ℝ) ≤ ε * d) (hm : d ≤ m) (ht : 1 ≤ t) :
    -(1 / 6 : ℝ) * ((m - d) + (5 / 4 : ℝ) * ε * d + t - 1) + m * (1 - (1 - ε)) * (𝒡 (1 / 6 : ℝ) - 1) ≤
      -((t + ε * d) / 60) := by
  have hd_pos : 0 < d := by nlinarith only [hε_pos, hεd]
  have hquad : 𝒡 (1 / 6 : ℝ) - 1 ≤ 3 / 16 := by
    have hq := exp_le_quadratic (x := 1 / 6) (by norm_num); linarith
  have hsub : m * (1 - (1 - ε)) * (𝒡 (1 / 6 : ℝ) - 1) ≤ m * ε * (3 / 16) := by
    have hnn : 0 ≤ m * ε := by nlinarith only [hd_pos, hm, hε_pos]
    have heq : m * (1 - (1 - ε)) = m * ε := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hquad hnn
  have hmd_neg : (m - d) * (ε * (3 / 16 : ℝ) - 1 / 6) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith only [hsub, hmd_neg, hεd, ht]

private lemma cjmm_exp_uh {ε d m t : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hεd : (10 ^ 6 : ℝ) ≤ ε * d) (hm : (1 + 5 * ε) * d ≤ m) (ht : 1 ≤ t) :
    -(1 / 2 : ℝ) * ((m - (1 + 5 * ε) * d) + (25 / 4 : ℝ) * ε * d + t - 1) +
      m * (1 - (1 - ε) ^ 2) * (𝒡 (1 / 2 : ℝ) - 1) ≤ -((t + ε * d) / 60) := by
  have hd_pos : 0 < d := by nlinarith only [hε_pos, hεd]
  have hquad : 𝒡 (1 / 2 : ℝ) - 1 ≤ 11 / 16 := by
    have hq := exp_le_quadratic (x := 1 / 2) (by norm_num); linarith
  have h1q : 1 - (1 - ε) ^ 2 ≤ 2 * ε := by nlinarith only [hε_pos]
  have hsub : m * (1 - (1 - ε) ^ 2) * (𝒡 (1 / 2 : ℝ) - 1) ≤ m * (2 * ε) * (11 / 16) := by
    have hm_nn : 0 ≤ m := by nlinarith only [hd_pos, hε_pos, hm]
    have hq_nn : 0 ≤ 1 - (1 - ε) ^ 2 := by nlinarith only [hε_pos, hε_le]
    have hexp_nn : 0 ≤ 𝒡 (1 / 2 : ℝ) - 1 := by linarith [𝓇 (1 / 2 : ℝ)]
    calc m * (1 - (1 - ε) ^ 2) * (𝒡 (1 / 2        : ℝ) - 1)
        ≤ m * (2 * ε) * (𝒡 (1 / 2 : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1q hm_nn) hexp_nn
      _ ≤ m * (2 * ε) * (11 / 16) :=
          mul_le_mul_of_nonneg_left hquad (by nlinarith only [hm_nn, hε_pos])
  have hmd_neg : (m - (1 + 5 * ε) * d) * ((2 * ε) * (11 / 16 : ℝ) - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hε2 : ε * (ε * d) ≤ (1 / 100 : ℝ) * (ε * d) := by nlinarith only [hε_le, hεd]
  nlinarith only [hsub, hmd_neg, hε2, hεd, ht]

private lemma cjmm_geom_sum {x : ℝ} (hx : (10 ^ 6 : ℝ) ≤ x) (N : ℕ) :
    ∑ t ∈ 𝓖 1 N, 𝒡 (-(((t : ℝ) + x) / 60)) ≤ 𝒡 (-(x / 100)) := by
  have hfactor : ∀ t : ℕ, 𝒡 (-(((t : ℝ) + x) / 60)) = 𝒡 (-(x / 60)) * (𝒡 (-(1 / 60 : ℝ))) ^ t := fun t => by
    rw [← 𝓿, ← 𝓏]; congr 1; ring
  simp_rw [hfactor]
  rw [← 𝒧]
  have hr_lt1 : 𝒡 (-(1 / 60 : ℝ)) < 1 := 𝖝.mpr (by norm_num)
  have hr_le : 𝒡 (-(1 / 60 : ℝ)) ≤ 60 / 61 := by
    rw [𝕛]
    have h1 : (61 / 60 : ℝ) ≤ 𝒡 (1 / 60 : ℝ) := by linarith [𝓇 (1 / 60 : ℝ)]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 61 / 60) h1
    linarith
  have hsum_le : ∑ t ∈ 𝓖 1 N, (𝒡 (-(1 / 60 : ℝ))) ^ t ≤ 61 := by
    have hsub : 𝓖 1 N ⊆ 𝒨 (N + 1) := by
      intro t ht; simp only [𝔛, 𝔐] at ht ⊢; omega
    calc ∑ t ∈ 𝓖 1 N, (𝒡 (-(1 / 60 : ℝ))) ^ t
        ≤ ∑ t ∈ 𝒨 (N + 1), (𝒡 (-(1 / 60 : ℝ))) ^ t := 𝒥 hsub fun _ _ _ => pow_nonneg (𝓈 _).le _
      _ = (1 - (𝒡 (-(1 / 60 : ℝ))) ^ (N + 1)) / (1 - 𝒡 (-(1 / 60 : ℝ))) := by
          rw [geom_sum_eq hr_lt1.ne]
          have hne1 : (1 : ℝ) - 𝒡 (-(1 / 60 : ℝ)) ≠ 0 := by linarith
          have hne2 : 𝒡 (-(1 / 60 : ℝ)) - 1 ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring
      _ ≤ 1 / (1 / 61 : ℝ) := by
          have hnum : 1 - (𝒡 (-(1 / 60 : ℝ))) ^ (N + 1) ≤ 1 := by
            linarith [pow_nonneg (𝓈 (-(1 / 60 : ℝ))).le (N + 1)]
          have hden : (1 / 61 : ℝ) ≤ 1 - 𝒡 (-(1 / 60 : ℝ)) := by linarith
          exact div_le_div₀ (by norm_num) hnum (by norm_num) hden
      _ = 61 := by norm_num
  have h61_le : (61 : ℝ) * 𝒡 (-(x / 60)) ≤ 𝒡 (-(x / 100)) := by
    have h1 : (61 : ℝ) ≤ 𝒡 (x / 150) := by linarith [𝓇 (x / 150)]
    have h3 := mul_le_mul_of_nonneg_right h1 (𝓈 (-(x / 60))).le
    rw [← 𝓏] at h3
    have harg : x / 150 + -(x / 60) = -(x / 100) := by ring
    rwa [harg] at h3
  calc 𝒡 (-(x / 60)) * ∑ t ∈ 𝓖 1 N, (𝒡 (-(1 / 60                        : ℝ))) ^ t
      ≤ 𝒡 (-(x / 60)) * 61 := mul_le_mul_of_nonneg_left hsum_le (𝓈 _).le
    _ = 61 * 𝒡 (-(x / 60)) := mul_comm _ _
    _ ≤ 𝒡 (-(x / 100)) := h61_le

private lemma cjmm_exp_absorb {ε d Δ : ℝ} (hε_pos : 0 < ε) (hεd : (10 ^ 6 : ℝ) ≤ ε * d) (hdΔ : d ≤ Δ) :
    4 * 𝒡 (-(ε * d / 100)) + 16 * (ε * Δ) * 𝒡 (-(ε * Δ / 500)) ≤ 𝒡 (-(ε * d / 1000)) := by
  have habsorb1 : 4 * 𝒡 (-(ε * d / 100)) ≤ (1 / 2 : ℝ) * 𝒡 (-(ε * d / 1000)) := by
    have h1 : (8 : ℝ) ≤ 𝒡 (9 * ε * d / 1000) := by linarith [𝓇 (9 * ε * d / 1000)]
    have h2 := mul_le_mul_of_nonneg_right h1 (𝓈 (-(ε * d / 100))).le
    rw [← 𝓏] at h2
    have harg : 9 * ε * d / 1000 + -(ε * d / 100) = -(ε * d / 1000) := by ring
    rw [harg] at h2; linarith
  have habsorb2 : 16 * (ε * Δ) * 𝒡 (-(ε * Δ / 500)) ≤ (1 / 2 : ℝ) * 𝒡 (-(ε * d / 1000)) := by
    have hεΔ : (10 ^ 6 : ℝ) ≤ ε * Δ := by nlinarith only [hε_pos, hεd, hdΔ]
    have h32 : 32 * (ε * Δ) ≤ 𝒡 (ε * Δ / 1000) := by
      have hcu := cube_div_six_le_exp (x := ε * Δ / 1000) (by linarith)
      have hu : (1000 : ℝ) ≤ ε * Δ / 1000 := by linarith
      nlinarith only [hcu, hu, sq_nonneg (ε * Δ / 1000 - 1000)]
    have hmul := mul_le_mul_of_nonneg_right h32 (𝓈 (-(ε * Δ / 500))).le
    rw [← 𝓏] at hmul
    have harg : ε * Δ / 1000 + -(ε * Δ / 500) = -(ε * Δ / 1000) := by ring
    rw [harg] at hmul
    have hmono : 𝒡 (-(ε * Δ / 1000)) ≤ 𝒡 (-(ε * d / 1000)) :=
      𝕖.mpr (by nlinarith only [hε_pos, hdΔ])
    linarith
  linarith

private lemma bernPMF_markov4 {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (X : (I → Bool) → ℝ) (B : ℝ)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hB_pos : 0 < B) (hE : (∑ ω : I → Bool, bernPMF p ω * X ω) ≤ B) :
    ∑ ω : I → Bool, bernPMF p ω * (if 4 * B < X ω then (1 : ℝ) else 0) < 1 / 4 := by
  by_cases hex : ∃ ω : I → Bool, 0 < bernPMF p ω ∧ 4 * B < X ω
  · obtain ⟨ω0, hpmf0, hX0⟩ := hex
    have hstrict : ∑ ω : I → Bool, bernPMF p ω * (if 4 * B < X ω then 4 * B else 0) <
        ∑ ω : I → Bool, bernPMF p ω * X ω := by
      refine 𝓺 (fun ω _ => ?_) ⟨ω0, 𝒠 ω0, ?_⟩
      · split_ifs with hlt
        · exact mul_le_mul_of_nonneg_left hlt.le (bernPMF_nonneg hp ω)
        · rw [mul_zero]; exact mul_nonneg (bernPMF_nonneg hp ω) (hX_nn ω)
      · rw [if_pos hX0]; exact mul_lt_mul_of_pos_left hX0 hpmf0
    have hfac : ∑ ω : I → Bool, bernPMF p ω * (if 4 * B < X ω then 4 * B else 0) =
        4 * B * ∑ ω : I → Bool, bernPMF p ω * (if 4 * B < X ω then (1 : ℝ) else 0) := by
      rw [𝒧]
      refine 𝒞 rfl fun ω _ => by split_ifs <;> ring
    rw [hfac] at hstrict
    nlinarith only [hstrict, hE, hB_pos]
  · push Not at hex
    have h0 : ∑ ω : I → Bool, bernPMF p ω * (if 4 * B < X ω then (1 : ℝ) else 0) = 0 := 𝒭 fun ω _ => by
        by_cases hlt : 4 * B < X ω
        · have hpmf0 : bernPMF p ω = 0 := le_antisymm (by
            by_contra hpos; push Not at hpos; linarith [hex ω hpos]) (bernPMF_nonneg hp ω)
          rw [hpmf0, zero_mul]
        · rw [if_neg hlt, mul_zero]
    rw [h0]; norm_num

private lemma cjmm_one_step_combine {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (d Δ ε : ℝ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) (hεd : (10 ^ 6 : ℝ) ≤ ε * d)
    (hΔ_ge : (1 + 10 * ε) * d ≤ Δ) (hdeg_hi : ∀ v, (G.degree v + f v : ℝ) ≤ Δ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (keptV : (I → Bool) → V → Prop) (V' : (I → Bool) → Finset V)
    (hV'_eq : ∀ ω, V' ω = 𝒝.filter (fun v => keptV ω v))
    (G' : (I → Bool) → SimpleGraph V) [∀ ω, DecidableRel (G' ω).Adj]
    (hG'_le : ∀ ω, G' ω ≤ G) (hG'_kept : ∀ ω u v, (G' ω).Adj u v → keptV ω u)
    (f' : (I → Bool) → V → ℕ) (hf'_le : ∀ ω v, f' ω v ≤ f v)
    (hEa : ∑ ω : I → Bool, bernPMF p ω * ((𝒣 V : ℝ) - ((V' ω).card : ℝ)) ≤ ε * (𝒣 V : ℝ))
    (hEb : ∑ ω : I → Bool, bernPMF p ω *
      (((V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ))).card : ℝ) ≤
      (𝒣 V : ℝ) * 𝒡 (-(ε * Δ / 500)))
    (hEc : ∑ ω : I → Bool, bernPMF p ω *
      (∑ v ∈ V' ω, ((𝔢 ((1 - (5 / 4 : ℝ) * ε) * d) - ((G' ω).degree v + f' ω v) : ℕ) : ℝ)) ≤
      (𝒣 V : ℝ) * 𝒡 (-(ε * d / 100))) :
    ∃ (W : Finset V) (G'' : SimpleGraph V) (_ : DecidableRel G''.Adj) (f'' : V → ℕ),
      (1 - 4 * ε) * (𝒣 V : ℝ) ≤ (W.card : ℝ) ∧
      G'' ≤ G ∧ (∀ u v, G''.Adj u v → u ∈ W) ∧
      (∑ v ∈ W, (f'' v : ℝ)) ≤ (∑ v : V, (f v : ℝ)) + (𝒣 V : ℝ) * 𝒡 (-(ε * d / 1000)) ∧
      ∀ v ∈ W, (1 - (5 / 4 : ℝ) * ε) * d ≤ (G''.degree v + f'' v : ℝ) ∧
        (G''.degree v + f'' v : ℝ) ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := by
  have hd_pos : 0 < d := by nlinarith only [hε_pos, hεd]
  have hΔ_pos : 0 < Δ := by nlinarith only [hd_pos, hε_pos, hΔ_ge]
  let targetLo : ℕ := 𝔢 ((1 - (5 / 4 : ℝ) * ε) * d)
  let gDef : (I → Bool) → V → ℕ := fun ω v => targetLo - ((G' ω).degree v + f' ω v)
  by_cases hVempty : 𝒣 V = 0
  · refine ⟨∅, ⊥, inferInstance, fun _ => 0, by simp [hVempty], bot_le, fun _ _ h => False.elim h,
      by simp [hVempty]; exact 𝒴 fun _ _ => 𝒬 _,
      fun _ h => absurd h (𝔵 _)⟩
  have hVpos : (0 : ℝ) < (𝒣 V : ℝ) := 𝓙.mpr (𝓷 hVempty)
  let Xa : (I → Bool) → ℝ := fun ω => (𝒣 V : ℝ) - ((V' ω).card : ℝ)
  let Xb : (I → Bool) → ℝ := fun ω => (((V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ))).card : ℝ)
  let Xc : (I → Bool) → ℝ := fun ω => ∑ v ∈ V' ω, (gDef ω v : ℝ)
  let Ba : ℝ := ε * (𝒣 V : ℝ)
  let Bb : ℝ := (𝒣 V : ℝ) * 𝒡 (-(ε * Δ / 500))
  let Bc : ℝ := (𝒣 V : ℝ) * 𝒡 (-(ε * d / 100))
  have hPa := bernPMF_markov4 hp Xa Ba (fun ω => by
    dsimp only [Xa]; have hle : (V' ω).card ≤ 𝒣 V := 𝖊 _
    have hler : ((V' ω).card : ℝ) ≤ (𝒣 V : ℝ) := by exact_mod_cast hle
    linarith) (by positivity) hEa
  have hPb := bernPMF_markov4 hp Xb Bb (fun ω => 𝒬 _) (by positivity) hEb
  have hPc := bernPMF_markov4 hp Xc Bc (fun ω => 𝒴 fun _ _ => 𝒬 _) (by positivity) hEc
  have hex_good : ∃ ω : I → Bool, Xa ω ≤ 4 * Ba ∧ Xb ω ≤ 4 * Bb ∧ Xc ω ≤ 4 * Bc := by
    by_contra hnone; push Not at hnone
    have hge1 : ∀ ω : I → Bool, (1 : ℝ) ≤
        (if 4 * Ba < Xa ω then (1 : ℝ) else 0) +
        (if 4 * Bb < Xb ω then (1 : ℝ) else 0) +
        (if 4 * Bc < Xc ω then (1 : ℝ) else 0) := by
      intro ω
      by_cases ha : 4 * Ba < Xa ω
      · rw [if_pos ha]
        have h1 : (0 : ℝ) ≤ (if 4 * Bb < Xb ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ (if 4 * Bc < Xc ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith only [h1, h2]
      · by_cases hb : 4 * Bb < Xb ω
        · rw [if_pos hb, if_neg ha]
          have h2 : (0 : ℝ) ≤ (if 4 * Bc < Xc ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith only [h2]
        · have hc : 4 * Bc < Xc ω := hnone ω (le_of_not_gt ha) (le_of_not_gt hb)
          rw [if_pos hc, if_neg ha, if_neg hb]
          norm_num
    have hsum_ge : (1 : ℝ) ≤
        (∑ ω : I → Bool, bernPMF p ω * (if 4 * Ba < Xa ω then (1 : ℝ) else 0)) +
        (∑ ω : I → Bool, bernPMF p ω * (if 4 * Bb < Xb ω then (1 : ℝ) else 0)) +
        (∑ ω : I → Bool, bernPMF p ω * (if 4 * Bc < Xc ω then (1 : ℝ) else 0)) := by
      calc (1 : ℝ) = ∑ ω : I → Bool, bernPMF p ω := (sum_bernPMF p).symm
        _ ≤ ∑ ω : I → Bool, bernPMF p ω *
              ((if 4 * Ba < Xa ω then (1 : ℝ) else 0) +
               (if 4 * Bb < Xb ω then (1 : ℝ) else 0) +
               (if 4 * Bc < Xc ω then (1 : ℝ) else 0)) := 𝒢 fun ω _ => by
              simpa [mul_one] using mul_le_mul_of_nonneg_left (hge1 ω) (bernPMF_nonneg hp ω)
        _ = (∑ ω : I → Bool, bernPMF p ω * (if 4 * Ba < Xa ω then (1 : ℝ) else 0)) +
            (∑ ω : I → Bool, bernPMF p ω * (if 4 * Bb < Xb ω then (1 : ℝ) else 0)) +
            (∑ ω : I → Bool, bernPMF p ω * (if 4 * Bc < Xc ω then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, 𝒷]
    linarith only [hPa, hPb, hPc, hsum_ge]
  obtain ⟨ω, hωa, hωb, hωc⟩ := hex_good
  let Bcap : ℕ := 𝓶 ((1 - (7 / 4 : ℝ) * ε) * Δ)
  obtain ⟨G'', hdecG'', hG''_le, hG''_deg, hG''_del⟩ := cap_max_degree (G' ω) Bcap
  have hBcap_le : (Bcap : ℝ) ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := 𝔓 (by nlinarith only [hε_le, hΔ_pos])
  have hBcap_gt : (1 - (7 / 4 : ℝ) * ε) * Δ - 1 < (Bcap : ℝ) := by
    linarith [𝔉 ((1 - (7 / 4 : ℝ) * ε) * Δ)]
  have hdel_bound : (∑ v ∈ V' ω, (((G' ω).degree v - G''.degree v : ℕ) : ℝ)) ≤
      16 * (𝒣 V : ℝ) * (ε * Δ) * 𝒡 (-(ε * Δ / 500)) := by
    have h1 : ∑ v ∈ V' ω, ((G' ω).degree v - G''.degree v) ≤ 2 * ∑ v : V, ((G' ω).degree v - Bcap) :=
      le_trans (𝓴 (𝒽 _)) hG''_del
    have h1r : (∑ v ∈ V' ω, (((G' ω).degree v - G''.degree v : ℕ) : ℝ)) ≤
        2 * ∑ v : V, (((G' ω).degree v - Bcap : ℕ) : ℝ) := by exact_mod_cast h1
    have hterm_exc : ∀ v : V, (((G' ω).degree v - Bcap : ℕ) : ℝ) ≤
        if v ∈ (V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ)) then 2 * ε * Δ else 0 := by
      intro v
      by_cases hmem : v ∈ (V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ))
      · rw [if_pos hmem]
        by_cases hge : Bcap ≤ (G' ω).degree v
        · rw [𝓬 hge]
          have hle_Δ : ((G' ω).degree v : ℝ) ≤ Δ := by
            have hle_G : (G' ω).degree v ≤ G.degree v := SimpleGraph.degree_le_of_le (hG'_le ω)
            have : ((G' ω).degree v : ℝ) ≤ (G.degree v + f v : ℝ) := by
              exact_mod_cast (le_trans hle_G (𝔙 _ _))
            linarith [hdeg_hi v]
          have h1_le : (1 : ℝ) ≤ (1 / 4 : ℝ) * ε * Δ := by nlinarith only [hεd, hΔ_ge, hε_pos, hd_pos]
          linarith only [hle_Δ, hBcap_gt, h1_le]
        · have : (G' ω).degree v - Bcap = 0 := 𝔺 (le_of_not_ge hge)
          rw [this, 𝓡]; positivity
      · rw [if_neg hmem]
        have hle_B : (G' ω).degree v ≤ Bcap := by
          by_cases hv' : v ∈ V' ω
          · have hnot_gt : ((G' ω).degree v : ℝ) ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := by
              simp only [𝒜, not_and, not_lt] at hmem; exact hmem hv'
            exact 𝔒 hnot_gt
          · have h0 : (G' ω).degree v = 0 := by
              rw [← (G' ω).card_neighborFinset_eq_degree (v := v), 𝓚, 𝓊]
              intro w hw
              have hk : keptV ω v := hG'_kept ω v w (((G' ω).mem_neighborFinset v w).mp hw)
              exact hv' (by rw [hV'_eq ω]; exact 𝒜.mpr ⟨𝒠 v, hk⟩)
            rw [h0]; exact Nat.zero_le _
        have : (G' ω).degree v - Bcap = 0 := 𝔺 hle_B
        rw [this, 𝓡]
    calc (∑ v ∈ V' ω, (((G' ω).degree v - G''.degree v : ℕ) : ℝ))
        ≤ 2 * ∑ v : V, (((G' ω).degree v - Bcap : ℕ) : ℝ) := h1r
      _ ≤ 2 * ∑ v : V, (if v ∈ (V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ))
            then 2 * ε * Δ else 0) := by gcongr; exact hterm_exc _
      _ = 2 * (Xb ω * (2 * ε * Δ)) := by
            rw [← 𝒩, 𝓗, 𝓹, 𝒦, nsmul_eq_mul]
      _ ≤ 2 * (4 * Bb * (2 * ε * Δ)) := by gcongr
      _ = 16 * (𝒣 V            : ℝ) * (ε * Δ) * 𝒡 (-(ε * Δ / 500)) := by dsimp only [Bb]; ring
  let f'' : V → ℕ := fun v =>
    min (f' ω v + gDef ω v + ((G' ω).degree v - G''.degree v)) (Bcap - G''.degree v)
  refine ⟨V' ω, G'', hdecG'', f'', ?_, hG''_le.trans (hG'_le ω), ?_, ?_, ?_⟩
  · dsimp only [Xa, Ba] at hωa; linarith only [hωa]
  · intro u v huv
    rw [hV'_eq ω]
    exact 𝒜.mpr ⟨𝒠 u, hG'_kept ω u v (hG''_le huv)⟩
  · have hsum_le : ∑ v ∈ V' ω, (f'' v : ℝ) ≤
        (∑ v : V, (f v : ℝ)) + Xc ω + ∑ v ∈ V' ω, (((G' ω).degree v - G''.degree v : ℕ) : ℝ) := by
      have hf'_le_sum : ∑ v ∈ V' ω, (f' ω v : ℝ) ≤ ∑ v : V, (f v : ℝ) := by
        calc ∑ v ∈ V' ω, (f' ω v : ℝ) ≤ ∑ v ∈ V' ω, (f v : ℝ) := 𝒢 fun v _ => by exact_mod_cast hf'_le ω v
          _ ≤ ∑ v : V, (f v : ℝ) := 𝒥 (𝒽 _) fun _ _ _ => 𝒬 _
      have hterm : ∀ v ∈ V' ω, (f'' v : ℝ) ≤
          (f' ω v : ℝ) + (gDef ω v : ℝ) + (((G' ω).degree v - G''.degree v : ℕ) : ℝ) := fun v _ => by
        have h1 : f'' v ≤ f' ω v + gDef ω v + ((G' ω).degree v - G''.degree v) := min_le_left _ _
        have h1r : (f'' v : ℝ) ≤ ((f' ω v + gDef ω v + ((G' ω).degree v - G''.degree v) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r; exact h1r
      calc ∑ v ∈ V' ω, (f'' v : ℝ)
          ≤ ∑ v ∈ V' ω, ((f' ω v : ℝ) + (gDef ω v : ℝ) + (((G' ω).degree v - G''.degree v : ℕ) : ℝ)) := 𝒢 hterm
        _ = (∑ v ∈ V' ω, (f' ω v : ℝ)) + Xc ω + ∑ v ∈ V' ω, (((G' ω).degree v - G''.degree v : ℕ) : ℝ) := by
            simp only [𝒷, Xc]
        _ ≤ (∑ v : V, (f v : ℝ)) + Xc ω + ∑ v ∈ V' ω, (((G' ω).degree v - G''.degree v : ℕ) : ℝ) := by linarith only [hf'_le_sum]
    have hdΔ : d ≤ Δ := by nlinarith only [hΔ_ge, hε_pos, hd_pos]
    have habsorb := cjmm_exp_absorb hε_pos hεd hdΔ
    calc ∑ v ∈ V' ω, (f'' v : ℝ)
        ≤ (∑ v : V, (f v : ℝ)) + 4 * Bc + 16 * (𝒣 V : ℝ) * (ε * Δ) * 𝒡 (-(ε * Δ / 500)) := by
          linarith only [hsum_le, hωc, hdel_bound]
      _ = (∑ v : V, (f v : ℝ)) + (𝒣 V : ℝ) * (4 * 𝒡 (-(ε * d / 100)) +
            16 * (ε * Δ) * 𝒡 (-(ε * Δ / 500))) := by dsimp only [Bc]; ring
      _ ≤ (∑ v : V, (f v : ℝ)) + (𝒣 V : ℝ) * 𝒡 (-(ε * d / 1000)) := by
          nlinarith only [habsorb, hVpos]
  · intro v _
    have hdeg_le_B : G''.degree v ≤ Bcap := hG''_deg v
    have hdeg_le_G' : G''.degree v ≤ (G' ω).degree v := SimpleGraph.degree_le_of_le hG''_le
    have hBcap_ge_target : targetLo ≤ Bcap := by
      have hgap_gt : (1 - (5 / 4 : ℝ) * ε) * d + 2 ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := by
        have hmul := mul_le_mul_of_nonneg_left hΔ_ge (by linarith only [hε_le] : (0 : ℝ) ≤ 1 - (7 / 4 : ℝ) * ε)
        nlinarith only [hmul, hε_le, hεd, hε_pos, hd_pos]
      have h1 : (targetLo : ℝ) < (1 - (5 / 4 : ℝ) * ε) * d + 1 := 𝕈 (by nlinarith only [hε_le, hd_pos])
      have h2 : (targetLo : ℝ) ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := by linarith only [hgap_gt, h1]
      exact 𝔒 h2
    have hlo_nat : targetLo ≤ G''.degree v + f'' v := by
      dsimp only [f'', gDef]
      rcases le_total (f' ω v + (targetLo - ((G' ω).degree v + f' ω v)) + ((G' ω).degree v - G''.degree v))
          (Bcap - G''.degree v) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have hhi_nat : G''.degree v + f'' v ≤ Bcap := by
      dsimp only [f'']
      have : f'' v ≤ Bcap - G''.degree v := min_le_right _ _
      omega
    constructor
    · exact le_trans (𝕟 _) (by rw [← 𝕝]; exact 𝔚.mpr hlo_nat)
    · exact le_trans (by rw [← 𝕝]; exact 𝔚.mpr hhi_nat) hBcap_le

private lemma cjmm_one_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (d Δ ε : ℝ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hεd : (10 ^ 6 : ℝ) ≤ ε * d) (hΔ_ge : (1 + 10 * ε) * d ≤ Δ)
    (hdeg_lo : ∀ v, d ≤ (G.degree v + f v : ℝ))
    (hdeg_hi : ∀ v, (G.degree v + f v : ℝ) ≤ Δ) :
    ∃ (W : Finset V) (G'' : SimpleGraph V) (_ : DecidableRel G''.Adj) (f'' : V → ℕ),
      (1 - 4 * ε) * (𝒣 V : ℝ) ≤ (W.card : ℝ) ∧
      G'' ≤ G ∧ (∀ u v, G''.Adj u v → u ∈ W) ∧
      (∑ v ∈ W, (f'' v : ℝ)) ≤ (∑ v : V, (f v : ℝ)) + (𝒣 V : ℝ) * 𝒡 (-(ε * d / 1000)) ∧
      ∀ v ∈ W, (1 - (5 / 4 : ℝ) * ε) * d ≤ (G''.degree v + f'' v : ℝ) ∧
        (G''.degree v + f'' v : ℝ) ≤ (1 - (7 / 4 : ℝ) * ε) * Δ := by
  classical
  have hd_pos : 0 < d := by nlinarith only [hε_pos, hεd]
  have hΔ_pos : 0 < Δ := by nlinarith only [hd_pos, hε_pos, hΔ_ge]
  let γ : ℝ := Δ / d - 1
  have hΔ_eq : Δ = (1 + γ) * d := by dsimp only [γ]; field_simp [hd_pos.ne']; ring
  have hγ_ge : 10 * ε ≤ γ := by
    have : (1 + 10 * ε) * d ≤ (1 + γ) * d := hΔ_eq ▸ hΔ_ge
    nlinarith only [this, hd_pos]
  let UL : Finset V := 𝒝.filter (fun v => (G.degree v + f v : ℝ) ≤ (1 + γ / 2) * d)
  let I := {v : V // v ∈ UL} ⊕ {e : Sym2 V // e ∈ G.edgeFinset} ⊕ Σ v : V, Fin (f v)
  let p : I → ℝ := fun i =>
    match i with
    | Sum.inl _ => 1 - ε
    | Sum.inr (Sum.inl e) =>
        if ∀ u ∈ e.1, u ∈ UL then 1
        else if ∃ u ∈ e.1, u ∈ UL then 1 - ε
        else (1 - ε) ^ 2
    | Sum.inr (Sum.inr ⟨v, _⟩) =>
        if v ∈ UL then 1 - ε else (1 - ε) ^ 2
  have hp : ∀ i : I, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    rcases i with v | (e | ⟨v, j⟩)
    · dsimp only [p]; constructor <;> linarith
    · dsimp only [p]; split_ifs <;> constructor <;> nlinarith
    · dsimp only [p]; split_ifs <;> constructor <;> nlinarith
  -- Random subgraph G' and stub count f' for outcome ω : I → Bool
  let keptV : (I → Bool) → V → Prop := fun ω v =>
    if h : v ∈ UL then ω (Sum.inl ⟨v, h⟩) = true else True
  let V' : (I → Bool) → Finset V := fun ω => 𝒝.filter (fun v => keptV ω v)
  let G' : (I → Bool) → SimpleGraph V := fun ω =>
    { Adj := fun u v => ∃ h : G.Adj u v, keptV ω u ∧ keptV ω v ∧
        ω (Sum.inr (Sum.inl ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)) = true
      symm := ⟨fun u v ⟨h, hu, hv, he⟩ => by
        refine ⟨(G.adj_comm u v).mp h, hv, hu, ?_⟩
        have hseq : (⟨s(v, u), G.mem_edgeFinset.mpr ((G.adj_comm u v).mp h)⟩ : {e // e ∈ G.edgeFinset}) =
            ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ := Subtype.ext Sym2.eq_swap
        rwa [hseq]⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  let f' : (I → Bool) → V → ℕ := fun ω v =>
    (𝒝.filter fun j : Fin (f v) => ω (Sum.inr (Sum.inr ⟨v, j⟩)) = true).card
  -- For each vertex v, define the G.degree v + f v disjoint coin blocks governing survival of incident edges + stubs
  let R (v : V) := {u : V // G.Adj v u} ⊕ Fin (f v)
  let blk (v : V) : R v → Finset I := fun r =>
    match r with
    | Sum.inl u =>
        let e_coin : I := Sum.inr (Sum.inl ⟨s(v, u.1), G.mem_edgeFinset.mpr u.2⟩)
        if hu : u.1 ∈ UL then {Sum.inl ⟨u.1, hu⟩, e_coin} else {e_coin}
    | Sum.inr j => {Sum.inr (Sum.inr ⟨v, j⟩)}
  have hR_card : ∀ v : V, 𝒣 (R v) = G.degree v + f v := fun v => by
    rw [𝕧, 𝓢]
    congr 1
    exact SimpleGraph.card_neighborSet_eq_degree (G := G) (v := v)
  have hblk_disj : ∀ v : V, ∀ r1 ∈ (𝒝 : Finset (R v)), ∀ r2 ∈ (𝒝 : Finset (R v)),
      r1 ≠ r2 → Disjoint (blk v r1) (blk v r2) := by
    intro v r1 _ r2 _ hne
    rw [𝒲]
    intro x hx1 hx2
    rcases r1 with u1 | j1 <;> rcases r2 with u2 | j2
    · have hu_ne : u1.1 ≠ u2.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      dsimp only [blk] at hx1 hx2
      have hx1' : (∃ h1 : u1.1 ∈ UL, x = Sum.inl ⟨u1.1, h1⟩) ∨
          x = Sum.inr (Sum.inl ⟨s(v, u1.1), G.mem_edgeFinset.mpr u1.2⟩) := by
        split_ifs at hx1 with h1
        · simp only [𝒱, 𝒯] at hx1
          rcases hx1 with rfl | rfl; exact Or.inl ⟨h1, rfl⟩; exact Or.inr rfl
        · rw [𝒯] at hx1; exact Or.inr hx1
      have hx2' : (∃ h2 : u2.1 ∈ UL, x = Sum.inl ⟨u2.1, h2⟩) ∨
          x = Sum.inr (Sum.inl ⟨s(v, u2.1), G.mem_edgeFinset.mpr u2.2⟩) := by
        split_ifs at hx2 with h2
        · simp only [𝒱, 𝒯] at hx2
          rcases hx2 with rfl | rfl; exact Or.inl ⟨h2, rfl⟩; exact Or.inr rfl
        · rw [𝒯] at hx2; exact Or.inr hx2
      rcases hx1' with ⟨_, rfl⟩ | rfl <;> rcases hx2' with ⟨_, h⟩ | h
      · injection h with h'; exact hu_ne (congrArg (fun z : {x : V // x ∈ UL} => z.1) h')
      · cases h
      · cases h
      · injection h with h'; injection h' with h''; have hsym := congrArg Subtype.val h''
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact hu_ne h2
        · exact G.ne_of_adj u1.2 h2.symm
    · dsimp only [blk] at hx1 hx2; rw [𝒯] at hx2; subst hx2
      split_ifs at hx1
      · simp only [𝒱, 𝒯] at hx1
        rcases hx1 with h | h <;> cases h
      · rw [𝒯] at hx1; cases hx1
    · dsimp only [blk] at hx1 hx2; rw [𝒯] at hx1; subst hx1
      split_ifs at hx2
      · simp only [𝒱, 𝒯] at hx2
        rcases hx2 with h | h <;> cases h
      · rw [𝒯] at hx2; cases hx2
    · dsimp only [blk] at hx1 hx2; rw [𝒯] at hx1 hx2
      subst hx1; injection hx2 with h'; injection h' with h''
      exact hne (congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h'').2))
  have hblk_not_v : ∀ (v : V) (hv : v ∈ UL) (r : R v), Sum.inl ⟨v, hv⟩ ∉ blk v r := by
    intro v hv r hmem
    rcases r with u | j
    · dsimp only [blk] at hmem
      split_ifs at hmem with hu
      · simp only [𝒱, 𝒯] at hmem
        rcases hmem with h | h
        · injection h with h'; exact G.ne_of_adj u.2 (congrArg Subtype.val h')
        · cases h
      · simp at hmem
    · simp [blk] at hmem
  -- Exact survival probability of each block of v
  have hblk_prob : ∀ (v : V) (r : R v),
      ∏ i ∈ blk v r, p i = if v ∈ UL then 1 - ε else (1 - ε) ^ 2 := by
    intro v r
    rcases r with u | j
    · dsimp only [blk]
      by_cases hu : u.1 ∈ UL
      · rw [dif_pos hu]
        have hne : (Sum.inl ⟨u.1, hu⟩ : I) ≠ Sum.inr (Sum.inl ⟨s(v, u.1), G.mem_edgeFinset.mpr u.2⟩) :=
          fun h => by cases h
        rw [𝕹 hne]
        dsimp only [p]
        by_cases hv : v ∈ UL
        · rw [if_pos hv]
          have hall : ∀ x ∈ s(v, u.1), x ∈ UL := fun x hx => by
            rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hv; exact hu
          rw [if_pos hall, mul_one]
        · rw [if_neg hv]
          have hnotall : ¬ ∀ x ∈ s(v, u.1), x ∈ UL := fun h => hv (h v (Sym2.mem_mk_left v u.1))
          have hex : ∃ x ∈ s(v, u.1), x ∈ UL := ⟨u.1, Sym2.mem_mk_right v u.1, hu⟩
          rw [if_neg hnotall, if_pos hex]; ring
      · rw [dif_neg hu, 𝕶]
        dsimp only [p]
        have hnotall : ¬ ∀ x ∈ s(v, u.1), x ∈ UL := fun h => hu (h u.1 (Sym2.mem_mk_right v u.1))
        by_cases hv : v ∈ UL
        · have hex : ∃ x ∈ s(v, u.1), x ∈ UL := ⟨v, Sym2.mem_mk_left v u.1, hv⟩
          rw [if_pos hv, if_neg hnotall, if_pos hex]
        · have hnoex : ¬ ∃ x ∈ s(v, u.1), x ∈ UL := by
            rintro ⟨x, hx, hxL⟩; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hv hxL; exact hu hxL
          rw [if_neg hv, if_neg hnotall, if_neg hnoex]
    · simp [blk, p]
  -- Exact identity: when keptV ω v, (G' ω).degree v + f' ω v = # {r : R v | ∀ i ∈ blk v r, ω i = true}
  have hcount_eq : ∀ (ω : I → Bool) (v : V), keptV ω v →
      (G' ω).degree v + f' ω v = (𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card := by
    intro ω v hkv
    have hsplit : (𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card =
        (𝒝.filter (fun u : {u : V // G.Adj v u} => ∀ i ∈ blk v (Sum.inl u), ω i = true)).card +
        (𝒝.filter (fun j : Fin (f v) => ∀ i ∈ blk v (Sum.inr j), ω i = true)).card := by
      rw [𝒸, 𝒸, 𝒸, 𝕤]
    rw [hsplit]
    congr 1
    · rw [← (G' ω).card_neighborFinset_eq_degree (v := v)]
      refine 𝒿 (fun u hu => ⟨u, ((G' ω).mem_neighborFinset v u).mp hu |>.1⟩) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hadj, _, hku, he⟩ := ((G' ω).mem_neighborFinset v u).mp hu
        refine 𝒜.mpr ⟨𝒠 _, fun i hi => ?_⟩
        dsimp only [blk] at hi
        by_cases huL : u ∈ UL
        · rw [dif_pos huL] at hi
          simp only [𝒱, 𝒯] at hi
          rcases hi with rfl | rfl
          · dsimp only [keptV] at hku; rwa [dif_pos huL] at hku
          · exact he
        · rw [dif_neg huL, 𝒯] at hi; subst hi; exact he
      · intro u1 _ u2 _ h; exact congrArg Subtype.val h
      · intro u hu
        have hall := (𝒜.mp hu).2
        refine ⟨u.1, ((G' ω).mem_neighborFinset v u.1).mpr ⟨u.2, hkv, ?_, ?_⟩, Subtype.ext rfl⟩
        · dsimp only [keptV]
          by_cases huL : u.1 ∈ UL
          · rw [dif_pos huL]; exact hall _ (by simp [blk, dif_pos huL])
          · rw [dif_neg huL]; trivial
        · by_cases huL : u.1 ∈ UL
          · exact hall _ (by simp [blk, dif_pos huL])
          · exact hall _ (by simp [blk, dif_neg huL])
    · dsimp only [f']; congr 1; ext j; simp [blk]
  -- (a) Expected deleted vertices ≤ ε * |V|
  have hEa : ∑ ω : I → Bool, bernPMF p ω * ((𝒣 V : ℝ) - ((V' ω).card : ℝ)) ≤
      ε * (𝒣 V : ℝ) := by
    have hcard_diff : ∀ ω : I → Bool, ((𝒣 V : ℝ) - ((V' ω).card : ℝ)) =
        ∑ v : V, if keptV ω v then (0 : ℝ) else 1 := fun ω => by
      have h1 : (V' ω).card + (𝒝.filter (fun v : V => ¬ keptV ω v)).card = 𝒣 V := by
        rw [← 𝓜]
        · rw [show V' ω ∪ 𝒝.filter (fun v : V => ¬ keptV ω v) = 𝒝 by
            ext v; simp [V']; tauto]; exact 𝒻
        · rw [𝒲]; intro v h1 h2
          simp only [V', 𝒜] at h1 h2; exact h2.2 h1.2
      have h1r : ((V' ω).card : ℝ) + ((𝒝.filter (fun v : V => ¬ keptV ω v)).card : ℝ) =
          (𝒣 V : ℝ) := by exact_mod_cast h1
      have h2 : ((𝒝.filter (fun v : V => ¬ keptV ω v)).card : ℝ) =
          ∑ v : V, if keptV ω v then (0 : ℝ) else 1 := by
        rw [𝒸, 𝔔]
        refine 𝒞 rfl fun v _ => by split_ifs <;> simp
      linarith
    simp_rw [hcard_diff, 𝒧]
    rw [𝒰]
    calc ∑ v : V, ∑ ω : I → Bool, bernPMF p ω * (if keptV ω v then (0 : ℝ) else 1)
        ≤ ∑ _v : V, ε := by
          refine 𝒢 fun v _ => ?_
          by_cases hv : v ∈ UL
          · have hrew : ∀ ω : I → Bool,
                bernPMF p ω * (if keptV ω v then (0 : ℝ) else 1) =
                bernPMF p ω - bernPMF p ω * (if ω (Sum.inl ⟨v, hv⟩) then (1 : ℝ) else 0) := fun ω => by
              simp only [keptV, dif_pos hv]; cases ω (Sum.inl ⟨v, hv⟩) <;> simp
            simp_rw [hrew]
            rw [𝓪, sum_bernPMF, sum_bernPMF_single]
            dsimp only [p]; linarith
          · have h0 : ∀ ω : I → Bool, (if keptV ω v then (0 : ℝ) else 1) = 0 := fun ω => by
              rw [if_pos]; dsimp only [keptV]; rw [dif_neg hv]; trivial
            simp [h0, hε_pos.le]
      _ = ε * (𝒣 V : ℝ) := by rw [𝒦, 𝒻, nsmul_eq_mul, mul_comm]
  -- (b) Expected high-degree vertices (# {v ∈ V' ω | (G' ω).degree v > (1 - 7/4 ε) Δ}) ≤ |V| exp(-ε Δ / 500)
  have hEb : ∑ ω : I → Bool, bernPMF p ω *
        (((V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ))).card : ℝ) ≤
      (𝒣 V : ℝ) * 𝒡 (-(ε * Δ / 500)) := by
    have hcard_b : ∀ ω : I → Bool,
        (((V' ω).filter (fun v => (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ))).card : ℝ) =
        ∑ v : V, if keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) then (1 : ℝ) else 0 := fun ω => by
      rw [𝒸, 𝔔, 𝒩]
      refine 𝒞 rfl fun v _ => by
        by_cases h1 : keptV ω v <;> by_cases h2 : (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) <;>
          simp [h1, h2]
    simp_rw [hcard_b, 𝒧]
    rw [𝒰]
    calc ∑ v : V, ∑ ω : I → Bool, bernPMF p ω *
            (if keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) then (1 : ℝ) else 0)
        ≤ ∑ _v : V, 𝒡 (-(ε * Δ / 500)) := by
          refine 𝒢 fun v _ => ?_
          by_cases hv : v ∈ UL
          · -- For v ∈ UL, (G' ω).degree v ≤ G.degree v + f v ≤ (1 + γ/2) d < (1 - 7/4 ε) Δ, so prob = 0!
            have hlt : (G.degree v + f v : ℝ) < (1 - (7 / 4 : ℝ) * ε) * Δ := by
              have h1 := (𝒜.mp hv).2
              rw [hΔ_eq]
              nlinarith [hγ_ge, hε_le, hε_pos, hd_pos]
            have h0 : ∀ ω : I → Bool,
                (if keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) then (1 : ℝ) else 0) = 0 := fun ω => by
              rw [if_neg]; rintro ⟨_, hgt⟩
              have hle : ((G' ω).degree v : ℝ) ≤ (G.degree v + f v : ℝ) := by
                have hle_G : (G' ω).degree v ≤ G.degree v := SimpleGraph.degree_le_of_le (fun _ _ h => h.1)
                have : (G' ω).degree v ≤ G.degree v + f v := le_trans hle_G (𝔙 _ _)
                exact_mod_cast this
              linarith
            simp [h0, (𝓈 _).le]
          · -- For v ∈ UH, either G.degree v + f v ≤ (1 - 7/4 ε) Δ (prob 0) or Chernoff with s = 1/16!
            by_cases hm_le : (G.degree v + f v : ℝ) ≤ (1 - (7 / 4 : ℝ) * ε) * Δ
            · have h0 : ∀ ω : I → Bool,
                  (if keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) then (1 : ℝ) else 0) = 0 := fun ω => by
                rw [if_neg]; rintro ⟨_, hgt⟩
                have hle : ((G' ω).degree v : ℝ) ≤ (G.degree v + f v : ℝ) := by
                  have hle_G : (G' ω).degree v ≤ G.degree v := SimpleGraph.degree_le_of_le (fun _ _ h => h.1)
                  exact_mod_cast (le_trans hle_G (𝔙 _ _))
                linarith
              simp [h0, (𝓈 _).le]
            · push Not at hm_le
              have hpt : ∀ ω : I → Bool,
                  bernPMF p ω * (if keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) then (1 : ℝ) else 0) ≤
                  bernPMF p ω * (if (((𝒝 : Finset (R v)).card : ℝ) -
                    ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ)) < (7 / 4 : ℝ) * ε * Δ
                    then (1 : ℝ) else 0) := by
                intro ω
                refine mul_le_mul_of_nonneg_left ?_ (bernPMF_nonneg hp ω)
                by_cases hcond : keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ)
                · rw [if_pos hcond, if_pos]
                  rw [𝒻, hR_card v, ← hcount_eq ω v hcond.1]
                  have hle_Δ := hdeg_hi v
                  have hdeg_le : ((G' ω).degree v : ℝ) ≤ ((G' ω).degree v + f' ω v : ℝ) := by
                    linarith [𝒬 (α := ℝ) (f' ω v)]
                  push_cast at hle_Δ ⊢
                  linarith [hcond.2]
                · rw [if_neg hcond]; split_ifs <;> norm_num
              have htail := bernPMF_fail_lower_tail hp (blk v) (𝒝 : Finset (R v)) (hblk_disj v)
                ((1 - ε) ^ 2) (fun r _ => by rw [hblk_prob v r, if_neg hv])
                (by nlinarith) (by nlinarith) ((7 / 4 : ℝ) * ε * Δ) (1 / 16) (by norm_num)
              have hexp_le : (1 / 16 : ℝ) * ((7 / 4 : ℝ) * ε * Δ) +
                  ((𝒝 : Finset (R v)).card : ℝ) * (1 - (1 - ε) ^ 2) * (𝒡 (-(1 / 16 : ℝ)) - 1) ≤
                  -(ε * Δ / 500) := by
                have hcard_eq : ((𝒝 : Finset (R v)).card : ℝ) = (G.degree v + f v : ℝ) := by
                  rw [𝒻, hR_card v]; push_cast; rfl
                rw [hcard_eq]
                exact cjmm_exp_b hε_pos hε_le hΔ_pos hm_le
              calc ∑ ω : I → Bool, bernPMF p ω *
                      (if keptV ω v ∧ (1 - (7 / 4 : ℝ) * ε) * Δ < ((G' ω).degree v : ℝ) then (1 : ℝ) else 0)
                  ≤ ∑ ω : I → Bool, bernPMF p ω * (if (((𝒝 : Finset (R v)).card : ℝ) -
                      ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ)) < (7 / 4 : ℝ) * ε * Δ
                      then (1 : ℝ) else 0) := 𝒢 fun ω _ => hpt ω
                _ ≤ 𝒡 ((1 / 16 : ℝ) * ((7 / 4 : ℝ) * ε * Δ) +
                      ((𝒝 : Finset (R v)).card : ℝ) * (1 - (1 - ε) ^ 2) * (𝒡 (-(1 / 16 : ℝ)) - 1)) := htail
                _ ≤ 𝒡 (-(ε * Δ / 500)) := 𝕖.mpr hexp_le
      _ = (𝒣 V : ℝ) * 𝒡 (-(ε * Δ / 500)) := by
          rw [𝒦, 𝒻, nsmul_eq_mul]
  -- (c) Expected deficit g(v) := ⌈(1 - 5/4 ε) d⌉ - (d_{G'}(v) + f'(v)) summed over v ∈ V' is ≤ |V| exp(-ε d / 100)
  let targetLo : ℕ := 𝔢 ((1 - (5 / 4 : ℝ) * ε) * d)
  let gDef : (I → Bool) → V → ℕ := fun ω v => targetLo - ((G' ω).degree v + f' ω v)
  have hEc : ∑ ω : I → Bool, bernPMF p ω * (∑ v ∈ V' ω, (gDef ω v : ℝ)) ≤
      (𝒣 V : ℝ) * 𝒡 (-(ε * d / 100)) := by
    have hsum_v : ∀ ω : I → Bool, (∑ v ∈ V' ω, (gDef ω v : ℝ)) =
        ∑ v : V, if keptV ω v then (gDef ω v : ℝ) else 0 := fun ω => by
      dsimp only [V']; rw [𝒩]
    simp_rw [hsum_v, 𝒧]
    rw [𝒰]
    calc ∑ v : V, ∑ ω : I → Bool, bernPMF p ω * (if keptV ω v then (gDef ω v : ℝ) else 0)
        ≤ ∑ _v : V, 𝒡 (-(ε * d / 100)) := by
          refine 𝒢 fun v _ => ?_
          -- Write (gDef ω v : ℝ) = ∑ t ∈ Finset.Icc 1 targetLo, if t ≤ gDef ω v then 1 else 0
          have hlayer : ∀ ω : I → Bool,
              (if keptV ω v then (gDef ω v : ℝ) else 0) =
              ∑ t ∈ 𝓖 1 targetLo, if keptV ω v ∧ t ≤ gDef ω v then (1 : ℝ) else 0 := by
            intro ω
            by_cases hkv : keptV ω v
            · rw [if_pos hkv]
              have hle : gDef ω v ≤ targetLo := Nat.sub_le _ _
              have hfilt : (𝓖 1 targetLo).filter (fun t => t ≤ gDef ω v) = 𝓖 1 (gDef ω v) := by
                ext t; simp only [𝒜, 𝔛]; omega
              calc (gDef ω v : ℝ) = ((𝓖 1 (gDef ω v)).card : ℝ) := by simp
                _ = (((𝓖 1 targetLo).filter (fun t => t ≤ gDef ω v)).card          : ℝ) := by rw [hfilt]
                _ = ∑ t ∈ 𝓖 1 targetLo, if t ≤ gDef ω v then (1          : ℝ) else 0 := by
                    rw [𝒸, 𝔔]
                    refine 𝒞 rfl fun t _ => by split_ifs <;> simp
                _ = ∑ t ∈ 𝓖 1 targetLo, if keptV ω v ∧ t ≤ gDef ω v then (1          : ℝ) else 0 := 𝒞 rfl fun t _ => by simp [hkv]
            · rw [if_neg hkv]; symm; exact 𝒭 fun t _ => if_neg (fun h => hkv h.1)
          simp_rw [hlayer, 𝒧]
          rw [𝒰]
          -- Bound each t ∈ Icc 1 targetLo by exp(-(t + ε d) / 60)
          have hterm_t : ∀ t ∈ 𝓖 1 targetLo,
              ∑ ω : I → Bool, bernPMF p ω * (if keptV ω v ∧ t ≤ gDef ω v then (1 : ℝ) else 0) ≤ 𝒡 (-(((t : ℝ) + ε * d) / 60)) := by
            intro t ht
            have ht1 : 1 ≤ t := (𝔛.mp ht).1
            have hceil_lt : (targetLo : ℝ) < (1 - (5 / 4 : ℝ) * ε) * d + 1 := 𝕈 (by nlinarith)
            let Gcond : (I → Bool) → ℝ := fun ω => if keptV ω v then 1 else 0
            have hGcond_nn : ∀ ω, 0 ≤ Gcond ω := fun ω => by dsimp only [Gcond]; split_ifs <;> norm_num
            have hGcond_sum_nn : 0 ≤ ∑ ω : I → Bool, bernPMF p ω * Gcond ω := 𝒴 fun ω _ => mul_nonneg (bernPMF_nonneg hp ω) (hGcond_nn ω)
            have hGcond_sum : ∑ ω : I → Bool, bernPMF p ω * Gcond ω ≤ 1 := by
              calc ∑ ω : I → Bool, bernPMF p ω * Gcond ω
                  ≤ ∑ ω : I → Bool, bernPMF p ω * 1 := 𝒢 fun ω _ => mul_le_mul_of_nonneg_left
                      (by dsimp only [Gcond]; split_ifs <;> norm_num) (bernPMF_nonneg hp ω)
                _ = 1 := by simp_rw [mul_one]; exact sum_bernPMF p
            have hGcond_indep : ∀ ω₁ ω₂ : I → Bool,
                (∀ i, i ∉ (𝒝           : Finset (R v)).biUnion (blk v) → ω₁ i = ω₂ i) →
                Gcond ω₁ = Gcond ω₂ := by
              intro ω₁ ω₂ heq
              dsimp only [Gcond, keptV]
              by_cases hv : v ∈ UL
              · have hnot : (Sum.inl ⟨v, hv⟩ : I) ∉ (𝒝 : Finset (R v)).biUnion (blk v) := by
                  simp only [𝒳, 𝒠, true_and, not_exists]
                  exact hblk_not_v v hv
                simp only [dif_pos hv, heq _ hnot]
              · simp only [dif_neg hv]
            have hcard_eq : ((𝒝 : Finset (R v)).card : ℝ) = (G.degree v + f v : ℝ) := by
              rw [𝒻, hR_card v]; push_cast; rfl
            by_cases hv : v ∈ UL
            · -- Case v ∈ UL: q = 1 - ε, s = 1/6
              let thresh : ℝ := ((G.degree v + f v : ℝ) - d) + (5 / 4 : ℝ) * ε * d + (t : ℝ) - 1
              have hpt : ∀ ω : I → Bool,
                  bernPMF p ω * (if keptV ω v ∧ t ≤ gDef ω v then (1 : ℝ) else 0) ≤
                  bernPMF p ω * Gcond ω * (if thresh ≤ ((𝒝 : Finset (R v)).card : ℝ) -
                    ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ)
                    then (1 : ℝ) else 0) := by
                intro ω
                by_cases hc : keptV ω v ∧ t ≤ gDef ω v
                · rw [if_pos hc]
                  have hG1 : Gcond ω = 1 := if_pos hc.1
                  have hge : thresh ≤ ((𝒝 : Finset (R v)).card : ℝ) -
                      ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ) := by
                    rw [hcard_eq, ← hcount_eq ω v hc.1]
                    have hsub_le : (G' ω).degree v + f' ω v + t ≤ targetLo := by
                      dsimp only [gDef] at hc; omega
                    have hsub_r : ((G' ω).degree v + f' ω v : ℝ) + (t : ℝ) ≤ (targetLo : ℝ) := by
                      exact_mod_cast hsub_le
                    dsimp only [thresh]; push_cast; linarith
                  rw [hG1, mul_one, if_pos hge, mul_one]
                · rw [if_neg hc, mul_zero]
                  exact mul_nonneg (mul_nonneg (bernPMF_nonneg hp ω) (hGcond_nn ω)) (by split_ifs <;> norm_num)
              have htail := bernPMF_fail_upper_tail_cond hp (blk v) (𝒝 : Finset (R v)) (hblk_disj v)
                Gcond hGcond_nn hGcond_indep (1 - ε) (fun r _ => by rw [hblk_prob v r, if_pos hv])
                (by linarith) (by linarith) thresh (1 / 6) (by norm_num)
              have hexp_le : -(1 / 6 : ℝ) * thresh +
                  ((𝒝 : Finset (R v)).card : ℝ) * (1 - (1 - ε)) * (𝒡 (1 / 6 : ℝ) - 1) ≤
                  -(((t : ℝ) + ε * d) / 60) := by
                rw [hcard_eq]; dsimp only [thresh]
                exact cjmm_exp_ul hε_pos hε_le hεd (hdeg_lo v) (by exact_mod_cast ht1)
              calc ∑ ω : I → Bool, bernPMF p ω * (if keptV ω v ∧ t ≤ gDef ω v then (1 : ℝ) else 0)
                  ≤ ∑ ω : I → Bool, bernPMF p ω * Gcond ω * (if thresh ≤ ((𝒝 : Finset (R v)).card : ℝ) -
                      ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ)
                      then (1 : ℝ) else 0) := 𝒢 fun ω _ => hpt ω
                _ ≤ 𝒡 (-(1 / 6 : ℝ) * thresh +
                      ((𝒝 : Finset (R v)).card : ℝ) * (1 - (1 - ε)) * (𝒡 (1 / 6 : ℝ) - 1)) *
                    ∑ ω : I → Bool, bernPMF p ω * Gcond ω := htail
                _ ≤ 𝒡 (-(((t : ℝ) + ε * d) / 60)) * 1 := by
                    gcongr
                _ = 𝒡 (-(((t : ℝ) + ε * d) / 60)) := mul_one _
            · -- Case v ∈ UH: m > (1 + γ/2) d ≥ (1 + 5 ε) d, q = (1 - ε)^2, s = 1/2
              have hm_ge : (1 + 5 * ε) * d ≤ (G.degree v + f v : ℝ) := by
                have hgt : (1 + γ / 2) * d < (G.degree v + f v : ℝ) := by
                  simp only [UL, 𝒜, 𝒠, true_and, not_le] at hv; exact hv
                nlinarith only [hgt, hγ_ge, hd_pos]
              let thresh : ℝ := ((G.degree v + f v : ℝ) - (1 + 5 * ε) * d) + (25 / 4 : ℝ) * ε * d + (t : ℝ) - 1
              have hpt : ∀ ω : I → Bool,
                  bernPMF p ω * (if keptV ω v ∧ t ≤ gDef ω v then (1 : ℝ) else 0) ≤
                  bernPMF p ω * Gcond ω * (if thresh ≤ ((𝒝 : Finset (R v)).card : ℝ) -
                    ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ)
                    then (1 : ℝ) else 0) := by
                intro ω
                by_cases hc : keptV ω v ∧ t ≤ gDef ω v
                · rw [if_pos hc]
                  have hG1 : Gcond ω = 1 := if_pos hc.1
                  have hge : thresh ≤ ((𝒝 : Finset (R v)).card : ℝ) -
                      ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ) := by
                    rw [hcard_eq, ← hcount_eq ω v hc.1]
                    have hsub_le : (G' ω).degree v + f' ω v + t ≤ targetLo := by
                      dsimp only [gDef] at hc; omega
                    have hsub_r : ((G' ω).degree v + f' ω v : ℝ) + (t : ℝ) ≤ (targetLo : ℝ) := by
                      exact_mod_cast hsub_le
                    dsimp only [thresh]; push_cast; linarith
                  rw [hG1, mul_one, if_pos hge, mul_one]
                · rw [if_neg hc, mul_zero]
                  exact mul_nonneg (mul_nonneg (bernPMF_nonneg hp ω) (hGcond_nn ω)) (by split_ifs <;> norm_num)
              have htail := bernPMF_fail_upper_tail_cond hp (blk v) (𝒝 : Finset (R v)) (hblk_disj v)
                Gcond hGcond_nn hGcond_indep ((1 - ε) ^ 2) (fun r _ => by rw [hblk_prob v r, if_neg hv])
                (by nlinarith only [hε_pos, hε_le]) (by nlinarith only [hε_pos, hε_le]) thresh (1 / 2) (by norm_num)
              have hexp_le : -(1 / 2 : ℝ) * thresh +
                  ((𝒝 : Finset (R v)).card : ℝ) * (1 - (1 - ε) ^ 2) * (𝒡 (1 / 2 : ℝ) - 1) ≤
                  -(((t : ℝ) + ε * d) / 60) := by
                rw [hcard_eq]; dsimp only [thresh]
                exact cjmm_exp_uh hε_pos hε_le hεd hm_ge (by exact_mod_cast ht1)
              calc ∑ ω : I → Bool, bernPMF p ω * (if keptV ω v ∧ t ≤ gDef ω v then (1 : ℝ) else 0)
                  ≤ ∑ ω : I → Bool, bernPMF p ω * Gcond ω * (if thresh ≤ ((𝒝 : Finset (R v)).card : ℝ) -
                      ((𝒝.filter (fun r : R v => ∀ i ∈ blk v r, ω i = true)).card : ℝ)
                      then (1 : ℝ) else 0) := 𝒢 fun ω _ => hpt ω
                _ ≤ 𝒡 (-(1 / 2 : ℝ) * thresh +
                      ((𝒝 : Finset (R v)).card : ℝ) * (1 - (1 - ε) ^ 2) * (𝒡 (1 / 2 : ℝ) - 1)) *
                    ∑ ω : I → Bool, bernPMF p ω * Gcond ω := htail
                _ ≤ 𝒡 (-(((t : ℝ) + ε * d) / 60)) * 1 := by gcongr
                _ = 𝒡 (-(((t        : ℝ) + ε * d) / 60)) := mul_one _
          exact le_trans (𝒢 hterm_t) (cjmm_geom_sum hεd targetLo)
      _ = (𝒣 V : ℝ) * 𝒡 (-(ε * d / 100)) := by
          rw [𝒦, 𝒻, nsmul_eq_mul]
  exact cjmm_one_step_combine G f d Δ ε hε_pos hε_le hεd hΔ_ge hdeg_hi
    p hp keptV V' (fun ω => by ext v; simp [V']) G' (fun _ _ _ h => h.1) (fun _ _ _ h => h.2.1)
    f' (fun ω v => by
      calc f' ω v ≤ (𝒝 : Finset (Fin (f v))).card := 𝖍 _ _
        _ = f v := by simp)
    hEa hEb hEc

/-! ### Section 3b: Iterated CJMM Near-Regularization & Almost-Regular k-Regular Subgraphs -/

private noncomputable def cjmmPair (d Δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (d, Δ)
  | i + 1 =>
      let p := cjmmPair d Δ i
      if p.2 ≤ p.1 + 10 ^ 7 then p
      else
        let ε := min (1 / 100 : ℝ) ((p.2 / p.1 - 1) / 10)
        ((1 - (5 / 4 : ℝ) * ε) * p.1, (1 - (7 / 4 : ℝ) * ε) * p.2)

private lemma cjmm_min_close_to_max {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Nonempty V)
    (d lam : ℝ) (hlam : 1 ≤ lam) (hd : (10 ^ 8 : ℝ) * lam ^ 3 ≤ d)
    (hdeg_lo : ∀ v, d ≤ (G.degree v : ℝ))
    (hdeg_hi : ∀ v, (G.degree v : ℝ) ≤ lam * d) :
    ∃ (W : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (g : V → ℕ) (d' : ℝ),
      W.Nonempty ∧ H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ W) ∧
      d / lam ^ 3 ≤ d' ∧ (∑ v ∈ W, (g v : ℝ)) ≤ (W.card : ℝ) ∧
      ∀ v ∈ W, d' ≤ (H.degree v + g v : ℝ) ∧ (H.degree v + g v : ℝ) ≤ d' + 10 ^ 7 := by
  let dSeq : ℕ → ℝ := fun i => (cjmmPair d (lam * d) i).1
  let ΔSeq : ℕ → ℝ := fun i => (cjmmPair d (lam * d) i).2
  let εSeq : ℕ → ℝ := fun i => min (1 / 100 : ℝ) ((ΔSeq i / dSeq i - 1) / 10)
  have hd_pos : 0 < d := by
    have h1 : (1 : ℝ) ≤ lam ^ 3 := one_le_pow₀ hlam
    nlinarith only [hd, h1]
  have hstep_eq : ∀ i, dSeq i + 10 ^ 7 < ΔSeq i →
      dSeq (i + 1) = (1 - (5 / 4 : ℝ) * εSeq i) * dSeq i ∧
      ΔSeq (i + 1) = (1 - (7 / 4 : ℝ) * εSeq i) * ΔSeq i := fun i hgt => by
    dsimp only [dSeq, ΔSeq, εSeq, cjmmPair]
    rw [if_neg (not_le.mpr hgt)]
    exact ⟨rfl, rfl⟩
  -- Invariant for all j such that no step before j terminated:
  -- 0 < dSeq j ∧ dSeq j ≤ ΔSeq j ∧ d / lam^3 ≤ dSeq j ∧ (ΔSeq j / dSeq j) ≤ lam * ∏ i ∈ range j, (1 - εSeq i / 2)
  have hinv : ∀ j : ℕ, (∀ i < j, dSeq i + 10 ^ 7 < ΔSeq i) →
      0 < dSeq j ∧ dSeq j ≤ ΔSeq j ∧
      (ΔSeq j / dSeq j) ≤ lam * ∏ i ∈ 𝒨 j, (1 - εSeq i / 2) ∧
      d / lam ^ 3 ≤ dSeq j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hd0 : dSeq 0 = d := rfl
      have hΔ0 : ΔSeq 0 = lam * d := rfl
      rw [hd0, hΔ0]
      refine ⟨hd_pos, by nlinarith only [hlam, hd_pos], ?_, ?_⟩
      · simp [mul_div_cancel_right₀ lam hd_pos.ne']
      · have h1 : (1 : ℝ) ≤ lam ^ 3 := one_le_pow₀ hlam
        exact div_le_self hd_pos.le h1
    | succ j ih =>
      intro hlt
      have hlt_prev : ∀ i < j, dSeq i + 10 ^ 7 < ΔSeq i := fun i hi => hlt i (Nat.lt_succ_of_lt hi)
      obtain ⟨hdj_pos, _, hrat_j, hdj_ge⟩ := ih hlt_prev
      have hgt_j : dSeq j + 10 ^ 7 < ΔSeq j := hlt j (𝔘 j)
      have hε_le : εSeq j ≤ 1 / 100 := min_le_left _ _
      have hε_pos : 0 < εSeq j := by
        dsimp only [εSeq]
        refine lt_min (by norm_num) ?_
        have h1 : 1 < ΔSeq j / dSeq j := (one_lt_div hdj_pos).mpr (by linarith only [hgt_j])
        linarith
      have hΔ_ge : (1 + 10 * εSeq j) * dSeq j ≤ ΔSeq j := by
        have h1 : εSeq j ≤ (ΔSeq j / dSeq j - 1) / 10 := min_le_right _ _
        have h2 : 1 + 10 * εSeq j ≤ ΔSeq j / dSeq j := by linarith
        exact (le_div_iff₀ hdj_pos).mp h2
      obtain ⟨hd_next, hΔ_next⟩ := hstep_eq j hgt_j
      have hdj1_pos : 0 < dSeq (j + 1) := by
        rw [hd_next]; nlinarith only [hdj_pos, hε_le]
      have hdj1_le : dSeq (j + 1) ≤ ΔSeq (j + 1) := by
        rw [hd_next, hΔ_next]
        have hmul := mul_le_mul_of_nonneg_left hΔ_ge (by linarith only [hε_le] : (0 : ℝ) ≤ 1 - (7 / 4 : ℝ) * εSeq j)
        have hpoly : 1 - (5 / 4 : ℝ) * εSeq j ≤ (1 - (7 / 4 : ℝ) * εSeq j) * (1 + 10 * εSeq j) := by
          nlinarith only [hε_pos, hε_le]
        have hmul2 := mul_le_mul_of_nonneg_right hpoly hdj_pos.le
        linarith only [hmul, hmul2]
      have hstep_rat : (1 - (7 / 4 : ℝ) * εSeq j) / (1 - (5 / 4 : ℝ) * εSeq j) ≤ 1 - εSeq j / 2 := by
        rw [div_le_iff₀ (by linarith only [hε_le] : (0 : ℝ) < 1 - (5 / 4 : ℝ) * εSeq j)]
        nlinarith only [sq_nonneg (εSeq j)]
      have hrat_j1 : ΔSeq (j + 1) / dSeq (j + 1) ≤ lam * ∏ i ∈ 𝒨 (j + 1), (1 - εSeq i / 2) := by
        rw [hd_next, hΔ_next, 𝔨, ← div_mul_div_comm]
        have hnn1 : 0 ≤ ΔSeq j / dSeq j := div_nonneg (by linarith only [hdj_pos, hgt_j]) hdj_pos.le
        have hnn2 : 0 ≤ 1 - εSeq j / 2 := by linarith only [hε_le]
        calc ((1 - (7 / 4 : ℝ) * εSeq j) / (1 - (5 / 4 : ℝ) * εSeq j)) * (ΔSeq j / dSeq j)
            ≤ (1 - εSeq j / 2) * (ΔSeq j / dSeq j) := mul_le_mul_of_nonneg_right hstep_rat hnn1
          _ ≤ (1 - εSeq j / 2) * (lam * ∏ i ∈ 𝒨 j, (1 - εSeq i / 2)) :=
              mul_le_mul_of_nonneg_left hrat_j hnn2
          _ = lam * ((∏ i ∈ 𝒨 j, (1 - εSeq i / 2)) * (1 - εSeq j / 2)) := by ring
      -- Prove dSeq (j+1) = d * ∏ (1 - 5/4 ε_i) ≥ d * (∏ (1 - ε_i / 2))^3 ≥ d / lam^3
      have hprod_d : ∀ m ≤ j + 1, dSeq m = d * ∏ i ∈ 𝒨 m, (1 - (5 / 4 : ℝ) * εSeq i) := by
        intro m
        induction m with
        | zero => intro _; simp [dSeq, cjmmPair]
        | succ m ihm =>
          intro hm
          rw [𝔨, ← mul_assoc, ← ihm (𝕑 hm),
            (hstep_eq m (hlt m hm)).1, mul_comm]
      have hprod_le : (∏ i ∈ 𝒨 (j + 1), (1 - εSeq i / 2)) ^ 3 ≤
          ∏ i ∈ 𝒨 (j + 1), (1 - (5 / 4 : ℝ) * εSeq i) := by
        rw [← 𝕷]
        refine 𝔄 (fun i hi => ?_) (fun i hi => ?_)
        · have hεi_le : εSeq i ≤ 1 / 100 := min_le_left _ _
          exact pow_nonneg (by linarith only [hεi_le]) 3
        · have hεi_le : εSeq i ≤ 1 / 100 := min_le_left _ _
          have hεi_pos : 0 < εSeq i := by
            have hdi := (ih (fun t ht => hlt t (lt_trans ht (𝔘 j))))
            -- Directly: i < j + 1 so dSeq i + 10^7 < ΔSeq i
            have hi_lt : i < j + 1 := 𝔐.mp hi
            have hdi_pos : 0 < dSeq i := by
              by_cases hij : i = j
              · subst hij; exact hdj_pos
              · exact (ih (fun t ht => hlt t (lt_trans ht (𝔘 j)))).1 |> fun _ => by
                  have hle_j : i ≤ j := 𝔖 hi_lt
                  -- Use hprod_d for i!
                  rw [hprod_d i (le_trans hle_j (𝔈 j))]
                  refine mul_pos hd_pos (𝕸 fun t _ => ?_)
                  have : εSeq t ≤ 1 / 100 := min_le_left _ _
                  linarith
            have h1 : 1 < ΔSeq i / dSeq i := (one_lt_div hdi_pos).mpr (by linarith [hlt i hi_lt])
            exact lt_min (by norm_num) (by linarith)
          nlinarith only [hεi_pos, hεi_le, sq_nonneg (εSeq i)]
      have hprod_inv : 1 / lam ≤ ∏ i ∈ 𝒨 (j + 1), (1 - εSeq i / 2) := by
        have h1 : 1 ≤ ΔSeq (j + 1) / dSeq (j + 1) := (one_le_div hdj1_pos).mpr hdj1_le
        have h2 : 1 ≤ lam * ∏ i ∈ 𝒨 (j + 1), (1 - εSeq i / 2) := le_trans h1 hrat_j1
        exact (div_le_iff₀ (by linarith only [hlam])).mpr (by linarith only [h2])
      have hdj1_ge : d / lam ^ 3 ≤ dSeq (j + 1) := by
        rw [hprod_d (j + 1) le_rfl]
        have hpow : (1 / lam) ^ 3 ≤ (∏ i ∈ 𝒨 (j + 1), (1 - εSeq i / 2)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hprod_inv 3
        have h1 : (1 / lam) ^ 3 = 1 / lam ^ 3 := by ring
        rw [h1] at hpow
        have h2 : d * (1 / lam ^ 3) ≤ d * ∏ i ∈ 𝒨 (j + 1), (1 - (5 / 4 : ℝ) * εSeq i) :=
          mul_le_mul_of_nonneg_left (le_trans hpow hprod_le) hd_pos.le
        simpa [div_eq_mul_inv] using h2
      exact ⟨hdj1_pos, hdj1_le, hrat_j1, hdj1_ge⟩
  -- Claim 2: whenever dSeq j + 10^7 < ΔSeq j (and no prior step terminated), εSeq j * dSeq j ≥ 10^6
  have hclaim2 : ∀ j, (∀ i ≤ j, dSeq i + 10 ^ 7 < ΔSeq i) →
      0 < εSeq j ∧ εSeq j ≤ 1 / 100 ∧ (1 + 10 * εSeq j) * dSeq j ≤ ΔSeq j ∧ (10 ^ 6 : ℝ) ≤ εSeq j * dSeq j := by
    intro j hlt
    obtain ⟨hdj_pos, _, _, hdj_ge⟩ := hinv j (fun i hi => hlt i hi.le)
    have hgt_j := hlt j le_rfl
    have hε_le : εSeq j ≤ 1 / 100 := min_le_left _ _
    have hε_pos : 0 < εSeq j :=
      lt_min (by norm_num) (by
        have h1 : 1 < ΔSeq j / dSeq j := (one_lt_div hdj_pos).mpr (by linarith only [hgt_j])
        linarith only [h1])
    have hΔ_ge : (1 + 10 * εSeq j) * dSeq j ≤ ΔSeq j := by
      have h1 : εSeq j ≤ (ΔSeq j / dSeq j - 1) / 10 := min_le_right _ _
      exact (le_div_iff₀ hdj_pos).mp (by linarith)
    have hεd_ge : (10 ^ 6 : ℝ) ≤ εSeq j * dSeq j := by
      rcases le_total (1 / 100 : ℝ) ((ΔSeq j / dSeq j - 1) / 10) with h | h
      · have hε_val : εSeq j = 1 / 100 := min_eq_left h
        rw [hε_val]
        have hlam3_pos : (0 : ℝ) < lam ^ 3 := pow_pos (by linarith only [hlam]) 3
        have hd_div : (10 ^ 8 : ℝ) ≤ d / lam ^ 3 := (le_div_iff₀ hlam3_pos).mpr (by linarith only [hd])
        linarith only [hdj_ge, hd_div]
      · have hε_val : εSeq j = (ΔSeq j / dSeq j - 1) / 10 := min_eq_right h
        rw [hε_val]
        have hrew : ((ΔSeq j / dSeq j - 1) / 10) * dSeq j = (ΔSeq j - dSeq j) / 10 := by
          field_simp [hdj_pos.ne']
        rw [hrew]; linarith only [hgt_j]
    exact ⟨hε_pos, hε_le, hΔ_ge, hεd_ge⟩
  -- Claim 3: geometric decay εSeq (j+1) * dSeq (j+1) ≤ (99/100) * (εSeq j * dSeq j)
  have hclaim3 : ∀ j, (∀ i ≤ j + 1, dSeq i + 10 ^ 7 < ΔSeq i) →
      εSeq (j + 1) * dSeq (j + 1) ≤ (99 / 100 : ℝ) * (εSeq j * dSeq j) := by
    intro j hlt
    obtain ⟨hdj_pos, _, _, _⟩ := hinv j (fun i hi => hlt i (le_trans hi.le (𝔈 j)))
    obtain ⟨hεj_pos, hεj_le, _, _⟩ := hclaim2 j (fun i hi => hlt i (le_trans hi (𝔈 j)))
    obtain ⟨hd_next, hΔ_next⟩ := hstep_eq j (hlt j (𝔈 j))
    have hdj1_pos : 0 < dSeq (j + 1) := by rw [hd_next]; nlinarith only [hdj_pos, hεj_le]
    rcases le_total (1 / 100 : ℝ) ((ΔSeq j / dSeq j - 1) / 10) with h | h
    · have hε_val : εSeq j = 1 / 100 := min_eq_left h
      have hε1_le : εSeq (j + 1) ≤ εSeq j := by rw [hε_val]; exact min_le_left _ _
      have hd1_le : dSeq (j + 1) ≤ (99 / 100 : ℝ) * dSeq j := by
        rw [hd_next, hε_val]; linarith only [hdj_pos]
      have hε1_nn : 0 ≤ εSeq (j + 1) := (hclaim2 (j + 1) hlt).1.le
      calc εSeq (j + 1) * dSeq (j + 1)
          ≤ εSeq j * dSeq (j + 1) := mul_le_mul_of_nonneg_right hε1_le hdj1_pos.le
        _ ≤ εSeq j * ((99 / 100 : ℝ) * dSeq j) := mul_le_mul_of_nonneg_left hd1_le hεj_pos.le
        _ = (99 / 100 : ℝ) * (εSeq j * dSeq j) := by ring
    · have hε_val : εSeq j = (ΔSeq j / dSeq j - 1) / 10 := min_eq_right h
      have hrat_eq : ΔSeq j / dSeq j = 1 + 10 * εSeq j := by rw [hε_val]; ring
      have hstep_rat : (1 - (7 / 4 : ℝ) * εSeq j) / (1 - (5 / 4 : ℝ) * εSeq j) ≤ 1 - εSeq j / 2 := by
        rw [div_le_iff₀ (by linarith only [hεj_le] : (0 : ℝ) < 1 - (5 / 4 : ℝ) * εSeq j)]
        nlinarith only [sq_nonneg (εSeq j)]
      have hrat1 : ΔSeq (j + 1) / dSeq (j + 1) ≤ 1 + (99 / 10 : ℝ) * εSeq j := by
        rw [hd_next, hΔ_next, ← div_mul_div_comm, hrat_eq]
        have hmul := mul_le_mul_of_nonneg_right hstep_rat (by linarith only [hεj_pos] : (0 : ℝ) ≤ 1 + 10 * εSeq j)
        nlinarith only [hmul, hεj_pos, sq_nonneg (εSeq j)]
      have hε1_le : εSeq (j + 1) ≤ (99 / 100 : ℝ) * εSeq j :=
        le_trans (min_le_right _ _) (by linarith only [hrat1])
      have hd1_le : dSeq (j + 1) ≤ dSeq j := by rw [hd_next]; nlinarith only [hdj_pos, hεj_pos]
      calc εSeq (j + 1) * dSeq (j + 1)
          ≤ ((99 / 100 : ℝ) * εSeq j) * dSeq (j + 1) := mul_le_mul_of_nonneg_right hε1_le hdj1_pos.le
        _ ≤ ((99 / 100 : ℝ) * εSeq j) * dSeq j := mul_le_mul_of_nonneg_left hd1_le (by linarith only [hεj_pos])
        _ = (99 / 100 : ℝ) * (εSeq j * dSeq j) := by ring
  -- Termination: ∃ k, ΔSeq k ≤ dSeq k + 10^7
  have hterm_ex : ∃ k : ℕ, ΔSeq k ≤ dSeq k + 10 ^ 7 := by
    by_contra hno; push Not at hno
    have hpow_le : ∀ j : ℕ, (10 ^ 6 : ℝ) ≤ (99 / 100 : ℝ) ^ j * (εSeq 0 * dSeq 0) := by
      intro j
      have hdecay : εSeq j * dSeq j ≤ (99 / 100 : ℝ) ^ j * (εSeq 0 * dSeq 0) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', mul_assoc]
          exact le_trans (hclaim3 j (fun i _ => hno i)) (mul_le_mul_of_nonneg_left ih (by norm_num))
      exact le_trans (hclaim2 j (fun i _ => hno i)).2.2.2 hdecay
    have h0_pos : 0 < εSeq 0 * dSeq 0 := by
      have := (hclaim2 0 (fun i _ => hno i)).2.2.2; linarith
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) h0_pos)
      (by norm_num : (99 / 100 : ℝ) < 1)
    have hlt := (lt_div_iff₀ h0_pos).mp hj
    linarith [hpow_le j]
  let k := Nat.find hterm_ex
  have hk_term : ΔSeq k ≤ dSeq k + 10 ^ 7 := Nat.find_spec hterm_ex
  have hk_min : ∀ i < k, dSeq i + 10 ^ 7 < ΔSeq i := fun i hi => lt_of_not_ge (Nat.find_min hterm_ex hi)
  -- Claim 4: inductive construction of (W_j, G_j, f_j) for all j ≤ k
  have hclaim4 : ∀ j ≤ k,
      ∃ (W : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (f : V → ℕ),
        W.Nonempty ∧ H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ W) ∧
        (∀ v ∈ W, dSeq j ≤ (H.degree v + f v : ℝ) ∧ (H.degree v + f v : ℝ) ≤ ΔSeq j) ∧
        (∑ v ∈ W, (f v : ℝ)) ≤ if j = 0 then 0 else (W.card : ℝ) * 𝒡 (-(εSeq (j - 1) * dSeq (j - 1) / 2000)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨𝒝, G, inferInstance, fun _ => 0, 𝕪, le_rfl,
        fun u _ _ => 𝒠 u, fun v _ => ?_, by simp⟩
      simp only [𝓡, add_zero]
      exact ⟨hdeg_lo v, hdeg_hi v⟩
    | succ j ih =>
      intro hj1_le
      have hj_lt : j < k := Nat.lt_of_succ_le hj1_le
      obtain ⟨Wj, Hj, hdecHj, fj, hWj_ne, hHj_le, hHj_supp, hHj_deg, hfj_sum⟩ := ih (𝕑 hj1_le)
      let _ : DecidableRel Hj.Adj := hdecHj
      -- Induce Hj onto subtype {v : V // v ∈ Wj}
      let Hsub : SimpleGraph {v : V // v ∈ Wj} :=
        { Adj := fun u v => Hj.Adj u.1 v.1
          symm := ⟨fun _ _ h => (Hj.adj_comm _ _).mp h⟩
          loopless := ⟨fun u h => Hj.loopless.irrefl u.1 h⟩ }
      let _ : DecidableRel Hsub.Adj := fun u v => hdecHj u.1 v.1
      have hHsub_deg : ∀ u : {v : V // v ∈ Wj}, Hsub.degree u = Hj.degree u.1 := by
        intro u
        rw [← Hsub.card_neighborFinset_eq_degree (v := u), ← Hj.card_neighborFinset_eq_degree (v := u.1)]
        refine 𝒿 (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
        · intro w1 _ w2 _ h; exact Subtype.ext h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨⟨w, hHj_supp w u.1 ((Hj.adj_comm _ _).mp hw)⟩,
            (Hsub.mem_neighborFinset u _).mpr hw, rfl⟩
      obtain ⟨hεj_pos, hεj_le, hΔj_ge, hεdj⟩ := hclaim2 j (fun i hi => hk_min i (lt_of_le_of_lt hi hj_lt))
      obtain ⟨W', G'', hdecG'', f'', hW'_card, hG''_le, hG''_supp, hf''_sum, hG''_deg⟩ :=
        cjmm_one_step Hsub (fun u => fj u.1) (dSeq j) (ΔSeq j) (εSeq j) hεj_pos hεj_le hεdj hΔj_ge
          (fun u => by rw [hHsub_deg u]; exact (hHj_deg u.1 u.2).1)
          (fun u => by rw [hHsub_deg u]; exact (hHj_deg u.1 u.2).2)
      let _ : DecidableRel G''.Adj := hdecG''
      -- Lift W', G'', f'' back to V
      let Wnext : Finset V := W'.map ⟨Subtype.val, Subtype.val_injective⟩
      let Hnext : SimpleGraph V :=
        { Adj := fun u v => ∃ (hu : u ∈ Wj) (hv : v ∈ Wj), G''.Adj ⟨u, hu⟩ ⟨v, hv⟩
          symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, (G''.adj_comm _ _).mp h⟩⟩
          loopless := ⟨fun u ⟨hu, _, h⟩ => G''.loopless.irrefl ⟨u, hu⟩ h⟩ }
      let _ : DecidableRel Hnext.Adj := fun u v =>
        if hu : u ∈ Wj then if hv : v ∈ Wj then
          decidable_of_iff (G''.Adj ⟨u, hu⟩ ⟨v, hv⟩)
            ⟨fun h => ⟨hu, hv, h⟩, fun ⟨_, _, h⟩ => h⟩
        else isFalse (fun ⟨_, hv', _⟩ => hv hv')
        else isFalse (fun ⟨hu', _, _⟩ => hu hu')
      let fnext : V → ℕ := fun v => if hv : v ∈ Wj then f'' ⟨v, hv⟩ else 0
      have hWnext_card : Wnext.card = W'.card := 𝕐 _
      have hWj_card_eq : 𝒣 {v : V // v ∈ Wj} = Wj.card := 𝓔 Wj
      have hWj_pos : (0 : ℝ) < (Wj.card : ℝ) := 𝓙.mpr hWj_ne.card_pos
      have hWnext_ge : (1 - 4 * εSeq j) * (Wj.card : ℝ) ≤ (Wnext.card : ℝ) := by
        rw [hWnext_card]; rwa [hWj_card_eq] at hW'_card
      have hWnext_ne : Wnext.Nonempty := by
        rw [𝓲]
        intro hemp
        rw [hemp, 𝔌, 𝓡] at hWnext_ge
        nlinarith only [hWnext_ge, hεj_le, hWj_pos]
      have hHnext_deg : ∀ (v : V) (hv : v ∈ Wj), Hnext.degree v = G''.degree ⟨v, hv⟩ := by
        intro v hv
        rw [← Hnext.card_neighborFinset_eq_degree (v := v), ← G''.card_neighborFinset_eq_degree (v := ⟨v, hv⟩)]
        refine 𝒿 (fun w hw => ⟨w, ((Hnext.mem_neighborFinset v w).mp hw).2.1⟩) ?_ ?_ ?_
        · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.2.2
        · intro w1 _ w2 _ h; exact congrArg Subtype.val h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w.1, (Hnext.mem_neighborFinset v w.1).mpr ⟨hv, w.2, hw⟩, Subtype.ext rfl⟩
      obtain ⟨hd_next, hΔ_next⟩ := hstep_eq j (hk_min j hj_lt)
      refine ⟨Wnext, Hnext, inferInstance, fnext, hWnext_ne,
        fun u v ⟨_, _, h⟩ => hHj_le (hG''_le h),
        fun u v ⟨hu, hv, h⟩ => 𝓋.mpr ⟨⟨u, hu⟩, hG''_supp ⟨u, hu⟩ ⟨v, hv⟩ h, rfl⟩,
        fun v hv => ?_, ?_⟩
      · obtain ⟨u, huW', rfl⟩ := 𝓋.mp hv
        simp only [𝕔]
        have hdeg_eq := hHnext_deg u.1 u.2
        have hf_eq : fnext u.1 = f'' u := dif_pos u.2
        rw [hdeg_eq, hf_eq, hd_next, hΔ_next]
        exact hG''_deg u huW'
      · simp only [𝓵, one_ne_zero, and_false, ↓reduceIte, 𝓸]
        have hsum_eq : ∑ v ∈ Wnext, (fnext v : ℝ) = ∑ u ∈ W', (f'' u : ℝ) := by
          rw [𝕰]
          refine 𝒞 rfl fun u _ => by simp [fnext, u.2]
        have hf_sub_eq : ∑ u : {v : V // v ∈ Wj}, (fj u.1 : ℝ) = ∑ v ∈ Wj, (fj v : ℝ) := 𝔳 Wj (fun v => (fj v : ℝ))
        rw [hsum_eq]
        rw [hf_sub_eq, hWj_card_eq] at hf''_sum
        have hWj_le2 : (Wj.card : ℝ) ≤ 2 * (Wnext.card : ℝ) := by nlinarith only [hWnext_ge, hεj_le]
        by_cases hj0 : j = 0
        · subst hj0
          rw [if_pos rfl] at hfj_sum
          have h2_le : (2 : ℝ) ≤ 𝒡 (εSeq 0 * dSeq 0 / 2000) := by
            linarith [𝓇 (εSeq 0 * dSeq 0 / 2000), hεdj]
          have hmul := mul_le_mul_of_nonneg_right h2_le (𝓈 (-(εSeq 0 * dSeq 0 / 1000))).le
          rw [← 𝓏] at hmul
          have harg : εSeq 0 * dSeq 0 / 2000 + -(εSeq 0 * dSeq 0 / 1000) = -(εSeq 0 * dSeq 0 / 2000) := by ring
          rw [harg] at hmul
          have hstep1 : ∑ u ∈ W', (f'' u : ℝ) ≤ (Wj.card : ℝ) * 𝒡 (-(εSeq 0 * dSeq 0 / 1000)) := by
            linarith only [hf''_sum, hfj_sum]
          calc ∑ u ∈ W', (f'' u : ℝ)
              ≤ (Wj.card : ℝ) * 𝒡 (-(εSeq 0 * dSeq 0 / 1000)) := hstep1
            _ ≤ (2 * (Wnext.card : ℝ)) * 𝒡 (-(εSeq 0 * dSeq 0 / 1000)) :=
                mul_le_mul_of_nonneg_right hWj_le2 (𝓈 _).le
            _ = (Wnext.card : ℝ) * (2 * 𝒡 (-(εSeq 0 * dSeq 0 / 1000))) := by ring
            _ ≤ (Wnext.card : ℝ) * 𝒡 (-(εSeq 0 * dSeq 0 / 2000)) :=
                mul_le_mul_of_nonneg_left hmul (𝒬 _)
        · rw [if_neg hj0] at hfj_sum
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          simp only [𝕗] at hfj_sum
          have hdec := hclaim3 m (fun i hi => hk_min i (lt_of_le_of_lt hi hj_lt))
          have hgap : (5 : ℝ) ≤ (εSeq m * dSeq m - εSeq (m + 1) * dSeq (m + 1)) / 2000 := by
            linarith only [hdec, hεdj]
          have h4_le1 : (4 : ℝ) ≤ 𝒡 ((εSeq m * dSeq m - εSeq (m + 1) * dSeq (m + 1)) / 2000) := by
            linarith [𝓇 ((εSeq m * dSeq m - εSeq (m + 1) * dSeq (m + 1)) / 2000), hgap]
          have hterm1 : 2 * 𝒡 (-(εSeq m * dSeq m / 2000)) ≤
              (1 / 2 : ℝ) * 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 2000)) := by
            have hmul := mul_le_mul_of_nonneg_right h4_le1 (𝓈 (-(εSeq m * dSeq m / 2000))).le
            rw [← 𝓏] at hmul
            have harg : (εSeq m * dSeq m - εSeq (m + 1) * dSeq (m + 1)) / 2000 + -(εSeq m * dSeq m / 2000) =
                -(εSeq (m + 1) * dSeq (m + 1) / 2000) := by ring
            rw [harg] at hmul; linarith only [hmul]
          have h4_le2 : (4 : ℝ) ≤ 𝒡 (εSeq (m + 1) * dSeq (m + 1) / 2000) := by
            linarith [𝓇 (εSeq (m + 1) * dSeq (m + 1) / 2000), hεdj]
          have hterm2 : 2 * 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 1000)) ≤
              (1 / 2 : ℝ) * 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 2000)) := by
            have hmul := mul_le_mul_of_nonneg_right h4_le2 (𝓈 (-(εSeq (m + 1) * dSeq (m + 1) / 1000))).le
            rw [← 𝓏] at hmul
            have harg : εSeq (m + 1) * dSeq (m + 1) / 2000 + -(εSeq (m + 1) * dSeq (m + 1) / 1000) =
                -(εSeq (m + 1) * dSeq (m + 1) / 2000) := by ring
            rw [harg] at hmul; linarith only [hmul]
          calc ∑ u ∈ W', (f'' u : ℝ)
              ≤ (Wj.card : ℝ) * 𝒡 (-(εSeq m * dSeq m / 2000)) +
                  (Wj.card : ℝ) * 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 1000)) := by
                linarith only [hf''_sum, hfj_sum]
            _ = (Wj.card : ℝ) * (𝒡 (-(εSeq m * dSeq m / 2000)) + 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 1000))) := by ring
            _ ≤ (2 * (Wnext.card : ℝ)) * (𝒡 (-(εSeq m * dSeq m / 2000)) + 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 1000))) :=
                mul_le_mul_of_nonneg_right hWj_le2 (by positivity)
            _ = (Wnext.card : ℝ) * (2 * 𝒡 (-(εSeq m * dSeq m / 2000)) +
                  2 * 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 1000))) := by ring
            _ ≤ (Wnext.card : ℝ) * 𝒡 (-(εSeq (m + 1) * dSeq (m + 1) / 2000)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hterm1, hterm2]) (𝒬 _)
  -- Extract j = k
  obtain ⟨Wk, Hk, hdecHk, fk, hWk_ne, hHk_le, hHk_supp, hHk_deg, hfk_sum⟩ := hclaim4 k le_rfl
  obtain ⟨_, _, _, hdk_ge⟩ := hinv k hk_min
  refine ⟨Wk, Hk, hdecHk, fk, dSeq k, hWk_ne, hHk_le, hHk_supp, hdk_ge, ?_, fun v hv => ?_⟩
  · by_cases hk0 : k = 0
    · rw [if_pos hk0] at hfk_sum; linarith only [hfk_sum, 𝒬 (α := ℝ) Wk.card]
    · rw [if_neg hk0] at hfk_sum
      have hkm1 : k - 1 < k := Nat.sub_lt (𝓷 hk0) Nat.one_pos
      have hεd_pos := (hclaim2 (k - 1) (fun i hi => hk_min i (lt_of_le_of_lt hi hkm1))).2.2.2
      have hexp_le1 : 𝒡 (-(εSeq (k - 1) * dSeq (k - 1) / 2000)) ≤ 1 :=
        𝖞.mpr (by linarith only [hεd_pos])
      calc ∑ v ∈ Wk, (fk v : ℝ)
          ≤ (Wk.card : ℝ) * 𝒡 (-(εSeq (k - 1) * dSeq (k - 1) / 2000)) := hfk_sum
        _ ≤ (Wk.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (𝒬 _)
        _ = (Wk.card : ℝ) := mul_one _
  · exact ⟨(hHk_deg v hv).1, le_trans (hHk_deg v hv).2 hk_term⟩

private lemma almost_regular_has_k_regular (k : ℕ) (hk : 1 ≤ k) :
    ∃ D₀ : ℝ, 0 < D₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
        Nonempty V →
        D₀ * (𝒣 V : ℝ) ≤ (∑ v : V, (F.degree v : ℝ)) →
        (∀ v : V, (F.degree v : ℝ) ≤ 20 * ((∑ w : V, (F.degree w : ℝ)) / (𝒣 V : ℝ))) →
        ∃ (S : Finset V) (J : SimpleGraph V),
          S.Nonempty ∧ J ≤ F ∧ (∀ u v, J.Adj u v → u ∈ S) ∧
          ∀ v ∈ S, J.degree v = k := by
  let gap : ℕ := 10 ^ 7 + 1
  let D₀ : ℝ := 8 * (160 : ℝ) ^ 3 * ((10 ^ 8 : ℝ) + 2 * ((2 ^ k : ℕ) : ℝ) * ((gap : ℝ) + 1) + 2)
  refine ⟨D₀, by positivity, ?_⟩
  intro V _ _ F _ hV havg_ge hΔ_le
  have hVpos : (0 : ℝ) < (𝒣 V : ℝ) := 𝓙.mpr 𝔎
  let avgDeg : ℝ := (∑ v : V, (F.degree v : ℝ)) / (𝒣 V : ℝ)
  have havg_D₀ : D₀ ≤ avgDeg := (le_div_iff₀ hVpos).mpr havg_ge
  have havg_pos : 0 < avgDeg := lt_of_lt_of_le (by positivity : (0 : ℝ) < D₀) havg_D₀
  -- Step 1: Max-cut bipartite subgraph B ≤ F with F.degree v ≤ 2 * B.degree v
  obtain ⟨side, B, hdecB, hB_le, hB_bip, hB_deg⟩ := bipartite_subgraph F
  have hB_avg : (avgDeg / 2) * (𝒣 V : ℝ) ≤ ∑ v : V, (B.degree v : ℝ) := by
    have hsum_F : ∑ v : V, (F.degree v : ℝ) = avgDeg * (𝒣 V : ℝ) := by
      dsimp only [avgDeg]; field_simp [hVpos.ne']
    have hle : ∑ v : V, (F.degree v : ℝ) ≤ 2 * ∑ v : V, (B.degree v : ℝ) := by
      rw [𝒧]
      exact 𝒢 fun v _ => by exact_mod_cast hB_deg v
    linarith only [hsum_F, hle]
  -- Step 2: Min-degree core W ⊆ V with deg_{B[W]}(v) ≥ avgDeg / 8
  obtain ⟨W, hW_ne, hW_deg⟩ := minDegree_core B hV (avgDeg / 2) (by linarith) hB_avg
  let BW : SimpleGraph {v : V // v ∈ W} :=
    { Adj := fun u v => B.Adj u.1 v.1
      symm := ⟨fun _ _ h => (B.adj_comm _ _).mp h⟩
      loopless := ⟨fun u h => B.loopless.irrefl u.1 h⟩ }
  let _ : DecidableRel BW.Adj := fun u v => hdecB u.1 v.1
  have hBW_ne : Nonempty {v : V // v ∈ W} := ⟨⟨hW_ne.choose, hW_ne.choose_spec⟩⟩
  have hBW_lo : ∀ u : {v : V // v ∈ W}, avgDeg / 8 ≤ (BW.degree u : ℝ) := by
    intro u
    have hcard : BW.degree u = (B.neighborFinset u.1 ∩ W).card := by
      rw [← BW.card_neighborFinset_eq_degree (v := u)]
      refine 𝒿 (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact 𝓛.mpr ⟨(B.mem_neighborFinset u.1 w.1).mpr hw, w.2⟩
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro w hw
        obtain ⟨hnb, hwW⟩ := 𝓛.mp hw
        exact ⟨⟨w, hwW⟩, (BW.mem_neighborFinset u _).mpr ((B.mem_neighborFinset u.1 w).mp hnb), rfl⟩
    rw [hcard]
    linarith [hW_deg u.1 u.2]
  have hBW_hi : ∀ u : {v : V // v ∈ W}, (BW.degree u : ℝ) ≤ 160 * (avgDeg / 8) := by
    intro u
    have h1 : BW.degree u ≤ B.degree u.1 := by
      rw [← BW.card_neighborFinset_eq_degree (v := u), ← B.card_neighborFinset_eq_degree (v := u.1)]
      refine 𝓠 Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
      simp only [𝓑, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
    have h2 : B.degree u.1 ≤ F.degree u.1 := SimpleGraph.degree_le_of_le hB_le
    have h3 : (BW.degree u : ℝ) ≤ (F.degree u.1 : ℝ) := by exact_mod_cast le_trans h1 h2
    linarith [hΔ_le u.1]
  -- Step 3: CJMM near-regularization on BW with d = avgDeg / 8 and lam = 160
  have hd_cjmm : (10 ^ 8 : ℝ) * (160 : ℝ) ^ 3 ≤ avgDeg / 8 := by
    dsimp only [D₀] at havg_D₀
    have hnn : (0 : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) * ((gap : ℝ) + 1) + 2 := by positivity
    nlinarith only [havg_D₀, hnn]
  obtain ⟨Wk, Hk, hdecHk, gk, d', hWk_ne, hHk_le, hHk_supp, hd'_ge, hgk_sum, hHk_deg⟩ :=
    cjmm_min_close_to_max BW hBW_ne (avgDeg / 8) 160 (by norm_num) hd_cjmm hBW_lo hBW_hi
  let _ : DecidableRel Hk.Adj := hdecHk
  -- Step 4: Induce Hk onto Wk (still bipartite!), apply bipartite_nearly_regular_has_k_regular
  let Hsub : SimpleGraph {u : {v : V // v ∈ W} // u ∈ Wk} :=
    { Adj := fun x y => Hk.Adj x.1 y.1
      symm := ⟨fun _ _ h => (Hk.adj_comm _ _).mp h⟩
      loopless := ⟨fun x h => Hk.loopless.irrefl x.1 h⟩ }
  let _ : DecidableRel Hsub.Adj := fun x y => hdecHk x.1 y.1
  have hHsub_ne : Nonempty {u : {v : V // v ∈ W} // u ∈ Wk} := ⟨⟨hWk_ne.choose, hWk_ne.choose_spec⟩⟩
  have hHsub_bip : ∀ x y : {u : {v : V // v ∈ W} // u ∈ Wk}, Hsub.Adj x y → side x.1.1 ≠ side y.1.1 :=
    fun x y h => hB_bip x.1.1 y.1.1 (hHk_le h)
  have hHsub_deg : ∀ x : {u : {v : V // v ∈ W} // u ∈ Wk}, Hsub.degree x = Hk.degree x.1 := by
    intro x
    rw [← Hsub.card_neighborFinset_eq_degree (v := x), ← Hk.card_neighborFinset_eq_degree (v := x.1)]
    refine 𝒿 (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨⟨y, hHk_supp y x.1 ((Hk.adj_comm _ _).mp hy)⟩, (Hsub.mem_neighborFinset x _).mpr hy, rfl⟩
  have hd''_big : 2 * ((2 ^ k : ℕ) : ℝ) * ((gap : ℝ) + 1) < d' - 1 := by
    dsimp only [D₀] at havg_D₀
    have h1 : (avgDeg / 8) / (160 : ℝ) ^ 3 = avgDeg / (8 * (160 : ℝ) ^ 3) := by ring
    rw [h1] at hd'_ge
    have h2 : (10 ^ 8 : ℝ) + 2 * ((2 ^ k : ℕ) : ℝ) * ((gap : ℝ) + 1) + 2 ≤ avgDeg / (8 * (160 : ℝ) ^ 3) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (160 : ℝ) ^ 3)).mpr (by rw [mul_comm]; exact havg_D₀)
    have h3 : (10 ^ 8 : ℝ) + 2 * ((2 ^ k : ℕ) : ℝ) * ((gap : ℝ) + 1) + 2 ≤ d' := le_trans h2 hd'_ge
    have h10 : (0 : ℝ) < (10 ^ 8 : ℝ) := by norm_num
    linarith only [h3, h10]
  have hHsub_avg : (d' - 1) * (𝒣 {u : {v : V // v ∈ W} // u ∈ Wk} : ℝ) ≤
      ∑ x : {u : {v : V // v ∈ W} // u ∈ Wk}, (Hsub.degree x : ℝ) := by
    have hcard_eq : 𝒣 {u : {v : V // v ∈ W} // u ∈ Wk} = Wk.card := 𝓔 Wk
    rw [hcard_eq]
    have hsum1 : d' * (Wk.card : ℝ) ≤ ∑ u ∈ Wk, ((Hk.degree u : ℝ) + (gk u : ℝ)) := by
      calc d' * (Wk.card : ℝ) = ∑ _u ∈ Wk, d' := by rw [𝒦, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Wk, ((Hk.degree u : ℝ) + (gk u : ℝ)) := 𝒢 fun u hu => (hHk_deg u hu).1
    rw [𝒷] at hsum1
    have hsum_sub : ∑ x : {u : {v : V // v ∈ W} // u ∈ Wk}, (Hsub.degree x : ℝ) =
        ∑ u ∈ Wk, (Hk.degree u : ℝ) := by
      calc ∑ x : {u : {v : V // v ∈ W} // u ∈ Wk}, (Hsub.degree x : ℝ)
          = ∑ x : {u : {v : V // v ∈ W} // u ∈ Wk}, (Hk.degree x.1 : ℝ) := 𝒞 rfl fun x _ => by rw [hHsub_deg x]
        _ = ∑ u ∈ Wk, (Hk.degree u : ℝ) := 𝔳 Wk (fun u => (Hk.degree u : ℝ))
    rw [hsum_sub]; linarith only [hsum1, hgk_sum]
  have hHsub_max : ∀ x : {u : {v : V // v ∈ W} // u ∈ Wk}, (Hsub.degree x : ℝ) ≤ (d' - 1) + (gap : ℝ) := by
    intro x
    rw [hHsub_deg x]
    have hhi := (hHk_deg x.1 x.2).2
    have hg_nn : (0 : ℝ) ≤ (gk x.1 : ℝ) := 𝒬 _
    have hgap_r : (gap : ℝ) = 10 ^ 7 + 1 := by dsimp only [gap]; norm_num
    linarith only [hhi, hg_nn, hgap_r]
  obtain ⟨Ssub, Jsub, hSsub_ne, hJsub_le, hJsub_supp, hJsub_deg⟩ :=
    bipartite_nearly_regular_has_k_regular Hsub (fun x => side x.1.1) hHsub_bip hHsub_ne
      k hk gap (d' - 1) hHsub_avg hHsub_max hd''_big
  -- Step 5: Lift (Ssub, Jsub) back to V
  let emb : {u : {v : V // v ∈ W} // u ∈ Wk} ↪ V :=
    ⟨fun x => x.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let S : Finset V := Ssub.map emb
  let J : SimpleGraph V :=
    { Adj := fun a b => ∃ (ha : a ∈ W) (ha' : (⟨a, ha⟩ : {v : V // v ∈ W}) ∈ Wk)
        (hb : b ∈ W) (hb' : (⟨b, hb⟩ : {v : V // v ∈ W}) ∈ Wk),
        Jsub.Adj ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩
      symm := ⟨fun _ _ ⟨ha, ha', hb, hb', h⟩ => ⟨hb, hb', ha, ha', (Jsub.adj_comm _ _).mp h⟩⟩
      loopless := ⟨fun a ⟨ha, ha', _, _, h⟩ => Jsub.loopless.irrefl ⟨⟨a, ha⟩, ha'⟩ h⟩ }
  refine ⟨S, J, hSsub_ne.map,
    fun _ _ ⟨_, _, _, _, h⟩ => hB_le (hHk_le (hJsub_le h)),
    fun a _ ⟨ha, ha', hb, hb', h⟩ => 𝓋.mpr ⟨⟨⟨a, ha⟩, ha'⟩, hJsub_supp _ _ h, rfl⟩,
    fun v hv => ?_⟩
  obtain ⟨x, hxS, rfl⟩ := 𝓋.mp hv
  have hdegJ : (J.neighborFinset x.1.1).card = k := by
    rw [← hJsub_deg x hxS, ← Jsub.card_neighborFinset_eq_degree (v := x)]
    refine 𝒿 (fun w hw => by
      have h := (J.mem_neighborFinset x.1.1 w).mp hw
      exact ⟨⟨w, h.2.2.1⟩, h.2.2.2.1⟩) ?_ ?_ ?_
    · intro w hw
      obtain ⟨_, _, _, _, hadj⟩ := (J.mem_neighborFinset x.1.1 w).mp hw
      exact (Jsub.mem_neighborFinset x _).mpr hadj
    · intro w1 _ w2 _ h; exact congrArg (fun z : {u : {v : V // v ∈ W} // u ∈ Wk} => z.1.1) h
    · intro y hy
      have hadj := (Jsub.mem_neighborFinset x y).mp hy
      exact ⟨y.1.1, (J.mem_neighborFinset x.1.1 y.1.1).mpr ⟨x.1.2, x.2, y.1.2, y.2, hadj⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hv_eq : emb x = x.1.1 := rfl
  rw [hv_eq]
  convert (J.card_neighborFinset_eq_degree (v := x.1.1)).symm.trans hdegJ

/-! ### Section 4a: Sivashankar Alternating Walks, Expected Visits & Path Weights -/

private lemma finFun_congr {n : ℕ} {V : Type*} (f : Fin n → V) {a b : Fin n} (h : a.1 = b.1) : f a = f b :=
  congrArg f (Fin.ext h)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (A B : Finset α) : ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := 𝕭 (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := 𝒴 fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (s : Finset β) (t : β → Finset α) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using 𝔶 with
  | empty => simp
  | insert a s ha ih =>
    rw [𝖑, 𝕅 ha]
    exact le_trans (sum_union_le_of_nonneg hf (t a) (s.biUnion t)) (add_le_add le_rfl ih)

private abbrev AltWalk (L : ℕ) (V : Type*) := Σ t : Fin L, Fin (2 * t.1 + 2) → V

private def wStart {L : ℕ} {V : Type*} (w : AltWalk L V) : V := w.2 ⟨0, by omega⟩

private def wEnd {L : ℕ} {V : Type*} (w : AltWalk L V) : V := w.2 ⟨2 * w.1.1 + 1, by omega⟩

private def wInternals {L : ℕ} {V : Type*} [DecidableEq V] (w : AltWalk L V) : Finset V :=
  𝒝.image (fun i : Fin (2 * w.1.1) => w.2 ⟨i.1 + 1, by omega⟩)

private def wEdges {L : ℕ} {V : Type*} [DecidableEq V] (w : AltWalk L V) : Finset (Sym2 V) :=
  𝒝.image (fun j : Fin (2 * w.1.1 + 1) => s(w.2 ⟨j.1, by omega⟩, w.2 ⟨j.1 + 1, by omega⟩))

private def revAltWalk {L : ℕ} {V : Type*} (w : AltWalk L V) : AltWalk L V :=
  ⟨w.1, fun j => w.2 ⟨2 * w.1.1 + 1 - j.1, by omega⟩⟩

private def IsValidPrefFrom {V : Type*} (Q H : SimpleGraph V) (S : Finset V) (m : ℕ)
    (w : Fin (2 * m + 1) → V) : Prop :=
  (∀ i : Fin (2 * m), w ⟨i.1 + 1, by omega⟩ ∈ S) ∧
  (∀ j : Fin m, Q.Adj (w ⟨2 * j.1, by omega⟩) (w ⟨2 * j.1 + 1, by omega⟩)) ∧
  (∀ j : Fin m, H.Adj (w ⟨2 * j.1 + 1, by omega⟩) (w ⟨2 * j.1 + 2, by omega⟩))

private def IsValidFrom {V : Type*} (Q H : SimpleGraph V) (S : Finset V) (t : ℕ)
    (w : Fin (2 * t + 2) → V) : Prop :=
  w ⟨2 * t + 1, by omega⟩ ∉ S ∧
  (∀ i : Fin (2 * t), w ⟨i.1 + 1, by omega⟩ ∈ S) ∧
  (∀ j : Fin (t + 1), Q.Adj (w ⟨2 * j.1, by omega⟩) (w ⟨2 * j.1 + 1, by omega⟩)) ∧
  (∀ j : Fin t, H.Adj (w ⟨2 * j.1 + 1, by omega⟩) (w ⟨2 * j.1 + 2, by omega⟩))

private def IsValidWalk {V : Type*} (Q H : SimpleGraph V) (S : Finset V) (t : ℕ)
    (w : Fin (2 * t + 2) → V) : Prop :=
  w ⟨0, by omega⟩ ∉ S ∧ IsValidFrom Q H S t w

private def IsGoodWalk {L : ℕ} {V : Type*} (Q H : SimpleGraph V) (S : Finset V)
    (w : AltWalk L V) : Prop :=
  IsValidWalk Q H S w.1.1 w.2 ∧ 𝓃 w.2

private noncomputable def walkPi (r q k : ℕ) {L : ℕ} {V : Type*} (w : AltWalk L V) : ℝ :=
  1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ w.1.1)

private lemma revAltWalk_involutive {L : ℕ} {V : Type*} (w : AltWalk L V) :
    revAltWalk (revAltWalk w) = w := by
  rcases w with ⟨t, f⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  dsimp only [revAltWalk]
  congr 1
  ext; dsimp only; omega

private lemma revAltWalk_start {L : ℕ} {V : Type*} (w : AltWalk L V) :
    wStart (revAltWalk w) = wEnd w := rfl

private lemma revAltWalk_end {L : ℕ} {V : Type*} (w : AltWalk L V) :
    wEnd (revAltWalk w) = wStart w := by
  dsimp only [wEnd, wStart, revAltWalk]
  exact finFun_congr w.2 (by dsimp only; omega)

private lemma revAltWalk_internals {L : ℕ} {V : Type*} [DecidableEq V] (w : AltWalk L V) :
    wInternals (revAltWalk w) = wInternals w := by
  ext v
  simp only [wInternals, revAltWalk, 𝒹]
  constructor
  · rintro ⟨i, _, hi⟩
    refine ⟨⟨2 * w.1.1 - 1 - i.1, by omega⟩, 𝒠 _, ?_⟩
    exact (finFun_congr w.2 (b := ⟨2 * w.1.1 + 1 - (i.1 + 1), by omega⟩) (by dsimp only; omega)).trans hi
  · rintro ⟨i, _, hi⟩
    refine ⟨⟨2 * w.1.1 - 1 - i.1, by omega⟩, 𝒠 _, ?_⟩
    exact (finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)).trans hi

private lemma revAltWalk_edges {L : ℕ} {V : Type*} [DecidableEq V] (w : AltWalk L V) :
    wEdges (revAltWalk w) = wEdges w := by
  ext e
  simp only [wEdges, revAltWalk, 𝒹]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨⟨2 * w.1.1 - j.1, by omega⟩, 𝒠 _, ?_⟩
    rw [Sym2.eq_swap, ← hj]
    exact congrArg₂ (fun a b => s(a, b))
      (finFun_congr w.2 (by dsimp only; omega))
      (finFun_congr w.2 (by dsimp only; omega))
  · rintro ⟨j, _, hj⟩
    refine ⟨⟨2 * w.1.1 - j.1, by omega⟩, 𝒠 _, ?_⟩
    rw [Sym2.eq_swap, ← hj]
    exact congrArg₂ (fun a b => s(a, b))
      (finFun_congr w.2 (by dsimp only; omega))
      (finFun_congr w.2 (by dsimp only; omega))

private lemma revAltWalk_isGood {L : ℕ} {V : Type*} (Q H : SimpleGraph V) (S : Finset V)
    (w : AltWalk L V) (hg : IsGoodWalk Q H S w) : IsGoodWalk Q H S (revAltWalk w) := by
  rcases w with ⟨t, f⟩
  rcases hg with ⟨⟨hstart, hend, hint, hQ, hH⟩, hinj⟩
  dsimp only [IsGoodWalk, IsValidWalk, IsValidFrom, revAltWalk] at hstart hend hint hQ hH hinj ⊢
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hend
  · rw [finFun_congr f (b := ⟨0, by omega⟩) (by dsimp only; omega)]; exact hstart
  · intro i
    have h := hint ⟨2 * t.1 - 1 - i.1, by omega⟩
    rwa [finFun_congr f (b := ⟨2 * t.1 - 1 - i.1 + 1, by omega⟩) (by dsimp only; omega)]
  · intro j
    have h := (Q.adj_comm _ _).mp (hQ ⟨t.1 - j.1, by omega⟩)
    have h1 : f ⟨2 * t.1 + 1 - 2 * j.1, by omega⟩ = f ⟨2 * (t.1 - j.1) + 1, by omega⟩ :=
      finFun_congr f (by dsimp only; omega)
    have h2 : f ⟨2 * t.1 + 1 - (2 * j.1 + 1), by omega⟩ = f ⟨2 * (t.1 - j.1), by omega⟩ :=
      finFun_congr f (by dsimp only; omega)
    rw [h1, h2]; exact h
  · intro j
    have h := (H.adj_comm _ _).mp (hH ⟨t.1 - 1 - j.1, by omega⟩)
    have h1 : f ⟨2 * t.1 + 1 - (2 * j.1 + 1), by omega⟩ = f ⟨2 * (t.1 - 1 - j.1) + 2, by omega⟩ :=
      finFun_congr f (by dsimp only; omega)
    have h2 : f ⟨2 * t.1 + 1 - (2 * j.1 + 2), by omega⟩ = f ⟨2 * (t.1 - 1 - j.1) + 1, by omega⟩ :=
      finFun_congr f (by dsimp only; omega)
    rw [h1, h2]; exact h
  · intro a b hab
    have h := hinj hab
    have hval : 2 * t.1 + 1 - a.1 = 2 * t.1 + 1 - b.1 := congrArg Fin.val h
    exact Fin.ext (by omega)

private lemma wInternals_card_le {L : ℕ} {V : Type*} [DecidableEq V] (w : AltWalk L V) :
    (wInternals w).card ≤ 2 * L := by
  calc (wInternals w).card ≤ (𝒝 : Finset (Fin (2 * w.1.1))).card := 𝖌
    _ = 2 * w.1.1 := by simp
    _ ≤ 2 * L := by omega

private noncomputable def pDistFrom {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (x0 : V) : ℕ → V → ℝ
  | 0, x => if x = x0 then 1 else 0
  | m + 1, s =>
      if s ∈ S then
        ∑ y ∈ H.neighborFinset s, ∑ x ∈ Q.neighborFinset y,
          pDistFrom Q H S r q k x0 m x / ((k : ℝ) * (if x ∈ S then (q : ℝ) else (r : ℝ)))
      else 0

private noncomputable def stopFrom {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (x0 : V) (m : ℕ) (v : V) : ℝ :=
  if v ∉ S then
    ∑ x ∈ Q.neighborFinset v,
      pDistFrom Q H S r q k x0 m x / (if x ∈ S then (q : ℝ) else (r : ℝ))
  else 0

private lemma pDistFrom_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (x0 : V) :
    ∀ m x, 0 ≤ pDistFrom Q H S r q k x0 m x := by
  intro m
  induction m with
  | zero => intro x; dsimp only [pDistFrom]; split_ifs <;> norm_num
  | succ m ih =>
    intro s; dsimp only [pDistFrom]
    split_ifs
    · refine 𝒴 fun y _ => 𝒴 fun x _ => ?_
      refine div_nonneg (ih x) (mul_nonneg (𝒬 _) ?_)
      split_ifs <;> exact 𝒬 _
    · exact le_rfl

private lemma stopFrom_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (x0 : V) (m : ℕ) (v : V) :
    0 ≤ stopFrom Q H S r q k x0 m v := by
  dsimp only [stopFrom]
  by_cases hv : v ∉ S
  · rw [if_pos hv]
    refine 𝒴 fun x _ => div_nonneg (pDistFrom_nonneg Q H S r q k x0 m x) ?_
    split_ifs <;> exact 𝒬 _
  · rw [if_neg hv]

private lemma pDistFrom_conservation {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x, Q.degree x = if x ∈ S then q else r) (x0 : V) (m : ℕ) :
    (∑ x : V, pDistFrom Q H S r q k x0 m x) =
      (∑ v : V, stopFrom Q H S r q k x0 m v) + ∑ x : V, pDistFrom Q H S r q k x0 (m + 1) x := by
  let dQ : V → ℝ := fun x => if x ∈ S then (q : ℝ) else (r : ℝ)
  have hdQ_pos : ∀ x, 0 < dQ x := fun x => by dsimp only [dQ]; split_ifs <;> exact_mod_cast (by assumption)
  have hS_part : ∑ s : V, pDistFrom Q H S r q k x0 (m + 1) s =
      ∑ y : V, if y ∈ S then ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x else 0 := by
    have h1 : ∑ s : V, pDistFrom Q H S r q k x0 (m + 1) s =
        ∑ s ∈ S, ∑ y ∈ H.neighborFinset s,
          (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) := by
      have hfilt : (𝒝 : Finset V).filter (fun s => s ∈ S) = S := by ext s; simp
      calc ∑ s : V, pDistFrom Q H S r q k x0 (m + 1) s
          = ∑ s : V, if s ∈ S then ∑ y ∈ H.neighborFinset s,
              (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) else 0 := by
            refine 𝒞 rfl fun s _ => ?_
            dsimp only [pDistFrom]
            split_ifs with hs
            · refine 𝒞 rfl fun y _ => ?_
              rw [𝓐]
              refine 𝒞 rfl fun x _ => by dsimp only [dQ]; ring
            · rfl
        _ = ∑ s ∈ S, ∑ y ∈ H.neighborFinset s,
              (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) := by
            rw [← 𝒩, hfilt]
    rw [h1]
    have hswap : ∑ s ∈ S, ∑ y ∈ H.neighborFinset s,
          (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) =
        ∑ y ∈ S, ∑ s ∈ H.neighborFinset y,
          (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) := by
      calc ∑ s ∈ S, ∑ y ∈ H.neighborFinset s,
              (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ)
          = ∑ s ∈ S, ∑ y ∈ S, if H.Adj s y then
              (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) else 0 := by
            refine 𝒞 rfl fun s _ => ?_
            rw [← 𝒩]
            refine 𝒞 (by
              ext y; simp only [𝒜, SimpleGraph.mem_neighborFinset]
              exact ⟨fun h => ⟨hH_supp y s ((H.adj_comm s y).mp h), h⟩, fun h => h.2⟩) fun _ _ => rfl
        _ = ∑ y ∈ S, ∑ s ∈ S, if H.Adj s y then
              (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) else 0 := 𝒰
        _ = ∑ y ∈ S, ∑ s ∈ H.neighborFinset y,
              (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) := by
            refine 𝒞 rfl fun y _ => ?_
            rw [← 𝒩]
            refine 𝒞 (by
              ext s; simp only [𝒜, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
              exact ⟨fun h => h.2, fun h => ⟨hH_supp s y ((H.adj_comm y s).mp h), h⟩⟩) fun _ _ => rfl
    rw [hswap]
    have hcancel : ∀ y ∈ S, ∑ _s ∈ H.neighborFinset y,
          (∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x) / (k : ℝ) =
        ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x := fun y hy => by
      rw [𝒦, nsmul_eq_mul, H.card_neighborFinset_eq_degree (v := y), hH_deg y hy]
      have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk.ne'
      field_simp [hk_ne]
    rw [𝒞 rfl hcancel, ← 𝒩]
    congr 1; ext y; simp
  rw [hS_part, ← 𝒷]
  have hcombine : ∀ y : V,
      stopFrom Q H S r q k x0 m y +
        (if y ∈ S then ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x else 0) =
      ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x := fun y => by
    dsimp only [stopFrom, dQ]
    by_cases hy : y ∈ S <;> simp [hy]
  simp_rw [hcombine]
  calc ∑ x : V, pDistFrom Q H S r q k x0 m x
      = ∑ x : V, ∑ _y ∈ Q.neighborFinset x, pDistFrom Q H S r q k x0 m x / dQ x := by
        refine 𝒞 rfl fun x _ => ?_
        rw [𝒦, nsmul_eq_mul, Q.card_neighborFinset_eq_degree (v := x), hQ_deg x]
        have hd_eq : ((if x ∈ S then q else r : ℕ) : ℝ) = dQ x := by dsimp only [dQ]; split_ifs <;> rfl
        rw [hd_eq]; field_simp [(hdQ_pos x).ne']
    _ = ∑ x : V, ∑ y : V, if Q.Adj x y then pDistFrom Q H S r q k x0 m x / dQ x else 0 := by
        refine 𝒞 rfl fun x _ => ?_
        rw [← 𝒩]
        refine 𝒞 (by ext y; simp [SimpleGraph.mem_neighborFinset]) fun _ _ => rfl
    _ = ∑ y : V, ∑ x : V, if Q.Adj x y then pDistFrom Q H S r q k x0 m x / dQ x else 0 := 𝒰
    _ = ∑ y : V, ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k x0 m x / dQ x := by
        refine 𝒞 rfl fun y _ => ?_
        rw [← 𝒩]
        refine 𝒞 (by ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]) fun _ _ => rfl

private lemma sum_stopFrom_add_surv {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x, Q.degree x = if x ∈ S then q else r) (x0 : V) (M : ℕ) :
    (∑ m ∈ 𝒨 M, ∑ v : V, stopFrom Q H S r q k x0 m v) +
      (∑ x : V, pDistFrom Q H S r q k x0 M x) = 1 := by
  induction M with
  | zero =>
    simp only [𝕆, 𝕊, zero_add, pDistFrom, 𝔾, 𝒠, ↓reduceIte]
  | succ M ih =>
    rw [𝓮, add_assoc]
    rw [← pDistFrom_conservation Q H S r q k hr hq hk hH_supp hH_deg hQ_deg x0 M]
    exact ih

private lemma sum_pDistFrom_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x, Q.degree x = if x ∈ S then q else r) (x0 : V) (m : ℕ) :
    ∑ x : V, pDistFrom Q H S r q k x0 m x ≤ 1 := by
  have h1 := sum_stopFrom_add_surv Q H S r q k hr hq hk hH_supp hH_deg hQ_deg x0 m
  have hnn : 0 ≤ ∑ j ∈ 𝒨 m, ∑ v : V, stopFrom Q H S r q k x0 j v := 𝒴 fun j _ => 𝒴 fun v _ => stopFrom_nonneg Q H S r q k x0 j v
  linarith

private lemma sum_pDistFrom_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x, Q.degree x = if x ∈ S then q else r) (x0 : V) {m M : ℕ} (h : m ≤ M) :
    ∑ x : V, pDistFrom Q H S r q k x0 M x ≤ ∑ x : V, pDistFrom Q H S r q k x0 m x := by
  induction M with
  | zero =>
    have hm0 : m = 0 := 𝔰 h
    subst hm0; exact le_rfl
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hstep := pDistFrom_conservation Q H S r q k hr hq hk hH_supp hH_deg hQ_deg x0 M
      have hnn : 0 ≤ ∑ v : V, stopFrom Q H S r q k x0 M v := 𝒴 fun v _ => stopFrom_nonneg Q H S r q k x0 M v
      linarith [ih (𝔖 hlt)]

private lemma aSum_le {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x, Q.degree x = if x ∈ S then q else r) :
    ∀ m x, ∑ j ∈ 𝒨 m, ∑ u ∈ 𝒝.filter (fun v : V => v ∉ S),
        pDistFrom Q H S r q k u j x ≤
      (if x ∈ S then (q : ℝ) else (r : ℝ)) / (r : ℝ) := by
  let U : Finset V := 𝒝.filter (fun v : V => v ∉ S)
  intro m
  induction m with
  | zero =>
    intro x; simp only [𝕆, 𝕊]
    refine div_nonneg ?_ (𝒬 _)
    split_ifs <;> exact 𝒬 _
  | succ m ih =>
    intro x
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      rw [𝔀]
      have h0 : ∑ u ∈ U, pDistFrom Q H S r q k u 0 x = 0 := 𝒭 fun u hu => by
          dsimp only [pDistFrom]
          rw [if_neg]; intro hxu; subst hxu; exact (𝒜.mp hu).2 hx
      rw [h0, add_zero]
      have hrew : ∑ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u (j + 1) x =
          ∑ y ∈ H.neighborFinset x, ∑ z ∈ Q.neighborFinset y,
            (∑ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u j z) /
              ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ))) := by
        have hstep : ∀ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u (j + 1) x =
            ∑ y ∈ H.neighborFinset x, ∑ z ∈ Q.neighborFinset y,
              (∑ u ∈ U, pDistFrom Q H S r q k u j z) /
                ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ))) := fun j _ => by
          simp_rw [pDistFrom, if_pos hx]
          rw [𝒰]
          refine 𝒞 rfl fun y _ => ?_
          rw [𝒰]
          refine 𝒞 rfl fun z _ => (𝓐 _ _ _).symm
        rw [𝒞 rfl hstep, 𝒰]
        refine 𝒞 rfl fun y _ => ?_
        rw [𝒰]
        refine 𝒞 rfl fun z _ => (𝓐 _ _ _).symm
      rw [hrew]
      have hterm : ∀ y ∈ H.neighborFinset x, ∀ z ∈ Q.neighborFinset y,
          (∑ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u j z) /
            ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ))) ≤ 1 / ((k : ℝ) * (r : ℝ)) := by
        intro y _ z _
        have hdz_pos : (0 : ℝ) < if z ∈ S then (q : ℝ) else (r : ℝ) := by split_ifs <;> exact_mod_cast (by assumption)
        have hih := ih z
        calc (∑ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u j z) /
              ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ)))
            ≤ ((if z ∈ S then (q : ℝ) else (r : ℝ)) / (r : ℝ)) /
              ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ))) :=
              div_le_div_of_nonneg_right hih (by positivity)
          _ = 1 / ((k : ℝ) * (r : ℝ)) := by
              have hne1 : (if z ∈ S then (q : ℝ) else (r : ℝ)) ≠ 0 := hdz_pos.ne'
              have hne2 : (k : ℝ) ≠ 0 := 𝒵.mpr hk.ne'
              have hne3 : (r : ℝ) ≠ 0 := 𝒵.mpr hr.ne'
              field_simp [hne1, hne2, hne3]
      calc ∑ y ∈ H.neighborFinset x, ∑ z ∈ Q.neighborFinset y,
              (∑ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u j z) /
                ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ)))
          ≤ ∑ y ∈ H.neighborFinset x, ∑ _z ∈ Q.neighborFinset y, (1 / ((k : ℝ) * (r : ℝ))) := 𝒢 fun y hy => 𝒢 fun z hz => hterm y hy z hz
        _ = ∑ y ∈ H.neighborFinset x, (q : ℝ) * (1 / ((k : ℝ) * (r : ℝ))) := by
            refine 𝒞 rfl fun y hy => ?_
            rw [𝒦, nsmul_eq_mul, Q.card_neighborFinset_eq_degree (v := y), hQ_deg y]
            have hyS : y ∈ S := hH_supp y x ((H.adj_comm x y).mp ((H.mem_neighborFinset x y).mp hy))
            rw [if_pos hyS]
        _ = (k : ℝ) * ((q : ℝ) * (1 / ((k : ℝ) * (r : ℝ)))) := by
            rw [𝒦, nsmul_eq_mul, H.card_neighborFinset_eq_degree (v := x), hH_deg x hx]
        _ = (q : ℝ) / (r : ℝ) := by
            have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk.ne'
            field_simp [hk_ne]
    · rw [if_neg hx, div_self (𝒵.mpr hr.ne')]
      rw [𝔀]
      have hrest : ∑ j ∈ 𝒨 m, ∑ u ∈ U, pDistFrom Q H S r q k u (j + 1) x = 0 := 𝒭 fun j _ => 𝒭 fun u _ => by simp [pDistFrom, hx]
      have h0 : ∑ u ∈ U, pDistFrom Q H S r q k u 0 x = 1 := by
        have hxU : x ∈ U := 𝒜.mpr ⟨𝒠 x, hx⟩
        rw [← 𝒪 _ _ hxU]
        simp only [pDistFrom, ↓reduceIte]
        have hz : ∑ u ∈ U.erase x, (if x = u then (1 : ℝ) else 0) = 0 := 𝒭 fun u hu => if_neg (𝒤 hu).symm
        rw [hz, add_zero]
      rw [hrest, h0, zero_add]

private noncomputable def prefWeight {V : Type*} (S : Finset V) (r q k : ℕ) (x0 : V) (m : ℕ) : ℝ :=
  if m = 0 then 1 else 1 / ((if x0 ∈ S then (q : ℝ) else (r : ℝ)) * (q : ℝ) ^ (m - 1) * (k : ℝ) ^ m)

private lemma pDistFrom_eq_card_pref {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (x0 : V) :
    ∀ m x, pDistFrom Q H S r q k x0 m x =
      ((𝒝.filter (fun w : Fin (2 * m + 1) → V =>
        IsValidPrefFrom Q H S m w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * m, by omega⟩ = x)).card : ℝ) *
      prefWeight S r q k x0 m := by
  intro m
  induction m with
  | zero =>
    intro x
    simp only [pDistFrom, prefWeight, ↓reduceIte, mul_one]
    by_cases hxx : x = x0
    · subst hxx; rw [if_pos rfl]
      have hcard : (𝒝.filter (fun w : Fin 1 → V =>
          IsValidPrefFrom Q H S 0 w ∧ w ⟨0, by omega⟩ = x ∧ w ⟨0, by omega⟩ = x)).card = 1 := by
        rw [𝖏]
        refine ⟨fun _ => x, ?_⟩
        ext w; simp only [𝒜, 𝒠, true_and, 𝒯]
        constructor
        · rintro ⟨_, h0, _⟩; funext i; fin_cases i; exact h0
        · rintro rfl; exact ⟨⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, rfl, rfl⟩
      rw [hcard, 𝔯]
    · rw [if_neg hxx]
      have hcard : (𝒝.filter (fun w : Fin 1 → V =>
          IsValidPrefFrom Q H S 0 w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨0, by omega⟩ = x)).card = 0 := by
        rw [𝓚, 𝓊]
        intro w hw; simp only [𝒜, 𝒠, true_and] at hw
        exact hxx (hw.2.2.symm.trans hw.2.1)
      rw [hcard, 𝓡]
  | succ m ih =>
    intro s
    by_cases hs : s ∈ S
    · dsimp only [pDistFrom]
      rw [if_pos hs]
      let Sbig := 𝒝.filter (fun w : Fin (2 * (m + 1) + 1) → V =>
        IsValidPrefFrom Q H S (m + 1) w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * (m + 1), by omega⟩ = s)
      let Sm (z : V) := 𝒝.filter (fun w : Fin (2 * m + 1) → V =>
        IsValidPrefFrom Q H S m w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * m, by omega⟩ = z)
      let T := (H.neighborFinset s).sigma fun y => (Q.neighborFinset y).sigma fun z => Sm z
      have hcard_eq : Sbig.card = ∑ y ∈ H.neighborFinset s, ∑ z ∈ Q.neighborFinset y, (Sm z).card := by
        have hTcard : T.card = ∑ y ∈ H.neighborFinset s, ∑ z ∈ Q.neighborFinset y, (Sm z).card := by
          dsimp only [T]; rw [𝔋]
          refine 𝒞 rfl fun y _ => 𝔋 _ _
        rw [← hTcard]
        refine 𝒿
          (fun w _ => (⟨w ⟨2 * m + 1, by omega⟩, ⟨w ⟨2 * m, by omega⟩, fun i : Fin (2 * m + 1) => w ⟨i.1, by omega⟩⟩⟩ :
            Σ _y : V, Σ _z : V, Fin (2 * m + 1) → V)) ?_ ?_ ?_
        · intro w hw
          obtain ⟨⟨hint, hQ, hH⟩, h0, hend⟩ := (𝒜.mp hw).2
          dsimp only [T]
          rw [𝓀, 𝓀]
          refine ⟨?_, ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset]
            have h := hH ⟨m, by omega⟩
            have h' := (H.adj_comm _ _).mp h
            convert h' using 2
            · exact hend.symm
          · rw [SimpleGraph.mem_neighborFinset]
            have h := hQ ⟨m, by omega⟩
            exact (Q.adj_comm _ _).mp h
          · refine 𝒜.mpr ⟨𝒠 _, ⟨⟨?_, ?_, ?_⟩, h0, rfl⟩⟩
            · intro i; exact hint ⟨i.1, by omega⟩
            · intro j; exact hQ ⟨j.1, by omega⟩
            · intro j; exact hH ⟨j.1, by omega⟩
        · intro w1 hw1 w2 hw2 heq
          have hend1 := (𝒜.mp hw1).2.2.2
          have hend2 := (𝒜.mp hw2).2.2.2
          have hy : w1 ⟨2 * m + 1, by omega⟩ = w2 ⟨2 * m + 1, by omega⟩ := congrArg Sigma.fst heq
          have htail : (⟨w1 ⟨2 * m, by omega⟩, fun i : Fin (2 * m + 1) => w1 ⟨i.1, by omega⟩⟩ :
              Σ _z : V, Fin (2 * m + 1) → V) =
              ⟨w2 ⟨2 * m, by omega⟩, fun i : Fin (2 * m + 1) => w2 ⟨i.1, by omega⟩⟩ :=
            eq_of_heq (Sigma.mk.inj heq).2
          have hpref : (fun i : Fin (2 * m + 1) => w1 ⟨i.1, by omega⟩) =
              (fun i : Fin (2 * m + 1) => w2 ⟨i.1, by omega⟩) :=
            eq_of_heq (Sigma.mk.inj htail).2
          funext i
          by_cases h1 : i.1 < 2 * m + 1
          · exact congrFun hpref ⟨i.1, h1⟩
          · by_cases h2 : i.1 = 2 * m + 1
            · rw [finFun_congr w1 (b := ⟨2 * m + 1, by omega⟩) (by dsimp only; omega),
                finFun_congr w2 (b := ⟨2 * m + 1, by omega⟩) (by dsimp only; omega)]
              exact hy
            · have h3 : i = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h3, hend1, hend2]
        · intro ⟨y, ⟨z, w0⟩⟩ hT
          dsimp only [T] at hT
          rw [𝓀, 𝓀] at hT
          obtain ⟨hy_nb, hz_nb, hw0⟩ := hT
          rw [SimpleGraph.mem_neighborFinset] at hy_nb hz_nb
          obtain ⟨⟨hint0, hQ0, hH0⟩, h0, hz_eq⟩ := (𝒜.mp hw0).2
          let w : Fin (2 * (m + 1) + 1) → V := fun i =>
            if h1 : i.1 < 2 * m + 1 then w0 ⟨i.1, h1⟩
            else if i.1 = 2 * m + 1 then y else s
          refine ⟨w, 𝒜.mpr ⟨𝒠 _, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
          · intro i
            dsimp only [w]
            by_cases h1 : i.1 + 1 < 2 * m + 1
            · rw [dif_pos h1]; exact hint0 ⟨i.1, by omega⟩
            · rw [dif_neg h1]
              by_cases h2 : i.1 + 1 = 2 * m + 1
              · rw [if_pos h2]; exact hH_supp y s ((H.adj_comm s y).mp hy_nb)
              · rw [if_neg h2]; exact hs
          · intro j
            dsimp only [w]
            by_cases hjm : j.1 < m
            · rw [dif_pos (by omega), dif_pos (by omega)]; exact hQ0 ⟨j.1, hjm⟩
            · have hjeq : j.1 = m := by omega
              rw [dif_pos (by omega), dif_neg (by omega), if_pos (by omega)]
              have hz' : w0 ⟨2 * j.1, by omega⟩ = z := by
                rw [finFun_congr w0 (b := ⟨2 * m, by omega⟩) (by dsimp only; omega)]; exact hz_eq
              rw [hz']; exact (Q.adj_comm y z).mp hz_nb
          · intro j
            dsimp only [w]
            by_cases hjm : j.1 < m
            · rw [dif_pos (by omega), dif_pos (by omega)]; exact hH0 ⟨j.1, hjm⟩
            · have hjeq : j.1 = m := by omega
              rw [dif_neg (by omega), if_pos (by omega), dif_neg (by omega), if_neg (by omega)]
              exact (H.adj_comm s y).mp hy_nb
          · dsimp only [w]; rw [dif_pos (by omega)]; exact h0
          · dsimp only [w]; rw [dif_neg (by omega), if_neg (by omega)]
          · refine Sigma.ext (by dsimp only [w]; rw [dif_neg (by omega), if_pos rfl]) (heq_of_eq ?_)
            refine Sigma.ext (by dsimp only [w]; rw [dif_pos (by omega)]; exact hz_eq) (heq_of_eq ?_)
            funext i; dsimp only [w]; rw [dif_pos i.isLt]
      -- Now connect the sum with weights
      have hterm : ∀ y ∈ H.neighborFinset s, ∀ z ∈ Q.neighborFinset y,
          pDistFrom Q H S r q k x0 m z / ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ))) =
          ((Sm z).card : ℝ) * prefWeight S r q k x0 (m + 1) := by
        intro y _ z _
        rw [ih z]
        have hSm_eq : (𝒝.filter (fun w : Fin (2 * m + 1) → V =>
            IsValidPrefFrom Q H S m w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * m, by omega⟩ = z)).card = (Sm z).card := rfl
        rw [hSm_eq]
        by_cases hcard0 : (Sm z).card = 0
        · rw [hcard0]; simp
        · obtain ⟨w0, hw0⟩ := 𝓌.mp (𝓷 hcard0)
          obtain ⟨⟨hint0, _, _⟩, h0, hz_eq⟩ := (𝒜.mp hw0).2
          have hq_ne : (q : ℝ) ≠ 0 := 𝒵.mpr hq.ne'
          have hr_ne : (r : ℝ) ≠ 0 := 𝒵.mpr hr.ne'
          have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk.ne'
          cases m with
          | zero =>
            have hzx0 : z = x0 := hz_eq.symm.trans h0
            subst hzx0
            simp only [prefWeight, ↓reduceIte, mul_one, 𝓵, one_ne_zero, and_false, 𝓸, pow_zero]
            by_cases hzS : z ∈ S
            · simp only [hzS, ↓reduceIte]; field_simp [hq_ne, hk_ne]; ring
            · simp only [hzS, ↓reduceIte]; field_simp [hr_ne, hk_ne]; ring
          | succ m' =>
            have hzS : z ∈ S := by
              have h := hint0 ⟨2 * m' + 1, by omega⟩
              have heq : w0 ⟨2 * m' + 1 + 1, by omega⟩ = z := hz_eq
              exact heq ▸ h
            simp only [prefWeight, 𝓵, one_ne_zero, and_false, ↓reduceIte, 𝓸, if_pos hzS]
            have hd_ne : (if x0 ∈ S then (q : ℝ) else (r : ℝ)) ≠ 0 := by split_ifs <;> assumption
            field_simp [hd_ne, hq_ne, hk_ne]; ring
      calc ∑ y ∈ H.neighborFinset s, ∑ z ∈ Q.neighborFinset y,
              pDistFrom Q H S r q k x0 m z / ((k : ℝ) * (if z ∈ S then (q : ℝ) else (r : ℝ)))
          = ∑ y ∈ H.neighborFinset s, ∑ z ∈ Q.neighborFinset y,
              ((Sm z).card : ℝ) * prefWeight S r q k x0 (m + 1) := 𝒞 rfl fun y hy => 𝒞 rfl fun z hz => hterm y hy z hz
        _ = (∑ y ∈ H.neighborFinset s, ∑ z ∈ Q.neighborFinset y, ((Sm z).card : ℝ)) *
              prefWeight S r q k x0 (m + 1) := by
            simp_rw [← 𝓄]
        _ = (Sbig.card : ℝ) * prefWeight S r q k x0 (m + 1) := by
            rw [hcard_eq]; push_cast; rfl
    · dsimp only [pDistFrom]; rw [if_neg hs]
      have hcard : (𝒝.filter (fun w : Fin (2 * (m + 1) + 1) → V =>
          IsValidPrefFrom Q H S (m + 1) w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * (m + 1), by omega⟩ = s)).card = 0 := by
        rw [𝓚, 𝓊]
        intro w hw
        simp only [𝒜, 𝒠, true_and] at hw
        have h := hw.1.1 ⟨2 * m + 1, by omega⟩
        have heq : w ⟨2 * m + 1 + 1, by omega⟩ = s := hw.2.2
        exact hs (heq ▸ h)
      rw [hcard, 𝓡, zero_mul]

private noncomputable def fromWeight {V : Type*} (S : Finset V) (r q k : ℕ) (x0 : V) (t : ℕ) : ℝ :=
  1 / ((if x0 ∈ S then (q : ℝ) else (r : ℝ)) * ((q : ℝ) * (k : ℝ)) ^ t)

private lemma stopFrom_eq_card_walk {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (x0 : V) (t : ℕ) (v : V) :
    stopFrom Q H S r q k x0 t v =
      ((𝒝.filter (fun w : Fin (2 * t + 2) → V =>
        IsValidFrom Q H S t w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * t + 1, by omega⟩ = v)).card : ℝ) *
      fromWeight S r q k x0 t := by
  by_cases hv : v ∉ S
  · dsimp only [stopFrom]; rw [if_pos hv]
    let Wbig := 𝒝.filter (fun w : Fin (2 * t + 2) → V =>
      IsValidFrom Q H S t w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * t + 1, by omega⟩ = v)
    let St (z : V) := 𝒝.filter (fun w : Fin (2 * t + 1) → V =>
      IsValidPrefFrom Q H S t w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * t, by omega⟩ = z)
    have hcard_eq : Wbig.card = ∑ z ∈ Q.neighborFinset v, (St z).card := by
      rw [← 𝔋]
      refine 𝒿
        (fun w _ => (⟨w ⟨2 * t, by omega⟩, fun i : Fin (2 * t + 1) => w ⟨i.1, by omega⟩⟩ :
          Σ _z : V, Fin (2 * t + 1) → V)) ?_ ?_ ?_
      · intro w hw
        obtain ⟨⟨_, hint, hQ, hH⟩, h0, hend⟩ := (𝒜.mp hw).2
        rw [𝓀]
        refine ⟨?_, 𝒜.mpr ⟨𝒠 _, ⟨⟨hint, fun j => hQ ⟨j.1, by omega⟩, hH⟩, h0, rfl⟩⟩⟩
        rw [SimpleGraph.mem_neighborFinset]
        have h := (Q.adj_comm _ _).mp (hQ ⟨t, by omega⟩)
        convert h using 2; exact hend.symm
      · intro w1 hw1 w2 hw2 heq
        have hend1 := (𝒜.mp hw1).2.2.2
        have hend2 := (𝒜.mp hw2).2.2.2
        have hpref : (fun i : Fin (2 * t + 1) => w1 ⟨i.1, by omega⟩) =
            (fun i : Fin (2 * t + 1) => w2 ⟨i.1, by omega⟩) := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases h1 : i.1 < 2 * t + 1
        · exact congrFun hpref ⟨i.1, h1⟩
        · have h2 : i = ⟨2 * t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h2, hend1, hend2]
      · intro ⟨z, w0⟩ hmem
        rw [𝓀] at hmem
        obtain ⟨hz_nb, hw0⟩ := hmem
        rw [SimpleGraph.mem_neighborFinset] at hz_nb
        obtain ⟨⟨hint0, hQ0, hH0⟩, h0, hz_eq⟩ := (𝒜.mp hw0).2
        let w : Fin (2 * t + 2) → V := fun i => if h : i.1 < 2 * t + 1 then w0 ⟨i.1, h⟩ else v
        refine ⟨w, 𝒜.mpr ⟨𝒠 _, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩, ?_⟩
        · dsimp only [w]; rw [dif_neg (by omega)]; exact hv
        · intro i; dsimp only [w]; rw [dif_pos (by omega)]; exact hint0 i
        · intro j; dsimp only [w]
          by_cases hjt : j.1 < t
          · rw [dif_pos (by omega), dif_pos (by omega)]; exact hQ0 ⟨j.1, hjt⟩
          · have hjeq : j.1 = t := by omega
            rw [dif_pos (by omega), dif_neg (by omega)]
            have hz' : w0 ⟨2 * j.1, by omega⟩ = z := by
              rw [finFun_congr w0 (b := ⟨2 * t, by omega⟩) (by dsimp only; omega)]; exact hz_eq
            rw [hz']; exact (Q.adj_comm v z).mp hz_nb
        · intro j; dsimp only [w]; rw [dif_pos (by omega), dif_pos (by omega)]; exact hH0 j
        · dsimp only [w]; rw [dif_pos (by omega)]; exact h0
        · dsimp only [w]; rw [dif_neg (by omega)]
        · refine Sigma.ext (by dsimp only [w]; rw [dif_pos (by omega)]; exact hz_eq) (heq_of_eq ?_)
          funext i; dsimp only [w]; rw [dif_pos i.isLt]
    have hterm : ∀ z ∈ Q.neighborFinset v,
        pDistFrom Q H S r q k x0 t z / (if z ∈ S then (q : ℝ) else (r : ℝ)) =
        ((St z).card : ℝ) * fromWeight S r q k x0 t := by
      intro z _
      rw [pDistFrom_eq_card_pref Q H S r q k hr hq hk hH_supp x0 t z]
      have hSt_eq : (𝒝.filter (fun w : Fin (2 * t + 1) → V =>
          IsValidPrefFrom Q H S t w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * t, by omega⟩ = z)).card = (St z).card := rfl
      rw [hSt_eq]
      by_cases hcard0 : (St z).card = 0
      · rw [hcard0]; simp
      · obtain ⟨w0, hw0⟩ := 𝓌.mp (𝓷 hcard0)
        obtain ⟨⟨hint0, _, _⟩, h0, hz_eq⟩ := (𝒜.mp hw0).2
        have hq_ne : (q : ℝ) ≠ 0 := 𝒵.mpr hq.ne'
        have hr_ne : (r : ℝ) ≠ 0 := 𝒵.mpr hr.ne'
        have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk.ne'
        cases t with
        | zero =>
          have hzx0 : z = x0 := hz_eq.symm.trans h0
          subst hzx0
          simp only [prefWeight, fromWeight, ↓reduceIte, mul_one, pow_zero]
          by_cases hzS : z ∈ S
          · simp only [hzS, ↓reduceIte]; field_simp [hq_ne]
          · simp only [hzS, ↓reduceIte]; field_simp [hr_ne]
        | succ t' =>
          have hzS : z ∈ S := by
            have h := hint0 ⟨2 * t' + 1, by omega⟩
            have heq : w0 ⟨2 * t' + 1 + 1, by omega⟩ = z := hz_eq
            exact heq ▸ h
          simp only [prefWeight, fromWeight, 𝓵, one_ne_zero, and_false, ↓reduceIte, 𝓸, if_pos hzS]
          have hd_ne : (if x0 ∈ S then (q : ℝ) else (r : ℝ)) ≠ 0 := by split_ifs <;> assumption
          field_simp [hd_ne, hq_ne, hk_ne]; ring
    calc ∑ z ∈ Q.neighborFinset v, pDistFrom Q H S r q k x0 t z / (if z ∈ S then (q : ℝ) else (r : ℝ))
        = ∑ z ∈ Q.neighborFinset v, ((St z).card : ℝ) * fromWeight S r q k x0 t := 𝒞 rfl hterm
      _ = (∑ z ∈ Q.neighborFinset v, ((St z).card : ℝ)) * fromWeight S r q k x0 t := (𝓄 _ _ _).symm
      _ = (Wbig.card : ℝ) * fromWeight S r q k x0 t := by rw [hcard_eq]; push_cast; rfl
  · dsimp only [stopFrom]; rw [if_neg hv]
    have hcard : (𝒝.filter (fun w : Fin (2 * t + 2) → V =>
        IsValidFrom Q H S t w ∧ w ⟨0, by omega⟩ = x0 ∧ w ⟨2 * t + 1, by omega⟩ = v)).card = 0 := by
      rw [𝓚, 𝓊]
      intro w hw; simp only [𝒜, 𝒠, true_and] at hw
      exact hw.1.1 (hw.2.2 ▸ not_not.mp hv)
    rw [hcard, 𝓡, zero_mul]

private lemma validWalk_split_bound {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k L : ℕ) (hr : 0 < r) (hq : 0 < q) (hk : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x, Q.degree x = if x ∈ S then q else r)
    (u : V) (hu : u ∉ S) (j : ℕ) (hj : j < L)
    (Pred : (Fin (2 * j + 1) → V) → V → V → Prop) :
    ∑ w ∈ 𝒝.filter (fun w : AltWalk L V =>
        IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧
        ∃ hjt : j < w.1.1,
          Pred (fun i => w.2 ⟨i.1, by omega⟩) (w.2 ⟨2 * j + 1, by omega⟩) (w.2 ⟨2 * j + 2, by omega⟩)),
        walkPi r q k w ≤
      ∑ w0 ∈ 𝒝.filter (fun w0 : Fin (2 * j + 1) → V => IsValidPrefFrom Q H S j w0 ∧ w0 ⟨0, by omega⟩ = u),
        prefWeight S r q k u j *
          ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j, by omega⟩),
            ∑ z ∈ H.neighborFinset y,
              if y ∈ S ∧ Pred w0 y z then
                1 / ((if w0 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))
              else 0 := by
  let Prefs := 𝒝.filter (fun w0 : Fin (2 * j + 1) → V => IsValidPrefFrom Q H S j w0 ∧ w0 ⟨0, by omega⟩ = u)
  let M : ℕ := L - j - 1
  let Suf (z : V) := 𝒝.filter (fun s : AltWalk M V => IsValidFrom Q H S s.1.1 s.2 ∧ s.2 ⟨0, by omega⟩ = z)
  let Big := 𝒝.filter (fun w : AltWalk L V =>
    IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧
    ∃ hjt : j < w.1.1,
      Pred (fun i => w.2 ⟨i.1, by omega⟩) (w.2 ⟨2 * j + 1, by omega⟩) (w.2 ⟨2 * j + 2, by omega⟩))
  -- For any z ∈ S, sum over Suf z of fromWeight S r q k z s.1.1 ≤ 1
  have hsuf_le : ∀ z ∈ S, ∑ s ∈ Suf z, fromWeight S r q k z s.1.1 ≤ 1 := by
    intro z _
    have hsum_eq : ∑ s ∈ Suf z, fromWeight S r q k z s.1.1 =
        ∑ m ∈ 𝒨 M, ∑ v : V, stopFrom Q H S r q k z m v := by
      have h1 : ∀ m ∈ 𝒨 M, ∑ v : V, stopFrom Q H S r q k z m v =
          ((𝒝.filter (fun f : Fin (2 * m + 2) → V =>
            IsValidFrom Q H S m f ∧ f ⟨0, by omega⟩ = z)).card : ℝ) * fromWeight S r q k z m := fun m _ => by
        simp_rw [stopFrom_eq_card_walk Q H S r q k hr hq hk hH_supp z m]
        rw [← 𝓄]; congr 1
        have hpart : ∑ v : V, (𝒝.filter (fun f : Fin (2 * m + 2) → V =>
            IsValidFrom Q H S m f ∧ f ⟨0, by omega⟩ = z ∧ f ⟨2 * m + 1, by omega⟩ = v)).card =
            (𝒝.filter (fun f : Fin (2 * m + 2) → V =>
              IsValidFrom Q H S m f ∧ f ⟨0, by omega⟩ = z)).card := by
          rw [← 𝓓]
          · congr 1; ext f
            simp only [𝒳, 𝒠, true_and, 𝒜]
            exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨f ⟨2 * m + 1, by omega⟩, h1, h2, rfl⟩⟩
          · intro v1 _ v2 _ hne; change Disjoint _ _; rw [𝒲]; intro f hf1 hf2
            exact hne ((𝒜.mp hf1).2.2.2.symm.trans (𝒜.mp hf2).2.2.2)
        exact_mod_cast hpart
      rw [𝒞 rfl h1]
      have h2 : ∑ s ∈ Suf z, fromWeight S r q k z s.1.1 =
          ∑ m : Fin M, ((𝒝.filter (fun f : Fin (2 * m.1 + 2) → V =>
            IsValidFrom Q H S m.1 f ∧ f ⟨0, by omega⟩ = z)).card : ℝ) * fromWeight S r q k z m.1 := by
        dsimp only [Suf]; rw [𝒩]
        have hsig : ∑ s : AltWalk M V, (if IsValidFrom Q H S s.1.1 s.2 ∧ s.2 ⟨0, by omega⟩ = z then fromWeight S r q k z s.1.1 else 0) =
            ∑ m : Fin M, ∑ f : Fin (2 * m.1 + 2) → V,
              if IsValidFrom Q H S m.1 f ∧ f ⟨0, by omega⟩ = z then fromWeight S r q k z m.1 else 0 := 𝓨 _
        rw [hsig]
        refine 𝒞 rfl fun m _ => ?_
        rw [← 𝒩, 𝒦, nsmul_eq_mul]
      rw [h2, Fin.sum_univ_eq_sum_range (fun m =>
        ((𝒝.filter (fun f : Fin (2 * m + 2) → V =>
          IsValidFrom Q H S m f ∧ f ⟨0, by omega⟩ = z)).card : ℝ) * fromWeight S r q k z m) M]
    rw [hsum_eq]
    have hcons := sum_stopFrom_add_surv Q H S r q k hr hq hk hH_supp hH_deg hQ_deg z M
    have hnn : 0 ≤ ∑ x : V, pDistFrom Q H S r q k z M x := 𝒴 fun x _ => pDistFrom_nonneg Q H S r q k z M x
    linarith
  -- Bijection from Big to Σ w0 ∈ Prefs, Σ y ∈ Q.nb (w0 (2j)), Σ z ∈ H.nb y, (filtered by y ∈ S ∧ Pred w0 y z) × Suf z
  let Dom := Prefs.sigma fun w0 =>
    (Q.neighborFinset (w0 ⟨2 * j, by omega⟩)).sigma fun y =>
      ((H.neighborFinset y).filter (fun z => y ∈ S ∧ Pred w0 y z)).sigma fun z => Suf z
  have hpi_factor : ∀ (w0 : Fin (2 * j + 1) → V) (hw0 : w0 ∈ Prefs) (z : V) (hz : z ∈ S) (m : ℕ),
      walkPi r q k (⟨⟨j + 1 + m, by omega⟩, fun _ => u⟩ : AltWalk (j + 1 + m + 1) V) =
        prefWeight S r q k u j * (1 / ((if w0 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))) *
        fromWeight S r q k z m := by
    intro w0 hw0 z hz m
    obtain ⟨⟨hint0, _, _⟩, h0⟩ := (𝒜.mp hw0).2
    have hq_ne : (q : ℝ) ≠ 0 := 𝒵.mpr hq.ne'
    have hr_ne : (r : ℝ) ≠ 0 := 𝒵.mpr hr.ne'
    have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk.ne'
    simp only [walkPi, prefWeight, fromWeight, if_neg hu, if_pos hz]
    cases j with
    | zero =>
      have h0' : w0 ⟨0, by omega⟩ = u := h0
      rw [if_pos rfl, h0', if_neg hu]
      field_simp [hr_ne, hq_ne, hk_ne]; ring
    | succ j' =>
      have hxS : w0 ⟨2 * (j' + 1), by omega⟩ ∈ S := hint0 ⟨2 * j' + 1, by omega⟩
      rw [if_neg (Nat.succ_ne_zero j'), if_pos hxS, 𝕗]
      field_simp [hr_ne, hq_ne, hk_ne]; ring
  -- Now write sum over Big as sum over Dom via Finset.sum_bij
  have hsum_bij : ∑ w ∈ Big, walkPi r q k w =
      ∑ x ∈ Dom,
        prefWeight S r q k u j *
        (1 / ((if x.1 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))) *
        fromWeight S r q k x.2.2.1 x.2.2.2.1.1 := by
    refine 𝓩
      (fun w hw => by
        have hjt : j < w.1.1 := (𝒜.mp hw).2.2.2.choose
        let w0 : Fin (2 * j + 1) → V := fun i => w.2 ⟨i.1, by omega⟩
        let y : V := w.2 ⟨2 * j + 1, by omega⟩
        let z : V := w.2 ⟨2 * j + 2, by omega⟩
        let m : Fin M := ⟨w.1.1 - j - 1, by omega⟩
        have hm_val : m.1 = w.1.1 - j - 1 := rfl
        let s : AltWalk M V := ⟨m, fun i => w.2 ⟨2 * j + 2 + i.1, by omega⟩⟩
        exact ⟨w0, ⟨y, ⟨z, s⟩⟩⟩) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨⟨hstart, hend, hint, hQ, hH⟩, hwu, hjt, hPred⟩ := (𝒜.mp hw).2
      dsimp only [Dom, Prefs, Suf]
      rw [𝓀, 𝓀, 𝓀]
      refine ⟨𝒜.mpr ⟨𝒠 _, ⟨⟨fun i => hint ⟨i.1, by omega⟩,
        fun t => hQ ⟨t.1, by omega⟩, fun t => hH ⟨t.1, by omega⟩⟩, hwu⟩⟩, ?_, ?_, ?_⟩
      · exact (Q.mem_neighborFinset _ _).mpr (hQ ⟨j, by omega⟩)
      · refine 𝒜.mpr ⟨(H.mem_neighborFinset _ _).mpr (hH ⟨j, by omega⟩),
          hint ⟨2 * j, by omega⟩, hPred⟩
      · refine 𝒜.mpr ⟨𝒠 _, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
        · dsimp only
          rw [finFun_congr w.2 (b := ⟨2 * w.1.1 + 1, by omega⟩) (by dsimp only; omega)]; exact hend
        · intro i; dsimp only at i ⊢
          rw [finFun_congr w.2 (b := ⟨(2 * j + 2 + i.1) + 1, by omega⟩) (by dsimp only; omega)]
          exact hint ⟨2 * j + 2 + i.1, by omega⟩
        · intro t; dsimp only at t ⊢
          have h1 : w.2 ⟨2 * j + 2 + 2 * t.1, by omega⟩ = w.2 ⟨2 * (j + 1 + t.1), by omega⟩ :=
            finFun_congr w.2 (by dsimp only; omega)
          have h2 : w.2 ⟨2 * j + 2 + (2 * t.1 + 1), by omega⟩ = w.2 ⟨2 * (j + 1 + t.1) + 1, by omega⟩ :=
            finFun_congr w.2 (by dsimp only; omega)
          rw [h1, h2]; exact hQ ⟨j + 1 + t.1, by omega⟩
        · intro t; dsimp only at t ⊢
          have h1 : w.2 ⟨2 * j + 2 + (2 * t.1 + 1), by omega⟩ = w.2 ⟨2 * (j + 1 + t.1) + 1, by omega⟩ :=
            finFun_congr w.2 (by dsimp only; omega)
          have h2 : w.2 ⟨2 * j + 2 + (2 * t.1 + 2), by omega⟩ = w.2 ⟨2 * (j + 1 + t.1) + 2, by omega⟩ :=
            finFun_congr w.2 (by dsimp only; omega)
          rw [h1, h2]; exact hH ⟨j + 1 + t.1, by omega⟩
        · rfl
    · intro w1 hw1 w2 hw2 heq
      have hjt1 : j < w1.1.1 := (𝒜.mp hw1).2.2.2.choose
      have hjt2 : j < w2.1.1 := (𝒜.mp hw2).2.2.2.choose
      have h1 : (fun i : Fin (2 * j + 1) => w1.2 ⟨i.1, by omega⟩) =
          (fun i : Fin (2 * j + 1) => w2.2 ⟨i.1, by omega⟩) := congrArg Sigma.fst heq
      have heq2 := eq_of_heq (Sigma.mk.inj heq).2
      have hy : w1.2 ⟨2 * j + 1, by omega⟩ = w2.2 ⟨2 * j + 1, by omega⟩ := congrArg Sigma.fst heq2
      have heq3 := eq_of_heq (Sigma.mk.inj heq2).2
      have hs : (⟨⟨w1.1.1 - j - 1, by omega⟩, fun i : Fin (2 * (w1.1.1 - j - 1) + 2) => w1.2 ⟨2 * j + 2 + i.1, by omega⟩⟩ : AltWalk M V) =
          ⟨⟨w2.1.1 - j - 1, by omega⟩, fun i : Fin (2 * (w2.1.1 - j - 1) + 2) => w2.2 ⟨2 * j + 2 + i.1, by omega⟩⟩ :=
        eq_of_heq (Sigma.mk.inj heq3).2
      have ht_eq : w1.1 = w2.1 := Fin.ext (by
        have h := congrArg (fun a : AltWalk M V => a.1.1) hs; dsimp only at h; omega)
      rcases w1 with ⟨t1, f1⟩; rcases w2 with ⟨t2, f2⟩
      dsimp only at ht_eq hjt1 hjt2 h1 hy hs
      subst ht_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      have hsf : (fun i : Fin (2 * (t1.1 - j - 1) + 2) => f1 ⟨2 * j + 2 + i.1, by omega⟩) =
          (fun i : Fin (2 * (t1.1 - j - 1) + 2) => f2 ⟨2 * j + 2 + i.1, by omega⟩) :=
        eq_of_heq (Sigma.mk.inj hs).2
      funext i
      have hi_lt : i.1 < 2 * t1.1 + 2 := i.isLt
      by_cases hlt : i.1 < 2 * j + 1
      · exact congrFun h1 ⟨i.1, hlt⟩
      · by_cases heqj : i.1 = 2 * j + 1
        · exact (finFun_congr f1 (b := ⟨2 * j + 1, by omega⟩) (by dsimp only; omega)).trans
            (hy.trans (finFun_congr f2 (b := ⟨2 * j + 1, by omega⟩) (by dsimp only; omega)).symm)
        · have h := congrFun hsf ⟨i.1 - (2 * j + 2), by omega⟩
          exact (finFun_congr f1 (b := ⟨2 * j + 2 + (i.1 - (2 * j + 2)), by omega⟩) (by dsimp only; omega)).trans
            (h.trans (finFun_congr f2 (b := ⟨2 * j + 2 + (i.1 - (2 * j + 2)), by omega⟩) (by dsimp only; omega)).symm)
    · intro ⟨w0, ⟨y, ⟨z, s⟩⟩⟩ hDom
      dsimp only [Dom, Prefs, Suf] at hDom
      rw [𝓀, 𝓀, 𝓀] at hDom
      obtain ⟨hw0, hy_nb, hz_f, hs_mem⟩ := hDom
      dsimp only at hw0 hy_nb hz_f hs_mem
      obtain ⟨⟨hint0, hQ0, hH0⟩, h0⟩ := (𝒜.mp hw0).2
      obtain ⟨hz_nb, hyS, hPred⟩ := 𝒜.mp hz_f
      obtain ⟨⟨hends, hints, hQs, hHs⟩, hs0⟩ := (𝒜.mp hs_mem).2
      rw [SimpleGraph.mem_neighborFinset] at hy_nb hz_nb
      have hzS : z ∈ S := hH_supp z y ((H.adj_comm y z).mp hz_nb)
      have hs1_lt : s.1.1 < M := s.1.2
      have hM_eq : M = L - j - 1 := rfl
      let t : Fin L := ⟨j + 1 + s.1.1, by omega⟩
      have ht_val : t.1 = j + 1 + s.1.1 := rfl
      let f : Fin (2 * t.1 + 2) → V := fun i =>
        if h1 : i.1 < 2 * j + 1 then w0 ⟨i.1, h1⟩
        else if i.1 = 2 * j + 1 then y
        else s.2 ⟨i.1 - (2 * j + 2), by have := i.isLt; omega⟩
      refine ⟨⟨t, f⟩, 𝒜.mpr ⟨𝒠 _, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨by dsimp only [t]; omega, ?_⟩⟩⟩, ?_⟩
      · dsimp only [f]; rw [dif_pos (by omega), h0]; exact hu
      · dsimp only [f, t]; rw [dif_neg (by omega), if_neg (by omega)]
        rw [finFun_congr s.2 (b := ⟨2 * s.1.1 + 1, by omega⟩) (by dsimp only; omega)]; exact hends
      · intro i; have hi_lt : i.1 < 2 * (j + 1 + s.1.1) := i.isLt
        dsimp only [f]
        by_cases h1 : i.1 + 1 < 2 * j + 1
        · rw [dif_pos h1]; exact hint0 ⟨i.1, by omega⟩
        · rw [dif_neg h1]
          by_cases h2 : i.1 + 1 = 2 * j + 1
          · rw [if_pos h2]; exact hyS
          · rw [if_neg h2]
            by_cases h3 : i.1 + 1 = 2 * j + 2
            · rw [finFun_congr s.2 (b := ⟨0, by omega⟩) (by dsimp only; omega), hs0]; exact hzS
            · rw [finFun_congr s.2 (b := ⟨(i.1 - (2 * j + 2)) + 1, by omega⟩) (by dsimp only; omega)]
              exact hints ⟨i.1 - (2 * j + 2), by omega⟩
      · intro l; have hl_lt : l.1 < j + 1 + s.1.1 + 1 := l.isLt
        dsimp only [f]
        by_cases hl : l.1 < j
        · rw [dif_pos (by omega), dif_pos (by omega)]; exact hQ0 ⟨l.1, hl⟩
        · by_cases hlj : l.1 = j
          · rw [dif_pos (by omega), dif_neg (by omega), if_pos (by omega)]
            rw [finFun_congr w0 (b := ⟨2 * j, by omega⟩) (by dsimp only; omega)]; exact hy_nb
          · rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
            have h1 : s.2 ⟨2 * l.1 - (2 * j + 2), by omega⟩ = s.2 ⟨2 * (l.1 - (j + 1)), by omega⟩ :=
              finFun_congr s.2 (by dsimp only; omega)
            have h2 : s.2 ⟨2 * l.1 + 1 - (2 * j + 2), by omega⟩ = s.2 ⟨2 * (l.1 - (j + 1)) + 1, by omega⟩ :=
              finFun_congr s.2 (by dsimp only; omega)
            rw [h1, h2]; exact hQs ⟨l.1 - (j + 1), by omega⟩
      · intro l; have hl_lt : l.1 < j + 1 + s.1.1 := l.isLt
        dsimp only [f]
        by_cases hl : l.1 < j
        · rw [dif_pos (by omega), dif_pos (by omega)]; exact hH0 ⟨l.1, hl⟩
        · by_cases hlj : l.1 = j
          · rw [dif_neg (by omega), if_pos (by omega), dif_neg (by omega), if_neg (by omega)]
            rw [finFun_congr s.2 (b := ⟨0, by omega⟩) (by dsimp only; omega), hs0]; exact hz_nb
          · rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
            have h1 : s.2 ⟨2 * l.1 + 1 - (2 * j + 2), by omega⟩ = s.2 ⟨2 * (l.1 - (j + 1)) + 1, by omega⟩ :=
              finFun_congr s.2 (by dsimp only; omega)
            have h2 : s.2 ⟨2 * l.1 + 2 - (2 * j + 2), by omega⟩ = s.2 ⟨2 * (l.1 - (j + 1)) + 2, by omega⟩ :=
              finFun_congr s.2 (by dsimp only; omega)
            rw [h1, h2]; exact hHs ⟨l.1 - (j + 1), by omega⟩
      · dsimp only [wStart, f]; rw [dif_pos (by omega)]; exact h0
      · dsimp only
        have hpref_eq : (fun i : Fin (2 * j + 1) => f ⟨i.1, by omega⟩) = w0 := by
          funext i; dsimp only [f]; rw [dif_pos i.isLt]
        have hy_eq : f ⟨2 * j + 1, by omega⟩ = y := by dsimp only [f]; rw [dif_neg (by omega), if_pos rfl]
        have hz_eq : f ⟨2 * j + 2, by omega⟩ = z := by
          dsimp only [f]; rw [dif_neg (by omega), if_neg (by omega)]
          rw [finFun_congr s.2 (b := ⟨0, by omega⟩) (by dsimp only; omega)]; exact hs0
        rw [hpref_eq, hy_eq, hz_eq]; exact hPred
      · refine Sigma.ext (by funext i; dsimp only [f]; rw [dif_pos i.isLt]) (heq_of_eq ?_)
        refine Sigma.ext (by dsimp only [f]; rw [dif_neg (by omega), if_pos rfl]) (heq_of_eq ?_)
        refine Sigma.ext (by
          dsimp only [f]; rw [dif_neg (by omega), if_neg (by omega)]
          rw [finFun_congr s.2 (b := ⟨0, by omega⟩) (by dsimp only; omega)]; exact hs0) (heq_of_eq ?_)
        rcases s with ⟨m, fs⟩
        dsimp only at ht_val hs1_lt
        refine Sigma.ext (Fin.ext (by dsimp only [t]; omega)) ?_
        refine 𝕣 (by congr 1; dsimp only [t]; omega) fun i₁ i₂ hi => heq_of_eq ?_
        have hval : i₁.1 = i₂.1 := (Fin.heq_ext_iff (by dsimp only [t]; omega)).mp hi
        have hi2_lt : i₂.1 < 2 * m.1 + 2 := i₂.isLt
        dsimp only [f]; rw [dif_neg (by dsimp only [t]; omega), if_neg (by dsimp only [t]; omega)]
        exact finFun_congr fs (by dsimp only; omega)
    · intro w hw
      have hjt : j < w.1.1 := (𝒜.mp hw).2.2.2.choose
      have hw0 : (fun i : Fin (2 * j + 1) => w.2 ⟨i.1, by omega⟩) ∈ Prefs := by
        obtain ⟨⟨_, _, hint, hQ, hH⟩, hwu, _, _⟩ := (𝒜.mp hw).2
        exact 𝒜.mpr ⟨𝒠 _, ⟨⟨fun i => hint ⟨i.1, by omega⟩,
          fun t => hQ ⟨t.1, by omega⟩, fun t => hH ⟨t.1, by omega⟩⟩, hwu⟩⟩
      have hzS : w.2 ⟨2 * j + 2, by omega⟩ ∈ S := by
        obtain ⟨⟨_, _, hint, _, _⟩, _, _, _⟩ := (𝒜.mp hw).2
        exact hint ⟨2 * j + 1, by omega⟩
      have hfac := hpi_factor (fun i => w.2 ⟨i.1, by omega⟩) hw0 (w.2 ⟨2 * j + 2, by omega⟩) hzS (w.1.1 - j - 1)
      have hpow : j + 1 + (w.1.1 - j - 1) = w.1.1 := by omega
      dsimp only [walkPi] at hfac ⊢
      rw [hpow] at hfac
      exact hfac
  rw [hsum_bij]
  dsimp only [Dom]
  rw [𝔏, 𝒞 rfl fun w0 _ => 𝔏 _ _ _]
  refine 𝒢 fun w0 _ => ?_
  rw [𝒧]
  refine 𝒢 fun y _ => ?_
  rw [𝔏, 𝒧]
  calc ∑ z ∈ (H.neighborFinset y).filter (fun z => y ∈ S ∧ Pred w0 y z),
          ∑ s ∈ Suf z, prefWeight S r q k u j *
            (1 / ((if w0 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))) *
            fromWeight S r q k z s.1.1
      = ∑ z ∈ (H.neighborFinset y).filter (fun z => y ∈ S ∧ Pred w0 y z),
          prefWeight S r q k u j *
          (1 / ((if w0 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))) *
          ∑ s ∈ Suf z, fromWeight S r q k z s.1.1 := by
        refine 𝒞 rfl fun z _ => (𝒧 _ _ _).symm
    _ ≤ ∑ z ∈ (H.neighborFinset y).filter (fun z => y ∈ S ∧ Pred w0 y z),
          prefWeight S r q k u j *
          (1 / ((if w0 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))) * 1 := by
        refine 𝒢 fun z hz => ?_
        have hzS : z ∈ S := hH_supp z y ((H.adj_comm y z).mp ((H.mem_neighborFinset y z).mp (𝒜.mp hz).1))
        refine mul_le_mul_of_nonneg_left (hsuf_le z hzS) ?_
        refine mul_nonneg ?_ (div_nonneg zero_le_one (mul_nonneg ?_ (𝒬 _)))
        · dsimp only [prefWeight]; split_ifs <;> positivity
        · split_ifs <;> exact 𝒬 _
    _ = ∑ z ∈ H.neighborFinset y,
          prefWeight S r q k u j *
          (if y ∈ S ∧ Pred w0 y z then 1 / ((if w0 ⟨2 * j, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) := by
        simp_rw [mul_one]
        rw [𝒩]
        refine 𝒞 rfl fun z _ => by split_ifs <;> ring

private lemma sivashankar_bad_walk_bound {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k L : ℕ) (hr_pos : 0 < r) (hq_pos : 0 < q) (hk_pos : 0 < k)
    (hq_gt_half : (r : ℝ) < 2 * (q : ℝ)) (hq_le_r : (q : ℝ) ≤ (r : ℝ)) (hL_ge3 : 3 ≤ L)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x : V, Q.degree x = if x ∈ S then q else r)
    (ε : ℝ) (hε_pos : 0 < ε) (hL_le : (L : ℝ) ≤ 3 / ε) (hεr : (100 : ℝ) ≤ ε * 𝒼 (r : ℝ))
    (u : V) (huS : u ∉ S) :
    ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ¬ 𝓃 w.2),
      walkPi r q k w ≤ (1 / 15 : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hwalkPi_nn : ∀ w : AltWalk L V, 0 ≤ walkPi r q k w := fun w => by dsimp only [walkPi]; positivity
  let BadU := 𝒝.filter (fun w           : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ¬ 𝓃 w.2)
  let BadRet := 𝒝.filter (fun w           : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ wEnd w = u)
  let BadQ (j : Fin L) (a : Fin (2 * j.1)) := 𝒝.filter (fun w : AltWalk L V =>
    IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧
    ∃ hjt : j.1 < w.1.1, w.2 ⟨2 * j.1 + 1, by omega⟩ = w.2 ⟨a.1 + 1, by omega⟩)
  let BadH (j : Fin L) (a : Fin (2 * j.1)) := 𝒝.filter (fun w : AltWalk L V =>
    IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧
    ∃ hjt : j.1 < w.1.1, w.2 ⟨2 * j.1 + 2, by omega⟩ = w.2 ⟨a.1 + 1, by omega⟩)
  have hcov : BadU ⊆ BadRet ∪ (𝒝 : Finset (Fin L)).biUnion fun j =>
      (𝒝 : Finset (Fin (2 * j.1))).biUnion fun a => BadQ j a ∪ BadH j a := by
    intro w hw
    obtain ⟨hval, hwu, hnotinj⟩ := (𝒜.mp hw).2
    rw [𝓅]
    have hex : ∃ p1 p2 : Fin (2 * w.1.1 + 2), p1.1 < p2.1 ∧ w.2 p1 = w.2 p2 := by
      unfold 𝓃 at hnotinj; push Not at hnotinj
      obtain ⟨p1, p2, heq, hne⟩ := hnotinj
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact ⟨p1, p2, hlt, heq⟩
      · exact ⟨p2, p1, hgt, heq.symm⟩
    obtain ⟨p1, p2, hlt, heq⟩ := hex
    rcases hval with ⟨hstart, hend, hint, hQ, hH⟩
    by_cases hp1 : p1.1 = 0
    · left
      have hp2 : p2.1 = 2 * w.1.1 + 1 := by
        by_contra hne
        have hp2S : w.2 p2 ∈ S := by
          have h := hint ⟨p2.1 - 1, by omega⟩
          rw [finFun_congr w.2 (b := ⟨p2.1 - 1 + 1, by omega⟩) (by dsimp only; omega)]; exact h
        have hp1eq : w.2 p1 = w.2 ⟨0, by omega⟩ := finFun_congr w.2 hp1
        exact hstart (hp1eq ▸ heq ▸ hp2S)
      refine 𝒜.mpr ⟨𝒠 _, ⟨hstart, hend, hint, hQ, hH⟩, hwu, ?_⟩
      dsimp only [wEnd]
      have h1 : w.2 ⟨2 * w.1.1 + 1, by omega⟩ = w.2 p2 := finFun_congr w.2 hp2.symm
      have h2 : w.2 p1 = w.2 ⟨0, by omega⟩ := finFun_congr w.2 hp1
      rw [h1, ← heq, h2]; exact hwu
    · right
      have hp2_lt : p2.1 < 2 * w.1.1 + 1 := by
        by_contra hge
        have hp2eq : p2 = ⟨2 * w.1.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hp1S : w.2 p1 ∈ S := by
          have h := hint ⟨p1.1 - 1, by omega⟩
          rw [finFun_congr w.2 (b := ⟨p1.1 - 1 + 1, by omega⟩) (by dsimp only; omega)]; exact h
        exact hend (hp2eq ▸ heq ▸ hp1S)
      let j_nat : ℕ := (p2.1 - 1) / 2
      have hjt : j_nat < w.1.1 := by omega
      have hjL : j_nat < L := lt_trans hjt w.1.2
      have hp1_le : p1.1 ≤ 2 * j_nat := by
        by_contra hgt
        have h1 : p1 = ⟨2 * j_nat + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : p2 = ⟨2 * j_nat + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hadj := hH ⟨j_nat, hjt⟩
        rw [← h1, ← h2, heq] at hadj
        exact H.loopless.irrefl _ hadj
      rw [𝒳]
      refine ⟨⟨j_nat, hjL⟩, 𝒠 _, ?_⟩
      rw [𝒳]
      refine ⟨⟨p1.1 - 1, by dsimp only; omega⟩, 𝒠 _, 𝓅.mpr ?_⟩
      by_cases hodd : p2.1 = 2 * j_nat + 1
      · left
        refine 𝒜.mpr ⟨𝒠 _, ⟨hstart, hend, hint, hQ, hH⟩, hwu, hjt, ?_⟩
        have h1 : w.2 ⟨2 * j_nat + 1, by omega⟩ = w.2 p2 := finFun_congr w.2 (by dsimp only; omega)
        have h2 : w.2 ⟨p1.1 - 1 + 1, by omega⟩ = w.2 p1 := finFun_congr w.2 (by dsimp only; omega)
        rw [h1, h2, heq]
      · right
        have heven : p2.1 = 2 * j_nat + 2 := by omega
        refine 𝒜.mpr ⟨𝒠 _, ⟨hstart, hend, hint, hQ, hH⟩, hwu, hjt, ?_⟩
        have h1 : w.2 ⟨2 * j_nat + 2, by omega⟩ = w.2 p2 := finFun_congr w.2 (by dsimp only; omega)
        have h2 : w.2 ⟨p1.1 - 1 + 1, by omega⟩ = w.2 p1 := finFun_congr w.2 (by dsimp only; omega)
        rw [h1, h2, heq]
  have hBadRet_le : ∑ w ∈ BadRet, walkPi r q k w ≤ (L : ℝ) / (q : ℝ) := by
    have hrew : ∑ w ∈ BadRet, walkPi r q k w = ∑ t ∈ 𝒨 L, stopFrom Q H S r q k u t u := by
      have hterm : ∀ t : ℕ, stopFrom Q H S r q k u t u =
          ((𝒝.filter (fun f : Fin (2 * t + 2) → V =>
            IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = u ∧ f ⟨2 * t + 1, by omega⟩ = u)).card : ℝ) *
          (1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ t)) := fun t => by
        rw [stopFrom_eq_card_walk Q H S r q k hr_pos hq_pos hk_pos hH_supp u t u, fromWeight, if_neg huS]
        congr 1; congr 1; congr 1; ext f; simp only [𝒜, 𝒠, true_and]
        exact ⟨fun ⟨hf, h0, he⟩ => ⟨⟨h0.symm ▸ huS, hf⟩, h0, he⟩, fun ⟨⟨_, hf⟩, h0, he⟩ => ⟨hf, h0, he⟩⟩
      rw [𝒞 rfl fun t _ => hterm t]
      rw [← Fin.sum_univ_eq_sum_range (fun t =>
        ((𝒝.filter (fun f : Fin (2 * t + 2) → V =>
          IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = u ∧ f ⟨2 * t + 1, by omega⟩ = u)).card : ℝ) *
        (1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ t))) L]
      dsimp only [BadRet]; rw [𝒩, 𝓨]
      refine 𝒞 rfl fun t _ => ?_
      rw [← 𝒩]
      simp only [walkPi, 𝒦, nsmul_eq_mul]
      congr 1
    rw [hrew]
    calc ∑ t ∈ 𝒨 L, stopFrom Q H S r q k u t u
        ≤ ∑ _t ∈ 𝒨 L, (1 / (q : ℝ)) := 𝒢 fun t _ => by
          dsimp only [stopFrom]; rw [if_pos huS]
          calc ∑ x ∈ Q.neighborFinset u, pDistFrom Q H S r q k u t x / (if x ∈ S then (q : ℝ) else (r : ℝ))
              ≤ ∑ x ∈ Q.neighborFinset u, pDistFrom Q H S r q k u t x / (q : ℝ) := 𝒢 fun x _ => div_le_div_of_nonneg_left
                  (pDistFrom_nonneg Q H S r q k u t x) (by exact_mod_cast hq_pos) (by split_ifs; exact le_rfl; exact hq_le_r)
            _ ≤ ∑ x : V, pDistFrom Q H S r q k u t x / (q : ℝ) := 𝒥 (𝒽 _) fun x _ _ =>
                  div_nonneg (pDistFrom_nonneg Q H S r q k u t x) (𝒬 _)
            _ = (∑ x : V, pDistFrom Q H S r q k u t x) / (q : ℝ) := (𝓐 _ _ _).symm
            _ ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_right
                  (sum_pDistFrom_le_one Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u t) (𝒬 _)
      _ = (L : ℝ) / (q : ℝ) := by rw [𝒦, 𝓼, nsmul_eq_mul]; ring
  have hpref_sum_le : ∀ j : ℕ,
      ∑ w0 ∈ 𝒝.filter (fun w0           : Fin (2 * j + 1) → V => IsValidPrefFrom Q H S j w0 ∧ w0 ⟨0, by omega⟩ = u),
        prefWeight S r q k u j ≤ 1 := fun j => by
    have h1 : ∑ w0 ∈ 𝒝.filter (fun w0 : Fin (2 * j + 1) → V => IsValidPrefFrom Q H S j w0 ∧ w0 ⟨0, by omega⟩ = u),
          prefWeight S r q k u j = ∑ x : V, pDistFrom Q H S r q k u j x := by
      simp_rw [pDistFrom_eq_card_pref Q H S r q k hr_pos hq_pos hk_pos hH_supp u j]
      rw [← 𝓄, 𝒦, nsmul_eq_mul]; congr 1
      have hpart : ∑ x : V, (𝒝.filter (fun w0 : Fin (2 * j + 1) → V =>
          IsValidPrefFrom Q H S j w0 ∧ w0 ⟨0, by omega⟩ = u ∧ w0 ⟨2 * j, by omega⟩ = x)).card =
          (𝒝.filter (fun w0 : Fin (2 * j + 1) → V =>
            IsValidPrefFrom Q H S j w0 ∧ w0 ⟨0, by omega⟩ = u)).card := by
        rw [← 𝓓]
        · congr 1; ext w0
          simp only [𝒳, 𝒠, true_and, 𝒜]
          exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨w0 ⟨2 * j, by omega⟩, h1, h2, rfl⟩⟩
        · intro x1 _ x2 _ hne; change Disjoint _ _; rw [𝒲]; intro w0 h1 h2
          exact hne ((𝒜.mp h1).2.2.2.symm.trans (𝒜.mp h2).2.2.2)
      exact_mod_cast hpart.symm
    rw [h1]
    exact sum_pDistFrom_le_one Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u j
  have hBadQ_le : ∀ (j : Fin L) (a : Fin (2 * j.1)), ∑ w ∈ BadQ j a, walkPi r q k w ≤ 1 / (q : ℝ) := by
    intro j a
    have hsp := validWalk_split_bound Q H S r q k L hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u huS j.1 j.2
      (fun w0 y _ => y = w0 ⟨a.1 + 1, by omega⟩)
    have hpw_nn : 0 ≤ prefWeight S r q k u j.1 := by unfold prefWeight; split_ifs <;> positivity
    refine le_trans (le_trans (le_of_eq (𝒞 (by ext w; simp [BadQ]) fun _ _ => rfl)) hsp) ?_
    refine le_trans (𝒢 fun w0 _ =>
      mul_le_mul_of_nonneg_left (c := 1 / (q : ℝ)) ?_ hpw_nn) ?_
    · let s0 : V := w0 ⟨a.1 + 1, by omega⟩
      have hs0_bound : ∑ y ∈ ({s0} : Finset V), ∑ _z ∈ H.neighborFinset y,
            (if y ∈ S then 1 / ((q : ℝ) * (k : ℝ)) else 0) ≤ 1 / (q : ℝ) := by
        rw [𝔮]
        by_cases hs0S : s0 ∈ S
        · simp only [if_pos hs0S, 𝒦, nsmul_eq_mul, H.card_neighborFinset_eq_degree (v := s0), hH_deg s0 hs0S]
          have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk_pos.ne'
          field_simp [hk_ne]; exact le_rfl
        · simp only [if_neg hs0S, 𝔫]; positivity
      refine le_trans ?_ hs0_bound
      rw [𝔮]
      by_cases hs0_mem : s0 ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩)
      · rw [← 𝒪 _ _ hs0_mem]
        refine le_trans (add_le_add le_rfl (le_of_eq (𝒭 fun y hy => 𝒭 fun _ _ =>
          if_neg (fun (h : y ∈ S ∧ y = w0 ⟨a.1 + 1, by omega⟩) => 𝒤 hy h.2)))) ?_
        rw [add_zero]
        refine 𝒢 fun _ _ => ?_
        by_cases hs0S : s0 ∈ S
        · rw [if_pos (⟨hs0S, rfl⟩ : s0 ∈ S ∧ s0 = w0 ⟨a.1 + 1, by omega⟩), if_pos hs0S]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right ?_ (𝒬 _))
          split_ifs; exact le_rfl; exact hq_le_r
        · rw [if_neg (fun (h : s0 ∈ S ∧ s0 = w0 ⟨a.1 + 1, by omega⟩) => hs0S h.1), if_neg hs0S]
      · refine le_trans (le_of_eq (𝒭 fun y hy => 𝒭 fun _ _ =>
          if_neg (fun (h : y ∈ S ∧ y = w0 ⟨a.1 + 1, by omega⟩) => hs0_mem (by dsimp only [s0]; rw [← h.2]; exact hy)))) ?_
        exact 𝒴 fun _ _ => by split_ifs <;> positivity
    · rw [← 𝓄]
      calc _ ≤ 1 * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_right
            ((𝒞 (by ext w0; simp) fun _ _ => rfl).trans_le (hpref_sum_le j.1)) (by positivity)
        _ = 1 / (q : ℝ) := one_mul _
  have hBadH_le : ∀ (j : Fin L) (a : Fin (2 * j.1)), ∑ w ∈ BadH j a, walkPi r q k w ≤ 1 / (q : ℝ) := by
    intro j a
    have hsp := validWalk_split_bound Q H S r q k L hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u huS j.1 j.2
      (fun w0 _ z => z = w0 ⟨a.1 + 1, by omega⟩)
    have hpw_nn : 0 ≤ prefWeight S r q k u j.1 := by unfold prefWeight; split_ifs <;> positivity
    refine le_trans (le_trans (le_of_eq (𝒞 (by ext w; simp [BadH]) fun _ _ => rfl)) hsp) ?_
    refine le_trans (𝒢 fun w0 hw0 =>
      mul_le_mul_of_nonneg_left (c := 1 / (q : ℝ)) ?_ hpw_nn) ?_
    · let s0 : V := w0 ⟨a.1 + 1, by omega⟩
      have hs0S : s0 ∈ S := (𝒜.mp hw0).2.1.1 a
      have htot : ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩),
            (if y ∈ H.neighborFinset s0 then 1 / ((q : ℝ) * (k : ℝ)) else 0) ≤ 1 / (q : ℝ) := by
        calc ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩),
                (if y ∈ H.neighborFinset s0 then 1 / ((q : ℝ) * (k : ℝ)) else 0)
            ≤ ∑ y : V, (if y ∈ H.neighborFinset s0 then 1 / ((q : ℝ) * (k : ℝ)) else 0) := 𝒥 (𝒽 _) fun _ _ _ => by split_ifs <;> positivity
          _ = (k : ℝ) * (1 / ((q : ℝ) * (k : ℝ))) := by
              rw [← 𝒩, 𝓗, 𝓹, 𝒦, nsmul_eq_mul, H.card_neighborFinset_eq_degree (v := s0), hH_deg s0 hs0S]
          _ = 1 / (q : ℝ) := by have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk_pos.ne'; field_simp [hk_ne]
      refine le_trans (𝒢 fun y _ => ?_) htot
      by_cases hyH : y ∈ H.neighborFinset s0
      · rw [if_pos hyH]
        have hs0_nb : s0 ∈ H.neighborFinset y := (H.mem_neighborFinset y s0).mpr ((H.adj_comm s0 y).mp ((H.mem_neighborFinset s0 y).mp hyH))
        rw [← 𝒪 _ _ hs0_nb]
        refine le_trans (add_le_add le_rfl (le_of_eq (𝒭 fun z hz =>
          if_neg (fun (h : y ∈ S ∧ z = w0 ⟨a.1 + 1, by omega⟩) => 𝒤 hz h.2)))) ?_
        rw [add_zero]
        by_cases hyS : y ∈ S ∧ s0 = w0 ⟨a.1 + 1, by omega⟩
        · rw [if_pos hyS]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_right ?_ (𝒬 _))
          split_ifs; exact le_rfl; exact hq_le_r
        · rw [if_neg hyS]; positivity
      · rw [if_neg hyH]
        exact le_of_eq (𝒭 fun z hz => if_neg (fun (h : y ∈ S ∧ z = w0 ⟨a.1 + 1, by omega⟩) => by
          have h1 : H.Adj y s0 := by dsimp only [s0]; rw [← h.2]; exact (H.mem_neighborFinset y z).mp hz
          exact hyH ((H.mem_neighborFinset s0 y).mpr ((H.adj_comm y s0).mp h1))))
    · rw [← 𝓄]
      calc _ ≤ 1 * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_right
            ((𝒞 (by ext w0; simp) fun _ _ => rfl).trans_le (hpref_sum_le j.1)) (by positivity)
        _ = 1 / (q : ℝ) := one_mul _
  have hunion_le : ∑ w ∈ BadU, walkPi r q k w ≤ ((4 * (L : ℝ) ^ 2 + (L : ℝ)) / (q : ℝ)) := by
    calc ∑ w ∈ BadU, walkPi r q k w
        ≤ ∑ w ∈ BadRet ∪ (𝒝 : Finset (Fin L)).biUnion (fun j =>
            (𝒝 : Finset (Fin (2 * j.1))).biUnion fun a => BadQ j a ∪ BadH j a), walkPi r q k w := 𝒥 hcov fun w _ _ => hwalkPi_nn w
      _ ≤ (∑ w ∈ BadRet, walkPi r q k w) +
          ∑ j : Fin L, ∑ a : Fin (2 * j.1), ((∑ w ∈ BadQ j a, walkPi r q k w) + ∑ w ∈ BadH j a, walkPi r q k w) := by
          refine le_trans (sum_union_le_of_nonneg hwalkPi_nn _ _) (add_le_add le_rfl ?_)
          refine le_trans (sum_biUnion_le_of_nonneg hwalkPi_nn _ _) (𝒢 fun j _ => ?_)
          refine le_trans (sum_biUnion_le_of_nonneg hwalkPi_nn _ _) (𝒢 fun a _ => ?_)
          exact sum_union_le_of_nonneg hwalkPi_nn _ _
      _ ≤ (L : ℝ) / (q : ℝ) + ∑ j : Fin L, ∑ _a : Fin (2 * j.1), (1 / (q : ℝ) + 1 / (q : ℝ)) :=
          add_le_add hBadRet_le (𝒢 fun j _ => 𝒢 fun a _ => add_le_add (hBadQ_le j a) (hBadH_le j a))
      _ ≤ (L : ℝ) / (q : ℝ) + ∑ _j : Fin L, (2 * (L : ℝ)) * (2 / (q : ℝ)) := by
          refine add_le_add le_rfl (𝒢 fun j _ => ?_)
          rw [𝒦, 𝒻, 𝓢, nsmul_eq_mul]
          have hj_le : (2 * j.1 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : 2 * j.1 ≤ 2 * L)
          have h2q : 1 / (q : ℝ) + 1 / (q : ℝ) = 2 / (q : ℝ) := by ring
          rw [h2q]; push_cast at hj_le ⊢
          exact mul_le_mul_of_nonneg_right hj_le (by positivity)
      _ = (4 * (L : ℝ) ^ 2 + (L : ℝ)) / (q : ℝ) := by
          rw [𝒦, 𝒻, 𝓢, nsmul_eq_mul]; ring
  have hnum_le : (4 * (L : ℝ) ^ 2 + (L : ℝ)) / (q : ℝ) ≤ 1 / 15 := by
    have hε2r : (10000 : ℝ) ≤ ε ^ 2 * (r : ℝ) := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hεr 2
      rw [mul_pow, 𝕚 (𝒬 r)] at hsq; linarith
    have hL2 : (L : ℝ) ^ 2 ≤ 9 / ε ^ 2 := by
      have h := pow_le_pow_left₀ hL_pos.le hL_le 2
      rw [div_pow] at h; norm_num at h; exact h
    have hL1 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith [show (3 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL_ge3]
    have h10L2 : 4 * (L : ℝ) ^ 2 + (L : ℝ) ≤ 5 * (L : ℝ) ^ 2 := by linarith
    have h5L2 : 5 * (L : ℝ) ^ 2 ≤ 45 / ε ^ 2 := by
      calc 5 * (L : ℝ) ^ 2 ≤ 5 * (9 / ε ^ 2) := by linarith
        _ = 45 / ε ^ 2 := by ring
    have h45 : 45 / ε ^ 2 ≤ (r : ℝ) / 30 := by
      rw [div_le_div_iff₀ (pow_pos hε_pos 2) (by norm_num : (0 : ℝ) < 30)]; linarith
    have hq_div : (4 * (L : ℝ) ^ 2 + (L : ℝ)) / (q : ℝ) ≤ (r : ℝ) / 30 / ((r : ℝ) / 2) := by
      have h1 : 4 * (L : ℝ) ^ 2 + (L : ℝ) ≤ (r : ℝ) / 30 := le_trans (le_trans h10L2 h5L2) h45
      calc (4 * (L : ℝ) ^ 2 + (L : ℝ)) / (q : ℝ)
          ≤ ((r : ℝ) / 30) / (q : ℝ) := div_le_div_of_nonneg_right h1 (𝒬 _)
        _ ≤ ((r : ℝ) / 30) / ((r : ℝ) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hsimp : (r : ℝ) / 30 / ((r : ℝ) / 2) = 1 / 15 := by
      have hr_ne : (r : ℝ) ≠ 0 := 𝒵.mpr hr_pos.ne'
      field_simp [hr_ne]; ring
    linarith
  exact le_trans hunion_le hnum_le

private lemma sivashankar_rev_double {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) (S : Finset V) (r q k L : ℕ)
    (idx : V ≃ Fin (𝒣 V)) (PropSym : AltWalk L V → Prop)
    (hsym : ∀ w, PropSym (revAltWalk w) ↔ PropSym w) :
    2 * ∑ w ∈ (𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ idx (wStart w) < idx (wEnd w))).filter PropSym,
        walkPi r q k w =
      ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ PropSym w), walkPi r q k w := by
  let Pset := 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ idx (wStart w) < idx (wEnd w))
  let A := 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ PropSym w ∧ idx (wStart w) < idx (wEnd w))
  let B := 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ PropSym w ∧ idx (wEnd w) < idx (wStart w))
  have hA_eq : A = Pset.filter PropSym := by
    ext w; simp only [A, Pset, 𝒜, 𝒠, true_and]; tauto
  have hdisj : Disjoint A B := by
    rw [𝒲]; intro w h1 h2
    exact lt_asymm (𝒜.mp h1).2.2.2 (𝒜.mp h2).2.2.2
  have hunion : A ∪ B = 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ PropSym w) := by
    ext w; simp only [A, B, 𝓅, 𝒜, 𝒠, true_and]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨hg, hp⟩
      have hne : wStart w ≠ wEnd w := fun h => by
        have := hg.2 h; have hval := congrArg Fin.val this; dsimp only at hval; omega
      have hine : idx (wStart w) ≠ idx (wEnd w) := fun h => hne (idx.injective h)
      rcases lt_or_gt_of_ne hine with hlt | hgt
      · exact Or.inl ⟨hg, hp, hlt⟩
      · exact Or.inr ⟨hg, hp, hgt⟩
  have hB_eq_A : ∑ w ∈ B, walkPi r q k w = ∑ w ∈ A, walkPi r q k w := by
    refine 𝓩 (fun w _ => revAltWalk w) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hg, hp, hlt⟩ := (𝒜.mp hw).2
      exact 𝒜.mpr ⟨𝒠 _, revAltWalk_isGood Q H S w hg,
        (hsym w).mpr hp, by rw [revAltWalk_start, revAltWalk_end]; exact hlt⟩
    · intro w1 _ w2 _ h
      have := congrArg revAltWalk h; rwa [revAltWalk_involutive, revAltWalk_involutive] at this
    · intro w hw
      obtain ⟨hg, hp, hlt⟩ := (𝒜.mp hw).2
      refine ⟨revAltWalk w, 𝒜.mpr ⟨𝒠 _, revAltWalk_isGood Q H S w hg,
        (hsym w).mpr hp, by rw [revAltWalk_start, revAltWalk_end]; exact hlt⟩, revAltWalk_involutive w⟩
    · intro w _; rfl
  calc 2 * ∑ w ∈ Pset.filter PropSym, walkPi r q k w
      = (∑ w ∈ A, walkPi r q k w) + ∑ w ∈ B, walkPi r q k w := by rw [← hA_eq, two_mul, hB_eq_A]
    _ = ∑ w ∈ 𝒝.filter (fun w           : AltWalk L V => IsGoodWalk Q H S w ∧ PropSym w), walkPi r q k w := by
        rw [← 𝕉 hdisj, hunion]

private lemma sivashankar_visit_u_s {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) [DecidableRel Q.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r q k L : ℕ) (hr_pos : 0 < r) (hq_pos : 0 < q) (hk_pos : 0 < k)
    (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_deg : ∀ x : V, Q.degree x = if x ∈ S then q else r)
    (u : V) (huS : u ∉ S) (s : V) (hs : s ∈ S) :
    ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w),
      walkPi r q k w ≤
    ∑ j ∈ 𝒨 L,
      ((∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
        pDistFrom Q H S r q k u (j + 1) s) := by
  have hwalkPi_nn : ∀ w : AltWalk L V, 0 ≤ walkPi r q k w := fun w => by dsimp only [walkPi]; positivity
  let Vis := 𝒝.filter (fun w           : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w)
  let VisQ (j : Fin L) := 𝒝.filter (fun w : AltWalk L V =>
    IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ∃ hjt : j.1 < w.1.1, w.2 ⟨2 * j.1 + 1, by omega⟩ = s)
  let VisH (j : Fin L) := 𝒝.filter (fun w : AltWalk L V =>
    IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ∃ hjt : j.1 < w.1.1, w.2 ⟨2 * j.1 + 2, by omega⟩ = s)
  have hcov : Vis ⊆ (𝒝 : Finset (Fin L)).biUnion fun j => VisQ j ∪ VisH j := by
    intro w hw
    obtain ⟨hg, hwu, hs_in⟩ := (𝒜.mp hw).2
    simp only [wInternals, 𝒹, 𝒠, true_and] at hs_in
    obtain ⟨i, hi⟩ := hs_in
    let j_nat : ℕ := i.1 / 2
    have hjt : j_nat < w.1.1 := by omega
    rw [𝒳]
    refine ⟨⟨j_nat, lt_trans hjt w.1.2⟩, 𝒠 _, 𝓅.mpr ?_⟩
    by_cases heven : i.1 % 2 = 0
    · left; refine 𝒜.mpr ⟨𝒠 _, hg.1, hwu, hjt, ?_⟩
      rw [finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)]; exact hi
    · right; refine 𝒜.mpr ⟨𝒠 _, hg.1, hwu, hjt, ?_⟩
      rw [finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)]; exact hi
  have hQ_step : ∀ j : Fin L, ∑ w ∈ VisQ j, walkPi r q k w ≤
      ∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j.1 x / (if x ∈ S then (q : ℝ) else (r : ℝ)) := by
    intro j
    have hsp := validWalk_split_bound Q H S r q k L hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u huS j.1 j.2
      (fun _ y _ => y = s)
    refine le_trans (le_trans (le_of_eq (𝒞 (by ext w; simp [VisQ]) fun _ _ => rfl)) hsp) ?_
    have hinner : ∀ w0 : Fin (2 * j.1 + 1) → V,
        ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩), ∑ _z ∈ H.neighborFinset y,
          (if y ∈ S ∧ y = s then 1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) =
        if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset s then
          1 / (if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ))
        else 0 := fun w0 => by
      by_cases hx_nb : w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset s
      · rw [if_pos hx_nb]
        have hs_nb : s ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩) :=
          (Q.mem_neighborFinset _ _).mpr ((Q.adj_comm _ _).mp ((Q.mem_neighborFinset _ _).mp hx_nb))
        rw [← 𝒪 _ _ hs_nb]
        have hrest : ∑ y ∈ (Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩)).erase s,
            ∑ _z ∈ H.neighborFinset y, (if y ∈ S ∧ y = s then
              1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) = 0 := 𝒭 fun y hy => 𝒭 fun _ _ => if_neg (fun (h : y ∈ S ∧ y = s) => 𝒤 hy h.2)
        rw [hrest, add_zero]
        have hsr : s ∈ S ∧ s = s := ⟨hs, rfl⟩
        rw [𝒞 rfl fun _ _ => if_pos hsr]
        simp only [𝒦, nsmul_eq_mul, H.card_neighborFinset_eq_degree (v := s), hH_deg s hs]
        have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk_pos.ne'
        field_simp [hk_ne]
      · rw [if_neg hx_nb]
        refine 𝒭 fun y hy => 𝒭 fun _ _ => if_neg (fun (h : y ∈ S ∧ y = s) => ?_)
        have h1 : Q.Adj (w0 ⟨2 * j.1, by omega⟩) s := h.2 ▸ ((Q.mem_neighborFinset _ _).mp hy)
        exact hx_nb ((Q.mem_neighborFinset s _).mpr ((Q.adj_comm _ _).mp h1))
    let Prefs := 𝒝.filter (fun w0 : Fin (2 * j.1 + 1) → V => IsValidPrefFrom Q H S j.1 w0 ∧ w0 ⟨0, by omega⟩ = u)
    refine le_trans (le_of_eq (𝒞 (s₂ := Prefs)
      (g := fun w0 => prefWeight S r q k u j.1 *
        (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset s then
          1 / (if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) else 0))
      (by ext w0; simp [Prefs]) (fun w0 _ => by congr 1; convert hinner w0))) ?_
    have hgroup : ∑ w0 ∈ Prefs, prefWeight S r q k u j.1 *
          (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset s then 1 / (if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) else 0) =
        ∑ x ∈ Q.neighborFinset s,
          ((Prefs.filter (fun w0 => w0 ⟨2 * j.1, by omega⟩ = x)).card : ℝ) * prefWeight S r q k u j.1 /
            (if x ∈ S then (q : ℝ) else (r : ℝ)) := by
      have h1 : ∑ w0 ∈ Prefs, prefWeight S r q k u j.1 *
            (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset s then 1 / (if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) else 0) =
          ∑ w0 ∈ Prefs, ∑ x ∈ Q.neighborFinset s,
            if w0 ⟨2 * j.1, by omega⟩ = x then prefWeight S r q k u j.1 / (if x ∈ S then (q : ℝ) else (r : ℝ)) else 0 := by
        refine 𝒞 rfl fun w0 _ => ?_
        rw [𝕄]
        split_ifs <;> ring
      rw [h1, 𝒰]
      refine 𝒞 rfl fun x _ => ?_
      rw [← 𝒩, 𝒦, nsmul_eq_mul]; ring
    rw [hgroup]
    refine le_of_eq (𝒞 rfl fun x _ => ?_)
    rw [pDistFrom_eq_card_pref Q H S r q k hr_pos hq_pos hk_pos hH_supp u j.1 x]
    have hcard_eq : (Prefs.filter (fun w0 => w0 ⟨2 * j.1, by omega⟩ = x)).card =
        (𝒝.filter (fun w0 : Fin (2 * j.1 + 1) → V =>
          IsValidPrefFrom Q H S j.1 w0 ∧ w0 ⟨0, by omega⟩ = u ∧ w0 ⟨2 * j.1, by omega⟩ = x)).card := by
      congr 1; ext w0; simp only [Prefs, 𝒜, 𝒠, true_and]; tauto
    rw [hcard_eq]
  have hH_step : ∀ j : Fin L, ∑ w ∈ VisH j, walkPi r q k w ≤ pDistFrom Q H S r q k u (j.1 + 1) s := by
    intro j
    have hsp := validWalk_split_bound Q H S r q k L hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u huS j.1 j.2
      (fun _ _ z => z = s)
    refine le_trans (le_trans (le_of_eq (𝒞 (by ext w; simp [VisH]) fun _ _ => rfl)) hsp) ?_
    dsimp only [pDistFrom]; rw [if_pos hs]
    let Prefs := 𝒝.filter (fun w0 : Fin (2 * j.1 + 1) → V => IsValidPrefFrom Q H S j.1 w0 ∧ w0 ⟨0, by omega⟩ = u)
    have hinner : ∀ w0 : Fin (2 * j.1 + 1) → V,
        ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩), ∑ z ∈ H.neighborFinset y,
          (if y ∈ S ∧ z = s then 1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) =
        ∑ y ∈ H.neighborFinset s,
          (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset y then
            1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))
          else 0) := fun w0 => by
      have h1 : ∀ y : V, (∑ z ∈ H.neighborFinset y,
            if y ∈ S ∧ z = s then 1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) =
          if y ∈ H.neighborFinset s then
            1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))
          else 0 := fun y => by
        by_cases hyH : y ∈ H.neighborFinset s
        · rw [if_pos hyH]
          have hyS : y ∈ S := hH_supp y s ((H.adj_comm s y).mp ((H.mem_neighborFinset s y).mp hyH))
          have hs_nb : s ∈ H.neighborFinset y := (H.mem_neighborFinset y s).mpr ((H.adj_comm s y).mp ((H.mem_neighborFinset s y).mp hyH))
          rw [← 𝒪 _ _ hs_nb]
          have hrest : ∑ z ∈ (H.neighborFinset y).erase s,
              (if y ∈ S ∧ z = s then 1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) = 0 := 𝒭 fun z hz => if_neg (fun (h : y ∈ S ∧ z = s) => 𝒤 hz h.2)
          rw [hrest, add_zero, if_pos (⟨hyS, rfl⟩ : y ∈ S ∧ s = s)]
        · rw [if_neg hyH]
          exact 𝒭 fun z hz => if_neg (fun (h : y ∈ S ∧ z = s) => hyH ((H.mem_neighborFinset s y).mpr
            ((H.adj_comm y s).mp (h.2 ▸ ((H.mem_neighborFinset y z).mp hz)))))
      simp_rw [h1]
      calc ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩),
              (if y ∈ H.neighborFinset s then 1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0)
          = ∑ y ∈ Q.neighborFinset (w0 ⟨2 * j.1, by omega⟩) ∩ H.neighborFinset s,
              1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) := by
            rw [← 𝒩, 𝓗]
        _ = ∑ y ∈ H.neighborFinset s,
              (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset y then
                1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ))
              else 0) := by
            rw [← 𝒩]
            refine 𝒞 (by
              ext y; simp only [𝓛, 𝒜, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]; tauto)
              fun _ _ => rfl
    refine le_trans (le_of_eq (𝒞 (s₂ := Prefs)
      (g := fun w0 => ∑ y ∈ H.neighborFinset s, prefWeight S r q k u j.1 *
        (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset y then
          1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0))
      (by ext w0; simp [Prefs]) (fun w0 _ => by rw [← 𝒧]; congr 1; convert hinner w0))) ?_
    rw [𝒰]
    refine le_of_eq (𝒞 rfl fun y _ => ?_)
    have hgroup : ∑ w0 ∈ Prefs, prefWeight S r q k u j.1 *
          (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset y then
            1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) =
        ∑ x ∈ Q.neighborFinset y,
          ((Prefs.filter (fun w0 => w0 ⟨2 * j.1, by omega⟩ = x)).card : ℝ) * prefWeight S r q k u j.1 /
            ((k : ℝ) * (if x ∈ S then (q : ℝ) else (r : ℝ))) := by
      have h1 : ∑ w0 ∈ Prefs, prefWeight S r q k u j.1 *
            (if w0 ⟨2 * j.1, by omega⟩ ∈ Q.neighborFinset y then
              1 / ((if w0 ⟨2 * j.1, by omega⟩ ∈ S then (q : ℝ) else (r : ℝ)) * (k : ℝ)) else 0) =
          ∑ w0 ∈ Prefs, ∑ x ∈ Q.neighborFinset y,
            if w0 ⟨2 * j.1, by omega⟩ = x then
              prefWeight S r q k u j.1 / ((k : ℝ) * (if x ∈ S then (q : ℝ) else (r : ℝ))) else 0 := by
        refine 𝒞 rfl fun w0 _ => ?_
        rw [𝕄]
        split_ifs <;> ring
      rw [h1, 𝒰]
      refine 𝒞 rfl fun x _ => ?_
      rw [← 𝒩, 𝒦, nsmul_eq_mul]; ring
    rw [hgroup]
    refine 𝒞 rfl fun x _ => ?_
    rw [pDistFrom_eq_card_pref Q H S r q k hr_pos hq_pos hk_pos hH_supp u j.1 x]
    have hcard_eq : (Prefs.filter (fun w0 => w0 ⟨2 * j.1, by omega⟩ = x)).card =
        (𝒝.filter (fun w0 : Fin (2 * j.1 + 1) → V =>
          IsValidPrefFrom Q H S j.1 w0 ∧ w0 ⟨0, by omega⟩ = u ∧ w0 ⟨2 * j.1, by omega⟩ = x)).card := by
      congr 1; ext w0; simp only [Prefs, 𝒜, 𝒠, true_and]; tauto
    rw [hcard_eq]
  calc ∑ w ∈ Vis, walkPi r q k w
      ≤ ∑ w ∈ (𝒝 : Finset (Fin L)).biUnion (fun j => VisQ j ∪ VisH j), walkPi r q k w := 𝒥 hcov fun w _ _ => hwalkPi_nn w
    _ ≤ ∑ j : Fin L, ((∑ w ∈ VisQ j, walkPi r q k w) + ∑ w ∈ VisH j, walkPi r q k w) :=
        le_trans (sum_biUnion_le_of_nonneg hwalkPi_nn _ _)
          (𝒢 fun j _ => sum_union_le_of_nonneg hwalkPi_nn _ _)
    _ ≤ ∑ j : Fin L, ((∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j.1 x / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
          pDistFrom Q H S r q k u (j.1 + 1) s) := 𝒢 fun j _ => add_le_add (hQ_step j) (hH_step j)
    _ = ∑ j ∈ 𝒨 L, ((∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
          pDistFrom Q H S r q k u (j + 1) s) :=
        Fin.sum_univ_eq_sum_range (fun j =>
          (∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
            pDistFrom Q H S r q k u (j + 1) s) L

private lemma sivashankar_good_walks {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S : Finset V) (r k : ℕ) (hk : 1 ≤ k) (hr : 2 * k < r)
    (hGreg : G.IsRegularOfDegree r)
    (hH_le : H ≤ G) (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hεr : (100 : ℝ) ≤ ε * 𝒼 (r : ℝ))
    (hU_big : ε * (𝒣 V : ℝ) ≤ ((𝒝.filter (fun v : V => v ∉ S)).card : ℝ)) :
    let Q : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ ¬ H.Adj u v
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨(G.adj_comm _ _).mp h1, fun h => h2 ((H.adj_comm _ _).mp h)⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
    let q : ℕ := r - k
    let L : ℕ := 𝓶 (3 / ε)
    let U : Finset V := 𝒝.filter (fun v : V => v ∉ S)
    let idx : V ≃ Fin (𝒣 V) := 𝕂 V
    let Pset : Finset (AltWalk L V) :=
      𝒝.filter (fun w => IsGoodWalk Q H S w ∧ idx (wStart w) < idx (wEnd w))
    let wP : AltWalk L V → ℝ := fun w => ((r : ℝ) / (2 * (L : ℝ))) * walkPi r q k w
    3 ≤ L ∧
    (∀ w ∈ Pset, 0 ≤ wP w) ∧
    (3 * (r : ℝ) * (U.card : ℝ) / (20 * (L : ℝ)) ≤ ∑ w ∈ Pset, wP w) ∧
    (∀ u ∈ U, ∑ w ∈ Pset.filter (fun w => wStart w = u ∨ wEnd w = u), wP w ≤ (r : ℝ) / (2 * (L : ℝ))) ∧
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)), wP w ≤ 1) ∧
    (∀ u ∈ U, ∀ s ∈ S,
      ∑ w ∈ Pset.filter (fun w => (wStart w = u ∨ wEnd w = u) ∧ s ∈ wInternals w), wP w ≤ 2) ∧
    (∀ s ∈ S,
      ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), wP w ≤ (r : ℝ) / (2 * (L : ℝ))) := by
  intro Q q L U idx Pset wP
  have hr_pos : 0 < r := by omega
  have hq_pos : 0 < q := by dsimp only [q]; omega
  have hk_pos : 0 < k := by omega
  have hq_gt_half : (r : ℝ) < 2 * (q : ℝ) := by
    have : r < 2 * q := by dsimp only [q]; omega
    exact_mod_cast this
  have hq_le_r : (q : ℝ) ≤ (r : ℝ) := by
    have : q ≤ r := by dsimp only [q]; omega
    exact_mod_cast this
  have hL_ge3 : 3 ≤ L := 𝔒 (by rw [le_div_iff₀ hε_pos]; norm_num; linarith)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_le : (L : ℝ) ≤ 3 / ε := 𝔓 (by positivity)
  have hL_gt : 3 / ε < (L : ℝ) + 1 := 𝔉 (3 / ε)
  have hQ_deg : ∀ x : V, Q.degree x = if x ∈ S then q else r := by
    intro x
    have hdisj : Disjoint (Q.neighborFinset x) (H.neighborFinset x) := by
      rw [𝒲]; intro y hyQ hyH
      rw [SimpleGraph.mem_neighborFinset] at hyQ hyH; exact hyQ.2 hyH
    have hunion : Q.neighborFinset x ∪ H.neighborFinset x = G.neighborFinset x := by
      ext y; simp only [𝓅, SimpleGraph.mem_neighborFinset, Q]
      constructor
      · rintro (⟨hG, _⟩ | hH); exact hG; exact hH_le hH
      · intro hG; by_cases hH : H.Adj x y; exact Or.inr hH; exact Or.inl ⟨hG, hH⟩
    have hsum : Q.degree x + H.degree x = r := by
      rw [← Q.card_neighborFinset_eq_degree (v := x), ← H.card_neighborFinset_eq_degree (v := x),
        ← 𝓜 hdisj, hunion, G.card_neighborFinset_eq_degree (v := x), hGreg x]
    by_cases hx : x ∈ S
    · rw [if_pos hx]; have := hH_deg x hx; dsimp only [q]; omega
    · rw [if_neg hx]
      have hH0 : H.degree x = 0 := by
        rw [← H.card_neighborFinset_eq_degree (v := x), 𝓚, 𝓊]
        intro y hy; exact hx (hH_supp x y ((H.mem_neighborFinset x y).mp hy))
      omega
  have hwalkPi_nn : ∀ w : AltWalk L V, 0 ≤ walkPi r q k w := fun w => by dsimp only [walkPi]; positivity
  -- Helper: sum of walkPi over ALL valid walks starting at u ∈ U equals 1 - surv u L
  have hsum_valid : ∀ u ∈ U,
      ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u),
        walkPi r q k w = 1 - ∑ x : V, pDistFrom Q H S r q k u L x := by
    intro u hu
    have huS : u ∉ S := (𝒜.mp hu).2
    have h1 : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u),
          walkPi r q k w =
        ∑ t ∈ 𝒨 L, ∑ v : V, stopFrom Q H S r q k u t v := by
      have hterm_t : ∀ t : ℕ, ∑ v : V, stopFrom Q H S r q k u t v =
          ((𝒝.filter (fun f : Fin (2 * t + 2) → V =>
            IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = u)).card : ℝ) *
          (1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ t)) := fun t => by
        simp_rw [stopFrom_eq_card_walk Q H S r q k hr_pos hq_pos hk_pos hH_supp u t, fromWeight, if_neg huS]
        rw [← 𝓄]; congr 1
        have hpart : ∑ v : V, (𝒝.filter (fun f : Fin (2 * t + 2) → V =>
            IsValidFrom Q H S t f ∧ f ⟨0, by omega⟩ = u ∧ f ⟨2 * t + 1, by omega⟩ = v)).card =
            (𝒝.filter (fun f : Fin (2 * t + 2) → V =>
              IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = u)).card := by
          rw [← 𝓓]
          · congr 1; ext f
            simp only [𝒳, 𝒠, true_and, 𝒜]
            constructor
            · rintro ⟨v, hvf, h0, _⟩; exact ⟨⟨h0.symm ▸ huS, hvf⟩, h0⟩
            · rintro ⟨⟨_, hvf⟩, h0⟩; exact ⟨f ⟨2 * t + 1, by omega⟩, hvf, h0, rfl⟩
          · intro v1 _ v2 _ hne; change Disjoint _ _; rw [𝒲]; intro f hf1 hf2
            exact hne ((𝒜.mp hf1).2.2.2.symm.trans (𝒜.mp hf2).2.2.2)
        exact_mod_cast hpart
      rw [𝒞 rfl fun t _ => hterm_t t]
      rw [← Fin.sum_univ_eq_sum_range (fun t =>
        ((𝒝.filter (fun f : Fin (2 * t + 2) → V =>
          IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = u)).card : ℝ) *
        (1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ t))) L]
      rw [𝒩, 𝓨]
      refine 𝒞 rfl fun t _ => ?_
      rw [← 𝒩]
      simp only [walkPi, 𝒦, nsmul_eq_mul]
      congr 1
    rw [h1]
    have hcons := sum_stopFrom_add_surv Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u L
    linarith
  -- Bound 1: ∑ u ∈ U, surv u L ≤ U.card / 3
  have hlong_bound : ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x ≤ (U.card : ℝ) / 3 := by
    have hmul : ((L : ℝ) + 1) * ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x ≤ (𝒣 V : ℝ) := by
      calc ((L : ℝ) + 1) * ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x
          = ∑ _j ∈ 𝒨 (L + 1), ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x := by
            rw [𝒦, 𝓼, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ j ∈ 𝒨 (L + 1), ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u j x := by
            refine 𝒢 fun j hj => 𝒢 fun u _ => ?_
            exact sum_pDistFrom_antitone Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u
              (𝔖 (𝔐.mp hj))
        _ = ∑ x : V, ∑ j ∈ 𝒨 (L + 1), ∑ u ∈ U, pDistFrom Q H S r q k u j x := by
            rw [𝒞 rfl fun j _ => 𝒰, 𝒰]
        _ ≤ ∑ x : V, (if x ∈ S then (q : ℝ) else (r : ℝ)) / (r : ℝ) := 𝒢 fun x _ => aSum_le Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg (L + 1) x
        _ ≤ ∑ _x : V, (1 : ℝ) := 𝒢 fun x _ => by
            split_ifs
            · exact (div_le_one (by exact_mod_cast hr_pos)).mpr hq_le_r
            · rw [div_self (𝒵.mpr hr_pos.ne')]
        _ = (𝒣 V : ℝ) := by simp
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
    have hdiv : ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x ≤ (𝒣 V : ℝ) / ((L : ℝ) + 1) :=
      (le_div_iff₀' hL1_pos).mpr hmul
    have hinv : 1 / ((L : ℝ) + 1) ≤ ε / 3 := by
      have h1 : 3 < ε * ((L : ℝ) + 1) := (div_lt_iff₀' hε_pos).mp hL_gt
      rw [div_le_div_iff₀ hL1_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    calc ∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x
        ≤ (𝒣 V : ℝ) / ((L : ℝ) + 1) := hdiv
      _ = (𝒣 V : ℝ) * (1 / ((L : ℝ) + 1)) := by ring
      _ ≤ (𝒣 V            : ℝ) * (ε / 3) := mul_le_mul_of_nonneg_left hinv (𝒬 _)
      _ = (ε * (𝒣 V            : ℝ)) / 3 := by ring
      _ ≤ (U.card : ℝ) / 3 := by linarith
  -- Bound 2: for each u ∈ U, sum of walkPi over valid non-injective walks starting at u is ≤ 1 / 15
  have hbad_bound : ∀ u ∈ U,
      ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ¬ 𝓃 w.2),
        walkPi r q k w ≤ (1 / 15 : ℝ) := fun u hu =>
    sivashankar_bad_walk_bound Q H S r q k L hr_pos hq_pos hk_pos hq_gt_half hq_le_r hL_ge3
      hH_supp hH_deg hQ_deg ε hε_pos hL_le hεr u (𝒜.mp hu).2
  -- Total good walk probability summed over u ∈ U: ≥ 3 N / 5
  have hgood_sum : (3 / 5 : ℝ) * (U.card : ℝ) ≤
      ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w), walkPi r q k w := by
    have hsplit_u : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w), walkPi r q k w =
        ∑ u ∈ U, ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u), walkPi r q k w := by
      rw [← 𝔿]
      · congr 1; ext w; simp only [𝒳, 𝒜, 𝒠, true_and, U]
        constructor
        · intro h; exact ⟨wStart w, h.1.1, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro u1 _ u2 _ hne; change Disjoint _ _; rw [𝒲]; intro w h1 h2
        exact hne ((𝒜.mp h1).2.2.symm.trans (𝒜.mp h2).2.2)
    rw [hsplit_u]
    have hper_u : ∀ u ∈ U,
        (1 - ∑ x : V, pDistFrom Q H S r q k u L x) - (1 / 15 : ℝ) ≤
        ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u), walkPi r q k w := by
      intro u hu
      have hdisj : Disjoint
          (𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u))
          (𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ¬ 𝓃 w.2)) := by
        rw [𝒲]; intro w h1 h2
        exact (𝒜.mp h2).2.2.2 (𝒜.mp h1).2.1.2
      have hunion : 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u) ∪
          𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u ∧ ¬ 𝓃 w.2) =
          𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u) := by
        ext w; simp only [𝓅, 𝒜, 𝒠, true_and]
        constructor
        · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hi : 𝓃 w.2
          · exact Or.inl ⟨⟨h1, hi⟩, h2⟩
          · exact Or.inr ⟨h1, h2, hi⟩
      have hsum_eq := 𝕉 hdisj (f := walkPi r q k)
      rw [hunion, hsum_valid u hu] at hsum_eq
      linarith [hbad_bound u hu]
    calc (3 / 5 : ℝ) * (U.card : ℝ)
        = (U.card : ℝ) - (U.card : ℝ) / 3 - (U.card : ℝ) / 15 := by ring
      _ ≤ (U.card : ℝ) - (∑ u ∈ U, ∑ x : V, pDistFrom Q H S r q k u L x) - (U.card : ℝ) / 15 := by linarith
      _ = ∑ u ∈ U, ((1 - ∑ x : V, pDistFrom Q H S r q k u L x) - (1 / 15 : ℝ)) := by
          simp only [𝓪, 𝒦, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ U, ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u), walkPi r q k w := 𝒢 hper_u
  have hrev_double : ∀ (PropSym : AltWalk L V → Prop),
      (∀ w, PropSym (revAltWalk w) ↔ PropSym w) →
      2 * ∑ w ∈ Pset.filter PropSym, walkPi r q k w =
        ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ PropSym w), walkPi r q k w :=
    fun PropSym hsym => sivashankar_rev_double Q H S r q k L idx PropSym hsym
  have hvisit_u_s : ∀ u ∈ U, ∀ s ∈ S,
      ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w),
        walkPi r q k w ≤
      ∑ j ∈ 𝒨 L,
        ((∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
          pDistFrom Q H S r q k u (j + 1) s) := fun u hu s hs =>
    sivashankar_visit_u_s Q H S r q k L hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u
      (𝒜.mp hu).2 s hs
  -- Assemble all 7 conclusions!
  refine ⟨hL_ge3, fun w _ => by dsimp only [wP, walkPi]; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · -- Total weight W ≥ 3 * r * |U| / (20 * L)
    have hdbl := hrev_double (fun _ => True) (fun _ => Iff.rfl)
    simp only [𝕿, and_true] at hdbl
    have hW_eq : ∑ w ∈ Pset, wP w = ((r : ℝ) / (2 * (L : ℝ))) * ∑ w ∈ Pset, walkPi r q k w :=
      (𝒧 _ _ _).symm
    rw [hW_eq]
    have hP_ge : (3 / 10 : ℝ) * (U.card : ℝ) ≤ ∑ w ∈ Pset, walkPi r q k w := by linarith [hdbl, hgood_sum]
    have hcoeff : 0 ≤ (r : ℝ) / (2 * (L : ℝ)) := by positivity
    calc 3 * (r : ℝ) * (U.card : ℝ) / (20 * (L : ℝ))
        = ((r : ℝ) / (2 * (L : ℝ))) * ((3 / 10 : ℝ) * (U.card : ℝ)) := by ring
      _ ≤ ((r : ℝ) / (2 * (L : ℝ))) * ∑ w ∈ Pset, walkPi r q k w := mul_le_mul_of_nonneg_left hP_ge hcoeff
  · -- Per-vertex weight ≤ r / (2 * L)
    intro u hu
    have hbi : ∑ w ∈ Pset.filter (fun w => wStart w = u ∨ wEnd w = u), walkPi r q k w =
        ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u), walkPi r q k w := by
      refine 𝓩 (fun w hw => if wStart w = u then w else revAltWalk w) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwP, hside⟩ := 𝒜.mp hw
        obtain ⟨hg, _⟩ := (𝒜.mp hwP).2
        split_ifs with hs1
        · exact 𝒜.mpr ⟨𝒠 _, hg, hs1⟩
        · have he : wEnd w = u := hside.resolve_left hs1
          exact 𝒜.mpr ⟨𝒠 _, revAltWalk_isGood Q H S w hg, by rw [revAltWalk_start]; exact he⟩
      · intro w1 hw1 w2 hw2 heq
        have hlt1 := (𝒜.mp (𝒜.mp hw1).1).2.2
        have hlt2 := (𝒜.mp (𝒜.mp hw2).1).2.2
        split_ifs at heq with h1 h2 h2
        · exact heq
        · exfalso; have := congrArg (fun w => idx (wStart w) < idx (wEnd w)) heq
          rw [revAltWalk_start, revAltWalk_end] at this
          exact lt_asymm hlt2 (this.mp hlt1)
        · exfalso
          have h1' : idx (wEnd w1) < idx (wStart w1) := by
            have := congrArg (fun w => idx (wStart w) < idx (wEnd w)) heq
            rw [revAltWalk_start, revAltWalk_end] at this; exact this.mpr hlt2
          exact lt_asymm hlt1 h1'
        · have := congrArg revAltWalk heq; rwa [revAltWalk_involutive, revAltWalk_involutive] at this
      · intro w hw
        obtain ⟨hg, hwu⟩ := (𝒜.mp hw).2
        have hne : wStart w ≠ wEnd w := fun h => by
          have := hg.2 h; have hv := congrArg Fin.val this; dsimp only at hv; omega
        rcases lt_or_gt_of_ne (fun h => hne (idx.injective h)) with hlt | hgt
        · refine ⟨w, 𝒜.mpr ⟨𝒜.mpr ⟨𝒠 _, hg, hlt⟩, Or.inl hwu⟩, by rw [if_pos hwu]⟩
        · refine ⟨revAltWalk w, 𝒜.mpr ⟨𝒜.mpr ⟨𝒠 _,
            revAltWalk_isGood Q H S w hg, by rw [revAltWalk_start, revAltWalk_end]; exact hgt⟩,
            Or.inr (by rw [revAltWalk_end]; exact hwu)⟩, ?_⟩
          rw [if_neg (by rw [revAltWalk_start]; exact hne.symm |> fun h => hwu ▸ h), revAltWalk_involutive]
      · intro w _; split_ifs <;> rfl
    have hle1 : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u), walkPi r q k w ≤ 1 := by
      have hsub : 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u) ⊆
          𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u) :=
        fun w hw => by
          obtain ⟨hg, hwu⟩ := (𝒜.mp hw).2
          exact 𝒜.mpr ⟨𝒠 _, hg.1, hwu⟩
      calc ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u), walkPi r q k w
          ≤ ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = u), walkPi r q k w := 𝒥 hsub fun w _ _ => hwalkPi_nn w
        _ = 1 - ∑ x : V, pDistFrom Q H S r q k u L x := hsum_valid u hu
        _ ≤ 1 := by
            have hnn : 0 ≤ ∑ x : V, pDistFrom Q H S r q k u L x := 𝒴 fun x _ => pDistFrom_nonneg Q H S r q k u L x
            linarith
    calc ∑ w ∈ Pset.filter (fun w => wStart w = u ∨ wEnd w = u), wP w
        = ((r : ℝ) / (2 * (L : ℝ))) * ∑ w ∈ Pset.filter (fun w => wStart w = u ∨ wEnd w = u), walkPi r q k w :=
          (𝒧 _ _ _).symm
      _ ≤ ((r : ℝ) / (2 * (L : ℝ))) * 1 := mul_le_mul_of_nonneg_left (hbi ▸ hle1) (by positivity)
      _ = (r : ℝ) / (2 * (L : ℝ)) := mul_one _
  · -- Row 1: pair (u, v) total weight ≤ 1
    intro u hu v hv huv
    have huS : u ∉ S := (𝒜.mp hu).2
    have hvS : v ∉ S := (𝒜.mp hv).2
    have hdbl := hrev_double (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)) (fun w => by
      rw [revAltWalk_start, revAltWalk_end]; tauto)
    have huv_le : ∀ a ∈ U, ∀ b ∈ U,
        ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = a ∧ wEnd w = b),
          walkPi r q k w ≤ (L : ℝ) / (q : ℝ) := by
      intro a ha b hb
      have haS : a ∉ S := (𝒜.mp ha).2
      have hbS : b ∉ S := (𝒜.mp hb).2
      have hsub : 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = a ∧ wEnd w = b) ⊆
          𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = a ∧ wEnd w = b) :=
        fun w hw => by obtain ⟨hg, h1, h2⟩ := (𝒜.mp hw).2; exact 𝒜.mpr ⟨𝒠 _, hg.1, h1, h2⟩
      have hrew : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = a ∧ wEnd w = b),
            walkPi r q k w = ∑ t ∈ 𝒨 L, stopFrom Q H S r q k a t b := by
        have hterm : ∀ t : ℕ, stopFrom Q H S r q k a t b =
            ((𝒝.filter (fun f : Fin (2 * t + 2) → V =>
              IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = a ∧ f ⟨2 * t + 1, by omega⟩ = b)).card : ℝ) *
            (1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ t)) := fun t => by
          rw [stopFrom_eq_card_walk Q H S r q k hr_pos hq_pos hk_pos hH_supp a t b, fromWeight, if_neg haS]
          congr 1; congr 1; congr 1; ext f; simp only [𝒜, 𝒠, true_and]
          exact ⟨fun ⟨hf, h0, he⟩ => ⟨⟨h0.symm ▸ haS, hf⟩, h0, he⟩, fun ⟨⟨_, hf⟩, h0, he⟩ => ⟨hf, h0, he⟩⟩
        rw [𝒞 rfl fun t _ => hterm t]
        rw [← Fin.sum_univ_eq_sum_range (fun t =>
          ((𝒝.filter (fun f : Fin (2 * t + 2) → V =>
            IsValidWalk Q H S t f ∧ f ⟨0, by omega⟩ = a ∧ f ⟨2 * t + 1, by omega⟩ = b)).card : ℝ) *
          (1 / ((r : ℝ) * ((q : ℝ) * (k : ℝ)) ^ t))) L]
        rw [𝒩, 𝓨]
        refine 𝒞 rfl fun t _ => ?_
        rw [← 𝒩]
        simp only [walkPi, 𝒦, nsmul_eq_mul]
        congr 1
      calc ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = a ∧ wEnd w = b), walkPi r q k w
          ≤ ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsValidWalk Q H S w.1.1 w.2 ∧ wStart w = a ∧ wEnd w = b), walkPi r q k w := 𝒥 hsub fun w _ _ => hwalkPi_nn w
        _ = ∑ t ∈ 𝒨 L, stopFrom Q H S r q k a t b := hrew
        _ ≤ ∑ _t ∈ 𝒨 L, (1 / (q : ℝ)) := 𝒢 fun t _ => by
            dsimp only [stopFrom]; rw [if_pos hbS]
            calc ∑ x ∈ Q.neighborFinset b, pDistFrom Q H S r q k a t x / (if x ∈ S then (q : ℝ) else (r : ℝ))
                ≤ ∑ x ∈ Q.neighborFinset b, pDistFrom Q H S r q k a t x / (q : ℝ) := 𝒢 fun x _ => div_le_div_of_nonneg_left (pDistFrom_nonneg Q H S r q k a t x)
                    (by exact_mod_cast hq_pos) (by split_ifs; exact le_rfl; exact hq_le_r)
              _ ≤ (∑ x : V, pDistFrom Q H S r q k a t x) / (q : ℝ) := by
                  rw [𝓐]
                  exact 𝒥 (𝒽 _) fun x _ _ =>
                    div_nonneg (pDistFrom_nonneg Q H S r q k a t x) (𝒬 _)
              _ ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_right
                    (sum_pDistFrom_le_one Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg a t) (𝒬 _)
        _ = (L : ℝ) / (q : ℝ) := by rw [𝒦, 𝓼, nsmul_eq_mul]; ring
    have hsplit : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧
          ((wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u))), walkPi r q k w ≤ 2 * ((L : ℝ) / (q : ℝ)) := by
      have hunion : 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧
            ((wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u))) =
          𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ wEnd w = v) ∪
          𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = v ∧ wEnd w = u) := by
        ext w; simp only [𝓅, 𝒜, 𝒠, true_and]; tauto
      rw [hunion]
      refine le_trans (sum_union_le_of_nonneg hwalkPi_nn _ _) ?_
      linarith [huv_le u hu v hv, huv_le v hv u hu]
    have hpi_le : ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)),
        walkPi r q k w ≤ (L : ℝ) / (q : ℝ) := by
      have hdbl' : 2 * ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)),
          walkPi r q k w =
          ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧
            ((wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u))), walkPi r q k w := by
        calc 2 * ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)), walkPi r q k w
            = 2 * _ := by congr 1; exact 𝒞 (by ext w; simp [Pset]) fun _ _ => rfl
          _ = _ := hdbl
          _ = _ := 𝒞 (by ext w; simp) fun _ _ => rfl
      linarith [hsplit]
    calc ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)), wP w
        = ((r : ℝ) / (2 * (L : ℝ))) * ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)), walkPi r q k w :=
          (𝒧 _ _ _).symm
      _ ≤ ((r : ℝ) / (2 * (L : ℝ))) * ((L : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hpi_le (by positivity)
      _ = (r : ℝ) / (2 * (q : ℝ)) := by field_simp [hL_pos.ne', (𝒵.mpr hq_pos.ne')]
      _ ≤ 1 := (div_le_one (by positivity)).mpr hq_gt_half.le
  · -- Row 2: endpoint u and internal s total weight ≤ 2
    intro u hu s hs
    have hbi : ∑ w ∈ Pset.filter (fun w => (wStart w = u ∨ wEnd w = u) ∧ s ∈ wInternals w), walkPi r q k w =
        ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w),
          walkPi r q k w := by
      refine 𝓩 (fun w _ => if wStart w = u then w else revAltWalk w) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwP, ⟨hside, hs_in⟩⟩ := 𝒜.mp hw
        obtain ⟨hg, _⟩ := (𝒜.mp hwP).2
        split_ifs with hs1
        · exact 𝒜.mpr ⟨𝒠 _, hg, hs1, hs_in⟩
        · have he : wEnd w = u := hside.resolve_left hs1
          exact 𝒜.mpr ⟨𝒠 _, revAltWalk_isGood Q H S w hg,
            by rw [revAltWalk_start]; exact he, by rw [revAltWalk_internals]; exact hs_in⟩
      · intro w1 hw1 w2 hw2 heq
        have hlt1 := (𝒜.mp (𝒜.mp hw1).1).2.2
        have hlt2 := (𝒜.mp (𝒜.mp hw2).1).2.2
        split_ifs at heq with h1 h2 h2
        · exact heq
        · exfalso; have := congrArg (fun w => idx (wStart w) < idx (wEnd w)) heq
          rw [revAltWalk_start, revAltWalk_end] at this
          exact lt_asymm hlt2 (this.mp hlt1)
        · exfalso
          have h1' : idx (wEnd w1) < idx (wStart w1) := by
            have := congrArg (fun w => idx (wStart w) < idx (wEnd w)) heq
            rw [revAltWalk_start, revAltWalk_end] at this; exact this.mpr hlt2
          exact lt_asymm hlt1 h1'
        · have := congrArg revAltWalk heq; rwa [revAltWalk_involutive, revAltWalk_involutive] at this
      · intro w hw
        obtain ⟨hg, hwu, hs_in⟩ := (𝒜.mp hw).2
        have hne : wStart w ≠ wEnd w := fun h => by
          have := hg.2 h; have hv := congrArg Fin.val this; dsimp only at hv; omega
        rcases lt_or_gt_of_ne (fun h => hne (idx.injective h)) with hlt | hgt
        · refine ⟨w, 𝒜.mpr ⟨𝒜.mpr ⟨𝒠 _, hg, hlt⟩, Or.inl hwu, hs_in⟩,
            by rw [if_pos hwu]⟩
        · refine ⟨revAltWalk w, 𝒜.mpr ⟨𝒜.mpr ⟨𝒠 _,
            revAltWalk_isGood Q H S w hg, by rw [revAltWalk_start, revAltWalk_end]; exact hgt⟩,
            Or.inr (by rw [revAltWalk_end]; exact hwu), by rw [revAltWalk_internals]; exact hs_in⟩, ?_⟩
          rw [if_neg (by rw [revAltWalk_start]; exact hne.symm |> fun h => hwu ▸ h), revAltWalk_involutive]
      · intro w _; split_ifs <;> rfl
    have hbound : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w),
          walkPi r q k w ≤ 2 * (L : ℝ) / (q : ℝ) := by
      refine le_trans (hvisit_u_s u hu s hs) ?_
      calc ∑ j ∈ 𝒨 L,
              ((∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
                pDistFrom Q H S r q k u (j + 1) s)
          ≤ ∑ _j ∈ 𝒨 L, (1 / (q : ℝ) + 1 / (q : ℝ)) := 𝒢 fun j _ => by
            refine add_le_add ?_ ?_
            · calc ∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ))
                  ≤ ∑ x ∈ Q.neighborFinset s, pDistFrom Q H S r q k u j x / (q : ℝ) := 𝒢 fun x _ => div_le_div_of_nonneg_left (pDistFrom_nonneg Q H S r q k u j x)
                      (by exact_mod_cast hq_pos) (by split_ifs; exact le_rfl; exact hq_le_r)
                _ ≤ (∑ x : V, pDistFrom Q H S r q k u j x) / (q : ℝ) := by
                    rw [𝓐]
                    exact 𝒥 (𝒽 _) fun x _ _ =>
                      div_nonneg (pDistFrom_nonneg Q H S r q k u j x) (𝒬 _)
                _ ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_right
                      (sum_pDistFrom_le_one Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u j) (𝒬 _)
            · dsimp only [pDistFrom]; rw [if_pos hs]
              calc ∑ y ∈ H.neighborFinset s, ∑ x ∈ Q.neighborFinset y,
                      pDistFrom Q H S r q k u j x / ((k : ℝ) * (if x ∈ S then (q : ℝ) else (r : ℝ)))
                  ≤ ∑ _y ∈ H.neighborFinset s, (1 / ((k : ℝ) * (q : ℝ))) := 𝒢 fun y _ => by
                    calc ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k u j x / ((k : ℝ) * (if x ∈ S then (q : ℝ) else (r : ℝ)))
                        ≤ ∑ x ∈ Q.neighborFinset y, pDistFrom Q H S r q k u j x / ((k : ℝ) * (q : ℝ)) := 𝒢 fun x _ => div_le_div_of_nonneg_left (pDistFrom_nonneg Q H S r q k u j x)
                            (by positivity) (mul_le_mul_of_nonneg_left (by split_ifs; exact le_rfl; exact hq_le_r) (𝒬 _))
                      _ ≤ (∑ x : V, pDistFrom Q H S r q k u j x) / ((k : ℝ) * (q : ℝ)) := by
                          rw [𝓐]
                          exact 𝒥 (𝒽 _) fun x _ _ =>
                            div_nonneg (pDistFrom_nonneg Q H S r q k u j x) (by positivity)
                      _ ≤ 1 / ((k : ℝ) * (q : ℝ)) := div_le_div_of_nonneg_right
                            (sum_pDistFrom_le_one Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg u j) (by positivity)
                _ = (k : ℝ) * (1 / ((k : ℝ) * (q : ℝ))) := by
                    rw [𝒦, nsmul_eq_mul, H.card_neighborFinset_eq_degree (v := s), hH_deg s hs]
                _ = 1 / (q : ℝ) := by have hk_ne : (k : ℝ) ≠ 0 := 𝒵.mpr hk_pos.ne'; field_simp [hk_ne]
        _ = 2 * (L : ℝ) / (q : ℝ) := by rw [𝒦, 𝓼, nsmul_eq_mul]; ring
    calc ∑ w ∈ Pset.filter (fun w => (wStart w = u ∨ wEnd w = u) ∧ s ∈ wInternals w), wP w
        = ((r : ℝ) / (2 * (L : ℝ))) * ∑ w ∈ Pset.filter (fun w => (wStart w = u ∨ wEnd w = u) ∧ s ∈ wInternals w), walkPi r q k w :=
          (𝒧 _ _ _).symm
      _ ≤ ((r : ℝ) / (2 * (L : ℝ))) * (2 * (L : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left (hbi ▸ hbound) (by positivity)
      _ = (r : ℝ) / (q : ℝ) := by field_simp [hL_pos.ne', (𝒵.mpr hq_pos.ne')]
      _ ≤ 2 := (div_le_iff₀ (by exact_mod_cast hq_pos)).mpr (by linarith)
  · -- Row 3: internal s total weight ≤ r / (2 * L)
    intro s hs
    have hdbl := hrev_double (fun w => s ∈ wInternals w) (fun w => by rw [revAltWalk_internals])
    have hsum_all : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ s ∈ wInternals w),
          walkPi r q k w ≤ 2 := by
      have hsplit_u : ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ s ∈ wInternals w), walkPi r q k w =
          ∑ u ∈ U, ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w),
            walkPi r q k w := by
        rw [← 𝔿]
        · congr 1; ext w; simp only [𝒳, 𝒜, 𝒠, true_and, U]
          constructor
          · rintro ⟨hg, hsin⟩; exact ⟨wStart w, hg.1.1, hg, rfl, hsin⟩
          · rintro ⟨_, _, hg, _, hsin⟩; exact ⟨hg, hsin⟩
        · intro u1 _ u2 _ hne; change Disjoint _ _; rw [𝒲]; intro w h1 h2
          exact hne ((𝒜.mp h1).2.2.1.symm.trans (𝒜.mp h2).2.2.1)
      rw [hsplit_u]
      have h1 : ∑ u ∈ U, ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ wStart w = u ∧ s ∈ wInternals w),
            walkPi r q k w ≤
          (∑ x ∈ Q.neighborFinset s,
            (∑ j ∈ 𝒨 L, ∑ u ∈ U, pDistFrom Q H S r q k u j x) / (if x ∈ S then (q : ℝ) else (r : ℝ))) +
          (∑ j ∈ 𝒨 (L + 1), ∑ u ∈ U, pDistFrom Q H S r q k u j s) := by
        refine le_trans (𝒢 fun u hu => hvisit_u_s u hu s hs) ?_
        simp_rw [𝒷]
        refine add_le_add ?_ ?_
        · rw [𝒰]
          have hswap : ∑ j ∈ 𝒨 L, ∑ u ∈ U, ∑ x ∈ Q.neighborFinset s,
                pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ)) =
              ∑ x ∈ Q.neighborFinset s,
                (∑ j ∈ 𝒨 L, ∑ u ∈ U, pDistFrom Q H S r q k u j x) / (if x ∈ S then (q : ℝ) else (r : ℝ)) := by
            have hstep : ∀ j ∈ 𝒨 L, ∑ u ∈ U, ∑ x ∈ Q.neighborFinset s,
                  pDistFrom Q H S r q k u j x / (if x ∈ S then (q : ℝ) else (r : ℝ)) =
                ∑ x ∈ Q.neighborFinset s, (∑ u ∈ U, pDistFrom Q H S r q k u j x) / (if x ∈ S then (q : ℝ) else (r : ℝ)) := fun j _ => by
              rw [𝒰]; exact 𝒞 rfl fun x _ => (𝓐 _ _ _).symm
            rw [𝒞 rfl hstep, 𝒰]
            exact 𝒞 rfl fun x _ => (𝓐 _ _ _).symm
          exact le_of_eq hswap
        · rw [𝒰, 𝔀]
          have h0 : ∑ u ∈ U, pDistFrom Q H S r q k u 0 s = 0 := 𝒭 fun u hu => by
              dsimp only [pDistFrom]; rw [if_neg]; intro hsu; exact (𝒜.mp hu).2 (hsu ▸ hs)
          rw [h0, add_zero]
      have hQ_part : ∑ x ∈ Q.neighborFinset s,
            (∑ j ∈ 𝒨 L, ∑ u ∈ U, pDistFrom Q H S r q k u j x) / (if x ∈ S then (q : ℝ) else (r : ℝ)) ≤
          (q : ℝ) / (r : ℝ) := by
        calc ∑ x ∈ Q.neighborFinset s,
                (∑ j ∈ 𝒨 L, ∑ u ∈ U, pDistFrom Q H S r q k u j x) / (if x ∈ S then (q : ℝ) else (r : ℝ))
            ≤ ∑ _x ∈ Q.neighborFinset s, (1 / (r : ℝ)) := 𝒢 fun x _ => by
              have hdx_pos : (0 : ℝ) < if x ∈ S then (q : ℝ) else (r : ℝ) := by split_ifs <;> exact_mod_cast (by assumption)
              have ha := aSum_le Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg L x
              calc (∑ j ∈ 𝒨 L, ∑ u ∈ U, pDistFrom Q H S r q k u j x) / (if x ∈ S then (q : ℝ) else (r : ℝ))
                  ≤ ((if x ∈ S then (q : ℝ) else (r : ℝ)) / (r : ℝ)) / (if x ∈ S then (q : ℝ) else (r : ℝ)) :=
                    div_le_div_of_nonneg_right ha hdx_pos.le
                _ = 1 / (r : ℝ) := by
                    have hne : (if x ∈ S then (q : ℝ) else (r : ℝ)) ≠ 0 := hdx_pos.ne'
                    field_simp [hne]
          _ = (q : ℝ) / (r : ℝ) := by
              rw [𝒦, nsmul_eq_mul, Q.card_neighborFinset_eq_degree (v := s), hQ_deg s, if_pos hs]; ring
      have hH_part : ∑ j ∈ 𝒨 (L + 1), ∑ u ∈ U, pDistFrom Q H S r q k u j s ≤ (q : ℝ) / (r : ℝ) := by
        have h := aSum_le Q H S r q k hr_pos hq_pos hk_pos hH_supp hH_deg hQ_deg (L + 1) s
        rwa [if_pos hs] at h
      have hqr_le1 : (q : ℝ) / (r : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hr_pos)).mpr hq_le_r
      linarith
    have hP_le1 : ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), walkPi r q k w ≤ 1 := by
      have hdbl' : 2 * ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), walkPi r q k w =
          ∑ w ∈ 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ s ∈ wInternals w),
            walkPi r q k w := by
        calc 2 * ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), walkPi r q k w
            = 2 * _ := by congr 1; exact 𝒞 (by ext w; simp [Pset]) fun _ _ => rfl
          _ = _ := hdbl
          _ = _ := 𝒞 (by ext w; simp) fun _ _ => rfl
      linarith [hsum_all]
    calc ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), wP w
        = ((r : ℝ) / (2 * (L : ℝ))) * ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), walkPi r q k w :=
          (𝒧 _ _ _).symm
      _ ≤ ((r : ℝ) / (2 * (L : ℝ))) * 1 := mul_le_mul_of_nonneg_left hP_le1 (by positivity)
      _ = (r : ℝ) / (2 * (L : ℝ)) := mul_one _

/-! ### Section 4b: Sivashankar Random Sampling & Conflict Removal -/

private noncomputable def prodPMF {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)]
    (q : (i : I) → α i → ℝ) (ω : (i : I) → α i) : ℝ :=
  ∏ i : I, q i (ω i)

private lemma prodPMF_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)]
    (q : (i : I) → α i → ℝ) (hq : ∀ i x, 0 ≤ q i x) (ω : (i : I) → α i) :
    0 ≤ prodPMF q ω := 𝔊 fun i _ => hq i (ω i)

private lemma sum_prodPMF {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)]
    (q : (i : I) → α i → ℝ) (hsum : ∀ i, ∑ x : α i, q i x = 1) :
    ∑ ω : (i : I) → α i, prodPMF q ω = 1 := by
  dsimp only [prodPMF]
  rw [← 𝓭]
  exact 𝓍 fun i _ => hsum i

private lemma sum_prodPMF_one {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)]
    (q : (i : I) → α i → ℝ) (hsum : ∀ i, ∑ x : α i, q i x = 1)
    (i₀ : I) (g : α i₀ → ℝ) :
    ∑ ω : (i : I) → α i, prodPMF q ω * g (ω i₀) = ∑ x : α i₀, q i₀ x * g x := by
  let q' : (i : I) → α i → ℝ := fun i x => if h : i = i₀ then q i x * g (h ▸ x) else q i x
  have hprod : ∀ ω : (i : I) → α i, prodPMF q ω * g (ω i₀) = ∏ i : I, q' i (ω i) := fun ω => by
    dsimp only [prodPMF]
    rw [← 𝒺 𝒝 _ (𝒠 i₀),
        ← 𝒺 𝒝 (fun i => q' i (ω i)) (𝒠 i₀)]
    have hhead : q' i₀ (ω i₀) = q i₀ (ω i₀) * g (ω i₀) := by dsimp only [q']; rw [dif_pos rfl]
    have htail : ∏ i ∈ 𝒝.erase i₀, q' i (ω i) = ∏ i ∈ 𝒝.erase i₀, q i (ω i) := 𝓁 rfl fun i hi => by dsimp only [q']; rw [dif_neg (𝒤 hi)]
    rw [hhead, htail]; ring
  simp_rw [hprod]
  rw [← 𝓭, ← 𝒺 𝒝 _ (𝒠 i₀)]
  have hhead : ∑ x : α i₀, q' i₀ x = ∑ x : α i₀, q i₀ x * g x := 𝒞 rfl fun x _ => by dsimp only [q']; rw [dif_pos rfl]
  have htail : ∏ i ∈ 𝒝.erase i₀, ∑ x : α i, q' i x = 1 := 𝓍 fun i hi => by
      have hne := 𝒤 hi
      have hq_eq : ∑ x : α i, q' i x = ∑ x : α i, q i x := 𝒞 rfl fun x _ => by dsimp only [q']; rw [dif_neg hne]
      rw [hq_eq]
      exact hsum i
  rw [hhead, htail, mul_one]

private lemma sum_prodPMF_two {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)]
    (q : (i : I) → α i → ℝ) (hsum : ∀ i, ∑ x : α i, q i x = 1)
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (g₁ : α i₁ → ℝ) (g₂ : α i₂ → ℝ) :
    ∑ ω : (i : I) → α i, prodPMF q ω * (g₁ (ω i₁) * g₂ (ω i₂)) =
      (∑ x : α i₁, q i₁ x * g₁ x) * (∑ y : α i₂, q i₂ y * g₂ y) := by
  let q' : (i : I) → α i → ℝ := fun i x =>
    if h1 : i = i₁ then q i x * g₁ (h1 ▸ x)
    else if h2 : i = i₂ then q i x * g₂ (h2 ▸ x)
    else q i x
  have hi₂_mem : i₂ ∈ (𝒝 : Finset I).erase i₁ := 𝓆.mpr ⟨hne.symm, 𝒠 i₂⟩
  have hprod : ∀ ω : (i : I) → α i, prodPMF q ω * (g₁ (ω i₁) * g₂ (ω i₂)) = ∏ i : I, q' i (ω i) := fun ω => by
    dsimp only [prodPMF]
    rw [← 𝒺 𝒝 _ (𝒠 i₁),
        ← 𝒺 _ _ hi₂_mem,
        ← 𝒺 𝒝 (fun i => q' i (ω i)) (𝒠 i₁),
        ← 𝒺 _ (fun i => q' i (ω i)) hi₂_mem]
    have h1 : q' i₁ (ω i₁) = q i₁ (ω i₁) * g₁ (ω i₁) := by dsimp only [q']; rw [dif_pos rfl]
    have h2 : q' i₂ (ω i₂) = q i₂ (ω i₂) * g₂ (ω i₂) := by dsimp only [q']; rw [dif_neg hne.symm, dif_pos rfl]
    have htail : ∏ i ∈ ((𝒝 : Finset I).erase i₁).erase i₂, q' i (ω i) =
        ∏ i ∈ ((𝒝           : Finset I).erase i₁).erase i₂, q i (ω i) := 𝓁 rfl fun i hi => by
        have hne2 := 𝒤 hi
        have hne1 := 𝒤 (𝓂 hi)
        dsimp only [q']; rw [dif_neg hne1, dif_neg hne2]
    rw [h1, h2, htail]; ring
  simp_rw [hprod]
  rw [← 𝓭, ← 𝒺 𝒝 _ (𝒠 i₁),
      ← 𝒺 _ _ hi₂_mem]
  have h1 : ∑ x : α i₁, q' i₁ x = ∑ x : α i₁, q i₁ x * g₁ x := 𝒞 rfl fun x _ => by dsimp only [q']; rw [dif_pos rfl]
  have h2 : ∑ y : α i₂, q' i₂ y = ∑ y : α i₂, q i₂ y * g₂ y := 𝒞 rfl fun y _ => by dsimp only [q']; rw [dif_neg hne.symm, dif_pos rfl]
  have htail : ∏ i ∈ ((𝒝 : Finset I).erase i₁).erase i₂, ∑ x : α i, q' i x = 1 := 𝓍 fun i hi => by
      have hne2 := 𝒤 hi
      have hne1 := 𝒤 (𝓂 hi)
      have hq_eq : ∑ x : α i, q' i x = ∑ x : α i, q i x := 𝒞 rfl fun x _ => by dsimp only [q']; rw [dif_neg hne1, dif_neg hne2]
      rw [hq_eq]
      exact hsum i
  rw [h1, h2, htail, mul_one]

private lemma bernPMF_all_true {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (A : Finset I) :
    ∑ ω : I → Bool, bernPMF (fun _ => p) ω * (if ∀ i ∈ A, ω i = true then (1 : ℝ) else 0) = p ^ A.card := by
  let f : I → Bool → ℝ := fun i b => (if b then p else 1 - p) * (if i ∈ A then (if b then 1 else 0) else 1)
  have hprod : ∀ ω : I → Bool,
      bernPMF (fun _ => p) ω * (if ∀ i ∈ A, ω i = true then (1 : ℝ) else 0) =
      ∏ i : I, f i (ω i) := fun ω => by
    dsimp only [f]
    rw [𝔣]
    dsimp only [bernPMF]; congr 1
    by_cases hall : ∀ i ∈ A, ω i = true
    · rw [if_pos hall]
      exact (𝓍 fun i _ => by
        by_cases hi : i ∈ A
        · rw [if_pos hi, hall i hi]; simp
        · rw [if_neg hi]).symm
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i0, hi0A, hi0f⟩ := hall
      have h0 : ω i0 = false := Ā.mpr hi0f
      exact (𝔅 (𝒠 i0) (by rw [if_pos hi0A, h0]; simp)).symm
  simp_rw [hprod]
  rw [← 𝓭 f]
  have hfac : ∀ i : I, ∑ b : Bool, f i b = if i ∈ A then p else 1 := fun i => by
    dsimp only [f]
    rw [𝕁]
    by_cases hi : i ∈ A <;> simp [hi]
  simp_rw [hfac, 𝕺, 𝓻, one_pow, mul_one, 𝓗, 𝓹]

private lemma greedy_remove_conflicts {α : Type*} [DecidableEq α]
    (Conf : α → α → Prop) [DecidableRel Conf] (hsym : ∀ a b, Conf a b → Conf b a) :
    ∀ n : ℕ, ∀ E : Finset α, E.card ≤ n →
      ∃ E' : Finset α, E' ⊆ E ∧
        (∀ a ∈ E', ∀ b ∈ E', a ≠ b → ¬ Conf a b) ∧
        2 * (E.card - E'.card) ≤ ((E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ Conf p.1 p.2)).card := by
  intro n
  induction n with
  | zero =>
    intro E hE
    have hE0 : E = ∅ := 𝓚.mp (𝕞.mp hE)
    subst hE0
    exact ⟨∅, 𝔡, fun _ h => by simp at h, by simp⟩
  | succ m ih =>
    intro E hE
    by_cases hclean : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ¬ Conf a b
    · exact ⟨E, 𝔡, hclean, by simp⟩
    · push Not at hclean
      obtain ⟨a, ha, b, hb, hab, hcab⟩ := hclean
      let E₁ : Finset α := E.erase a
      have hE₁_card : E₁.card + 1 = E.card := 𝔟 ha
      obtain ⟨E', hE'_sub, hE'_clean, hE'_bound⟩ := ih E₁ (by omega)
      have hsub : E' ⊆ E := 𝔝 hE'_sub (𝔇 a E)
      have hcard_le : E'.card ≤ E₁.card := 𝓒 hE'_sub
      let C₁ := (E₁ ×ˢ E₁).filter (fun p => p.1 ≠ p.2 ∧ Conf p.1 p.2)
      let C := (E ×ˢ E).filter (fun p => p.1 ≠ p.2 ∧ Conf p.1 p.2)
      have hC_sub : insert (a, b) (insert (b, a) C₁) ⊆ C := by
        intro p hp
        simp only [𝒱] at hp
        rcases hp with rfl | rfl | hp1
        · exact 𝒜.mpr ⟨𝓎.mpr ⟨ha, hb⟩, hab, hcab⟩
        · exact 𝒜.mpr ⟨𝓎.mpr ⟨hb, ha⟩, hab.symm, hsym a b hcab⟩
        · obtain ⟨hmem, h1, h2⟩ := 𝒜.mp hp1
          obtain ⟨hp1a, hp1b⟩ := 𝓎.mp hmem
          exact 𝒜.mpr ⟨𝓎.mpr ⟨𝓂 hp1a, 𝓂 hp1b⟩, h1, h2⟩
      have hab_not : (a, b) ∉ insert (b, a) C₁ := by
        simp only [𝒱, Prod.mk.injEq, not_or]
        refine ⟨fun h => hab h.1, fun h => ?_⟩
        exact 𝔴 a E (𝓎.mp (𝒜.mp h).1).1
      have hba_not : (b, a) ∉ C₁ := fun h => 𝔴 a E (𝓎.mp (𝒜.mp h).1).2
      have hC_card : C₁.card + 2 ≤ C.card := by
        have h1 := 𝓒 hC_sub
        rw [𝒶 hab_not, 𝒶 hba_not] at h1
        omega
      refine ⟨E', hsub, hE'_clean, ?_⟩
      dsimp only [C, C₁] at hC_card
      omega

private lemma sivashankar_conflict_weights {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) (S U : Finset V) (r L : ℕ)
    (Pset : Finset (AltWalk L V)) (wP : AltWalk L V → ℝ)
    (hU_def : ∀ v : V, v ∈ U ↔ v ∉ S)
    (hP_good : ∀ w ∈ Pset, IsGoodWalk Q H S w)
    (hwP_nn : ∀ w ∈ Pset, 0 ≤ wP w)
    (hrow2 : ∀ u ∈ U, ∀ s ∈ S,
      ∑ w ∈ Pset.filter (fun w => (wStart w = u ∨ wEnd w = u) ∧ s ∈ wInternals w), wP w ≤ 2)
    (hrow3 : ∀ s ∈ S,
      ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), wP w ≤ (r : ℝ) / (2 * (L : ℝ)))
    (hL_pos : 0 < L) :
    (∑ w1 ∈ Pset, wP w1 *
      ∑ w2 ∈ Pset.filter (fun w2 =>
        (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1 ∨ wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧
        ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2 ≤
      8 * (L : ℝ) * ∑ w1 ∈ Pset, wP w1) ∧
    (∑ w1 ∈ Pset, wP w1 *
      ∑ w2 ∈ Pset.filter (fun w2 => ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2 ≤
      (r : ℝ) * ∑ w1 ∈ Pset, wP w1) := by
  have hL_rpos : (0 : ℝ) < (L : ℝ) := 𝓙.mpr hL_pos
  have hint_S : ∀ w1 ∈ Pset, ∀ s ∈ wInternals w1, s ∈ S := fun w1 hw1 s hs => by
    simp only [wInternals, 𝒹] at hs
    obtain ⟨i, _, rfl⟩ := hs
    exact (hP_good w1 hw1).1.2.2.1 i
  constructor
  · rw [𝒧]
    refine 𝒢 fun w1 hw1 => ?_
    rw [mul_comm (8 * (L : ℝ)) (wP w1)]
    refine mul_le_mul_of_nonneg_left ?_ (hwP_nn w1 hw1)
    have hcov : Pset.filter (fun w2 =>
        (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1 ∨ wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧
        ¬ Disjoint (wInternals w1) (wInternals w2)) ⊆
        (wInternals w1).biUnion fun s =>
          Pset.filter (fun w2 => (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1) ∧ s ∈ wInternals w2) ∪
          Pset.filter (fun w2 => (wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧ s ∈ wInternals w2) := by
      intro w2 hw2
      obtain ⟨hw2P, hside, hnd⟩ := 𝒜.mp hw2
      rw [𝔤] at hnd
      obtain ⟨s, hs1, hs2⟩ := hnd
      rw [𝒳]
      refine ⟨s, hs1, 𝓅.mpr ?_⟩
      rcases hside with h | h | h | h
      · exact Or.inl (𝒜.mpr ⟨hw2P, Or.inl h, hs2⟩)
      · exact Or.inl (𝒜.mpr ⟨hw2P, Or.inr h, hs2⟩)
      · exact Or.inr (𝒜.mpr ⟨hw2P, Or.inl h, hs2⟩)
      · exact Or.inr (𝒜.mpr ⟨hw2P, Or.inr h, hs2⟩)
    have hwP_nn' : ∀ w : AltWalk L V, 0 ≤ if w ∈ Pset then wP w else 0 := fun w => by
      split_ifs with h; exact hwP_nn w h; exact le_rfl
    have hstU : wStart w1 ∈ U := (hU_def _).mpr (hP_good w1 hw1).1.1
    have hedU : wEnd w1 ∈ U := (hU_def _).mpr (hP_good w1 hw1).1.2.1
    calc ∑ w2 ∈ Pset.filter (fun w2 =>
            (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1 ∨ wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧
            ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2
        = ∑ w2 ∈ Pset.filter (fun w2 =>
            (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1 ∨ wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧
            ¬ Disjoint (wInternals w1) (wInternals w2)), (if w2 ∈ Pset then wP w2 else 0) := 𝒞 rfl fun w2 hw2 => (if_pos (𝒜.mp hw2).1).symm
      _ ≤ ∑ w2 ∈ (wInternals w1).biUnion (fun s =>
            Pset.filter (fun w2 => (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1) ∧ s ∈ wInternals w2) ∪
            Pset.filter (fun w2 => (wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧ s ∈ wInternals w2)),
            (if w2 ∈ Pset then wP w2 else 0) := 𝒥 hcov fun w2 _ _ => hwP_nn' w2
      _ ≤ ∑ s ∈ wInternals w1,
            ((∑ w2 ∈ Pset.filter (fun w2 => (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1) ∧ s ∈ wInternals w2), wP w2) +
             (∑ w2 ∈ Pset.filter (fun w2 => (wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧ s ∈ wInternals w2), wP w2)) := by
          refine le_trans (sum_biUnion_le_of_nonneg hwP_nn' _ _) (𝒢 fun s _ => ?_)
          refine le_trans (sum_union_le_of_nonneg hwP_nn' _ _) (add_le_add ?_ ?_)
          · exact le_of_eq (𝒞 rfl fun w2 hw2 => if_pos (𝒜.mp hw2).1)
          · exact le_of_eq (𝒞 rfl fun w2 hw2 => if_pos (𝒜.mp hw2).1)
      _ ≤ ∑ _s ∈ wInternals w1, ((2 : ℝ) + 2) := 𝒢 fun s hs => add_le_add (hrow2 (wStart w1) hstU s (hint_S w1 hw1 s hs))
            (hrow2 (wEnd w1) hedU s (hint_S w1 hw1 s hs))
      _ = ((wInternals w1).card : ℝ) * 4 := by rw [𝒦, nsmul_eq_mul]; ring
      _ ≤ (2 * (L : ℝ)) * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast wInternals_card_le w1) (by norm_num)
      _ = 8 * (L : ℝ) := by ring
  · rw [𝒧]
    refine 𝒢 fun w1 hw1 => ?_
    rw [mul_comm (r : ℝ) (wP w1)]
    refine mul_le_mul_of_nonneg_left ?_ (hwP_nn w1 hw1)
    have hcov : Pset.filter (fun w2 => ¬ Disjoint (wInternals w1) (wInternals w2)) ⊆
        (wInternals w1).biUnion fun s => Pset.filter (fun w2 => s ∈ wInternals w2) := by
      intro w2 hw2
      obtain ⟨hw2P, hnd⟩ := 𝒜.mp hw2
      rw [𝔤] at hnd
      obtain ⟨s, hs1, hs2⟩ := hnd
      exact 𝒳.mpr ⟨s, hs1, 𝒜.mpr ⟨hw2P, hs2⟩⟩
    have hwP_nn' : ∀ w : AltWalk L V, 0 ≤ if w ∈ Pset then wP w else 0 := fun w => by
      split_ifs with h; exact hwP_nn w h; exact le_rfl
    calc ∑ w2 ∈ Pset.filter (fun w2 => ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2
        = ∑ w2 ∈ Pset.filter (fun w2 => ¬ Disjoint (wInternals w1) (wInternals w2)), (if w2 ∈ Pset then wP w2 else 0) := 𝒞 rfl fun w2 hw2 => (if_pos (𝒜.mp hw2).1).symm
      _ ≤ ∑ w2 ∈ (wInternals w1).biUnion (fun s => Pset.filter (fun w2 => s ∈ wInternals w2)),
            (if w2 ∈ Pset then wP w2 else 0) := 𝒥 hcov fun w2 _ _ => hwP_nn' w2
      _ ≤ ∑ s ∈ wInternals w1, ∑ w2 ∈ Pset.filter (fun w2 => s ∈ wInternals w2), wP w2 := by
          refine le_trans (sum_biUnion_le_of_nonneg hwP_nn' _ _) (𝒢 fun s _ => ?_)
          exact le_of_eq (𝒞 rfl fun w2 hw2 => if_pos (𝒜.mp hw2).1)
      _ ≤ ∑ _s ∈ wInternals w1, ((r : ℝ) / (2 * (L : ℝ))) := 𝒢 fun s hs => hrow3 s (hint_S w1 hw1 s hs)
      _ = ((wInternals w1).card : ℝ) * ((r : ℝ) / (2 * (L : ℝ))) := by rw [𝒦, nsmul_eq_mul]
      _ ≤ (2 * (L : ℝ)) * ((r : ℝ) / (2 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast wInternals_card_le w1) (by positivity)
      _ = (r : ℝ) := by field_simp [hL_rpos.ne']

private lemma double_sum_pull {A B C : Type*} [Fintype A] [Fintype B]
    (wA : A → ℝ) (wB : B → ℝ) (s : Finset C) (f : C → A → B → ℝ) :
    (∑ a : A, wA a * ∑ b : B, wB b * ∑ c ∈ s, f c a b) =
    ∑ c ∈ s, (∑ a : A, wA a * ∑ b : B, wB b * f c a b) := by
  have h1 : ∀ a : A, wA a * ∑ b : B, wB b * ∑ c ∈ s, f c a b =
      ∑ c ∈ s, wA a * ∑ b : B, wB b * f c a b := fun a => by
    have h2 : ∀ b : B, wB b * ∑ c ∈ s, f c a b = ∑ c ∈ s, wB b * f c a b := fun _ => 𝒧 _ _ _
    rw [𝒞 rfl fun b _ => h2 b, 𝒰, 𝒧]
  rw [𝒞 rfl fun a _ => h1 a, 𝒰]

private def optionPMF {α : Type*} [Fintype α] (wt : α → ℝ) : Option α → ℝ
  | none => 1 - ∑ a : α, wt a
  | some a => wt a

private lemma optionPMF_nonneg {α : Type*} [Fintype α] (wt : α → ℝ)
    (hwt_nn : ∀ a, 0 ≤ wt a) (hsum_le1 : ∑ a : α, wt a ≤ 1) (x : Option α) :
    0 ≤ optionPMF wt x := by
  cases x with
  | none => dsimp only [optionPMF]; linarith
  | some a => exact hwt_nn a

private lemma optionPMF_sum {α : Type*} [Fintype α] (wt : α → ℝ) :
    ∑ x : Option α, optionPMF wt x = 1 := by
  rw [𝔲]; dsimp only [optionPMF]; ring

private lemma optionPMF_isSome {α : Type*} [Fintype α] (wt : α → ℝ) :
    ∑ x : Option α, optionPMF wt x * (if x.isSome = true then (1 : ℝ) else 0) = ∑ a : α, wt a := by
  rw [𝔲]; simp [optionPMF]

private def optConf {Pair : Type*} {Paths : Pair → Type*}
    (ConfP : (a b : Pair) → Paths a → Paths b → Bool)
    {a b : Pair} (o₁ : Option (Paths a)) (o₂ : Option (Paths b)) : Bool :=
  match o₁, o₂ with
  | some P₁, some P₂ => ConfP a b P₁ P₂
  | _, _ => false

private def edgeSel {U_t Pair : Type*} {Paths : Pair → Type*}
    (ep1 ep2 : Pair → U_t) (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)) (e : Pair) : Bool :=
  ωX (ep1 e) && ωX (ep2 e) && (ωP e).isSome

private lemma edgeSel_iff {U_t Pair : Type*} {Paths : Pair → Type*}
    (ep1 ep2 : Pair → U_t) (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)) (e : Pair) :
    edgeSel ep1 ep2 ωX ωP e = true ↔ ωX (ep1 e) = true ∧ ωX (ep2 e) = true ∧ (ωP e).isSome = true := by
  dsimp only [edgeSel]
  simp only [ā, and_assoc]

private noncomputable def prodExp {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    (p : ℝ) (wt : (e : Pair) → Paths e → ℝ)
    (f : (U_t → Bool) → ((e : Pair) → Option (Paths e)) → ℝ) : ℝ :=
  ∑ ωX : U_t → Bool, bernPMF (fun _ => p) ωX *
    ∑ ωP : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) ωP * f ωX ωP

private lemma prodExp_prod {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    (p : ℝ) (wt : (e : Pair) → Paths e → ℝ)
    (g : (U_t → Bool) → ℝ) (h : ((e : Pair) → Option (Paths e)) → ℝ) :
    prodExp p wt (fun ωX ωP => g ωX * h ωP) =
    (∑ ωX : U_t → Bool, bernPMF (fun _ => p) ωX * g ωX) *
    (∑ ωP : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) ωP * h ωP) := by
  dsimp only [prodExp]
  have h1 : ∀ ωX : U_t → Bool,
      (∑ ωP : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) ωP * (g ωX * h ωP)) =
      g ωX * ∑ ωP : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) ωP * h ωP := fun ωX => by
    rw [𝒧]; refine 𝒞 rfl fun _ _ => by ring
  simp_rw [h1]; rw [𝓄]; refine 𝒞 rfl fun _ _ => by ring

private lemma prodExp_add {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    (p : ℝ) (wt : (e : Pair) → Paths e → ℝ)
    (f g : (U_t → Bool) → ((e : Pair) → Option (Paths e)) → ℝ) :
    prodExp p wt (fun ωX ωP => f ωX ωP + g ωX ωP) = prodExp p wt f + prodExp p wt g := by
  dsimp only [prodExp]; simp_rw [mul_add, 𝒷, mul_add, 𝒷]

private lemma prodExp_sub {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    (p : ℝ) (wt : (e : Pair) → Paths e → ℝ)
    (f g : (U_t → Bool) → ((e : Pair) → Option (Paths e)) → ℝ) :
    prodExp p wt (fun ωX ωP => f ωX ωP - g ωX ωP) = prodExp p wt f - prodExp p wt g := by
  dsimp only [prodExp]; simp_rw [mul_sub, 𝓪, mul_sub, 𝓪]

private lemma prodExp_cmul {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    (p : ℝ) (wt : (e : Pair) → Paths e → ℝ) (c : ℝ)
    (f : (U_t → Bool) → ((e : Pair) → Option (Paths e)) → ℝ) :
    prodExp p wt (fun ωX ωP => c * f ωX ωP) = c * prodExp p wt f := by
  dsimp only [prodExp]; rw [𝒧]; refine 𝒞 rfl fun ωX _ => ?_
  have hinner : ∑ ωP : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) ωP * (c * f ωX ωP) =
      c * ∑ ωP : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) ωP * f ωX ωP := by
    rw [𝒧]; exact 𝒞 rfl fun _ _ => by ring
  rw [hinner]; ring

private lemma prodExp_congr {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    {p : ℝ} {wt : (e : Pair) → Paths e → ℝ}
    {f g : (U_t → Bool) → ((e : Pair) → Option (Paths e)) → ℝ}
    (h : ∀ ωX ωP, f ωX ωP = g ωX ωP) :
    prodExp p wt f = prodExp p wt g := by
  dsimp only [prodExp]; exact 𝒞 rfl fun ωX _ => by congr 1; exact 𝒞 rfl fun ωP _ => by rw [h]

private lemma prodExp_sel1 {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    {Paths : Pair → Type*} [∀ e, Fintype (Paths e)]
    (ep1 ep2 : Pair → U_t) (hep_ne : ∀ e, ep1 e ≠ ep2 e)
    (p : ℝ) (wt : (e : Pair) → Paths e → ℝ) (e : Pair) :
    prodExp p wt (fun ωX ωP => if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0) =
    (∑ P : Paths e, wt e P) * p ^ 2 := by
  have hfac : ∀ (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)),
      (if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0) =
      (if ∀ u ∈ ({ep1 e, ep2 e} : Finset U_t), ωX u = true then (1 : ℝ) else 0) *
      (if (ωP e).isSome = true then (1 : ℝ) else 0) := fun ωX ωP => by
    simp only [edgeSel_iff, 𝒱, 𝒯, forall_eq_or_imp, forall_eq]
    by_cases h1 : ωX (ep1 e) = true <;> by_cases h2 : ωX (ep2 e) = true <;>
      by_cases h3 : (ωP e).isSome = true <;> simp [h1, h2, h3]
  rw [prodExp_congr hfac, prodExp_prod, bernPMF_all_true,
    sum_prodPMF_one (fun e' => optionPMF (wt e')) (fun e' => optionPMF_sum (wt e')) e
      (fun x => if x.isSome = true then (1 : ℝ) else 0), 𝓯 (hep_ne e), optionPMF_isSome]; ring

private lemma sivashankar_prob_deg2_bound {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    (ep1 ep2 : Pair → U_t) (hep_ne : ∀ e, ep1 e ≠ ep2 e)
    (hep_uniq : ∀ e₁ e₂, s(ep1 e₁, ep2 e₁) = s(ep1 e₂, ep2 e₂) → e₁ = e₂)
    (Paths : Pair → Type*) [∀ e, Fintype (Paths e)]
    (wt : (e : Pair) → Paths e → ℝ) (hwt_nn : ∀ e P, 0 ≤ wt e P)
    (p D rR LR : ℝ) (hp_pos : 0 < p) (hD_def : D = p * rR / (2 * LR))
    (hdeg_le : ∀ u : U_t, ∑ e ∈ 𝒝.filter (fun e : Pair => ep1 e = u ∨ ep2 e = u), (∑ P : Paths e, wt e P) ≤ rR / (2 * LR)) :
    prodExp p wt (fun ωX ωP =>
      ∑ u : U_t, ((((𝒝.filter (fun e : Pair => edgeSel ep1 ep2 ωX ωP e = true)).filter
        (fun e => ep1 e = u ∨ ep2 e = u)).card : ℝ) ^ 2)) ≤
    2 * (D + 1) * ((∑ e : Pair, ∑ P : Paths e, wt e P) * p ^ 2) := by
  let We (e : Pair) : ℝ := ∑ P : Paths e, wt e P
  have hWe_nn : ∀ e, 0 ≤ We e := fun e => 𝒴 fun P _ => hwt_nn e P
  let M : ℝ := (∑ e : Pair, We e) * p ^ 2
  let inc (u : U_t) : Finset Pair := 𝒝.filter (fun e : Pair => ep1 e = u ∨ ep2 e = u)
  let degA (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)) (u : U_t) : ℕ :=
    ((𝒝.filter (fun e : Pair => edgeSel ep1 ep2 ωX ωP e = true)).filter (fun e => ep1 e = u ∨ ep2 e = u)).card
  have hdeg_eq : ∀ (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)) (u : U_t),
      (degA ωX ωP u : ℝ) = ∑ e ∈ inc u, (if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0) := fun ωX ωP u => by
    dsimp only [degA, inc]; rw [𝖁, 𝒸, 𝒩]
    push_cast; exact 𝒞 rfl fun e _ => by
      by_cases hs : edgeSel ep1 ep2 ωX ωP e = true <;> by_cases he : ep1 e = u ∨ ep2 e = u <;> simp [hs, he]
  have hsq_exp : ∀ (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)) (u : U_t),
      (degA ωX ωP u : ℝ) ^ 2 =
      (∑ e ∈ inc u, (if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0)) +
      ∑ e₁ ∈ inc u, ∑ e₂ ∈ (inc u).erase e₁,
        ((if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
         (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0)) := fun ωX ωP u => by
    rw [hdeg_eq, sq, 𝓄]
    have h1 : ∀ e₁ ∈ inc u,
        (if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
          ∑ e₂ ∈ inc u, (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0) =
        (if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) +
        ∑ e₂ ∈ (inc u).erase e₁,
          ((if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
           (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0)) := fun e₁ he₁ => by
      rw [𝒧, ← 𝒪 _ _ he₁]; congr 1; split_ifs <;> ring
    rw [𝒞 rfl h1, 𝒷]
  have hpair_inc : ∀ (u : U_t) (e₁ : Pair), e₁ ∈ inc u → ∀ (e₂ : Pair), e₂ ∈ (inc u).erase e₁ →
      prodExp p wt (fun ωX ωP =>
        (if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
        (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0)) =
      p ^ 3 * We e₁ * We e₂ := fun u e₁ he₁ e₂ he₂ => by
    have hne : e₁ ≠ e₂ := (𝒤 he₂).symm
    have he₂' : e₂ ∈ inc u := 𝓂 he₂
    let A : Finset U_t := {ep1 e₁, ep2 e₁, ep1 e₂, ep2 e₂}
    have hA3 : A.card = 3 := by
      have h1 : ep1 e₁ = u ∨ ep2 e₁ = u := (𝒜.mp he₁).2
      have h2 : ep1 e₂ = u ∨ ep2 e₂ = u := (𝒜.mp he₂').2
      let v1 : U_t := if ep1 e₁ = u then ep2 e₁ else ep1 e₁
      let v2 : U_t := if ep1 e₂ = u then ep2 e₂ else ep1 e₂
      have huv1 : u ≠ v1 := by
        dsimp only [v1]; rcases h1 with h | h
        · rw [if_pos h, ← h]; exact hep_ne e₁
        · rw [if_neg (fun h' => hep_ne e₁ (h'.trans h.symm)), ← h]; exact (hep_ne e₁).symm
      have huv2 : u ≠ v2 := by
        dsimp only [v2]; rcases h2 with h | h
        · rw [if_pos h, ← h]; exact hep_ne e₂
        · rw [if_neg (fun h' => hep_ne e₂ (h'.trans h.symm)), ← h]; exact (hep_ne e₂).symm
      have hv1v2 : v1 ≠ v2 := by
        intro hv; apply hne; apply hep_uniq
        have hs1 : s(ep1 e₁, ep2 e₁) = s(u, v1) := by
          dsimp only [v1]; rcases h1 with h | h
          · rw [if_pos h, h]
          · rw [if_neg (fun h' => hep_ne e₁ (h'.trans h.symm)), h, Sym2.eq_swap]
        have hs2 : s(ep1 e₂, ep2 e₂) = s(u, v2) := by
          dsimp only [v2]; rcases h2 with h | h
          · rw [if_pos h, h]
          · rw [if_neg (fun h' => hep_ne e₂ (h'.trans h.symm)), h, Sym2.eq_swap]
        rw [hs1, hs2, hv]
      have hAeq : A = {u, v1, v2} := by
        ext x; simp only [A, 𝒱, 𝒯]
        dsimp only [v1, v2]; rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
        · rw [if_pos h1', if_pos h2', h1', h2']; tauto
        · rw [if_pos h1', if_neg (fun h' => hep_ne e₂ (h'.trans h2'.symm)), h1', h2']; tauto
        · rw [if_neg (fun h' => hep_ne e₁ (h'.trans h1'.symm)), if_pos h2', h1', h2']; tauto
        · rw [if_neg (fun h' => hep_ne e₁ (h'.trans h1'.symm)),
              if_neg (fun h' => hep_ne e₂ (h'.trans h2'.symm)), h1', h2']; tauto
      rw [hAeq, 𝒶 (by simp [huv1, huv2]), 𝓯 hv1v2]
    have hfac : ∀ (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)),
        (if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
        (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0) =
        (if ∀ x ∈ A, ωX x = true then (1 : ℝ) else 0) *
        ((if (ωP e₁).isSome = true then (1 : ℝ) else 0) * (if (ωP e₂).isSome = true then (1 : ℝ) else 0)) := fun ωX ωP => by
      by_cases hA : ∀ x ∈ A, ωX x = true
      · rw [if_pos hA]
        have h11 : ωX (ep1 e₁) = true := hA (ep1 e₁) (by simp [A])
        have h12 : ωX (ep2 e₁) = true := hA (ep2 e₁) (by simp [A])
        have h21 : ωX (ep1 e₂) = true := hA (ep1 e₂) (by simp [A])
        have h22 : ωX (ep2 e₂) = true := hA (ep2 e₂) (by simp [A])
        simp only [edgeSel_iff, h11, h12, h21, h22, true_and]; ring
      · rw [if_neg hA, zero_mul]
        by_cases hs1 : edgeSel ep1 ep2 ωX ωP e₁ = true
        · by_cases hs2 : edgeSel ep1 ep2 ωX ωP e₂ = true
          · exfalso; apply hA; intro x hx
            have hs1' := (edgeSel_iff ep1 ep2 ωX ωP e₁).mp hs1
            have hs2' := (edgeSel_iff ep1 ep2 ωX ωP e₂).mp hs2
            simp only [A, 𝒱, 𝒯] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hs1'.1
            · exact hs1'.2.1
            · exact hs2'.1
            · exact hs2'.2.1
          · simp [hs1, hs2]
        · simp [hs1]
    rw [prodExp_congr hfac, prodExp_prod, bernPMF_all_true, hA3,
      sum_prodPMF_two (fun e => optionPMF (wt e)) (fun e => optionPMF_sum (wt e)) hne
        (fun x => if x.isSome = true then (1 : ℝ) else 0)
        (fun y => if y.isSome = true then (1 : ℝ) else 0),
      optionPMF_isSome, optionPMF_isSome]; dsimp only [We]; ring
  have hsum_eq : prodExp p wt (fun ωX ωP => ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2)) =
      ∑ u : U_t, ((∑ e ∈ inc u, We e * p ^ 2) +
        ∑ e₁ ∈ inc u, ∑ e₂ ∈ (inc u).erase e₁, (p ^ 3 * We e₁ * We e₂)) := by
    rw [prodExp_congr (fun ωX ωP => 𝒞 rfl fun u _ => hsq_exp ωX ωP u)]
    dsimp only [prodExp]
    rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) 𝒝
      (fun u ωX ωP => (∑ e ∈ inc u, (if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0)) +
        ∑ e₁ ∈ inc u, ∑ e₂ ∈ (inc u).erase e₁,
          ((if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
           (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0)))]
    refine 𝒞 rfl fun u _ => ?_
    change prodExp p wt _ = _
    rw [prodExp_add]
    congr 1
    · dsimp only [prodExp]
      rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) (inc u)
        (fun e ωX ωP => if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0)]
      exact 𝒞 rfl fun e _ => prodExp_sel1 ep1 ep2 hep_ne p wt e
    · dsimp only [prodExp]
      rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) (inc u)
        (fun e₁ ωX ωP => ∑ e₂ ∈ (inc u).erase e₁,
          ((if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
           (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0)))]
      refine 𝒞 rfl fun e₁ he₁ => ?_
      rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) ((inc u).erase e₁)
        (fun e₂ ωX ωP => (if edgeSel ep1 ep2 ωX ωP e₁ = true then (1 : ℝ) else 0) *
          (if edgeSel ep1 ep2 ωX ωP e₂ = true then (1 : ℝ) else 0))]
      exact 𝒞 rfl fun e₂ he₂ => hpair_inc u e₁ he₁ e₂ he₂
  have hdiag : ∑ u : U_t, ∑ e ∈ inc u, We e * p ^ 2 = 2 * M := by
    have h1 : ∑ u : U_t, ∑ e ∈ inc u, We e * p ^ 2 = ∑ e : Pair, ∑ u : U_t, (if ep1 e = u ∨ ep2 e = u then We e * p ^ 2 else 0) := by
      have hstep : ∀ u : U_t, ∑ e ∈ inc u, We e * p ^ 2 = ∑ e : Pair, (if ep1 e = u ∨ ep2 e = u then We e * p ^ 2 else 0) := fun u => by
        dsimp only [inc]; rw [𝒩]
      simp_rw [hstep]; rw [𝒰]
    have h2 : ∀ e : Pair, (∑ u : U_t, if ep1 e = u ∨ ep2 e = u then We e * p ^ 2 else 0) = 2 * (We e * p ^ 2) := fun e => by
      rw [← 𝒩]
      have hf : 𝒝.filter (fun u : U_t => ep1 e = u ∨ ep2 e = u) = {ep1 e, ep2 e} := by
        ext u; simp only [𝒜, 𝒠, true_and, 𝒱, 𝒯]; tauto
      rw [hf, 𝒦, 𝓯 (hep_ne e), nsmul_eq_mul]; norm_num
    rw [h1, 𝒞 rfl fun e _ => h2 e, ← 𝒧, ← 𝓄]
  have hoff : ∑ u : U_t, ∑ e₁ ∈ inc u, ∑ e₂ ∈ (inc u).erase e₁, (p ^ 3 * We e₁ * We e₂) ≤ D * (2 * M) := by
    calc ∑ u : U_t, ∑ e₁ ∈ inc u, ∑ e₂ ∈ (inc u).erase e₁, (p ^ 3 * We e₁ * We e₂)
        ≤ ∑ u : U_t, ∑ e₁ ∈ inc u, (D * (We e₁ * p ^ 2)) := 𝒢 fun u _ => 𝒢 fun e₁ _ => by
          have hsub : ∑ e₂ ∈ (inc u).erase e₁, We e₂ ≤ rR / (2 * LR) :=
            le_trans (𝒥 (𝔇 _ _) fun e₂ _ _ => hWe_nn e₂) (hdeg_le u)
          calc ∑ e₂ ∈ (inc u).erase e₁, (p ^ 3 * We e₁ * We e₂)
              = (p ^ 3 * We e₁) * ∑ e₂ ∈ (inc u).erase e₁, We e₂ := (𝒧 _ _ _).symm
            _ ≤ (p ^ 3 * We e₁) * (rR / (2 * LR)) := mul_le_mul_of_nonneg_left hsub (mul_nonneg (by positivity) (hWe_nn e₁))
            _ = D * (We e₁ * p ^ 2) := by rw [hD_def]; ring
      _ = D * ∑ u : U_t, ∑ e₁ ∈ inc u, We e₁ * p ^ 2 := by simp_rw [← 𝒧]
      _ = D * (2 * M) := by rw [hdiag]
  change prodExp p wt (fun ωX ωP => ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2)) ≤ 2 * (D + 1) * M
  rw [hsum_eq, 𝒷, hdiag]; linarith

private lemma sivashankar_prob_tord_bound {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    (ep1 ep2 : Pair → U_t) (hep_ne : ∀ e, ep1 e ≠ ep2 e)
    (hep_uniq : ∀ e₁ e₂, s(ep1 e₁, ep2 e₁) = s(ep1 e₂, ep2 e₂) → e₁ = e₂)
    (Paths : Pair → Type*) [∀ e, Fintype (Paths e)] [∀ e, DecidableEq (Paths e)]
    (wt : (e : Pair) → Paths e → ℝ) (hwt_nn : ∀ e P, 0 ≤ wt e P)
    (ConfP : (e₁ e₂ : Pair) → Paths e₁ → Paths e₂ → Bool)
    (p rR LR : ℝ) (hp_pos : 0 < p) (hp_le1 : p ≤ 1)
    (hCW1 : ∑ e₁ : Pair, ∑ e₂ : Pair,
      (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) ≤
      8 * LR * ∑ e : Pair, ∑ P : Paths e, wt e P)
    (hCW2 : ∑ e₁ : Pair, ∑ e₂ : Pair,
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) ≤
      rR * ∑ e : Pair, ∑ P : Paths e, wt e P)
    (hT_ratio : p ^ 3 * (8 * LR) + p ^ 4 * rR ≤ p ^ 2 * (49 / 400)) :
    prodExp p wt (fun ωX ωP =>
      ((((𝒝.filter (fun e : Pair => edgeSel ep1 ep2 ωX ωP e = true)) ×ˢ
         (𝒝.filter (fun e : Pair => edgeSel ep1 ep2 ωX ωP e = true))).filter
        (fun q => q.1 ≠ q.2 ∧ optConf ConfP (ωP q.1) (ωP q.2) = true)).card : ℝ)) ≤
    (49 / 400) * ((∑ e : Pair, ∑ P : Paths e, wt e P) * p ^ 2) := by
  let W : ℝ := ∑ e : Pair, ∑ P : Paths e, wt e P
  have hW_nn : 0 ≤ W := 𝒴 fun e _ => 𝒴 fun P _ => hwt_nn e P
  have hT_eq : ∀ (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)),
      ((((𝒝.filter (fun e : Pair => edgeSel ep1 ep2 ωX ωP e = true)) ×ˢ
         (𝒝.filter (fun e : Pair => edgeSel ep1 ep2 ωX ωP e = true))).filter
        (fun q => q.1 ≠ q.2 ∧ optConf ConfP (ωP q.1) (ωP q.2) = true)).card : ℝ) =
      ∑ e₁ : Pair, ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
        (if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
            optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0) := fun ωX ωP => by
    rw [𝒸, 𝕯]; push_cast; rw [𝒩]
    refine 𝒞 rfl fun e₁ _ => ?_
    by_cases h1 : edgeSel ep1 ep2 ωX ωP e₁ = true
    · rw [if_pos h1, 𝒩, ← 𝒪 _ _ (𝒠 e₁)]
      have hself : (if edgeSel ep1 ep2 ωX ωP e₁ = true then
          if e₁ ≠ e₁ ∧ optConf ConfP (ωP e₁) (ωP e₁) = true then (1 : ℝ) else 0 else 0) = 0 := by simp
      rw [hself, zero_add]
      exact 𝒞 rfl fun e₂ he₂ => by
        have hne : e₁ ≠ e₂ := (𝒤 he₂).symm
        by_cases h2 : edgeSel ep1 ep2 ωX ωP e₂ = true
        · by_cases hc : optConf ConfP (ωP e₁) (ωP e₂) = true
          · rw [if_pos h2, if_pos ⟨hne, hc⟩, if_pos ⟨h1, h2, hc⟩]
          · rw [if_pos h2, if_neg (fun h => hc h.2), if_neg (fun h => hc h.2.2)]
        · rw [if_neg h2, if_neg (fun h => h2 h.2.1)]
    · rw [if_neg h1]; exact (𝒭 fun e₂ _ => if_neg (fun h => h1 h.1)).symm
  have hpair_T : ∀ (e₁ e₂ : Pair), e₂ ∈ (𝒝 : Finset Pair).erase e₁ →
      prodExp p wt (fun ωX ωP =>
        if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
           optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0) =
      p ^ (({ep1 e₁, ep2 e₁, ep1 e₂, ep2 e₂} : Finset U_t).card) *
      ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) := fun e₁ e₂ he₂ => by
    have hne : e₁ ≠ e₂ := (𝒤 he₂).symm
    let A : Finset U_t := {ep1 e₁, ep2 e₁, ep1 e₂, ep2 e₂}
    have hConf_ind : ∀ ωP : (e : Pair) → Option (Paths e),
        (if (ωP e₁).isSome = true ∧ (ωP e₂).isSome = true ∧ optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0) =
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂,
          (if ConfP e₁ e₂ P₁ P₂ = true then
            (if ωP e₁ = some P₁ then (1 : ℝ) else 0) * (if ωP e₂ = some P₂ then (1 : ℝ) else 0)
          else 0) := fun ωP => by
      rcases 𝓣 (ωP e₁) with h1 | ⟨P₁, h1⟩
      · rw [h1]; simp only [𝔹, 𝕍, false_and, ↓reduceIte]
        symm; exact 𝒭 fun Q₁ _ => 𝒭 fun Q₂ _ => by
          by_cases hc : ConfP e₁ e₂ Q₁ Q₂ = true <;> simp [hc]
      · rcases 𝓣 (ωP e₂) with h2 | ⟨P₂, h2⟩
        · rw [h1, h2]; simp only [𝔹, 𝕍, false_and, and_false, ↓reduceIte]
          symm; exact 𝒭 fun Q₁ _ => 𝒭 fun Q₂ _ => by
            by_cases hc : ConfP e₁ e₂ Q₁ Q₂ = true <;> simp [hc]
        · rw [h1, h2]; simp only [𝕩, true_and, optConf]
          symm
          rw [𝓱 P₁]
          · rw [𝓱 P₂]
            · by_cases hc : ConfP e₁ e₂ P₁ P₂ = true <;> simp [hc]
            · intro Q₂ _ hne2; by_cases hc : ConfP e₁ e₂ P₁ Q₂ = true <;> simp [hc, hne2.symm]
            · intro h; exact absurd (𝒠 _) h
          · intro Q₁ _ hne1; exact 𝒭 fun Q₂ _ => by by_cases hc : ConfP e₁ e₂ Q₁ Q₂ = true <;> simp [hc, hne1.symm]
          · intro h; exact absurd (𝒠 _) h
    have hfac : ∀ (ωX : U_t → Bool) (ωP : (e : Pair) → Option (Paths e)),
        (if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
            optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0) =
        (if ∀ x ∈ A, ωX x = true then (1 : ℝ) else 0) *
        (if (ωP e₁).isSome = true ∧ (ωP e₂).isSome = true ∧ optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0) := fun ωX ωP => by
      by_cases hA : ∀ x ∈ A, ωX x = true
      · rw [if_pos hA]
        have h11 : ωX (ep1 e₁) = true := hA (ep1 e₁) (by simp [A])
        have h12 : ωX (ep2 e₁) = true := hA (ep2 e₁) (by simp [A])
        have h21 : ωX (ep1 e₂) = true := hA (ep1 e₂) (by simp [A])
        have h22 : ωX (ep2 e₂) = true := hA (ep2 e₂) (by simp [A])
        simp only [edgeSel_iff, h11, h12, h21, h22, true_and, one_mul]
      · rw [if_neg hA, zero_mul]
        rw [if_neg]; rintro ⟨hs1, hs2, _⟩; apply hA; intro x hx
        have hs1' := (edgeSel_iff ep1 ep2 ωX ωP e₁).mp hs1
        have hs2' := (edgeSel_iff ep1 ep2 ωX ωP e₂).mp hs2
        simp only [A, 𝒱, 𝒯] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hs1'.1
        · exact hs1'.2.1
        · exact hs2'.1
        · exact hs2'.2.1
    rw [prodExp_congr hfac, prodExp_prod, bernPMF_all_true]
    congr 1
    simp_rw [hConf_ind, 𝒧]
    rw [𝒰]
    refine 𝒞 rfl fun P₁ _ => ?_
    rw [𝒰]
    refine 𝒞 rfl fun P₂ _ => ?_
    by_cases hnd : ConfP e₁ e₂ P₁ P₂ = true
    · simp_rw [if_pos hnd]
      rw [sum_prodPMF_two (fun e => optionPMF (wt e)) (fun e => optionPMF_sum (wt e)) hne
        (fun x => if x = some P₁ then (1 : ℝ) else 0)
        (fun y => if y = some P₂ then (1 : ℝ) else 0)]
      have hs1 : ∑ x : Option (Paths e₁), optionPMF (wt e₁) x * (if x = some P₁ then (1 : ℝ) else 0) = wt e₁ P₁ := by
        rw [𝓱 (some P₁)]; simp [optionPMF]; intro b _ hb; simp [hb]; intro h; exact absurd (𝒠 _) h
      have hs2 : ∑ y : Option (Paths e₂), optionPMF (wt e₂) y * (if y = some P₂ then (1 : ℝ) else 0) = wt e₂ P₂ := by
        rw [𝓱 (some P₂)]; simp [optionPMF]; intro b _ hb; simp [hb]; intro h; exact absurd (𝒠 _) h
      rw [hs1, hs2]
    · simp_rw [if_neg hnd, mul_zero, 𝔫]
  have hsplit_p : ∀ (e₁ e₂ : Pair), e₂ ∈ (𝒝 : Finset Pair).erase e₁ →
      p ^ (({ep1 e₁, ep2 e₁, ep1 e₂, ep2 e₂} : Finset U_t).card) ≤
      (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then p ^ 3 else 0) + p ^ 4 := fun e₁ e₂ he₂ => by
    have hne : e₁ ≠ e₂ := (𝒤 he₂).symm
    let A : Finset U_t := {ep1 e₁, ep2 e₁, ep1 e₂, ep2 e₂}
    by_cases hsh : ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁
    · rw [if_pos hsh]
      have h3 : 3 ≤ A.card := by
        by_contra hlt; push Not at hlt
        have hsub : ({ep1 e₁, ep2 e₁} : Finset U_t) ⊆ A := by intro x hx; simp only [A, 𝒱, 𝒯] at hx ⊢; tauto
        have hEqA : ({ep1 e₁, ep2 e₁} : Finset U_t) = A := 𝖃 hsub (by rw [𝓯 (hep_ne e₁)]; omega)
        have h21 : ep1 e₂ ∈ ({ep1 e₁, ep2 e₁} : Finset U_t) := by rw [hEqA]; simp [A]
        have h22 : ep2 e₂ ∈ ({ep1 e₁, ep2 e₁} : Finset U_t) := by rw [hEqA]; simp [A]
        simp only [𝒱, 𝒯] at h21 h22
        apply hne; apply hep_uniq
        rcases h21 with h21 | h21 <;> rcases h22 with h22 | h22
        · exact absurd (h21.trans h22.symm) (hep_ne e₂)
        · rw [h21, h22]
        · rw [h21, h22, Sym2.eq_swap]
        · exact absurd (h21.trans h22.symm) (hep_ne e₂)
      linarith [pow_le_pow_of_le_one hp_pos.le hp_le1 h3, pow_nonneg hp_pos.le 4]
    · rw [if_neg hsh, zero_add]
      have h4 : A.card = 4 := by
        dsimp only [A]
        rw [𝒶, 𝒶, 𝓯 (hep_ne e₂)]
        · simp only [𝒱, 𝒯]; tauto
        · simp only [𝒱, 𝒯]
          rintro (h | h | h); exact hep_ne e₁ h; exact hsh (Or.inl h.symm); exact hsh (Or.inr (Or.inl h.symm))
      rw [h4]
  rw [prodExp_congr hT_eq]
  dsimp only [prodExp]
  rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) 𝒝
    (fun e₁ ωX ωP => ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
      if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
         optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0)]
  have hinner : ∀ e₁ : Pair,
      prodExp p wt (fun ωX ωP => ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
        (if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
            optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0)) ≤
      p ^ 3 * ∑ e₂ : Pair, (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) +
      p ^ 4 * ∑ e₂ : Pair, ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) := fun e₁ => by
    dsimp only [prodExp]
    rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) ((𝒝 : Finset Pair).erase e₁)
      (fun e₂ ωX ωP => if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
         optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0)]
    change ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
      prodExp p wt (fun ωX ωP => if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
         optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0) ≤ _
    calc ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
            prodExp p wt (fun ωX ωP => if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
               optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0)
        = ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
            p ^ (({ep1 e₁, ep2 e₁, ep1 e₂, ep2 e₂} : Finset U_t).card) *
            ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) := 𝒞 rfl fun e₂ he₂ => hpair_T e₁ e₂ he₂
      _ ≤ ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
            (((if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then p ^ 3 else 0) + p ^ 4) *
            ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0)) := 𝒢 fun e₂ he₂ => mul_le_mul_of_nonneg_right (hsplit_p e₁ e₂ he₂)
            (𝒴 fun P₁ _ => 𝒴 fun P₂ _ => by split_ifs; exact mul_nonneg (hwt_nn _ _) (hwt_nn _ _); exact le_rfl)
      _ ≤ ∑ e₂ : Pair,
            (((if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then p ^ 3 else 0) + p ^ 4) *
            ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0)) := 𝒥 (𝔇 _ _) fun e₂ _ _ =>
            mul_nonneg (add_nonneg (by split_ifs <;> positivity) (by positivity))
              (𝒴 fun P₁ _ => 𝒴 fun P₂ _ => by split_ifs; exact mul_nonneg (hwt_nn _ _) (hwt_nn _ _); exact le_rfl)
      _ = p ^ 3 * ∑ e₂ : Pair, (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
            ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) +
          p ^ 4 * ∑ e₂ : Pair, ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) := by
          simp_rw [add_mul, 𝒷, 𝒧]
          congr 1; refine 𝒞 rfl fun e₂ _ => by split_ifs <;> ring
  change ∑ e₁ : Pair, prodExp p wt (fun ωX ωP => ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
    (if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
        optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0)) ≤ (49 / 400) * (W * p ^ 2)
  calc ∑ e₁ : Pair, prodExp p wt (fun ωX ωP => ∑ e₂ ∈ (𝒝 : Finset Pair).erase e₁,
          (if edgeSel ep1 ep2 ωX ωP e₁ = true ∧ edgeSel ep1 ep2 ωX ωP e₂ = true ∧
              optConf ConfP (ωP e₁) (ωP e₂) = true then (1 : ℝ) else 0))
      ≤ p ^ 3 * (∑ e₁ : Pair, ∑ e₂ : Pair,
          (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
          ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0)) +
        p ^ 4 * (∑ e₁ : Pair, ∑ e₂ : Pair,
          ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0)) := by
        refine le_trans (𝒢 fun e₁ _ => hinner e₁) ?_
        rw [𝒷, ← 𝒧, ← 𝒧]
    _ ≤ p ^ 3 * (8 * LR * W) + p ^ 4 * (rR * W) :=
        add_le_add (mul_le_mul_of_nonneg_left hCW1 (by positivity)) (mul_le_mul_of_nonneg_left hCW2 (by positivity))
    _ = (p ^ 3 * (8 * LR) + p ^ 4 * rR) * W := by ring
    _ ≤ (p ^ 2 * (49 / 400)) * W := mul_le_mul_of_nonneg_right hT_ratio hW_nn
    _ = (49 / 400) * (W * p ^ 2) := by ring

private lemma sivashankar_prob_core {U_t Pair : Type*} [Fintype U_t] [DecidableEq U_t]
    [Fintype Pair] [DecidableEq Pair]
    (ep1 ep2 : Pair → U_t) (hep_ne : ∀ e, ep1 e ≠ ep2 e)
    (hep_uniq : ∀ e₁ e₂, s(ep1 e₁, ep2 e₁) = s(ep1 e₂, ep2 e₂) → e₁ = e₂)
    (Paths : Pair → Type*) [∀ e, Fintype (Paths e)] [∀ e, DecidableEq (Paths e)]
    (wt : (e : Pair) → Paths e → ℝ) (hwt_nn : ∀ e P, 0 ≤ wt e P)
    (hWe_le1 : ∀ e, ∑ P : Paths e, wt e P ≤ 1)
    (ConfP : (e₁ e₂ : Pair) → Paths e₁ → Paths e₂ → Bool)
    (hConfP_sym : ∀ (e₁ e₂ : Pair) (P₁ : Paths e₁) (P₂ : Paths e₂), ConfP e₁ e₂ P₁ P₂ = true → ConfP e₂ e₁ P₂ P₁ = true)
    (p D rR LR : ℝ) (hp_pos : 0 < p) (hp_le1 : p ≤ 1) (hD_gt4 : 4 < D) (hM_pos : 0 < (∑ e : Pair, ∑ P : Paths e, wt e P) * p ^ 2)
    (hD_def : D = p * rR / (2 * LR))
    (hM_ge : (3 / 10 : ℝ) * (𝒣 U_t : ℝ) * p * D ≤ (∑ e : Pair, ∑ P : Paths e, wt e P) * p ^ 2)
    (hdeg_le : ∀ u : U_t, ∑ e ∈ 𝒝.filter (fun e : Pair => ep1 e = u ∨ ep2 e = u), (∑ P : Paths e, wt e P) ≤ rR / (2 * LR))
    (hCW1 : ∑ e₁ : Pair, ∑ e₂ : Pair,
      (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) ≤
      8 * LR * ∑ e : Pair, ∑ P : Paths e, wt e P)
    (hCW2 : ∑ e₁ : Pair, ∑ e₂ : Pair,
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if ConfP e₁ e₂ P₁ P₂ = true then wt e₁ P₁ * wt e₂ P₂ else 0) ≤
      rR * ∑ e : Pair, ∑ P : Paths e, wt e P)
    (hT_ratio : p ^ 3 * (8 * LR) + p ^ 4 * rR ≤ p ^ 2 * (49 / 400)) :
    ∃ (Xset : Finset U_t) (Eclean : Finset Pair) (pick : (e : Pair) → Option (Paths e)),
      (∀ e ∈ Eclean, ep1 e ∈ Xset ∧ ep2 e ∈ Xset ∧ (pick e).isSome = true) ∧
      (∀ u : U_t, ((Eclean.filter (fun e => ep1 e = u ∨ ep2 e = u)).card : ℝ) ≤ 6 * D) ∧
      (∀ e₁ ∈ Eclean, ∀ e₂ ∈ Eclean, e₁ ≠ e₂ →
        ∀ (P₁ : Paths e₁) (P₂ : Paths e₂), pick e₁ = some P₁ → pick e₂ = some P₂ → ConfP e₁ e₂ P₁ P₂ ≠ true) ∧
      (3 * D / 20) * (Xset.card : ℝ) < (Eclean.card : ℝ) := by
  have hD_pos : 0 < D := by linarith
  let M : ℝ := (∑ e : Pair, ∑ P : Paths e, wt e P) * p ^ 2
  let ΩX := U_t → Bool
  let ΩP := (e : Pair) → Option (Paths e)
  let EA (ωX : ΩX) (ωP : ΩP) : Finset Pair := 𝒝.filter (fun e => edgeSel ep1 ep2 ωX ωP e = true)
  let degA (ωX : ΩX) (ωP : ΩP) (u : U_t) : ℕ := ((EA ωX ωP).filter (fun e => ep1 e = u ∨ ep2 e = u)).card
  let Tord (ωX : ΩX) (ωP : ΩP) : ℕ :=
    ((EA ωX ωP ×ˢ EA ωX ωP).filter (fun q => q.1 ≠ q.2 ∧ optConf ConfP (ωP q.1) (ωP q.2) = true)).card
  let Xset (ωX : ΩX) : Finset U_t := 𝒝.filter (fun u => ωX u = true)
  have hprod_sum : ∑ ωP : ΩP, prodPMF (fun e => optionPMF (wt e)) ωP = 1 :=
    sum_prodPMF (fun e => optionPMF (wt e)) (fun e => optionPMF_sum (wt e))
  have hEX : prodExp p wt (fun ωX _ => ((Xset ωX).card : ℝ)) = (𝒣 U_t : ℝ) * p := by
    have hcard : ∀ (ωX : ΩX) (_ : ΩP),
        ((Xset ωX).card : ℝ) = ∑ u : U_t, (if ∀ x ∈ ({u} : Finset U_t), ωX x = true then (1 : ℝ) else 0) := fun ωX _ => by
      dsimp only [Xset]; rw [𝒸]; push_cast; refine 𝒞 rfl fun u _ => by simp
    rw [prodExp_congr hcard]
    dsimp only [prodExp]
    rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) 𝒝
      (fun u (ωX : ΩX) (_ : ΩP) => if ∀ x ∈ ({u} : Finset U_t), ωX x = true then (1 : ℝ) else 0)]
    have hu : ∀ u : U_t, prodExp p wt (fun ωX _ => if ∀ x ∈ ({u} : Finset U_t), ωX x = true then (1 : ℝ) else 0) = p := fun u => by
      have h1 : ∀ (ωX : ΩX) (_ : ΩP), (if ∀ x ∈ ({u} : Finset U_t), ωX x = true then (1 : ℝ) else 0) =
          (if ∀ x ∈ ({u} : Finset U_t), ωX x = true then (1 : ℝ) else 0) * (1 : ℝ) := fun _ _ => (mul_one _).symm
      rw [prodExp_congr h1, prodExp_prod, bernPMF_all_true, 𝖆, pow_one]
      simp only [mul_one]
      rw [show (∑ x : (e : Pair) → Option (Paths e), prodPMF (fun e => optionPMF (wt e)) x) = 1 from hprod_sum, mul_one]
    change ∑ u : U_t, prodExp p wt (fun ωX _ => if ∀ x ∈ ({u} : Finset U_t), ωX x = true then (1 : ℝ) else 0) = _
    simp_rw [hu, 𝒦, 𝒻, nsmul_eq_mul]
  have hEEA : prodExp p wt (fun ωX ωP => ((EA ωX ωP).card : ℝ)) = M := by
    have hcard : ∀ (ωX : ΩX) (ωP : ΩP),
        ((EA ωX ωP).card : ℝ) = ∑ e : Pair, (if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0) := fun ωX ωP => by
      dsimp only [EA]; rw [𝒸]; push_cast; rfl
    rw [prodExp_congr hcard]
    dsimp only [prodExp]
    rw [double_sum_pull (bernPMF (fun _ => p)) (prodPMF (fun e => optionPMF (wt e))) 𝒝
      (fun e ωX ωP => if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0)]
    change ∑ e : Pair, prodExp p wt (fun ωX ωP => if edgeSel ep1 ep2 ωX ωP e = true then (1 : ℝ) else 0) = M
    simp_rw [prodExp_sel1 ep1 ep2 hep_ne p wt, ← 𝓄]; rfl
  have hEdeg2 : prodExp p wt (fun ωX ωP => ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2)) ≤ 2 * (D + 1) * M :=
    sivashankar_prob_deg2_bound ep1 ep2 hep_ne hep_uniq Paths wt hwt_nn p D rR LR hp_pos hD_def hdeg_le
  have hETord : prodExp p wt (fun ωX ωP => (Tord ωX ωP : ℝ)) ≤ (49 / 400) * M :=
    sivashankar_prob_tord_bound ep1 ep2 hep_ne hep_uniq Paths wt hwt_nn ConfP p rR LR hp_pos hp_le1 hCW1 hCW2 hT_ratio
  let score (ωX : ΩX) (ωP : ΩP) : ℝ :=
    ((EA ωX ωP).card : ℝ) - (1 / (6 * D)) * (∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2)) -
      (Tord ωX ωP : ℝ) / 2 - (3 * D / 20) * ((Xset ωX).card : ℝ)
  have hEscore_pos : 0 < prodExp p wt score := by
    have hdiv2 : ∀ (ωX : ΩX) (ωP : ΩP), (Tord ωX ωP : ℝ) / 2 = (1 / 2 : ℝ) * (Tord ωX ωP : ℝ) := fun _ _ => by ring
    have hlin : prodExp p wt score =
        prodExp p wt (fun ωX ωP => ((EA ωX ωP).card : ℝ)) -
        (1 / (6 * D)) * prodExp p wt (fun ωX ωP => ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2)) -
        (1 / 2) * prodExp p wt (fun ωX ωP => (Tord ωX ωP : ℝ)) -
        (3 * D / 20) * prodExp p wt (fun ωX _ => ((Xset ωX).card : ℝ)) := by
      dsimp only [score]
      rw [prodExp_sub, prodExp_sub, prodExp_sub, prodExp_congr hdiv2, prodExp_cmul, prodExp_cmul, prodExp_cmul]
    rw [hlin, hEEA, hEX]
    have hZ_le : (1 / (6 * D)) * prodExp p wt (fun ωX ωP => ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2)) ≤ (5 / 12) * M := by
      have h1 := mul_le_mul_of_nonneg_left hEdeg2 (by positivity : 0 ≤ 1 / (6 * D))
      have hfrac : (1 / (6 * D)) * (2 * (D + 1)) ≤ 5 / 12 := by
        rw [show (1 / (6 * D)) * (2 * (D + 1)) = (D + 1) / (3 * D) by field_simp [hD_pos.ne']; ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]; linarith
      nlinarith [hM_pos]
    linarith [hETord, hM_ge]
  have hex : ∃ (ωX : ΩX) (ωP : ΩP), 0 < score ωX ωP := by
    by_contra hno; push Not at hno
    have hle : prodExp p wt score ≤ 0 := by
      refine 𝕃 fun ωX _ => mul_nonpos_of_nonneg_of_nonpos
        (𝔊 fun u _ => by split_ifs; exact hp_pos.le; linarith) ?_
      exact 𝕃 fun ωP _ => mul_nonpos_of_nonneg_of_nonpos
        (prodPMF_nonneg (fun e => optionPMF (wt e)) (fun e x => optionPMF_nonneg (wt e) (hwt_nn e) (hWe_le1 e) x) ωP)
        (hno ωX ωP)
    linarith
  obtain ⟨ωX, ωP, hscore_pos⟩ := hex
  let Etrim : Finset Pair := (EA ωX ωP).filter (fun e => (degA ωX ωP (ep1 e) : ℝ) ≤ 6 * D ∧ (degA ωX ωP (ep2 e) : ℝ) ≤ 6 * D)
  have hZ_bound : (((EA ωX ωP).card - Etrim.card : ℕ) : ℝ) ≤ (1 / (6 * D)) * ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2) := by
    have hdiff : (EA ωX ωP).card - Etrim.card = (EA ωX ωP \ Etrim).card := by
      have hsub : Etrim ⊆ EA ωX ωP := 𝓘 _ _
      have := 𝖇 hsub; omega
    rw [hdiff]
    let BadV : Finset U_t := 𝒝.filter (fun u : U_t => 6 * D < (degA ωX ωP u : ℝ))
    have hcov : EA ωX ωP \ Etrim ⊆ BadV.biUnion (fun u => (EA ωX ωP).filter (fun e => ep1 e = u ∨ ep2 e = u)) := by
      intro e he
      obtain ⟨heA, heNT⟩ := 𝕼.mp he
      have hbad : ¬ ((degA ωX ωP (ep1 e) : ℝ) ≤ 6 * D ∧ (degA ωX ωP (ep2 e) : ℝ) ≤ 6 * D) :=
        fun h => heNT (𝒜.mpr ⟨heA, h⟩)
      rw [not_and_or, not_le, not_le] at hbad
      rcases hbad with h1 | h2
      · exact 𝒳.mpr ⟨ep1 e, 𝒜.mpr ⟨𝒠 _, h1⟩, 𝒜.mpr ⟨heA, Or.inl rfl⟩⟩
      · exact 𝒳.mpr ⟨ep2 e, 𝒜.mpr ⟨𝒠 _, h2⟩, 𝒜.mpr ⟨heA, Or.inr rfl⟩⟩
    have hcard_le : (EA ωX ωP \ Etrim).card ≤ ∑ u ∈ BadV, degA ωX ωP u :=
      le_trans (𝓒 hcov) 𝔂
    calc ((EA ωX ωP \ Etrim).card : ℝ)
        ≤ ∑ u ∈ BadV, (degA ωX ωP u : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ u ∈ BadV, (degA ωX ωP u : ℝ) ^ 2 / (6 * D) := 𝒢 fun u hu => by
          have hgt : 6 * D < (degA ωX ωP u : ℝ) := (𝒜.mp hu).2
          rw [le_div_iff₀ (by linarith : (0 : ℝ) < 6 * D)]; nlinarith
      _ ≤ ∑ u : U_t, (degA ωX ωP u : ℝ) ^ 2 / (6 * D) := 𝒥 (𝒽 _) fun _ _ _ =>
            div_nonneg (sq_nonneg _) (by linarith : (0 : ℝ) ≤ 6 * D)
      _ = (1 / (6 * D)) * ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2) := by rw [← 𝓐]; ring
  have hConf_sym : ∀ a b : Pair, optConf ConfP (ωP a) (ωP b) = true → optConf ConfP (ωP b) (ωP a) = true := by
    intro a b hab
    rcases 𝓣 (ωP a) with ha | ⟨P₁, ha⟩
    · rw [ha] at hab; simp [optConf] at hab
    · rcases 𝓣 (ωP b) with hb | ⟨P₂, hb⟩
      · rw [ha, hb] at hab; simp [optConf] at hab
      · rw [ha, hb] at hab ⊢; exact hConfP_sym a b P₁ P₂ hab
  obtain ⟨Eclean, hEclean_sub, hEclean_clean, hEclean_bound⟩ :=
    greedy_remove_conflicts (fun a b => optConf ConfP (ωP a) (ωP b) = true) hConf_sym Etrim.card Etrim le_rfl
  have hTclean_le : ((Etrim ×ˢ Etrim).filter (fun q => q.1 ≠ q.2 ∧ optConf ConfP (ωP q.1) (ωP q.2) = true)).card ≤ Tord ωX ωP := by
    have h1 : ((Etrim ×ˢ Etrim).filter (fun q => q.1 ≠ q.2 ∧ optConf ConfP (ωP q.1) (ωP q.2) = true)) ⊆
        ((EA ωX ωP ×ˢ EA ωX ωP).filter (fun q => q.1 ≠ q.2 ∧ optConf ConfP (ωP q.1) (ωP q.2) = true)) := by
      intro q hq
      obtain ⟨hmem, h1, h2⟩ := 𝒜.mp hq
      obtain ⟨ha, hb⟩ := 𝓎.mp hmem
      exact 𝒜.mpr ⟨𝓎.mpr ⟨𝓘 _ _ ha, 𝓘 _ _ hb⟩, h1, h2⟩
    exact 𝓒 h1
  have hEclean_gt : (3 * D / 20) * ((Xset ωX).card : ℝ) < (Eclean.card : ℝ) := by
    have h1 : Etrim.card ≤ (EA ωX ωP).card := 𝓒 (𝓘 _ _)
    have h2 : Eclean.card ≤ Etrim.card := 𝓒 hEclean_sub
    have h3 : 2 * ((Etrim.card : ℝ) - (Eclean.card : ℝ)) ≤ (Tord ωX ωP : ℝ) := by
      have hnat : 2 * (Etrim.card - Eclean.card) ≤ Tord ωX ωP := le_trans hEclean_bound hTclean_le
      have hcast : (2 * (Etrim.card - Eclean.card) : ℝ) ≤ (Tord ωX ωP : ℝ) := by
        have := 𝔚 (α := ℝ).mpr hnat
        rw [𝔕, 𝓬 h2] at this; push_cast at this; exact this
      exact hcast
    have h4 : ((EA ωX ωP).card : ℝ) - (Etrim.card : ℝ) ≤ (1 / (6 * D)) * ∑ u : U_t, ((degA ωX ωP u : ℝ) ^ 2) := by
      rwa [𝓬 h1] at hZ_bound
    dsimp only [score] at hscore_pos
    linarith
  refine ⟨Xset ωX, Eclean, ωP, ?_, ?_, ?_, hEclean_gt⟩
  · intro e he
    have hsel : edgeSel ep1 ep2 ωX ωP e = true := (𝒜.mp (𝓘 _ _ (hEclean_sub he))).2
    have hsel' := (edgeSel_iff ep1 ep2 ωX ωP e).mp hsel
    exact ⟨𝒜.mpr ⟨𝒠 _, hsel'.1⟩, 𝒜.mpr ⟨𝒠 _, hsel'.2.1⟩, hsel'.2.2⟩
  · intro u
    let incC := Eclean.filter (fun e => ep1 e = u ∨ ep2 e = u)
    by_cases hne : incC.Nonempty
    · obtain ⟨e0, he0⟩ := hne
      obtain ⟨he0C, he0u⟩ := 𝒜.mp he0
      have hdegA_le : (degA ωX ωP u : ℝ) ≤ 6 * D := by
        obtain ⟨_, h1, h2⟩ := 𝒜.mp (hEclean_sub he0C)
        rcases he0u with rfl | rfl; exact h1; exact h2
      have hsub : incC ⊆ (EA ωX ωP).filter (fun e => ep1 e = u ∨ ep2 e = u) := 𝖀 _ (𝔝 hEclean_sub (𝓘 _ _))
      exact le_trans (by exact_mod_cast 𝓒 hsub) hdegA_le
    · rw [𝔍] at hne
      have h0 : incC.card = 0 := by rw [hne, 𝔌]
      dsimp only [incC] at h0; rw [h0, 𝓡]; linarith
  · intro e₁ he₁ e₂ he₂ hne P₁ P₂ h1 h2 hc
    have hopt : optConf ConfP (ωP e₁) (ωP e₂) = true := by rw [h1, h2]; exact hc
    exact hEclean_clean e₁ he₁ e₂ he₂ hne hopt

private lemma sivashankar_extract_graph {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) (S U : Finset V) (L : ℕ) (hL_pos : 0 < L) (hU_ne : U.Nonempty)
    (idx : V ≃ Fin (𝒣 V))
    (Pset : Finset (AltWalk L V))
    (hP_good : ∀ w ∈ Pset, IsGoodWalk Q H S w)
    (D target : ℝ) (hD_pos : 0 < D) (htarget : target ≤ 3 * D / 10)
    (Xset : Finset U)
    (Eclean : Finset { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 })
    (pick : (e : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 }) →
      Option { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 })
    (hEc_mem : ∀ e ∈ Eclean, (⟨e.1.1, e.2.1⟩ : U) ∈ Xset ∧ (⟨e.1.2, e.2.2.1⟩ : U) ∈ Xset ∧ (pick e).isSome = true)
    (hEc_deg : ∀ u : U, ((Eclean.filter (fun e => (⟨e.1.1, e.2.1⟩ : U) = u ∨ (⟨e.1.2, e.2.2.1⟩ : U) = u)).card : ℝ) ≤ 6 * D)
    (hEc_disj : ∀ e₁ ∈ Eclean, ∀ e₂ ∈ Eclean, e₁ ≠ e₂ →
      ∀ (P₁ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₁.1.1 ∧ wEnd P = e₁.1.2 })
        (P₂ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₂.1.1 ∧ wEnd P = e₂.1.2 }),
        pick e₁ = some P₁ → pick e₂ = some P₂ → Disjoint (wInternals P₁.1) (wInternals P₂.1))
    (hEclean_gt : (3 * D / 20) * (Xset.card : ℝ) < (Eclean.card : ℝ)) :
    ∃ (X : Finset V) (F : SimpleGraph X) (_ : DecidableRel F.Adj) (pathOf : Sym2 V → AltWalk L V),
      X ⊆ U ∧ X.Nonempty ∧
      target * (X.card : ℝ) ≤ ∑ v : X, (F.degree v : ℝ) ∧
      (∀ v : X, (F.degree v : ℝ) ≤ 20 * ((∑ w : X, (F.degree w : ℝ)) / (X.card : ℝ))) ∧
      (∀ u v : X, F.Adj u v →
        IsGoodWalk Q H S (pathOf s(u.1, v.1)) ∧
        s(wStart (pathOf s(u.1, v.1)), wEnd (pathOf s(u.1, v.1))) = s(u.1, v.1)) ∧
      (∀ u₁ v₁ u₂ v₂ : X, F.Adj u₁ v₁ → F.Adj u₂ v₂ → s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) →
        Disjoint (wInternals (pathOf s(u₁.1, v₁.1))) (wInternals (pathOf s(u₂.1, v₂.1)))) := by
  let Pair := { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 }
  let Paths (e : Pair) := { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 }
  have hpair_uniq : ∀ (e₁ e₂ : Pair), s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2) → e₁ = e₂ := by
    intro e₁ e₂ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; have hlt1 := e₁.2.2.2; have hlt2 := e₂.2.2.2; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
  have hpair_ne : ∀ e : Pair, e.1.1 ≠ e.1.2 := fun e h => lt_irrefl _ (h ▸ e.2.2.2)
  let X : Finset V := Xset.map (𝓫 _)
  have hX_sub : X ⊆ U := by intro v hv; obtain ⟨u, _, rfl⟩ := 𝓋.mp hv; exact u.2
  have hX_card : X.card = Xset.card := 𝕐 _
  have hEclean_pos : 0 < Eclean.card := by
    have hnn : 0 ≤ (3 * D / 20) * (Xset.card : ℝ) := by positivity
    have : (0 : ℝ) < (Eclean.card : ℝ) := lt_of_le_of_lt hnn hEclean_gt
    exact_mod_cast this
  have hX_ne : X.Nonempty := by
    obtain ⟨e, he⟩ := 𝓌.mp hEclean_pos
    exact ⟨e.1.1, 𝓋.mpr ⟨⟨e.1.1, e.2.1⟩, (hEc_mem e he).1, rfl⟩⟩
  let F : SimpleGraph X :=
    { Adj := fun u v => ∃ e ∈ Eclean, s(e.1.1, e.1.2) = s(u.1, v.1)
      symm := ⟨fun _ _ ⟨e, he, hs⟩ => ⟨e, he, hs.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨e, _, hs⟩ => by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hpair_ne e (h1.trans h2.symm)⟩ }
  let _ : DecidableRel F.Adj := Classical.decRel _
  have hF_edges : F.edgeFinset.card = Eclean.card := by
    symm
    refine 𝒿 (fun e he =>
      have h1 : e.1.1 ∈ X := 𝓋.mpr ⟨⟨e.1.1, e.2.1⟩, (hEc_mem e he).1, rfl⟩
      have h2 : e.1.2 ∈ X := 𝓋.mpr ⟨⟨e.1.2, e.2.2.1⟩, (hEc_mem e he).2.1, rfl⟩
      s((⟨e.1.1, h1⟩ : X), (⟨e.1.2, h2⟩ : X))) ?_ ?_ ?_
    · intro e he; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact ⟨e, he, rfl⟩
    · intro e₁ _ e₂ _ h; apply hpair_uniq; simpa using congrArg (Sym2.map Subtype.val) h
    · intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs
        obtain ⟨e, he, hseq⟩ := hs; refine ⟨e, he, ?_⟩
        rcases Sym2.eq_iff.mp hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg₂ (fun a b : X => s(a, b)) (Subtype.ext h1) (Subtype.ext h2)
        · rw [Sym2.eq_swap]; exact congrArg₂ (fun a b : X => s(a, b)) (Subtype.ext h2) (Subtype.ext h1)
  have hF_sum_deg : ∑ v : X, (F.degree v : ℝ) = 2 * (Eclean.card : ℝ) := by
    have h := F.sum_degrees_eq_twice_card_edges; rw [hF_edges] at h; exact_mod_cast h
  have hF_avg_ge : (3 * D / 10) * (X.card : ℝ) ≤ ∑ v : X, (F.degree v : ℝ) := by
    rw [hF_sum_deg, hX_card]; linarith
  have hF_deg_le : ∀ v : X, (F.degree v : ℝ) ≤ 6 * D := by
    intro v
    let vU : U := ⟨v.1, hX_sub v.2⟩
    have hdeg_le_clean : F.degree v ≤ (Eclean.filter (fun e => (⟨e.1.1, e.2.1⟩ : U) = vU ∨ (⟨e.1.2, e.2.2.1⟩ : U) = vU)).card := by
      rw [← F.card_neighborFinset_eq_degree (v := v)]
      have hEc_ex : ∃ e : Pair, e ∈ Eclean := 𝓌.mp hEclean_pos
      let edgeOf (w : X) : Pair :=
        if h : ∃ e ∈ Eclean, s(e.1.1, e.1.2) = s(v.1, w.1) then h.choose else hEc_ex.choose
      refine 𝓠 edgeOf ?_ ?_
      · intro w hw
        have hadj : ∃ e ∈ Eclean, s(e.1.1, e.1.2) = s(v.1, w.1) := (F.mem_neighborFinset v w).mp hw
        change edgeOf w ∈ _
        dsimp only [edgeOf]
        rw [dif_pos hadj]
        obtain ⟨heC, hseq⟩ := hadj.choose_spec
        refine 𝓑.mpr (𝒜.mpr ⟨heC, ?_⟩)
        rcases Sym2.eq_iff.mp hseq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr (Subtype.ext h2)
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 : ∃ e ∈ Eclean, s(e.1.1, e.1.2) = s(v.1, w₁.1) := (F.mem_neighborFinset v w₁).mp hw₁
        have h2 : ∃ e ∈ Eclean, s(e.1.1, e.1.2) = s(v.1, w₂.1) := (F.mem_neighborFinset v w₂).mp hw₂
        dsimp only [edgeOf] at heq
        rw [dif_pos h1, dif_pos h2] at heq
        have hs : s(v.1, w₁.1) = s(v.1, w₂.1) := h1.choose_spec.2.symm.trans (heq ▸ h2.choose_spec.2)
        rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1', h2'⟩
        · exact Subtype.ext h
        · exact Subtype.ext (h2'.trans h1')
    exact le_trans (by exact_mod_cast hdeg_le_clean) (hEc_deg vU)
  let defaultWalk : AltWalk L V := ⟨⟨0, hL_pos⟩, fun _ => hU_ne.choose⟩
  let pathOf (s : Sym2 V) : AltWalk L V :=
    if h : ∃ (e : Pair) (P : Paths e), e ∈ Eclean ∧ s(e.1.1, e.1.2) = s ∧ pick e = some P
    then h.choose_spec.choose.1
    else defaultWalk
  have hpathOf_eq : ∀ (e : Pair) (P : Paths e), e ∈ Eclean → pick e = some P →
      pathOf s(e.1.1, e.1.2) = P.1 := fun e P heC hωP => by
    have hex : ∃ (e' : Pair) (P' : Paths e'), e' ∈ Eclean ∧ s(e'.1.1, e'.1.2) = s(e.1.1, e.1.2) ∧ pick e' = some P' :=
      ⟨e, P, heC, rfl, hωP⟩
    dsimp only [pathOf]; rw [dif_pos hex]
    have hgen : ∀ (e' : Pair) (P' : Paths e'), s(e'.1.1, e'.1.2) = s(e.1.1, e.1.2) → pick e' = some P' → P'.1 = P.1 := by
      intro e' P' hs' hω'
      have he_eq : e' = e := hpair_uniq e' e hs'
      subst he_eq
      exact congrArg Subtype.val (Option.some.inj (hω'.symm.trans hωP))
    obtain ⟨_, hs', hω'⟩ := hex.choose_spec.choose_spec
    exact hgen hex.choose hex.choose_spec.choose hs' hω'
  refine ⟨X, F, inferInstance, pathOf, hX_sub, hX_ne, ?_, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right htarget (𝒬 _)) hF_avg_ge
  · intro v
    have hXpos : (0 : ℝ) < (X.card : ℝ) := 𝓙.mpr hX_ne.card_pos
    have havg : 3 * D / 10 ≤ (∑ w : X, (F.degree w : ℝ)) / (X.card : ℝ) := (le_div_iff₀ hXpos).mpr hF_avg_ge
    linarith [hF_deg_le v]
  · intro u v huv
    obtain ⟨e, heC, hseq⟩ := huv
    obtain ⟨P, hωP⟩ := 𝓽.mp (hEc_mem e heC).2.2
    rw [← hseq, hpathOf_eq e P heC hωP]
    exact ⟨hP_good P.1 P.2.1, by rw [P.2.2.1, P.2.2.2]⟩
  · intro u₁ v₁ u₂ v₂ h1 h2 hne_s
    obtain ⟨e₁, he1C, hs1⟩ := h1
    obtain ⟨e₂, he2C, hs2⟩ := h2
    have hne_e : e₁ ≠ e₂ := fun h => hne_s (hs1.symm.trans ((congrArg (fun e : Pair => s(e.1.1, e.1.2)) h).trans hs2))
    obtain ⟨P₁, hω1⟩ := 𝓽.mp (hEc_mem e₁ he1C).2.2
    obtain ⟨P₂, hω2⟩ := 𝓽.mp (hEc_mem e₂ he2C).2.2
    rw [← hs1, ← hs2, hpathOf_eq e₁ P₁ he1C hω1, hpathOf_eq e₂ P₂ he2C hω2]
    exact hEc_disj e₁ he1C e₂ he2C hne_e P₁ P₂ hω1 hω2

private lemma sivashankar_cw_transfer {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (r L : ℕ) (idx : V ≃ Fin (𝒣 V))
    (Pset : Finset (AltWalk L V)) (wP : AltWalk L V → ℝ)
    (confB : (e₁ e₂ : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 }) →
      { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₁.1.1 ∧ wEnd P = e₁.1.2 } →
      { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₂.1.1 ∧ wEnd P = e₂.1.2 } → Bool)
    (hconfB_iff : ∀ (e₁ e₂ : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 })
      (P₁ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₁.1.1 ∧ wEnd P = e₁.1.2 })
      (P₂ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₂.1.1 ∧ wEnd P = e₂.1.2 }),
      confB e₁ e₂ P₁ P₂ = true ↔ ¬ Disjoint (wInternals P₁.1) (wInternals P₂.1))
    (hbij_Pset : ∀ (Ffn : AltWalk L V → ℝ),
      ∑ e : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
        ∑ P : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 }, Ffn P.1 =
      ∑ w ∈ Pset, Ffn w)
    (hCW1_raw : ∑ w1 ∈ Pset, wP w1 *
      ∑ w2 ∈ Pset.filter (fun w2 =>
        (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1 ∨ wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧
        ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2 ≤
      8 * (L : ℝ) * ∑ w1 ∈ Pset, wP w1)
    (hCW2_raw : ∑ w1 ∈ Pset, wP w1 *
      ∑ w2 ∈ Pset.filter (fun w2 => ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2 ≤
      (r : ℝ) * ∑ w1 ∈ Pset, wP w1) :
    (∑ e₁ : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
      ∑ e₂ : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
      (if (⟨e₂.1.1, e₂.2.1⟩ : U) = ⟨e₁.1.1, e₁.2.1⟩ ∨ (⟨e₂.1.2, e₂.2.2.1⟩ : U) = ⟨e₁.1.1, e₁.2.1⟩ ∨
          (⟨e₂.1.1, e₂.2.1⟩ : U) = ⟨e₁.1.2, e₁.2.2.1⟩ ∨ (⟨e₂.1.2, e₂.2.2.1⟩ : U) = ⟨e₁.1.2, e₁.2.2.1⟩
        then (1 : ℝ) else 0) *
      ∑ P₁ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₁.1.1 ∧ wEnd P = e₁.1.2 },
        ∑ P₂ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₂.1.1 ∧ wEnd P = e₂.1.2 },
          (if confB e₁ e₂ P₁ P₂ = true then wP P₁.1 * wP P₂.1 else 0) ≤
      8 * (L : ℝ) * ∑ e : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
        ∑ P : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 }, wP P.1) ∧
    (∑ e₁ : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
      ∑ e₂ : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
      ∑ P₁ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₁.1.1 ∧ wEnd P = e₁.1.2 },
        ∑ P₂ : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e₂.1.1 ∧ wEnd P = e₂.1.2 },
          (if confB e₁ e₂ P₁ P₂ = true then wP P₁.1 * wP P₂.1 else 0) ≤
      (r : ℝ) * ∑ e : { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 },
        ∑ P : { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 }, wP P.1) := by
  let Pair := { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 }
  let Paths (e : Pair) := { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 }
  let ep1 (e : Pair) : U := ⟨e.1.1, e.2.1⟩
  let ep2 (e : Pair) : U := ⟨e.1.2, e.2.2.1⟩
  rw [hbij_Pset wP]
  constructor
  · have heq : ∑ e₁ : Pair, ∑ e₂ : Pair,
        (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
          ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if confB e₁ e₂ P₁ P₂ = true then wP P₁.1 * wP P₂.1 else 0) =
        ∑ w1 ∈ Pset, wP w1 * ∑ w2 ∈ Pset.filter (fun w2 =>
          (wStart w2 = wStart w1 ∨ wEnd w2 = wStart w1 ∨ wStart w2 = wEnd w1 ∨ wEnd w2 = wEnd w1) ∧
          ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2 := by
      rw [← hbij_Pset]
      refine 𝒞 rfl fun e₁ _ => ?_
      have h1 : ∀ e₂ : Pair,
          (if ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁ then (1 : ℝ) else 0) *
            ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if confB e₁ e₂ P₁ P₂ = true then wP P₁.1 * wP P₂.1 else 0) =
          ∑ P₁ : Paths e₁, wP P₁.1 * ∑ P₂ : Paths e₂,
            (if (wStart P₂.1 = wStart P₁.1 ∨ wEnd P₂.1 = wStart P₁.1 ∨ wStart P₂.1 = wEnd P₁.1 ∨ wEnd P₂.1 = wEnd P₁.1) ∧
                ¬ Disjoint (wInternals P₁.1) (wInternals P₂.1) then wP P₂.1 else 0) := fun e₂ => by
        rw [𝒧]; refine 𝒞 rfl fun P₁ _ => ?_
        rw [𝒧, 𝒧]; refine 𝒞 rfl fun P₂ _ => ?_
        have hcond : (ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁) ↔
            (wStart P₂.1 = wStart P₁.1 ∨ wEnd P₂.1 = wStart P₁.1 ∨ wStart P₂.1 = wEnd P₁.1 ∨ wEnd P₂.1 = wEnd P₁.1) := by
          simp only [ep1, ep2, Subtype.ext_iff, P₁.2.2.1, P₁.2.2.2, P₂.2.2.1, P₂.2.2.2]
        by_cases h1' : ep1 e₂ = ep1 e₁ ∨ ep2 e₂ = ep1 e₁ ∨ ep1 e₂ = ep2 e₁ ∨ ep2 e₂ = ep2 e₁
        · rw [if_pos h1']; by_cases h2' : confB e₁ e₂ P₁ P₂ = true
          · rw [if_pos h2', if_pos ⟨hcond.mp h1', (hconfB_iff e₁ e₂ P₁ P₂).mp h2'⟩]; ring
          · rw [if_neg h2', if_neg (fun h => h2' ((hconfB_iff e₁ e₂ P₁ P₂).mpr h.2))]; ring
        · rw [if_neg h1', zero_mul, if_neg (fun h => h1' (hcond.mpr h.1)), mul_zero]
      simp_rw [h1]; rw [𝒰]
      refine 𝒞 rfl fun P₁ _ => ?_
      rw [← 𝒧]; congr 1
      rw [hbij_Pset (fun w2 => if (wStart w2 = wStart P₁.1 ∨ wEnd w2 = wStart P₁.1 ∨ wStart w2 = wEnd P₁.1 ∨ wEnd w2 = wEnd P₁.1) ∧
          ¬ Disjoint (wInternals P₁.1) (wInternals w2) then wP w2 else 0), 𝒩]
    rw [heq]; exact hCW1_raw
  · have heq : ∑ e₁ : Pair, ∑ e₂ : Pair,
        ∑ P₁ : Paths e₁, ∑ P₂ : Paths e₂, (if confB e₁ e₂ P₁ P₂ = true then wP P₁.1 * wP P₂.1 else 0) =
        ∑ w1 ∈ Pset, wP w1 * ∑ w2 ∈ Pset.filter (fun w2 => ¬ Disjoint (wInternals w1) (wInternals w2)), wP w2 := by
      rw [← hbij_Pset]
      refine 𝒞 rfl fun e₁ _ => ?_
      rw [𝒰]
      refine 𝒞 rfl fun P₁ _ => ?_
      have h1 : ∀ e₂ : Pair, ∑ P₂ : Paths e₂, (if confB e₁ e₂ P₁ P₂ = true then wP P₁.1 * wP P₂.1 else 0) =
          wP P₁.1 * ∑ P₂ : Paths e₂, (if ¬ Disjoint (wInternals P₁.1) (wInternals P₂.1) then wP P₂.1 else 0) := fun e₂ => by
        rw [𝒧]; refine 𝒞 rfl fun P₂ _ => ?_
        by_cases h2' : confB e₁ e₂ P₁ P₂ = true
        · rw [if_pos h2', if_pos ((hconfB_iff e₁ e₂ P₁ P₂).mp h2')]
        · rw [if_neg h2', if_neg (fun h => h2' ((hconfB_iff e₁ e₂ P₁ P₂).mpr h)), mul_zero]
      simp_rw [h1, ← 𝒧]; congr 1
      rw [hbij_Pset (fun w2 => if ¬ Disjoint (wInternals P₁.1) (wInternals w2) then wP w2 else 0), 𝒩]
    rw [heq]; exact hCW2_raw

private lemma sivashankar_random_select {V : Type*} [Fintype V] [DecidableEq V]
    (Q H : SimpleGraph V) (S : Finset V) (r L : ℕ) (hr_pos : 0 < r) (hL_ge3 : 3 ≤ L)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hεr : (100 : ℝ) ≤ ε * 𝒼 (r : ℝ))
    (hL_le : (L : ℝ) ≤ 3 / ε)
    (U : Finset V) (hU_def : U = 𝒝.filter (fun v : V => v ∉ S)) (hU_ne : U.Nonempty)
    (idx : V ≃ Fin (𝒣 V))
    (Pset : Finset (AltWalk L V))
    (hPset_def : Pset = 𝒝.filter (fun w : AltWalk L V => IsGoodWalk Q H S w ∧ idx (wStart w) < idx (wEnd w)))
    (wP : AltWalk L V → ℝ)
    (hwP_nn : ∀ w ∈ Pset, 0 ≤ wP w)
    (hW_ge : 3 * (r : ℝ) * (U.card : ℝ) / (20 * (L : ℝ)) ≤ ∑ w ∈ Pset, wP w)
    (hdeg_le : ∀ u ∈ U, ∑ w ∈ Pset.filter (fun w => wStart w = u ∨ wEnd w = u), wP w ≤ (r : ℝ) / (2 * (L : ℝ)))
    (hrow1 : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ∑ w ∈ Pset.filter (fun w => (wStart w = u ∧ wEnd w = v) ∨ (wStart w = v ∧ wEnd w = u)), wP w ≤ 1)
    (hrow2 : ∀ u ∈ U, ∀ s ∈ S,
      ∑ w ∈ Pset.filter (fun w => (wStart w = u ∨ wEnd w = u) ∧ s ∈ wInternals w), wP w ≤ 2)
    (hrow3 : ∀ s ∈ S,
      ∑ w ∈ Pset.filter (fun w => s ∈ wInternals w), wP w ≤ (r : ℝ) / (2 * (L : ℝ))) :
    ∃ (X : Finset V) (F : SimpleGraph X) (_ : DecidableRel F.Adj) (pathOf : Sym2 V → AltWalk L V),
      X ⊆ U ∧ X.Nonempty ∧
      (ε * 𝒼 (r : ℝ) / 80) * (X.card : ℝ) ≤ ∑ v : X, (F.degree v : ℝ) ∧
      (∀ v : X, (F.degree v : ℝ) ≤ 20 * ((∑ w : X, (F.degree w : ℝ)) / (X.card : ℝ))) ∧
      (∀ u v : X, F.Adj u v →
        IsGoodWalk Q H S (pathOf s(u.1, v.1)) ∧
        s(wStart (pathOf s(u.1, v.1)), wEnd (pathOf s(u.1, v.1))) = s(u.1, v.1)) ∧
      (∀ u₁ v₁ u₂ v₂ : X, F.Adj u₁ v₁ → F.Adj u₂ v₂ → s(u₁.1, v₁.1) ≠ s(u₂.1, v₂.1) →
        Disjoint (wInternals (pathOf s(u₁.1, v₁.1))) (wInternals (pathOf s(u₂.1, v₂.1)))) := by
  have hL_pos : 0 < L := by omega
  have hL_rpos : (0 : ℝ) < (L : ℝ) := 𝓙.mpr hL_pos
  have hsr_pos : (0 : ℝ) < 𝒼 (r : ℝ) := 𝖗.mpr (𝓙.mpr hr_pos)
  have hsr_ge : (100 : ℝ) ≤ 𝒼 (r : ℝ) := by nlinarith
  let p : ℝ := 1 / (4 * 𝒼 (r : ℝ))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one (by positivity)]; linarith
  let D : ℝ := p * (r : ℝ) / (2 * (L : ℝ))
  have hD_eq : D = 𝒼 (r : ℝ) / (8 * (L : ℝ)) := by
    dsimp only [D, p]
    have hsq : 𝒼 (r : ℝ) * 𝒼 (r : ℝ) = (r : ℝ) := 𝖙 (𝒬 r)
    field_simp [hsr_pos.ne', hL_rpos.ne']
    nlinarith [hsq]
  have hL_div_sr : (L : ℝ) / 𝒼 (r : ℝ) ≤ 3 / 100 := by
    have h1 : (L : ℝ) * ε ≤ 3 := (le_div_iff₀ hε_pos).mp hL_le
    have h2 : 100 * (L : ℝ) * ε ≤ 3 * ε * 𝒼 (r : ℝ) := by nlinarith
    have h3 : 100 * (L : ℝ) ≤ 3 * 𝒼 (r : ℝ) := by nlinarith
    rw [div_le_div_iff₀ hsr_pos (by norm_num : (0 : ℝ) < 100)]; linarith
  have hD_gt4 : (4 : ℝ) < D := by
    rw [hD_eq, lt_div_iff₀ (by positivity)]
    have h3 : 100 * (L : ℝ) ≤ 3 * 𝒼 (r : ℝ) := by
      have := (div_le_div_iff₀ hsr_pos (by norm_num : (0 : ℝ) < 100)).mp hL_div_sr; linarith
    linarith
  have hD_pos : 0 < D := by linarith
  have h3D10_ge : ε * 𝒼 (r : ℝ) / 80 ≤ 3 * D / 10 := by
    rw [hD_eq]
    have h1 : (L : ℝ) * ε ≤ 3 := (le_div_iff₀ hε_pos).mp hL_le
    have h2 : ε * 𝒼 (r : ℝ) * (8 * (L : ℝ)) ≤ 24 * 𝒼 (r : ℝ) := by nlinarith
    have h3 : 3 * (𝒼 (r : ℝ) / (8 * (L : ℝ))) / 10 = 3 * 𝒼 (r : ℝ) / (80 * (L : ℝ)) := by
      field_simp [hL_rpos.ne']; ring
    rw [h3, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 80) (by positivity)]
    nlinarith
  let Pair := { e : V × V // e.1 ∈ U ∧ e.2 ∈ U ∧ idx e.1 < idx e.2 }
  let Paths (e : Pair) := { P : AltWalk L V // P ∈ Pset ∧ wStart P = e.1.1 ∧ wEnd P = e.1.2 }
  let ep1 (e : Pair) : U := ⟨e.1.1, e.2.1⟩
  let ep2 (e : Pair) : U := ⟨e.1.2, e.2.2.1⟩
  have hpair_uniq : ∀ (e₁ e₂ : Pair), s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2) → e₁ = e₂ := by
    intro e₁ e₂ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; have hlt1 := e₁.2.2.2; have hlt2 := e₂.2.2.2; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
  have hpair_ne : ∀ e : Pair, e.1.1 ≠ e.1.2 := fun e h => lt_irrefl _ (h ▸ e.2.2.2)
  have hep_ne : ∀ e : Pair, ep1 e ≠ ep2 e := fun e h => hpair_ne e (congrArg Subtype.val h)
  have hep_uniq : ∀ e₁ e₂ : Pair, s(ep1 e₁, ep2 e₁) = s(ep1 e₂, ep2 e₂) → e₁ = e₂ := fun e₁ e₂ h =>
    hpair_uniq e₁ e₂ (by simpa [ep1, ep2] using congrArg (Sym2.map Subtype.val) h)
  have hU_mem : ∀ v : V, v ∈ U ↔ v ∉ S := fun v => by rw [hU_def]; simp
  have hP_good : ∀ w ∈ Pset, IsGoodWalk Q H S w := fun w hw => by rw [hPset_def] at hw; exact (𝒜.mp hw).2.1
  have hP_lt : ∀ w ∈ Pset, idx (wStart w) < idx (wEnd w) := fun w hw => by rw [hPset_def] at hw; exact (𝒜.mp hw).2.2
  have hWe_le1 : ∀ e : Pair, ∑ P : Paths e, wP P.1 ≤ 1 := fun e => by
    have hWe_eq : ∑ P : Paths e, wP P.1 = ∑ w ∈ Pset.filter (fun w => wStart w = e.1.1 ∧ wEnd w = e.1.2), wP w := by
      refine 𝓩 (fun P _ => P.1) ?_ ?_ ?_ ?_
      · intro P _; exact 𝒜.mpr ⟨P.2.1, P.2.2⟩
      · intro P₁ _ P₂ _ h; exact Subtype.ext h
      · intro w hw; obtain ⟨hwP, hst, hed⟩ := 𝒜.mp hw; exact ⟨⟨w, hwP, hst, hed⟩, 𝒠 _, rfl⟩
      · intro _ _; rfl
    rw [hWe_eq]
    have hsub : Pset.filter (fun w => wStart w = e.1.1 ∧ wEnd w = e.1.2) ⊆
        Pset.filter (fun w => (wStart w = e.1.1 ∧ wEnd w = e.1.2) ∨ (wStart w = e.1.2 ∧ wEnd w = e.1.1)) :=
      fun w hw => by obtain ⟨h1, h2⟩ := 𝒜.mp hw; exact 𝒜.mpr ⟨h1, Or.inl h2⟩
    exact le_trans (𝒥 hsub fun w hw _ => hwP_nn w (𝒜.mp hw).1)
      (hrow1 e.1.1 e.2.1 e.1.2 e.2.2.1 (hpair_ne e))
  have hbij_Pset : ∀ (Ffn : AltWalk L V → ℝ),
      ∑ e : Pair, ∑ P : Paths e, Ffn P.1 = ∑ w ∈ Pset, Ffn w := fun Ffn => by
    rw [← 𝓨 (fun q : Σ e : Pair, Paths e => Ffn q.2.1)]
    refine 𝓩 (fun q _ => q.2.1) ?_ ?_ ?_ ?_
    · rintro ⟨_, P⟩ _; exact P.2.1
    · rintro ⟨e₁, P₁⟩ _ ⟨e₂, P₂⟩ _ h
      have he : e₁ = e₂ := Subtype.ext (Prod.ext (P₁.2.2.1.symm.trans (h ▸ P₂.2.2.1))
        (P₁.2.2.2.symm.trans (h ▸ P₂.2.2.2)))
      refine Sigma.ext he ?_; cases he; exact heq_of_eq (Subtype.ext h)
    · intro w hw
      let e : Pair := ⟨(wStart w, wEnd w), (hU_mem _).mpr (hP_good w hw).1.1,
        (hU_mem _).mpr (hP_good w hw).1.2.1, hP_lt w hw⟩
      exact ⟨⟨e, ⟨w, hw, rfl, rfl⟩⟩, 𝒠 _, rfl⟩
    · intro _ _; rfl
  have hW_eq_sum : ∑ w ∈ Pset, wP w = ∑ e : Pair, ∑ P : Paths e, wP P.1 := (hbij_Pset wP).symm
  have hM_ge : (3 / 10 : ℝ) * (𝒣 U : ℝ) * p * D ≤ (∑ e : Pair, ∑ P : Paths e, wP P.1) * p ^ 2 := by
    rw [← hW_eq_sum, 𝓔]
    dsimp only [D]
    calc (3 / 10 : ℝ) * (U.card : ℝ) * p * (p * (r : ℝ) / (2 * (L : ℝ)))
        = (3 * (r : ℝ) * (U.card : ℝ) / (20 * (L : ℝ))) * p ^ 2 := by ring
      _ ≤ (∑ w ∈ Pset, wP w) * p ^ 2 := mul_le_mul_of_nonneg_right hW_ge (by positivity)
  have hM_pos : 0 < (∑ e : Pair, ∑ P : Paths e, wP P.1) * p ^ 2 := by
    have hUpos : (0 : ℝ) < (𝒣 U : ℝ) := by rw [𝓔]; exact 𝓙.mpr hU_ne.card_pos
    have : 0 < (3 / 10 : ℝ) * (𝒣 U : ℝ) * p * D := by positivity
    linarith
  have hdeg_le' : ∀ u : U, ∑ e ∈ 𝒝.filter (fun e : Pair => ep1 e = u ∨ ep2 e = u), (∑ P : Paths e, wP P.1) ≤ (r : ℝ) / (2 * (L : ℝ)) := fun u => by
    have h1 : ∑ e ∈ 𝒝.filter (fun e : Pair => ep1 e = u ∨ ep2 e = u), (∑ P : Paths e, wP P.1) =
        ∑ w ∈ Pset.filter (fun w => wStart w = u.1 ∨ wEnd w = u.1), wP w := by
      rw [𝒩]
      have h2 : ∑ e : Pair, (if ep1 e = u ∨ ep2 e = u then ∑ P : Paths e, wP P.1 else 0) =
          ∑ e : Pair, ∑ P : Paths e, (if wStart P.1 = u.1 ∨ wEnd P.1 = u.1 then wP P.1 else 0) := by
        refine 𝒞 rfl fun e _ => ?_
        by_cases he : ep1 e = u ∨ ep2 e = u
        · rw [if_pos he]; refine 𝒞 rfl fun P _ => ?_
          have hP : wStart P.1 = u.1 ∨ wEnd P.1 = u.1 := by
            rw [P.2.2.1, P.2.2.2]; rcases he with h | h <;> [left; right] <;> exact congrArg Subtype.val h
          rw [if_pos hP]
        · rw [if_neg he]; symm; refine 𝒭 fun P _ => if_neg (fun hP => he ?_)
          rw [P.2.2.1, P.2.2.2] at hP; rcases hP with h | h <;> [left; right] <;> exact Subtype.ext h
      rw [h2, hbij_Pset (fun w => if wStart w = u.1 ∨ wEnd w = u.1 then wP w else 0), 𝒩]
    rw [h1]; exact hdeg_le u.1 u.2
  let confB (e₁ e₂ : Pair) (P₁ : Paths e₁) (P₂ : Paths e₂) : Bool :=
    decide (¬ Disjoint (wInternals P₁.1) (wInternals P₂.1))
  have hconfB_iff : ∀ (e₁ e₂ : Pair) (P₁ : Paths e₁) (P₂ : Paths e₂),
      confB e₁ e₂ P₁ P₂ = true ↔ ¬ Disjoint (wInternals P₁.1) (wInternals P₂.1) := fun _ _ _ _ => decide_eq_true_iff
  obtain ⟨hCW1_raw, hCW2_raw⟩ := sivashankar_conflict_weights Q H S U r L Pset wP hU_mem hP_good hwP_nn hrow2 hrow3 hL_pos
  obtain ⟨hCW1, hCW2⟩ := sivashankar_cw_transfer U r L idx Pset wP confB hconfB_iff hbij_Pset hCW1_raw hCW2_raw
  have hT_ratio : p ^ 3 * (8 * (L : ℝ)) + p ^ 4 * (r : ℝ) ≤ p ^ 2 * (49 / 400) := by
    have h1 : p ^ 3 * (8 * (L : ℝ)) = p ^ 2 * (2 * ((L : ℝ) / 𝒼 (r : ℝ))) := by
      dsimp only [p]; field_simp [hsr_pos.ne']; ring
    have h2 : p ^ 4 * (r : ℝ) = p ^ 2 * (1 / 16) := by
      dsimp only [p]; have hsq : 𝒼 (r : ℝ) ^ 2 = (r : ℝ) := 𝕚 (𝒬 r)
      field_simp [hsr_pos.ne']; nlinarith [hsq]
    rw [h1, h2]
    have hle : 2 * ((L : ℝ) / 𝒼 (r : ℝ)) + 1 / 16 ≤ 49 / 400 := by linarith [hL_div_sr]
    nlinarith [pow_nonneg hp_pos.le 2]
  obtain ⟨Xset, Eclean, pick, hEc_mem, hEc_deg, hEc_clean, hEclean_gt⟩ :=
    sivashankar_prob_core ep1 ep2 hep_ne hep_uniq Paths (fun _ P => wP P.1)
      (fun _ P => hwP_nn P.1 P.2.1) hWe_le1 confB
      (fun e₁ e₂ P₁ P₂ h => (hconfB_iff e₂ e₁ P₂ P₁).mpr (fun hd => (hconfB_iff e₁ e₂ P₁ P₂).mp h hd.symm))
      p D (r : ℝ) (L : ℝ) hp_pos hp_le1 hD_gt4 hM_pos rfl hM_ge hdeg_le' hCW1 hCW2 hT_ratio
  exact sivashankar_extract_graph Q H S U L hL_pos hU_ne idx Pset hP_good
    D (ε * 𝒼 (r : ℝ) / 80) hD_pos h3D10_ge Xset Eclean pick hEc_mem hEc_deg
    (fun e₁ he₁ e₂ he₂ hne P₁ P₂ h1 h2 => not_not.mp (fun hnd => hEc_clean e₁ he₁ e₂ he₂ hne P₁ P₂ h1 h2 ((hconfB_iff e₁ e₂ P₁ P₂).mpr hnd)))
    hEclean_gt

/-! ### Section 4c: Path Augmentation & Main Theorem (Alon–Mubayi Conjecture) -/

private lemma goodWalk_edge_adj_G {L : ℕ} {V : Type*} [DecidableEq V]
    (G H Q : SimpleGraph V) (S : Finset V) (hH_le : H ≤ G)
    (hQ_def : ∀ u v, Q.Adj u v ↔ G.Adj u v ∧ ¬ H.Adj u v)
    (w : AltWalk L V) (hg : IsGoodWalk Q H S w) (x y : V) (he : s(x, y) ∈ wEdges w) :
    G.Adj x y ∧ x ≠ y ∧ (x ∈ S ∨ x = wStart w ∨ x = wEnd w) := by
  simp only [wEdges, 𝒹] at he
  obtain ⟨j, _, hj⟩ := he
  rcases hg with ⟨⟨hstart, hend, hint, hQ, hH⟩, hinj⟩
  have hadj : G.Adj (w.2 ⟨j.1, by omega⟩) (w.2 ⟨j.1 + 1, by omega⟩) := by
    by_cases hev : j.1 % 2 = 0
    · have h := (hQ_def _ _).mp (hQ ⟨j.1 / 2, by omega⟩)
      have h1 : w.2 ⟨2 * (j.1 / 2), by omega⟩ = w.2 ⟨j.1, by omega⟩ := finFun_congr w.2 (by dsimp only; omega)
      have h2 : w.2 ⟨2 * (j.1 / 2) + 1, by omega⟩ = w.2 ⟨j.1 + 1, by omega⟩ := finFun_congr w.2 (by dsimp only; omega)
      rw [← h1, ← h2]; exact h.1
    · have h := hH_le (hH ⟨j.1 / 2, by omega⟩)
      have h1 : w.2 ⟨2 * (j.1 / 2) + 1, by omega⟩ = w.2 ⟨j.1, by omega⟩ := finFun_congr w.2 (by dsimp only; omega)
      have h2 : w.2 ⟨2 * (j.1 / 2) + 2, by omega⟩ = w.2 ⟨j.1 + 1, by omega⟩ := finFun_congr w.2 (by dsimp only; omega)
      rw [← h1, ← h2]; exact h
  have hmem_v : ∀ i : Fin (2 * w.1.1 + 2), w.2 i ∈ S ∨ w.2 i = wStart w ∨ w.2 i = wEnd w := fun i => by
    by_cases h0 : i.1 = 0
    · right; left; exact finFun_congr w.2 h0
    · by_cases he : i.1 = 2 * w.1.1 + 1
      · right; right; exact finFun_congr w.2 he
      · left; have h := hint ⟨i.1 - 1, by omega⟩
        rwa [finFun_congr w.2 (b := ⟨i.1 - 1 + 1, by omega⟩) (by dsimp only; omega)]
  rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨h1 ▸ h2 ▸ hadj, (h1 ▸ h2 ▸ hadj).ne, h1 ▸ hmem_v ⟨j.1, by omega⟩⟩
  · refine ⟨(G.adj_comm _ _).mp (h1 ▸ h2 ▸ hadj), ((G.adj_comm _ _).mp (h1 ▸ h2 ▸ hadj)).ne,
      h2 ▸ hmem_v ⟨j.1 + 1, by omega⟩⟩

private lemma goodWalk_edge_notMem_S {L : ℕ} {V : Type*} [DecidableEq V]
    (Q H : SimpleGraph V) (S : Finset V) (w : AltWalk L V) (hg : IsGoodWalk Q H S w)
    (x : V) (hxS : x ∉ S) (y : V) :
    s(x, y) ∈ wEdges w ↔
      (x = wStart w ∧ y = w.2 ⟨1, by omega⟩) ∨
      (x = wEnd w ∧ y = w.2 ⟨2 * w.1.1, by omega⟩) := by
  rcases hg with ⟨⟨hstart, hend, hint, _, _⟩, hinj⟩
  constructor
  · intro he
    simp only [wEdges, 𝒹] at he
    obtain ⟨j, _, hj⟩ := he
    have hind_end : ∀ i : Fin (2 * w.1.1 + 2), w.2 i = x → i.1 = 0 ∨ i.1 = 2 * w.1.1 + 1 := fun i hi => by
      by_contra h; push Not at h
      have hS := hint ⟨i.1 - 1, by omega⟩
      rw [finFun_congr w.2 (b := i) (by dsimp only; omega), hi] at hS
      exact hxS hS
    rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hind_end ⟨j.1, by omega⟩ h1 with hj0 | hje
      · dsimp only at hj0
        left; exact ⟨h1.symm.trans (finFun_congr w.2 (b := ⟨0, by omega⟩) hj0), h2.symm.trans (finFun_congr w.2 (by dsimp only; omega))⟩
      · exfalso; dsimp only at hje; omega
    · rcases hind_end ⟨j.1 + 1, by omega⟩ h2 with hj0 | hje
      · exfalso; dsimp only at hj0; omega
      · dsimp only at hje
        right; exact ⟨h2.symm.trans (finFun_congr w.2 (b := ⟨2 * w.1.1 + 1, by omega⟩) hje), h1.symm.trans (finFun_congr w.2 (by dsimp only; omega))⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · simp only [wEdges, 𝒹]
      refine ⟨⟨0, by omega⟩, 𝒠 _, ?_⟩
      exact congrArg₂ (fun a b => s(a, b)) hx.symm hy.symm
    · simp only [wEdges, 𝒹]
      refine ⟨⟨2 * w.1.1, by omega⟩, 𝒠 _, ?_⟩
      rw [Sym2.eq_swap]
      exact congrArg₂ (fun a b => s(a, b)) hx.symm hy.symm

private lemma goodWalk_edge_mem_S {L : ℕ} {V : Type*} [DecidableEq V]
    (G H Q : SimpleGraph V) (S : Finset V) (hQ_def : ∀ u v, Q.Adj u v ↔ G.Adj u v ∧ ¬ H.Adj u v)
    (w : AltWalk L V) (hg : IsGoodWalk Q H S w) (x : V) (hxS : x ∈ S) :
    (x ∉ wInternals w → ∀ y, s(x, y) ∉ wEdges w) ∧
    (x ∈ wInternals w → ∃ y_add y_rem : V,
      y_add ≠ y_rem ∧ ¬ H.Adj x y_add ∧ H.Adj x y_rem ∧
      ∀ y : V, s(x, y) ∈ wEdges w ↔ y = y_add ∨ y = y_rem) := by
  rcases hg with ⟨⟨hstart, hend, hint, hQ, hH⟩, hinj⟩
  constructor
  · intro hxni y he
    simp only [wEdges, 𝒹] at he
    obtain ⟨j, _, hj⟩ := he
    have hnot_end : ∀ i : Fin (2 * w.1.1 + 2), w.2 i = x → 1 ≤ i.1 ∧ i.1 ≤ 2 * w.1.1 := fun i hi => by
      constructor
      · by_contra h; have h0 : i.1 = 0 := by omega
        exact hstart ((finFun_congr w.2 (b := ⟨0, by omega⟩) h0).symm.trans hi ▸ hxS)
      · by_contra h; have he : i.1 = 2 * w.1.1 + 1 := by omega
        exact hend ((finFun_congr w.2 (b := ⟨2 * w.1.1 + 1, by omega⟩) he).symm.trans hi ▸ hxS)
    rcases Sym2.eq_iff.mp hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hb := hnot_end ⟨j.1, by omega⟩ h1; dsimp only at hb
      apply hxni; simp only [wInternals, 𝒹]
      exact ⟨⟨j.1 - 1, by omega⟩, 𝒠 _, (finFun_congr w.2 (b := ⟨j.1, by omega⟩) (by dsimp only; omega)).trans h1⟩
    · have hb := hnot_end ⟨j.1 + 1, by omega⟩ h2; dsimp only at hb
      apply hxni; simp only [wInternals, 𝒹]
      exact ⟨⟨j.1, by omega⟩, 𝒠 _, h2⟩
  · intro hxi
    simp only [wInternals, 𝒹] at hxi
    obtain ⟨i, _, hi⟩ := hxi
    let yp : V := w.2 ⟨i.1, by omega⟩
    let yn : V := w.2 ⟨i.1 + 2, by omega⟩
    have hne_pn : yp ≠ yn := fun h => by
      have := congrArg Fin.val (hinj h); dsimp only at this; omega
    have hmem_iff : ∀ y : V, s(x, y) ∈ wEdges w ↔ y = yp ∨ y = yn := fun y => by
      constructor
      · intro he
        simp only [wEdges, 𝒹] at he
        obtain ⟨j, _, hj⟩ := he
        rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hj_eq := congrArg Fin.val (hinj (h1.trans hi.symm)); dsimp only at hj_eq
          right; exact h2.symm.trans (finFun_congr w.2 (by dsimp only; omega))
        · have hj_eq := congrArg Fin.val (hinj (h2.trans hi.symm)); dsimp only at hj_eq
          left; exact h1.symm.trans (finFun_congr w.2 (by dsimp only; omega))
      · rintro (rfl | rfl)
        · simp only [wEdges, 𝒹]
          refine ⟨⟨i.1, by omega⟩, 𝒠 _, ?_⟩
          rw [Sym2.eq_swap]; exact congrArg₂ (fun a b => s(a, b)) hi rfl
        · simp only [wEdges, 𝒹]
          refine ⟨⟨i.1 + 1, by omega⟩, 𝒠 _, ?_⟩
          exact congrArg₂ (fun a b => s(a, b)) hi rfl
    by_cases hev : i.1 % 2 = 0
    · refine ⟨yp, yn, hne_pn, ?_, ?_, hmem_iff⟩
      · have hq := (Q.adj_comm _ _).mp (hQ ⟨i.1 / 2, by omega⟩)
        have h1 : w.2 ⟨2 * (i.1 / 2) + 1, by omega⟩ = x := (finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)).trans hi
        have h2 : w.2 ⟨2 * (i.1 / 2), by omega⟩ = yp := finFun_congr w.2 (by dsimp only; omega)
        rw [h1, h2] at hq; exact ((hQ_def _ _).mp hq).2
      · have hh := hH ⟨i.1 / 2, by omega⟩
        have h1 : w.2 ⟨2 * (i.1 / 2) + 1, by omega⟩ = x := (finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)).trans hi
        have h2 : w.2 ⟨2 * (i.1 / 2) + 2, by omega⟩ = yn := finFun_congr w.2 (by dsimp only; omega)
        rw [h1, h2] at hh; exact hh
    · refine ⟨yn, yp, hne_pn.symm, ?_, ?_, fun y => (hmem_iff y).trans or_comm⟩
      · have hq := hQ ⟨i.1 / 2 + 1, by omega⟩
        have h1 : w.2 ⟨2 * (i.1 / 2 + 1), by omega⟩ = x := (finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)).trans hi
        have h2 : w.2 ⟨2 * (i.1 / 2 + 1) + 1, by omega⟩ = yn := finFun_congr w.2 (by dsimp only; omega)
        rw [h1, h2] at hq; exact ((hQ_def _ _).mp hq).2
      · have hh := (H.adj_comm _ _).mp (hH ⟨i.1 / 2, by omega⟩)
        have h1 : w.2 ⟨2 * (i.1 / 2) + 2, by omega⟩ = x := (finFun_congr w.2 (b := ⟨i.1 + 1, by omega⟩) (by dsimp only; omega)).trans hi
        have h2 : w.2 ⟨2 * (i.1 / 2) + 1, by omega⟩ = yp := finFun_congr w.2 (by dsimp only; omega)
        rw [h1, h2] at hh; exact hh

private lemma augment_regular_subgraph {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G H Q : SimpleGraph V) [DecidableRel H.Adj]
    (S W : Finset V) (k : ℕ) (hk : 1 ≤ k)
    (hH_le : H ≤ G) (hH_supp : ∀ u v, H.Adj u v → u ∈ S) (hH_deg : ∀ v ∈ S, H.degree v = k)
    (hQ_def : ∀ u v, Q.Adj u v ↔ G.Adj u v ∧ ¬ H.Adj u v)
    (hWS_disj : Disjoint W S)
    (J : SimpleGraph V) [DecidableRel J.Adj]
    (hJ_supp : ∀ u v, J.Adj u v → u ∈ W) (hJ_deg : ∀ v ∈ W, J.degree v = k)
    (pathOf : Sym2 V → AltWalk L V)
    (hpath_good : ∀ e ∈ J.edgeFinset, IsGoodWalk Q H S (pathOf e) ∧
      s(wStart (pathOf e), wEnd (pathOf e)) = e)
    (hpath_disj : ∀ e₁ ∈ J.edgeFinset, ∀ e₂ ∈ J.edgeFinset, e₁ ≠ e₂ →
      Disjoint (wInternals (pathOf e₁)) (wInternals (pathOf e₂))) :
    ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj),
      H' ≤ G ∧ (∀ u v, H'.Adj u v → u ∈ S ∪ W) ∧ ∀ v ∈ S ∪ W, H'.degree v = k := by
  classical
  let inPaths (u v : V) : Prop := ∃ e ∈ J.edgeFinset, s(u, v) ∈ wEdges (pathOf e)
  let H' : SimpleGraph V :=
    { Adj := fun u v => (H.Adj u v ∧ ¬ inPaths u v) ∨ (¬ H.Adj u v ∧ inPaths u v)
      symm := ⟨fun u v h => by
        have hsym : inPaths u v ↔ inPaths v u := by
          dsimp only [inPaths]; simp_rw [Sym2.eq_swap]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(H.adj_comm u v).mp h1, mt hsym.mpr h2⟩
        · exact Or.inr ⟨fun h => h1 ((H.adj_comm v u).mp h), hsym.mp h2⟩⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨h1, _⟩ | ⟨_, ⟨e, heJ, heW⟩⟩
        · exact H.loopless.irrefl u h1
        · exact (goodWalk_edge_adj_G G H Q S hH_le hQ_def (pathOf e) (hpath_good e heJ).1 u u heW).2.1 rfl⟩ }
  let _ : DecidableRel H'.Adj := Classical.decRel _
  refine ⟨H', inferInstance, ?_, ?_, ?_⟩
  · intro u v huv
    rcases huv with ⟨h1, _⟩ | ⟨_, ⟨e, heJ, heW⟩⟩
    · exact hH_le h1
    · exact (goodWalk_edge_adj_G G H Q S hH_le hQ_def (pathOf e) (hpath_good e heJ).1 u v heW).1
  · intro u v huv
    rw [𝓅]
    rcases huv with ⟨h1, _⟩ | ⟨_, ⟨e, heJ, heW⟩⟩
    · exact Or.inl (hH_supp u v h1)
    · rcases (goodWalk_edge_adj_G G H Q S hH_le hQ_def (pathOf e) (hpath_good e heJ).1 u v heW).2.2 with hS | hst | hed
      · exact Or.inl hS
      · right
        have hmem : u ∈ e := by rw [← (hpath_good e heJ).2, hst]; simp
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heJ
          rcases Sym2.mem_iff.mp hmem with h | h
          · rw [h]; exact hJ_supp a b heJ
          · rw [h]; exact hJ_supp b a ((J.adj_comm a b).mp heJ)
      · right
        have hmem : u ∈ e := by rw [← (hpath_good e heJ).2, hed]; simp
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heJ
          rcases Sym2.mem_iff.mp hmem with h | h
          · rw [h]; exact hJ_supp a b heJ
          · rw [h]; exact hJ_supp b a ((J.adj_comm a b).mp heJ)
  · intro x hx
    rcases 𝓅.mp hx with hxS | hxW
    · -- Case x ∈ S
      by_cases hex : ∃ e ∈ J.edgeFinset, x ∈ wInternals (pathOf e)
      · obtain ⟨e0, he0J, hx_in0⟩ := hex
        have huniq : ∀ e ∈ J.edgeFinset, e ≠ e0 → ∀ y, s(x, y) ∉ wEdges (pathOf e) := fun e heJ hne y => by
          have hni : x ∉ wInternals (pathOf e) :=
            𝒲.mp (hpath_disj e0 he0J e heJ hne.symm) hx_in0
          exact (goodWalk_edge_mem_S G H Q S hQ_def (pathOf e) (hpath_good e heJ).1 x hxS).1 hni y
        obtain ⟨y_add, y_rem, hne_yr, hnH_add, hH_rem, hiff⟩ :=
          (goodWalk_edge_mem_S G H Q S hQ_def (pathOf e0) (hpath_good e0 he0J).1 x hxS).2 hx_in0
        have hnb_eq : H'.neighborFinset x = insert y_add ((H.neighborFinset x).erase y_rem) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, 𝒱, 𝓆]
          have hin_iff : inPaths x y ↔ y = y_add ∨ y = y_rem := by
            constructor
            · rintro ⟨e, heJ, heW⟩
              by_cases hee : e = e0
              · subst hee; exact (hiff y).mp heW
              · exact absurd heW (huniq e heJ hee y)
            · intro hy; exact ⟨e0, he0J, (hiff y).mpr hy⟩
          change ((H.Adj x y ∧ ¬ inPaths x y) ∨ (¬ H.Adj x y ∧ inPaths x y)) ↔
            y = y_add ∨ y ≠ y_rem ∧ H.Adj x y
          rw [hin_iff]
          constructor
          · rintro (⟨hH, hni⟩ | ⟨hnH, rfl | rfl⟩)
            · right; exact ⟨fun h => hni (Or.inr h), hH⟩
            · left; rfl
            · exact absurd hH_rem hnH
          · rintro (rfl | ⟨hne, hH⟩)
            · exact Or.inr ⟨hnH_add, Or.inl rfl⟩
            · exact Or.inl ⟨hH, by rintro (rfl | rfl); exact hnH_add hH; exact hne rfl⟩
        have hnot_mem : y_add ∉ (H.neighborFinset x).erase y_rem := fun h =>
          hnH_add ((H.mem_neighborFinset x y_add).mp (𝓂 h))
        have hrem_mem : y_rem ∈ H.neighborFinset x := (H.mem_neighborFinset x y_rem).mpr hH_rem
        rw [← H'.card_neighborFinset_eq_degree (v := x), hnb_eq, 𝒶 hnot_mem, 𝓾 hrem_mem,
          H.card_neighborFinset_eq_degree (v := x), hH_deg x hxS]
        omega
      · push Not at hex
        have hno_in : ∀ y, ¬ inPaths x y := fun y ⟨e, heJ, heW⟩ =>
          (goodWalk_edge_mem_S G H Q S hQ_def (pathOf e) (hpath_good e heJ).1 x hxS).1 (hex e heJ) y heW
        have hnb_eq : H'.neighborFinset x = H.neighborFinset x := by
          ext y; simp only [SimpleGraph.mem_neighborFinset]
          change ((H.Adj x y ∧ ¬ inPaths x y) ∨ (¬ H.Adj x y ∧ inPaths x y)) ↔ H.Adj x y
          simp [hno_in y]
        rw [← H'.card_neighborFinset_eq_degree (v := x), hnb_eq,
          H.card_neighborFinset_eq_degree (v := x), hH_deg x hxS]
    · -- Case x ∈ W (so x ∉ S)
      have hxS : x ∉ S := 𝒲.mp hWS_disj hxW
      have hnoH : ∀ y, ¬ H.Adj x y := fun y h => hxS (hH_supp x y h)
      have hH'_iff : ∀ y, H'.Adj x y ↔ inPaths x y := fun y => by
        change ((H.Adj x y ∧ ¬ inPaths x y) ∨ (¬ H.Adj x y ∧ inPaths x y)) ↔ inPaths x y
        have := hnoH y; tauto
      -- Bijection between J.neighborFinset x and H'.neighborFinset x
      rw [← H'.card_neighborFinset_eq_degree (v := x), ← hJ_deg x hxW,
        ← J.card_neighborFinset_eq_degree (v := x)]
      symm
      let walkEndNb (w : AltWalk L V) : V :=
        if x = wStart w then w.2 ⟨1, by omega⟩ else w.2 ⟨2 * w.1.1, by omega⟩
      let nbOf (z : V) : V := walkEndNb (pathOf s(x, z))
      have hnbOf_mem : ∀ z ∈ J.neighborFinset x, s(x, nbOf z) ∈ wEdges (pathOf s(x, z)) := fun z hz => by
        have heJ : s(x, z) ∈ J.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (J.mem_neighborFinset x z).mp hz
        obtain ⟨hg, hse⟩ := hpath_good s(x, z) heJ
        rw [goodWalk_edge_notMem_S Q H S (pathOf s(x, z)) hg x hxS]
        dsimp only [nbOf, walkEndNb]
        by_cases hst : x = wStart (pathOf s(x, z))
        · rw [if_pos hst]; exact Or.inl ⟨hst, rfl⟩
        · rw [if_neg hst]; right
          have hxe : x ∈ s(wStart (pathOf s(x, z)), wEnd (pathOf s(x, z))) := by rw [hse]; simp
          rcases Sym2.mem_iff.mp hxe with h | h
          · exact absurd h hst
          · exact ⟨h, rfl⟩
      refine 𝒿 (fun z _ => nbOf z) ?_ ?_ ?_
      · intro z hz
        have heJ : s(x, z) ∈ J.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (J.mem_neighborFinset x z).mp hz
        rw [SimpleGraph.mem_neighborFinset, hH'_iff]
        exact ⟨s(x, z), heJ, hnbOf_mem z hz⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        by_contra hne_z
        have he1J : s(x, z₁) ∈ J.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (J.mem_neighborFinset x z₁).mp hz₁
        have he2J : s(x, z₂) ∈ J.edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (J.mem_neighborFinset x z₂).mp hz₂
        have hne_e : s(x, z₁) ≠ s(x, z₂) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne_z h2
          · exact J.loopless.irrefl x (h2 ▸ (J.mem_neighborFinset x z₁).mp hz₁)
        let y : V := nbOf z₁
        have hy1 : s(x, y) ∈ wEdges (pathOf s(x, z₁)) := hnbOf_mem z₁ hz₁
        have hy2 : s(x, y) ∈ wEdges (pathOf s(x, z₂)) := by dsimp only [y]; rw [hEq]; exact hnbOf_mem z₂ hz₂
        obtain ⟨hg1, hse1⟩ := hpath_good s(x, z₁) he1J
        obtain ⟨hg2, hse2⟩ := hpath_good s(x, z₂) he2J
        by_cases hyS : y ∈ S
        · have hy1' : s(y, x) ∈ wEdges (pathOf s(x, z₁)) := by rw [Sym2.eq_swap (a := y) (b := x)]; exact hy1
          have hy2' : s(y, x) ∈ wEdges (pathOf s(x, z₂)) := by rw [Sym2.eq_swap (a := y) (b := x)]; exact hy2
          have hy_in1 : y ∈ wInternals (pathOf s(x, z₁)) := by
            by_contra hni; exact (goodWalk_edge_mem_S G H Q S hQ_def _ hg1 y hyS).1 hni x hy1'
          have hy_in2 : y ∈ wInternals (pathOf s(x, z₂)) := by
            by_contra hni; exact (goodWalk_edge_mem_S G H Q S hQ_def _ hg2 y hyS).1 hni x hy2'
          exact 𝒲.mp (hpath_disj _ he1J _ he2J hne_e) hy_in1 hy_in2
        · -- y ∉ S, so y is the other endpoint of both paths
          have hy_end : ∀ (z : V) (heJ : s(x, z) ∈ J.edgeFinset), s(x, y) ∈ wEdges (pathOf s(x, z)) → y = z := fun z heJ hwe => by
            obtain ⟨hg, hse⟩ := hpath_good s(x, z) heJ
            have hwe' : s(y, x) ∈ wEdges (pathOf s(x, z)) := by rw [Sym2.eq_swap (a := y) (b := x)]; exact hwe
            rcases (goodWalk_edge_adj_G G H Q S hH_le hQ_def _ hg y x hwe').2.2 with hS | hst | hed
            · exact absurd hS hyS
            · have hy_mem : y ∈ s(x, z) := by rw [← hse, hst]; simp
              rcases Sym2.mem_iff.mp hy_mem with hxy | hyz
              · exact absurd hxy (goodWalk_edge_adj_G G H Q S hH_le hQ_def _ hg y x hwe').2.1
              · exact hyz
            · have hy_mem : y ∈ s(x, z) := by rw [← hse, hed]; simp
              rcases Sym2.mem_iff.mp hy_mem with hxy | hyz
              · exact absurd hxy (goodWalk_edge_adj_G G H Q S hH_le hQ_def _ hg y x hwe').2.1
              · exact hyz
          exact hne_z ((hy_end z₁ he1J hy1).symm.trans (hy_end z₂ he2J hy2))
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset, hH'_iff] at hy
        obtain ⟨e, heJ, heW⟩ := hy
        obtain ⟨hg, hse⟩ := hpath_good e heJ
        have hxe : x ∈ e := by
          rcases (goodWalk_edge_notMem_S Q H S (pathOf e) hg x hxS y).mp heW with ⟨hst, _⟩ | ⟨hed, _⟩
          · rw [← hse, hst]; simp
          · rw [← hse, hed]; simp
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heJ
          have hex_z : ∃ z ∈ J.neighborFinset x, s(x, z) = s(a, b) := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact ⟨b, (J.mem_neighborFinset x b).mpr heJ, rfl⟩
            · exact ⟨a, (J.mem_neighborFinset x a).mpr ((J.adj_comm a x).mp heJ), Sym2.eq_swap⟩
          obtain ⟨z, hz, hsz⟩ := hex_z
          refine ⟨z, hz, ?_⟩
          have hnb_eq : nbOf z = walkEndNb (pathOf s(a, b)) := congrArg (fun e => walkEndNb (pathOf e)) hsz
          rw [hnb_eq]
          rcases (goodWalk_edge_notMem_S Q H S (pathOf s(a, b)) hg x hxS y).mp heW with ⟨hst, hy1⟩ | ⟨hed, hy2⟩
          · dsimp only [walkEndNb]; rw [if_pos hst]; exact hy1.symm
          · dsimp only [walkEndNb]
            have hne_se : x ≠ wStart (pathOf s(a, b)) := fun h => by
              have := hg.2 (h.symm.trans hed); have hv := congrArg Fin.val this; dsimp only at hv; omega
            rw [if_neg hne_se]; exact hy2.symm

theorem alon_mubayi_main :
    ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k → ∃ r₀ : ℕ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
        r₀ ≤ r → G.IsRegularOfDegree r →
        ∃ (S : Finset V) (H : SimpleGraph V), H ≤ G ∧
          (∀ v w, H.Adj v w → v ∈ S) ∧
          (∀ v ∈ S, 𝕡 {w : V // H.Adj v w} = k) ∧
          (1 - ε) * (𝒣 V : ℝ) ≤ (S.card : ℝ) := by
  intro ε hε k hk
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨D₀, hD₀_pos, hD₀⟩ := almost_regular_has_k_regular k hk
  let M₀ : ℝ := max 100 (80 * D₀)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) (le_max_left _ _)
  let r₀ : ℕ := max (2 * k + 1) (𝔢 ((M₀ / ε') ^ 2) + 1)
  refine ⟨r₀, ?_⟩
  intro V _ G _ r hr hGreg
  classical
  have hr_2k : 2 * k < r := by
    have : 2 * k + 1 ≤ r := le_trans (le_max_left _ _) hr; omega
  have hr_pos : 0 < r := by omega
  have hM₀_le : M₀ ≤ ε' * 𝒼 (r : ℝ) := by
    have hceil : (M₀ / ε') ^ 2 ≤ (r : ℝ) := by
      have h1 : 𝔢 ((M₀ / ε') ^ 2) ≤ r := le_trans (𝔈 _) (le_trans (le_max_right _ _) hr)
      exact le_trans (𝕟 _) (by exact_mod_cast h1)
    have hsqrt : M₀ / ε' ≤ 𝒼 (r : ℝ) := by
      rw [← 𝖖 (by positivity : 0 ≤ M₀ / ε')]
      exact 𝖘 hceil
    rw [mul_comm]; exact (div_le_iff₀ hε'_pos).mp hsqrt
  have h100_le : (100 : ℝ) ≤ ε' * 𝒼 (r : ℝ) := le_trans (le_max_left _ _) hM₀_le
  have hD₀_le : D₀ ≤ ε' * 𝒼 (r : ℝ) / 80 := by
    have : 80 * D₀ ≤ ε' * 𝒼 (r : ℝ) := le_trans (le_max_right _ _) hM₀_le
    linarith
  -- Choose a k-regular subgraph (S, H) maximizing S.card
  let GoodS : Finset (Finset V) := 𝒝.filter (fun S : Finset V =>
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ S) ∧ ∀ v ∈ S, H.degree v = k)
  have hGoodS_ne : GoodS.Nonempty := by
    refine ⟨∅, 𝒜.mpr ⟨𝒠 _, ⊥, inferInstance, bot_le,
      fun _ _ h => False.elim h, fun _ h => False.elim (𝔵 _ h)⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := 𝓧 GoodS 𝖐 hGoodS_ne
  obtain ⟨H, hdecH, hH_le, hH_supp, hH_deg⟩ := (𝒜.mp hS_mem).2
  have hS_big : (1 - ε) * (𝒣 V : ℝ) ≤ (S.card : ℝ) := by
    by_contra hlt; push Not at hlt
    have hS_lt' : (S.card : ℝ) < (1 - ε') * (𝒣 V : ℝ) := by
      have h1 : (1 - ε) * (𝒣 V : ℝ) ≤ (1 - ε') * (𝒣 V : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (𝒬 _)
      linarith
    let U : Finset V := 𝒝.filter (fun v : V => v ∉ S)
    have hUS_card : U.card + S.card = 𝒣 V := by
      have h1 := 𝖎 (s := (𝒝 : Finset V)) (p := fun v => v ∉ S)
      have h2 : (𝒝.filter (fun v : V => ¬ v ∉ S)).card = S.card := by
        congr 1; ext v; simp
      rw [h2, 𝒻] at h1; exact h1
    have hU_big : ε' * (𝒣 V : ℝ) ≤ (U.card : ℝ) := by
      have : (U.card : ℝ) + (S.card : ℝ) = (𝒣 V : ℝ) := by exact_mod_cast hUS_card
      linarith
    have hU_ne : U.Nonempty := by
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by
        have : (U.card : ℝ) + (S.card : ℝ) = (𝒣 V : ℝ) := by exact_mod_cast hUS_card
        have hVpos : (0 : ℝ) < (𝒣 V : ℝ) := by
          by_contra hle; push Not at hle
          have h0 : 𝒣 V = 0 := 𝕞.mp (by exact_mod_cast hle)
          have hS0 : S.card = 0 := by omega
          rw [h0, hS0] at hS_lt'; simp at hS_lt'
        nlinarith
      exact 𝓌.mp (by exact_mod_cast hUpos)
    let _ : DecidableRel H.Adj := hdecH
    obtain ⟨hL_ge3, hwP_nn, hW_ge, hdeg_le, hrow1, hrow2, hrow3⟩ :=
      sivashankar_good_walks G H S r k hk hr_2k hGreg hH_le hH_supp hH_deg ε' hε'_pos hε'_le1 h100_le hU_big
    let Q : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ ¬ H.Adj u v
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨(G.adj_comm _ _).mp h1, fun h => h2 ((H.adj_comm _ _).mp h)⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
    let L : ℕ := 𝓶 (3 / ε')
    let idx : V ≃ Fin (𝒣 V) := 𝕂 V
    let Pset : Finset (AltWalk L V) :=
      𝒝.filter (fun w => IsGoodWalk Q H S w ∧ idx (wStart w) < idx (wEnd w))
    let wP : AltWalk L V → ℝ := fun w => ((r : ℝ) / (2 * (L : ℝ))) * walkPi r (r - k) k w
    have hL_le : (L : ℝ) ≤ 3 / ε' := 𝔓 (by positivity)
    obtain ⟨X, F, hdecF, pathOf, hX_sub, hX_ne, hF_avg, hF_max, hpath_goodF, hpath_disjF⟩ :=
      sivashankar_random_select Q H S r L hr_pos hL_ge3 ε' hε'_pos hε'_le1 h100_le hL_le
        U rfl hU_ne idx Pset rfl wP hwP_nn hW_ge hdeg_le hrow1 hrow2 hrow3
    let _ : DecidableRel F.Adj := hdecF
    have hF_avg_D₀ : D₀ * (𝒣 X : ℝ) ≤ ∑ v : X, (F.degree v : ℝ) := by
      rw [𝓔]
      exact le_trans (mul_le_mul_of_nonneg_right hD₀_le (𝒬 _)) hF_avg
    have hF_max' : ∀ v : X, (F.degree v : ℝ) ≤ 20 * ((∑ w : X, (F.degree w : ℝ)) / (𝒣 X : ℝ)) := by
      intro v; rw [𝓔]; exact hF_max v
    obtain ⟨Wsub, Jsub, hWsub_ne, hJsub_le, hJsub_supp, hJsub_deg⟩ :=
      hD₀ F hX_ne.to_subtype hF_avg_D₀ hF_max'
    -- Lift (Wsub, Jsub) to (W, J) on V
    let W : Finset V := Wsub.map (𝓫 _)
    have hW_ne : W.Nonempty := hWsub_ne.map
    have hWS_disj : Disjoint W S := by
      rw [𝒲]; intro v hvW hvS
      obtain ⟨u, _, rfl⟩ := 𝓋.mp hvW
      exact (𝒜.mp (hX_sub u.2)).2 hvS
    let J : SimpleGraph V :=
      { Adj := fun a b => ∃ (ha : a ∈ X) (hb : b ∈ X), Jsub.Adj ⟨a, ha⟩ ⟨b, hb⟩
        symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, (Jsub.adj_comm _ _).mp h⟩⟩
        loopless := ⟨fun a ⟨ha, _, h⟩ => Jsub.loopless.irrefl ⟨a, ha⟩ h⟩ }
    let _ : DecidableRel J.Adj := Classical.decRel _
    have hJ_supp : ∀ a b, J.Adj a b → a ∈ W := fun a _ ⟨ha, _, h⟩ =>
      𝓋.mpr ⟨⟨a, ha⟩, hJsub_supp _ _ h, rfl⟩
    have hJ_deg : ∀ v ∈ W, J.degree v = k := fun v hv => by
      obtain ⟨x, hxW, rfl⟩ := 𝓋.mp hv
      have hx_eq : (𝓫 fun x => x ∈ X) x = x.1 := rfl
      rw [hx_eq, ← J.card_neighborFinset_eq_degree (v := x.1), ← hJsub_deg x hxW,
        ← Jsub.card_neighborFinset_eq_degree (v := x)]
      refine 𝒿 (fun y hy => ⟨y, ((J.mem_neighborFinset x.1 y).mp hy).2.1⟩) ?_ ?_ ?_
      · intro y hy
        obtain ⟨_, _, h⟩ := (J.mem_neighborFinset x.1 y).mp hy
        exact (Jsub.mem_neighborFinset x _).mpr h
      · intro y1 _ y2 _ h; exact congrArg Subtype.val h
      · intro y hy
        have hadj := (Jsub.mem_neighborFinset x y).mp hy
        exact ⟨y.1, (J.mem_neighborFinset x.1 y.1).mpr ⟨x.2, y.2, hadj⟩, Subtype.ext rfl⟩
    have hpath_goodJ : ∀ e ∈ J.edgeFinset, IsGoodWalk Q H S (pathOf e) ∧
        s(wStart (pathOf e), wEnd (pathOf e)) = e := fun e he => by
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        obtain ⟨ha, hb, hadj⟩ := he
        exact hpath_goodF ⟨a, ha⟩ ⟨b, hb⟩ (hJsub_le hadj)
    have hpath_disjJ : ∀ e₁ ∈ J.edgeFinset, ∀ e₂ ∈ J.edgeFinset, e₁ ≠ e₂ →
        Disjoint (wInternals (pathOf e₁)) (wInternals (pathOf e₂)) := fun e₁ he1 e₂ he2 hne => by
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1 he2
          obtain ⟨ha1, hb1, h1⟩ := he1
          obtain ⟨ha2, hb2, h2⟩ := he2
          exact hpath_disjF ⟨a₁, ha1⟩ ⟨b₁, hb1⟩ ⟨a₂, ha2⟩ ⟨b₂, hb2⟩ (hJsub_le h1) (hJsub_le h2) hne
    obtain ⟨H', hdecH', hH'_le, hH'_supp, hH'_deg⟩ :=
      augment_regular_subgraph G H Q S W k hk hH_le hH_supp hH_deg (fun _ _ => Iff.rfl) hWS_disj
        J hJ_supp hJ_deg pathOf hpath_goodJ hpath_disjJ
    have hSW_mem : S ∪ W ∈ GoodS := 𝒜.mpr ⟨𝒠 _, H', hdecH', hH'_le, hH'_supp, hH'_deg⟩
    have hle := hS_max (S ∪ W) hSW_mem
    rw [𝓜 hWS_disj.symm] at hle
    have hW_pos : 0 < W.card := hW_ne.card_pos
    omega
  refine ⟨S, H, hH_le, hH_supp, fun v hv => ?_, hS_big⟩
  let _ : DecidableRel H.Adj := hdecH
  rw [← degree_eq_natCard H v]
  exact hH_deg v hv

end OMA.P_opg_nearly_spanning_regular_subgraphs

theorem OMA.solution : OMA.R_opg_nearly_spanning_regular_subgraphs_R1.H2 := by
  intro j hj k hk
  obtain ⟨r0, hr0⟩ := OMA.P_opg_nearly_spanning_regular_subgraphs.alon_mubayi_main
    (1 / (j : ℝ)) (by positivity) k hk
  refine ⟨r0, ?_⟩
  intro V _ G _ r hr hGreg
  obtain ⟨S, H, hH_le, hH_supp, hH_deg, hS_card⟩ := hr0 V G r hr hGreg
  refine ⟨S, H, hH_le, hH_supp, hH_deg, ?_⟩
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hmul : (1 - 1 / (j : ℝ)) * (j : ℝ) = (j : ℝ) - 1 := by
    field_simp
  have hreal : ((j : ℝ) - 1) * (𝒣 V : ℝ) ≤ (j : ℝ) * (S.card : ℝ) := by
    calc ((j : ℝ) - 1) * (𝒣 V : ℝ)
        = ((1 - 1 / (j : ℝ)) * (j : ℝ)) * (𝒣 V : ℝ) := by rw [hmul]
      _ = (j : ℝ) * ((1 - 1 / (j : ℝ)) * (𝒣 V : ℝ)) := by ring
      _ ≤ (j : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_card (le_of_lt hjR)
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [𝓬 (by omega : 1 ≤ j)]
    norm_num
  rw [← 𝔚 (α := ℝ), 𝔕, 𝔕, hcast]
  simpa using hreal
