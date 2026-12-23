import OMAReductions.R_arxiv_2305_11749_R1
open Bool renaming false_eq_true → 𝓮
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_image → 𝒢,mem_univ → 𝒥,mem_union_right → 𝒦,mem_union_left → 𝒩,sum_congr → 𝒬,mem_product → 𝒯,sum_const → 𝒰,sum_le_sum → 𝒱,mem_insert → 𝒲,mem_singleton → 𝒳,mem_union → 𝒴,card_image_of_injective → 𝒵,card_filter → 𝒷,mem_compl → 𝒹,card_eq_sum_ones → 𝒽,disjoint_left → 𝒿,card_union_of_disjoint → 𝓀,mem_sdiff → 𝓁,card_univ → 𝓂,card_insert_of_notMem → 𝓃,card_le_univ → 𝓅,card_le_card → 𝓆,sum_fiberwise_of_maps_to → 𝓇,filter_subset → 𝓉,sum_le_sum_of_subset_of_nonneg → 𝓌,mem_map → 𝓍,eq_of_subset_of_card_le → 𝓐,sum_add_distrib → 𝓒,card_map → 𝓙,card_sdiff_add_card_eq_card → 𝓚,mem_of_mem_erase → 𝓛,mul_sum → 𝓠,sum_const_zero → 𝓡,sum_union → 𝓢,card_union_le → 𝓣,sum_lt_sum_of_nonempty → 𝓥,sum_comm → 𝓦,card_pos → 𝓧,card_bij → 𝓨,filter_congr → 𝓩,card_product → 𝓪,image_image → 𝓬,card_add_card_compl → 𝓭,card_erase_of_mem → 𝓱,ne_of_mem_erase → 𝓴,disjoint_sdiff → 𝓵,disjoint_right → 𝓶,card_singleton → 𝓷,sum_div → 𝓸,union_subset → 𝓹,range → 𝓺,card_empty → 𝓻,sum_mul → 𝓽,sum_ite → 𝓾,le_max' → 𝓿,insert_erase → 𝔄,card_eq_zero → 𝔅,sum_mul_sum → 𝔇,image_congr → 𝔈,filter_true → 𝔉,inter_univ → 𝔎,card_sdiff → 𝔏,sum_image → 𝔑,mem_range → 𝔒,mem_inter → 𝔓,max'_mem → 𝔔,univ_nonempty → 𝔡,univ_inter → 𝔢,union_sdiff_of_subset → 𝔣,sum_sub_distrib → 𝔤,sum_product' → 𝔥,sum_product → 𝔦,sum_nonneg → 𝔧,sum_mul_sq_le_sq_mul_sq → 𝔨,sum_le_univ_sum_of_nonneg → 𝔩,sum_filter → 𝔪,sum_empty → 𝔫,sum_boole → 𝔬,subset_univ → 𝔭,sdiff_subset → 𝔮,nonempty_range_iff → 𝔯,mem_biUnion → 𝔰,max'_le → 𝔱,inter_subset_right → 𝔲,filter_mem_eq_inter → 𝔳,filter_false → 𝔴,card_range → 𝔵,card_filter_le → 𝔶,card_biUnion_le → 𝔷
open Fintype renaming card → 𝒪,card_fin → 𝒻,card_pos → 𝓏,sum_prod_type → 𝓓,card_fun → 𝓔,card_coe → 𝓖,card_prod → 𝓜,sum_prod_type' → 𝓳
open Function renaming comp_apply → 𝒾,Injective → 𝓫,comp_assoc → 𝔁
open Nat renaming cast_pos → 𝒶,cast_nonneg → 𝒸,cast_le → 𝓈,succ_le_of_lt → 𝓊,ceil → 𝓋,mul_le_mul_right → 𝓎,mul_le_mul_left → 𝓑,succ_pos → 𝓗,cast_sum → 𝓘,sub_add_cancel → 𝓯,pos_of_ne_zero → 𝓰,le_ceil → 𝓲,cast_mul → 𝓼,cast_zero → 𝔀,strong_induction_on → 𝔂,cast_pow → 𝔃,add_lt_add_right → 𝔊,add_le_add_right → 𝔍,add_lt_add_left → 𝔐,lt_succ_of_lt → 𝔖,le_add_right → 𝔗,floor_le → 𝔘,cast_sub → 𝔙,cast_one → 𝔚,cast_add → 𝔛,zero_le → 𝔜,mul_one → 𝔞,floor → 𝔟


-- Credit: @dynamicwebpaige
-- Complete self-contained proof of OMA.R_arxiv_2305_11749_R1.H2
-- (quarter-density reduced 3-graph embedding for the six-color layered palette):
-- Part 1 (Core): finite hypergraph Ramsey, reversal symmetry, AM-GM forward/backward
--   squared-degree dichotomy, and 4-uniform Ramsey upgrade to supersaturated forward K_4^(3)-.
-- Part 2 (Mantel): iterative independent-set-growth proof of the supersaturated
--   multipartite squared-degree Mantel theorem.
-- Part 3 (Embedding): embedding every FitsSixColors 3-graph into any reduced 3-graph with
--   supersaturated forward K_4^(3)- via interval cloning and adjacent vertex merging.

namespace QuarterDensityH2.Core

open OMA.S_arxiv_2305_11749

/-!
### Section 1: Finite hypergraph Ramsey theorem (arbitrary uniformity k)
-/

lemma ramsey_fin_sub_card {n a : ℕ} (ha : a ≤ n) :
    (𝒜.filter           (fun x : Fin n => x.val < a)).card = a := by
  have hbij : 𝒜.filter           (fun x : Fin n => x.val < a) =
      𝒜.map           ⟨fun i : Fin a => ⟨i.val, lt_of_lt_of_le i.isLt ha⟩,
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext x
    simp only [𝒞                , 𝒥              , true_and, 𝓍             ]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hbij, 𝓙              , 𝓂               , 𝒻               ]

lemma map_preimage_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) {U : Finset α} {s : Finset β} (hs : s ⊆ U.map f) :
    ∃ s' : Finset α, s' ⊆ U ∧ s'.card = s.card ∧ s'.map f = s := by
  let s' : Finset α := U.filter (fun x => f x ∈ s)
  have hsub : s' ⊆ U := 𝓉                    _ _
  have hmap : s'.map f = s := by
    ext y
    simp only [𝓍             , 𝒞                , s']
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
      exact hfx
    · intro hy
      rcases 𝓍.mp              (hs hy) with ⟨x, hxU, rfl⟩
      exact ⟨x, ⟨hxU, hy⟩, rfl⟩
  refine ⟨s', hsub, ?_, hmap⟩
  rw [← 𝓙               f, hmap]

theorem ramsey_hypergraph :
    ∀ (k a b : ℕ), ∃ N : ℕ, ∀ c : Finset (Fin N) → Bool,
      (∃ S : Finset (Fin N), S.card = a ∧ ∀ s ⊆ S, s.card = k → c s = true) ∨
      (∃ S : Finset (Fin N), S.card = b ∧ ∀ s ⊆ S, s.card = k → c s = false) := by
  intro k
  induction k with
  | zero =>
    intro a b
    refine ⟨max a b, fun c => ?_⟩
    cases hc : c ∅
    · right
      refine ⟨𝒜.filter           (fun x : Fin (max a b) => x.val < b),
        ramsey_fin_sub_card (le_max_right a b), ?_⟩
      intro s _ hs
      rw [𝔅.mp                   hs, hc]
    · left
      refine ⟨𝒜.filter           (fun x : Fin (max a b) => x.val < a),
        ramsey_fin_sub_card (le_max_left a b), ?_⟩
      intro s _ hs
      rw [𝔅.mp                   hs, hc]
  | succ k ihk =>
    intro a b
    suffices h : ∀ m a b : ℕ, a + b = m →
        ∃ N : ℕ, ∀ c : Finset (Fin N) → Bool,
          (∃ S : Finset (Fin N), S.card = a ∧ ∀ s ⊆ S, s.card = k + 1 → c s = true) ∨
          (∃ S : Finset (Fin N), S.card = b ∧ ∀ s ⊆ S, s.card = k + 1 → c s = false) by
      exact h (a + b) a b rfl
    intro m
    induction m using 𝔂                       with
    | h m ihm =>
      intro a b hab
      by_cases ha : a < k + 1
      · refine ⟨a, fun c => Or.inl ⟨𝒜          , by simp, ?_⟩⟩
        intro s _ hs
        have hle : s.card ≤ a := by simpa using 𝓅                   s
        omega
      by_cases hb : b < k + 1
      · refine ⟨b, fun c => Or.inr ⟨𝒜          , by simp, ?_⟩⟩
        intro s _ hs
        have hle : s.card ≤ b := by simpa using 𝓅                   s
        omega
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      obtain ⟨N₁, hN₁⟩ := ihm (a - 1 + b) (by omega) (a - 1) b rfl
      obtain ⟨N₂, hN₂⟩ := ihm (a + (b - 1)) (by omega) a (b - 1) rfl
      obtain ⟨M, hM⟩ := ihk N₁ N₂
      refine ⟨M + 1, fun c => ?_⟩
      let succE : Fin M ↪ Fin (M + 1) := ⟨Fin.succ, Fin.succ_injective M⟩
      let c' : Finset (Fin M) → Bool := fun s => c (insert 0 (s.map succE))
      rcases hM c' with ⟨T, hTcard, hTmono⟩ | ⟨T, hTcard, hTmono⟩
      · let o : Fin N₁ ≃o T := T.orderIsoOfFin hTcard
        let f : Fin N₁ ↪ Fin M := ⟨fun i => (o i).val,
          fun i j h => o.injective (Subtype.ext h)⟩
        let g : Fin N₁ ↪ Fin (M + 1) := f.trans succE
        have hg_ne0 : ∀ x : Fin N₁, g x ≠ 0 := fun x => Fin.succ_ne_zero _
        let cT : Finset (Fin N₁) → Bool := fun s => c (s.map g)
        rcases hN₁ cT with ⟨U, hUcard, hUmono⟩ | ⟨U, hUcard, hUmono⟩
        · left
          refine ⟨insert 0 (U.map g), ?_, ?_⟩
          · have hnot0 : (0 : Fin (M + 1)) ∉ U.map g := by
              simp only [𝓍             ]
              rintro ⟨x, _, hx⟩
              exact hg_ne0 x hx
            rw [𝓃                            hnot0, 𝓙              , hUcard]
            omega
          · intro s hs hscard
            by_cases h0 : (0 : Fin (M + 1)) ∈ s
            · have hs_erase : s.erase 0 ⊆ U.map g := by
                intro y hy
                have hne : y ≠ 0 := 𝓴                      hy
                have hmem := hs (𝓛                       hy)
                rcases 𝒲.mp                 hmem with rfl | hmem'
                · exact False.elim (hne rfl)
                · exact hmem'
              have hs_subT : s.erase 0 ⊆ T.map succE := by
                intro y hy
                rcases 𝓍.mp              (hs_erase hy) with ⟨x, _, rfl⟩
                exact 𝓍.mpr              ⟨f x, (o x).2, rfl⟩
              obtain ⟨s', hs'T, hs'card, hs'map⟩ := map_preimage_subset succE hs_subT
              have hcard_k : s'.card = k := by
                have he := 𝓱                        h0
                omega
              have hs_eq : s = insert 0 (s'.map succE) := by
                rw [hs'map, 𝔄                   h0]
              rw [hs_eq]
              exact hTmono s' hs'T hcard_k
            · have hs_sub : s ⊆ U.map g := by
                intro y hy
                rcases 𝒲.mp                 (hs hy) with rfl | hy'
                · exact False.elim (h0 hy)
                · exact hy'
              obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs_sub
              rw [← hs'map]
              exact hUmono s' hs'U (by omega)
        · right
          refine ⟨U.map g, by rw [𝓙              , hUcard], ?_⟩
          intro s hs hscard
          obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs
          rw [← hs'map]
          exact hUmono s' hs'U (by omega)
      · let o : Fin N₂ ≃o T := T.orderIsoOfFin hTcard
        let f : Fin N₂ ↪ Fin M := ⟨fun i => (o i).val,
          fun i j h => o.injective (Subtype.ext h)⟩
        let g : Fin N₂ ↪ Fin (M + 1) := f.trans succE
        have hg_ne0 : ∀ x : Fin N₂, g x ≠ 0 := fun x => Fin.succ_ne_zero _
        let cT : Finset (Fin N₂) → Bool := fun s => c (s.map g)
        rcases hN₂ cT with ⟨U, hUcard, hUmono⟩ | ⟨U, hUcard, hUmono⟩
        · left
          refine ⟨U.map g, by rw [𝓙              , hUcard], ?_⟩
          intro s hs hscard
          obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs
          rw [← hs'map]
          exact hUmono s' hs'U (by omega)
        · right
          refine ⟨insert 0 (U.map g), ?_, ?_⟩
          · have hnot0 : (0 : Fin (M + 1)) ∉ U.map g := by
              simp only [𝓍             ]
              rintro ⟨x, _, hx⟩
              exact hg_ne0 x hx
            rw [𝓃                            hnot0, 𝓙              , hUcard]
            omega
          · intro s hs hscard
            by_cases h0 : (0 : Fin (M + 1)) ∈ s
            · have hs_erase : s.erase 0 ⊆ U.map g := by
                intro y hy
                have hne : y ≠ 0 := 𝓴                      hy
                have hmem := hs (𝓛                       hy)
                rcases 𝒲.mp                 hmem with rfl | hmem'
                · exact False.elim (hne rfl)
                · exact hmem'
              have hs_subT : s.erase 0 ⊆ T.map succE := by
                intro y hy
                rcases 𝓍.mp              (hs_erase hy) with ⟨x, _, rfl⟩
                exact 𝓍.mpr              ⟨f x, (o x).2, rfl⟩
              obtain ⟨s', hs'T, hs'card, hs'map⟩ := map_preimage_subset succE hs_subT
              have hcard_k : s'.card = k := by
                have he := 𝓱                        h0
                omega
              have hs_eq : s = insert 0 (s'.map succE) := by
                rw [hs'map, 𝔄                   h0]
              rw [hs_eq]
              exact hTmono s' hs'T hcard_k
            · have hs_sub : s ⊆ U.map g := by
                intro y hy
                rcases 𝒲.mp                 (hs hy) with rfl | hy'
                · exact False.elim (h0 hy)
                · exact hy'
              obtain ⟨s', hs'U, hs'card, hs'map⟩ := map_preimage_subset g hs_sub
              rw [← hs'map]
              exact hUmono s' hs'U (by omega)

lemma card_triple_fin {n : ℕ} {i j k : Fin n} (h1 : i < j) (h2 : j < k) :
    ({i, j, k} : Finset (Fin n)).card = 3 := by
  have hij : i ≠ j := ne_of_lt h1
  have hik : i ≠ k := ne_of_lt (lt_trans h1 h2)
  have hjk : j ≠ k := ne_of_lt h2
  rw [𝓃                            (by simp [hij, hik]),
      𝓃                            (by simp [hjk]),
      𝓷                    ]

lemma card_quad_fin {n : ℕ} {i j k l : Fin n} (h1 : i < j) (h2 : j < k) (h3 : k < l) :
    ({i, j, k, l} : Finset (Fin n)).card = 4 := by
  have hij : i ≠ j := ne_of_lt h1
  have hik : i ≠ k := ne_of_lt (lt_trans h1 h2)
  have hil : i ≠ l := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
  have hjk : j ≠ k := ne_of_lt h2
  have hjl : j ≠ l := ne_of_lt (lt_trans h2 h3)
  have hkl : k ≠ l := ne_of_lt h3
  rw [𝓃                            (by simp [hij, hik, hil]),
      𝓃                            (by simp [hjk, hjl]),
      𝓃                            (by simp [hkl]),
      𝓷                    ]

lemma sorted_triple_eq {n : ℕ} {a b c x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (heq : ({a, b, c} : Finset (Fin n)) = {x, y, z}) :
    a = x ∧ b = y ∧ c = z := by
  have ha : a ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hx : x ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ by simp
  have hz : z ∈ ({a, b, c} : Finset (Fin n)) := heq.symm ▸ by simp
  simp only [𝒲                , 𝒳                   ] at ha hb hc hx hz
  have hac : a < c := lt_trans hab hbc
  have hxz : x < z := lt_trans hxy hyz
  have hax : a = x := le_antisymm
    (by
      rcases hx with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab
      · exact le_of_lt hac)
    (by
      rcases ha with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hxy
      · exact le_of_lt hxz)
  have hcz : c = z := le_antisymm
    (by
      rcases hc with rfl | rfl | rfl
      · exact le_of_lt hxz
      · exact le_of_lt hyz
      · exact le_rfl)
    (by
      rcases hz with rfl | rfl | rfl
      · exact le_of_lt hac
      · exact le_of_lt hbc
      · exact le_rfl)
  have hby : b = y := by
    rcases hb with rfl | rfl | rfl
    · exfalso; rw [hax] at hab; exact lt_irrefl _ hab
    · rfl
    · exfalso; rw [hcz] at hbc; exact lt_irrefl _ hbc
  exact ⟨hax, hby, hcz⟩

lemma sorted_quad_eq {n : ℕ} {a b c d w x y z : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hwx : w < x) (hxy : x < y) (hyz : y < z)
    (heq : ({a, b, c, d} : Finset (Fin n)) = {w, x, y, z}) :
    a = w ∧ b = x ∧ c = y ∧ d = z := by
  have ha : a ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hb : b ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hc : c ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hd : d ∈ ({w, x, y, z} : Finset (Fin n)) := heq ▸ by simp
  have hw : w ∈ ({a, b, c, d} : Finset (Fin n)) := heq.symm ▸ by simp
  have hx : x ∈ ({a, b, c, d} : Finset (Fin n)) := heq.symm ▸ by simp
  have hz : z ∈ ({a, b, c, d} : Finset (Fin n)) := heq.symm ▸ by simp
  simp only [𝒲                , 𝒳                   ] at ha hb hc hd hw hx hz
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have hwy : w < y := lt_trans hwx hxy
  have hwz : w < z := lt_trans hwy hyz
  have hxz : x < z := lt_trans hxy hyz
  have haw : a = w := le_antisymm
    (by
      rcases hw with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hab
      · exact le_of_lt hac
      · exact le_of_lt had)
    (by
      rcases ha with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hwx
      · exact le_of_lt hwy
      · exact le_of_lt hwz)
  have hdz : d = z := le_antisymm
    (by
      rcases hd with rfl | rfl | rfl | rfl
      · exact le_of_lt hwz
      · exact le_of_lt hxz
      · exact le_of_lt hyz
      · exact le_rfl)
    (by
      rcases hz with rfl | rfl | rfl | rfl
      · exact le_of_lt had
      · exact le_of_lt hbd
      · exact le_of_lt hcd
      · exact le_rfl)
  have hbx : b = x := le_antisymm
    (by rcases hx with rfl | rfl | rfl | rfl
        · exfalso; rw [haw] at hwx; exact lt_irrefl _ hwx
        · exact le_rfl
        · exact le_of_lt hbc
        · exfalso; rw [hdz] at hxz; exact lt_irrefl _ hxz)
    (by rcases hb with rfl | rfl | rfl | rfl
        · exfalso; rw [haw] at hab; exact lt_irrefl _ hab
        · exact le_rfl
        · exact le_of_lt hxy
        · exact le_of_lt hxz)
  have hcy : c = y := by
    rcases hc with rfl | rfl | rfl | rfl
    · exfalso; rw [haw] at hac; exact lt_irrefl _ hac
    · exfalso; rw [hbx] at hbc; exact lt_irrefl _ hbc
    · rfl
    · exfalso; rw [hdz] at hcd; exact lt_irrefl _ hcd
  exact ⟨haw, hbx, hcy, hdz⟩

lemma ramsey_ordered_triples (a b : ℕ) :
    ∃ N : ℕ, ∀ P : Fin N → Fin N → Fin N → Prop,
      (∃ φ : Fin a → Fin N, StrictMono φ ∧
        ∀ i j k : Fin a, i < j → j < k → P (φ i) (φ j) (φ k)) ∨
      (∃ φ : Fin b → Fin N, StrictMono φ ∧
        ∀ i j k : Fin b, i < j → j < k → ¬ P (φ i) (φ j) (φ k)) := by
  obtain ⟨N, hN⟩ := ramsey_hypergraph 3 a b
  refine ⟨N, fun P => ?_⟩
  classical
  let c : Finset (Fin N) → Bool := fun s =>
    if hs : s.card = 3 then
      let o : Fin 3 ≃o s := s.orderIsoOfFin hs
      decide (P (o 0).val (o 1).val (o 2).val)
    else false
  have hc_eval : ∀ x y z : Fin N, x < y → y < z →
      c {x, y, z} = decide (P x y z) := by
    intro x y z hxy hyz
    have hcard : ({x, y, z} : Finset (Fin N)).card = 3 := card_triple_fin hxy hyz
    dsimp only [c]
    rw [dif_pos hcard]
    let o := ({x, y, z} : Finset (Fin N)).orderIsoOfFin hcard
    have h01 : (o 0).val < (o 1).val := o.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : (o 1).val < (o 2).val := o.strictMono (by decide : (1 : Fin 3) < 2)
    have hset : ({(o 0).val, (o 1).val, (o 2).val} : Finset (Fin N)) = {x, y, z} := by
      apply 𝓐                             
      · intro w hw
        simp only [𝒲                , 𝒳                   ] at hw
        rcases hw with rfl | rfl | rfl
        · exact (o 0).2
        · exact (o 1).2
        · exact (o 2).2
      · rw [hcard, card_triple_fin h01 h12]
    obtain ⟨h0eq, h1eq, h2eq⟩ := sorted_triple_eq h01 h12 hxy hyz hset
    change decide (P (o 0).val (o 1).val (o 2).val) = decide (P x y z)
    rw [h0eq, h1eq, h2eq]
  rcases hN c with ⟨S, hScard, hSmono⟩ | ⟨S, hScard, hSmono⟩
  · left
    let o : Fin a ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k hij hjk
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have hsub : ({(o i).val, (o j).val, (o k).val} : Finset (Fin N)) ⊆ S := by
      intro w hw
      simp only [𝒲                , 𝒳                   ] at hw
      rcases hw with rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
    have ht := hSmono _ hsub (card_triple_fin h1 h2)
    rw [hc_eval _ _ _ h1 h2] at ht
    exact of_decide_eq_true ht
  · right
    let o : Fin b ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k hij hjk
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have hsub : ({(o i).val, (o j).val, (o k).val} : Finset (Fin N)) ⊆ S := by
      intro w hw
      simp only [𝒲                , 𝒳                   ] at hw
      rcases hw with rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
    have hf := hSmono _ hsub (card_triple_fin h1 h2)
    rw [hc_eval _ _ _ h1 h2] at hf
    exact of_decide_eq_false hf

lemma ramsey_ordered_quads (a b : ℕ) :
    ∃ N : ℕ, ∀ P : Fin N → Fin N → Fin N → Fin N → Prop,
      (∃ φ : Fin a → Fin N, StrictMono φ ∧
        ∀ i j k l : Fin a, i < j → j < k → k < l → P (φ i) (φ j) (φ k) (φ l)) ∨
      (∃ φ : Fin b → Fin N, StrictMono φ ∧
        ∀ i j k l : Fin b, i < j → j < k → k < l → ¬ P (φ i) (φ j) (φ k) (φ l)) := by
  obtain ⟨N, hN⟩ := ramsey_hypergraph 4 a b
  refine ⟨N, fun P => ?_⟩
  classical
  let c : Finset (Fin N) → Bool := fun s =>
    if hs : s.card = 4 then
      let o : Fin 4 ≃o s := s.orderIsoOfFin hs
      decide (P (o 0).val (o 1).val (o 2).val (o 3).val)
    else false
  have hc_eval : ∀ w x y z : Fin N, w < x → x < y → y < z →
      c {w, x, y, z} = decide (P w x y z) := by
    intro w x y z hwx hxy hyz
    have hcard : ({w, x, y, z} : Finset (Fin N)).card = 4 := card_quad_fin hwx hxy hyz
    dsimp only [c]
    rw [dif_pos hcard]
    let o := ({w, x, y, z} : Finset (Fin N)).orderIsoOfFin hcard
    have h01 : (o 0).val < (o 1).val := o.strictMono (by decide : (0 : Fin 4) < 1)
    have h12 : (o 1).val < (o 2).val := o.strictMono (by decide : (1 : Fin 4) < 2)
    have h23 : (o 2).val < (o 3).val := o.strictMono (by decide : (2 : Fin 4) < 3)
    have hset : ({(o 0).val, (o 1).val, (o 2).val, (o 3).val} : Finset (Fin N)) = {w, x, y, z} := by
      apply 𝓐                             
      · intro u hu
        simp only [𝒲                , 𝒳                   ] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact (o 0).2
        · exact (o 1).2
        · exact (o 2).2
        · exact (o 3).2
      · rw [hcard, card_quad_fin h01 h12 h23]
    obtain ⟨h0eq, h1eq, h2eq, h3eq⟩ := sorted_quad_eq h01 h12 h23 hwx hxy hyz hset
    change decide (P (o 0).val (o 1).val (o 2).val (o 3).val) = decide (P w x y z)
    rw [h0eq, h1eq, h2eq, h3eq]
  rcases hN c with ⟨S, hScard, hSmono⟩ | ⟨S, hScard, hSmono⟩
  · left
    let o : Fin a ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k l hij hjk hkl
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have h3 : (o k).val < (o l).val := o.strictMono hkl
    have hsub : ({(o i).val, (o j).val, (o k).val, (o l).val} : Finset (Fin N)) ⊆ S := by
      intro u hu
      simp only [𝒲                , 𝒳                   ] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
      · exact (o l).2
    have ht := hSmono _ hsub (card_quad_fin h1 h2 h3)
    rw [hc_eval _ _ _ _ h1 h2 h3] at ht
    exact of_decide_eq_true ht
  · right
    let o : Fin b ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro i j k l hij hjk hkl
    have h1 : (o i).val < (o j).val := o.strictMono hij
    have h2 : (o j).val < (o k).val := o.strictMono hjk
    have h3 : (o k).val < (o l).val := o.strictMono hkl
    have hsub : ({(o i).val, (o j).val, (o k).val, (o l).val} : Finset (Fin N)) ⊆ S := by
      intro u hu
      simp only [𝒲                , 𝒳                   ] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact (o i).2
      · exact (o j).2
      · exact (o k).2
      · exact (o l).2
    have hf := hSmono _ hsub (card_quad_fin h1 h2 h3)
    rw [hc_eval _ _ _ _ h1 h2 h3] at hf
    exact of_decide_eq_false hf

/-!
### Section 2: Reversal symmetry and AM-GM forward/backward dichotomy
-/

lemma embed_of_sub_embed {m M N t : ℕ} {F : Edges m}
    {A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t)}
    {ψ : Fin M → Fin N} (hψ : StrictMono ψ)
    (hemb : ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin M) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c i j, c j k, c i k) ∈ A (ψ (φ i)) (ψ (φ j)) (ψ (φ k))) :
    ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k) := by
  rcases hemb with ⟨e, φ, c, hφ, hmem⟩
  exact ⟨e, fun i => ψ (φ i), c, hψ.comp hφ, hmem⟩

lemma embed_of_rev_embed {m M N t : ℕ} {F : Edges m}
    {A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t)}
    {ψ : Fin M → Fin N} (hψ : StrictMono ψ)
    (hemb : ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin M) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c j k, c i j, c i k) ∈ A (ψ (φ k).rev) (ψ (φ j).rev) (ψ (φ i).rev)) :
    ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
      StrictMono φ ∧
      ∀ i j k : Fin m, i < j → j < k →
        ({e i, e j, e k} : Finset (Fin m)) ∈ F →
        (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k) := by
  rcases hemb with ⟨e, φ, c, hφ, hmem⟩
  let e' : Fin m ≃ Fin m := Fin.revPerm.trans e
  let φ' : Fin m → Fin N := fun i => ψ (φ i.rev).rev
  let c' : Fin m → Fin m → Fin t := fun i j => c j.rev i.rev
  have hφ' : StrictMono φ' := by
    intro i j hij
    apply hψ
    exact Fin.rev_lt_rev.mpr (hφ (Fin.rev_lt_rev.mpr hij))
  refine ⟨e', φ', c', hφ', ?_⟩
  intro i j k hij hjk hF
  have hk'j' : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
  have hj'i' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hF' : ({e k.rev, e j.rev, e i.rev} : Finset (Fin m)) ∈ F := by
    have hset : ({e k.rev, e j.rev, e i.rev} : Finset (Fin m)) = {e' i, e' j, e' k} := by
      ext x
      simp only [e', Equiv.trans_apply, Fin.revPerm_apply, 𝒲                , 𝒳                   ]
      tauto
    rw [hset]
    exact hF
  have h := hmem k.rev j.rev i.rev hk'j' hj'i' hF'
  simpa [φ', c'] using h

lemma triple_amgm_dichotomy {t : ℕ}
    (S : Finset (Fin t × Fin t × Fin t)) {d η : ℝ} (hη : 0 < η)
    (hS : (d + 2 * η) * (t : ℝ) ^ 3 ≤ (S.card : ℝ)) :
    d * (t : ℝ) ^ 3 ≤
      ∑ γ : Fin t, (((𝒜.filter           (fun α : Fin t =>
        η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ S)).card : ℝ))).card : ℝ) ^ 2) ∨
    d * (t : ℝ) ^ 3 ≤
      ∑ γ : Fin t, (((𝒜.filter           (fun β : Fin t =>
        η * (t : ℝ) ≤ ((𝒜.filter           (fun α : Fin t => (α, β, γ) ∈ S)).card : ℝ))).card : ℝ) ^ 2) := by
  let P1 : Fin t → Finset (Fin t) := fun γ =>
    𝒜.filter           (fun α : Fin t =>
      η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ S)).card : ℝ))
  let P2 : Fin t → Finset (Fin t) := fun γ =>
    𝒜.filter           (fun β : Fin t =>
      η * (t : ℝ) ≤ ((𝒜.filter           (fun α : Fin t => (α, β, γ) ∈ S)).card : ℝ))
  have hslice : ∀ γ : Fin t,
      (((𝒜           ×ˢ 𝒜          ).filter (fun p : Fin t × Fin t => (p.1, p.2, γ) ∈ S)).card : ℝ) ≤
      ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) + 2 * η * (t : ℝ) ^ 2 := by
    intro γ
    let E := (𝒜           ×ˢ 𝒜          ).filter (fun p : Fin t × Fin t => (p.1, p.2, γ) ∈ S)
    let E0 := E.filter (fun p => p.1 ∈ P1 γ ∧ p.2 ∈ P2 γ)
    let E1 := E.filter (fun p => p.1 ∉ P1 γ)
    let E2 := E.filter (fun p => p.2 ∉ P2 γ)
    have hcov : E ⊆ E0 ∪ (E1 ∪ E2) := by
      intro p hp
      simp only [𝒴               , E0, E1, E2, 𝒞                ]
      by_cases h1 : p.1 ∈ P1 γ
      · by_cases h2 : p.2 ∈ P2 γ
        · exact Or.inl ⟨hp, h1, h2⟩
        · exact Or.inr (Or.inr ⟨hp, h2⟩)
      · exact Or.inr (Or.inl ⟨hp, h1⟩)
    have hEcard : E.card ≤ E0.card + E1.card + E2.card := by
      calc E.card ≤ (E0 ∪ (E1 ∪ E2)).card := 𝓆                   hcov
        _ ≤ E0.card + (E1 ∪ E2).card := 𝓣                    _ _
        _ ≤ E0.card + (E1.card + E2.card) := Nat.add_le_add_left (𝓣                    _ _) _
        _ = E0.card + E1.card + E2.card := by omega
    have hE0 : E0.card ≤ (P1 γ).card * (P2 γ).card := by
      have hsub : E0 ⊆ P1 γ ×ˢ P2 γ := by
        intro p hp
        simp only [E0, 𝒞                , 𝒯                 ] at hp ⊢
        exact hp.2
      calc E0.card ≤ (P1 γ ×ˢ P2 γ).card := 𝓆                   hsub
        _ = (P1 γ).card * (P2 γ).card := 𝓪                   _ _
    have hE1 : (E1.card : ℝ) ≤ η * (t : ℝ) ^ 2 := by
      have hfib : E1.card = ∑ α ∈ 𝒜.filter           (fun α : Fin t => α ∉ P1 γ),
          (𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ S)).card := by
        rw [𝒽                      , ← 𝓇                               (t := 𝒜.filter           (fun α : Fin t => α ∉ P1 γ)) (g := Prod.fst)]
        · apply 𝒬                rfl
          intro α hα
          simp only [𝒞                , 𝒥              , true_and] at hα
          rw [← 𝒽                      ]
          apply 𝓨               (fun p _ => p.2)
          · intro p hp
            simp only [E1, E, 𝒞                , 𝒯                 , 𝒥              , true_and] at hp ⊢
            rw [← hp.2]
            exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [𝒞                ] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
          · intro β hβ
            simp only [𝒞                , 𝒥              , true_and] at hβ
            refine ⟨(α, β), ?_, rfl⟩
            simp [E1, E, hβ, hα]
        · intro p hp
          simp only [E1, 𝒞                , 𝒥              , true_and] at hp ⊢
          exact hp.2
      rw [hfib, 𝓘           ]
      calc ∑ α ∈ 𝒜.filter           (fun α : Fin t => α ∉ P1 γ),
              ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ S)).card : ℝ)
          ≤ ∑ _α ∈ 𝒜.filter           (fun α : Fin t => α ∉ P1 γ), η * (t : ℝ) := by
            apply 𝒱                
            intro α hα
            simp only [P1, 𝒞                , 𝒥              , true_and, not_le] at hα
            exact le_of_lt hα
        _ = ((𝒜.filter           (fun α : Fin t => α ∉ P1 γ)).card : ℝ) * (η * (t : ℝ)) := by
            rw [𝒰               , nsmul_eq_mul]
        _ ≤ (t : ℝ) * (η * (t : ℝ)) := by
            have hle : ((𝒜.filter           (fun α : Fin t => α ∉ P1 γ)).card : ℝ) ≤ (t : ℝ) := by
              have h1 : (𝒜.filter           (fun α : Fin t => α ∉ P1 γ)).card ≤ 𝒪            (Fin t) :=
                𝓅                   _
              simpa using (𝓈           (α := ℝ)).mpr h1
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg hη.le (𝒸               t))
        _ = η * (t : ℝ) ^ 2 := by ring
    have hE2 : (E2.card : ℝ) ≤ η * (t : ℝ) ^ 2 := by
      have hfib : E2.card = ∑ β ∈ 𝒜.filter           (fun β : Fin t => β ∉ P2 γ),
          (𝒜.filter           (fun α : Fin t => (α, β, γ) ∈ S)).card := by
        rw [𝒽                      , ← 𝓇                               (t := 𝒜.filter           (fun β : Fin t => β ∉ P2 γ)) (g := Prod.snd)]
        · apply 𝒬                rfl
          intro β hβ
          simp only [𝒞                , 𝒥              , true_and] at hβ
          rw [← 𝒽                      ]
          apply 𝓨               (fun p _ => p.1)
          · intro p hp
            simp only [E2, E, 𝒞                , 𝒯                 , 𝒥              , true_and] at hp ⊢
            rw [← hp.2]
            exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [𝒞                ] at hp₁ hp₂
            exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
          · intro α hα
            simp only [𝒞                , 𝒥              , true_and] at hα
            refine ⟨(α, β), ?_, rfl⟩
            simp [E2, E, hα, hβ]
        · intro p hp
          simp only [E2, 𝒞                , 𝒥              , true_and] at hp ⊢
          exact hp.2
      rw [hfib, 𝓘           ]
      calc ∑ β ∈ 𝒜.filter           (fun β : Fin t => β ∉ P2 γ),
              ((𝒜.filter           (fun α : Fin t => (α, β, γ) ∈ S)).card : ℝ)
          ≤ ∑ _β ∈ 𝒜.filter           (fun β : Fin t => β ∉ P2 γ), η * (t : ℝ) := by
            apply 𝒱                
            intro β hβ
            simp only [P2, 𝒞                , 𝒥              , true_and, not_le] at hβ
            exact le_of_lt hβ
        _ = ((𝒜.filter           (fun β : Fin t => β ∉ P2 γ)).card : ℝ) * (η * (t : ℝ)) := by
            rw [𝒰               , nsmul_eq_mul]
        _ ≤ (t : ℝ) * (η * (t : ℝ)) := by
            have hle : ((𝒜.filter           (fun β : Fin t => β ∉ P2 γ)).card : ℝ) ≤ (t : ℝ) := by
              have h1 : (𝒜.filter           (fun β : Fin t => β ∉ P2 γ)).card ≤ 𝒪            (Fin t) :=
                𝓅                   _
              simpa using (𝓈           (α := ℝ)).mpr h1
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg hη.le (𝒸               t))
        _ = η * (t : ℝ) ^ 2 := by ring
    have hE0r : (E0.card : ℝ) ≤ ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) := by
      exact_mod_cast hE0
    have hEcardr : (E.card : ℝ) ≤ (E0.card : ℝ) + (E1.card : ℝ) + (E2.card : ℝ) := by
      exact_mod_cast hEcard
    linarith
  have hSsum : S.card = ∑ γ : Fin t,
      ((𝒜           ×ˢ 𝒜          ).filter (fun p : Fin t × Fin t => (p.1, p.2, γ) ∈ S)).card := by
    rw [𝒽                      , ← 𝓇                               (t := 𝒜          ) (g := fun p : Fin t × Fin t × Fin t => p.2.2)]
    · apply 𝒬                rfl
      intro γ _
      rw [← 𝒽                      ]
      apply 𝓨               (fun p _ => (p.1, p.2.1))
      · intro p hp
        simp only [𝒞                , 𝒯                 , 𝒥              , true_and] at hp ⊢
        rcases p with ⟨α, β, γ'⟩
        dsimp only at hp ⊢
        rw [← hp.2]
        exact hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [𝒞                ] at hp₁ hp₂
        rcases p₁ with ⟨α₁, β₁, γ₁⟩
        rcases p₂ with ⟨α₂, β₂, γ₂⟩
        dsimp only at hp₁ hp₂ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rw [h1, h2, hp₁.2, hp₂.2]
      · intro p hp
        simp only [𝒞                , 𝒯                 , 𝒥              , true_and] at hp
        refine ⟨(p.1, p.2, γ), ?_, rfl⟩
        simp [hp]
    · intro _ _; exact 𝒥               _
  have hprod : d * (t : ℝ) ^ 3 ≤ ∑ γ : Fin t, ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) := by
    have hsum_le : (S.card : ℝ) ≤
        ∑ γ : Fin t, (((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) + 2 * η * (t : ℝ) ^ 2) := by
      rw [hSsum, 𝓘           ]
      exact 𝒱                 (fun γ _ => hslice γ)
    rw [𝓒                     , 𝒰               , 𝓂               , 𝒻               , nsmul_eq_mul] at hsum_le
    linarith
  have hamgm : ∑ γ : Fin t, ((P1 γ).card : ℝ) * ((P2 γ).card : ℝ) ≤
      (1 / 2 : ℝ) * (∑ γ : Fin t, ((P1 γ).card : ℝ) ^ 2) +
      (1 / 2 : ℝ) * (∑ γ : Fin t, ((P2 γ).card : ℝ) ^ 2) := by
    rw [𝓠             , 𝓠             , ← 𝓒                     ]
    apply 𝒱                
    intro γ _
    nlinarith [sq_nonneg (((P1 γ).card : ℝ) - ((P2 γ).card : ℝ))]
  by_contra hboth
  push Not at hboth
  linarith

/-!
### Section 3: Sub-reduction hypotheses and 4-uniform Ramsey assembly
-/

/-- Supersaturated multipartite squared-degree Mantel theorem (Reiher-Rodl-Schacht):
    for every eps > 0 there exist M and zeta > 0 such that every M-partite graph
    on parts of size t whose backward squared-degree average exceeds 1 / 4 + eps
    on every pair j < k contains a triple j < k < l with at least zeta * t ^ 3 triangles. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (t : ℕ), 0 < t →
        ∀ G : Fin M → Fin M → Finset (Fin t × Fin t),
          (∀ j k : Fin M, j < k →
            ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
              ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2)) →
          ∃ j k l : Fin M, j < k ∧ k < l ∧
            ζ * (t : ℝ) ^ 3 ≤
              (((𝒜           ×ˢ (𝒜           ×ˢ 𝒜          )).filter
                (fun p : Fin t × Fin t × Fin t =>
                  (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ)

/-- Palette embedding from supersaturated forward K_4^(3)- configurations:
    every triple system fitting the six-color layered palette embeds into every
    sufficiently large reduced 3-graph in which every 4-tuple i < j < k < l
    supports at least theta * t ^ 6 forward K_4^(3)- configurations. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → FitsSixColors F →
    ∀ θ : ℝ, 0 < θ →
      ∃ M : ℕ, ∀ (t : ℕ), 0 < t →
        ∀ A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t),
          (∀ i j k l : Fin M, i < j → j < k → k < l →
            θ * (t : ℝ) ^ 6 ≤
              ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
                (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A i j k)).card : ℝ) *
                 ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A i j l)).card : ℝ) *
                 ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A i k l)).card : ℝ))) →
          ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin M) (c : Fin m → Fin m → Fin t),
            StrictMono φ ∧
            ∀ i j k : Fin m, i < j → j < k →
              ({e i, e j, e k} : Finset (Fin m)) ∈ F →
              (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k)

lemma dense_k4m_from_forward_sq_deg {M₁ M_target : ℕ} {ε η ζ : ℝ}
    (hη : 0 < η)
    (hM₁ : ∀ (t : ℕ), 0 < t →
      ∀ G : Fin M₁ → Fin M₁ → Finset (Fin t × Fin t),
        (∀ j k : Fin M₁, j < k →
          ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
            ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2)) →
        ∃ j k l : Fin M₁, j < k ∧ k < l ∧
          ζ * (t : ℝ) ^ 3 ≤
            (((𝒜           ×ˢ (𝒜           ×ˢ 𝒜          )).filter
              (fun p : Fin t × Fin t × Fin t =>
                (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ)) :
    ∃ N : ℕ,
      ∀ (t : ℕ), 0 < t →
        ∀ A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t),
          (∀ i j k : Fin N, i < j → j < k →
            ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
              ∑ γ : Fin t, (((𝒜.filter           (fun α : Fin t =>
                η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ A i j k)).card : ℝ))).card : ℝ) ^ 2)) →
          ∃ ψ : Fin M_target → Fin N, StrictMono ψ ∧
            ∀ i j k l : Fin M_target, i < j → j < k → k < l →
              (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤
                ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
                  (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A (ψ i) (ψ j) (ψ k))).card : ℝ) *
                   ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A (ψ i) (ψ j) (ψ l))).card : ℝ) *
                   ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (ψ i) (ψ k) (ψ l))).card : ℝ)) := by
  obtain ⟨N, hN⟩ := ramsey_ordered_quads M_target (M₁ + 1)
  refine ⟨N, ?_⟩
  intro t ht A hsq
  let K4count : Fin N → Fin N → Fin N → Fin N → ℝ := fun i j k l =>
    ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
      (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A i j k)).card : ℝ) *
       ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A i j l)).card : ℝ) *
       ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A i k l)).card : ℝ))
  let P : Fin N → Fin N → Fin N → Fin N → Prop := fun i j k l =>
    (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤ K4count i j k l
  rcases hN P with ⟨ψ, hψ, hgood⟩ | ⟨ψ, hψ, hbad⟩
  · exact ⟨ψ, hψ, hgood⟩
  · exfalso
    let x₀ : Fin N := ψ 0
    let G : Fin M₁ → Fin M₁ → Finset (Fin t × Fin t) := fun j k =>
      (𝒜           ×ˢ 𝒜          ).filter (fun p : Fin t × Fin t =>
        η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (p.1, β, p.2) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ))
    have hG : ∀ j k : Fin M₁, j < k →
        ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
          ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2) := by
      intro j k hjk
      have h1' : x₀ < ψ j.succ := hψ (Fin.succ_pos j)
      have h2' : ψ j.succ < ψ k.succ := hψ (Fin.succ_lt_succ_iff.mpr hjk)
      have h := hsq x₀ (ψ j.succ) (ψ k.succ) h1' h2'
      refine h.trans_eq ?_
      apply 𝒬                rfl
      intro v _
      have hfeq : 𝒜.filter           (fun α : Fin t =>
            η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, v) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ)) =
          𝒜.filter           (fun u : Fin t => (u, v) ∈ G j k) := by
        ext u
        simp [G]
      rw [hfeq]
    obtain ⟨j, k, l, hjk, hkl, htri⟩ := hM₁ t ht G hG
    have hnotP := hbad 0 j.succ k.succ l.succ (Fin.succ_pos j)
      (Fin.succ_lt_succ_iff.mpr hjk) (Fin.succ_lt_succ_iff.mpr hkl)
    apply hnotP
    dsimp only [P, K4count]
    let Tris := (𝒜           ×ˢ (𝒜           ×ˢ 𝒜          )).filter
      (fun p : Fin t × Fin t × Fin t =>
        (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)
    have hsum_eq :
        ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
          (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
           ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
           ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) =
        ∑ p ∈ (𝒜           ×ˢ (𝒜           ×ˢ 𝒜          ) : Finset (Fin t × Fin t × Fin t)),
          (((𝒜.filter           (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
           ((𝒜.filter           (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
           ((𝒜.filter           (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
      simp only [𝔦                 ]
    change (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤
      ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
        (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
         ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
         ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ))
    rw [hsum_eq]
    have hge_tris :
        ∑ p ∈ Tris, (η * (t : ℝ)) ^ 3 ≤
        ∑ p ∈ (𝒜           ×ˢ (𝒜           ×ˢ 𝒜          ) : Finset (Fin t × Fin t × Fin t)),
          (((𝒜.filter           (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
           ((𝒜.filter           (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
           ((𝒜.filter           (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
      calc ∑ p ∈ Tris, (η * (t : ℝ)) ^ 3
          ≤ ∑ p ∈ Tris,
              (((𝒜.filter           (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
               ((𝒜.filter           (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
               ((𝒜.filter           (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
            apply 𝒱                
            intro p hp
            simp only [Tris, G, 𝒞                , 𝒯                 , 𝒥              , true_and] at hp
            have hηt : 0 ≤ η * (t : ℝ) := mul_nonneg hη.le (𝒸               t)
            have h12 : (η * (t : ℝ)) * (η * (t : ℝ)) ≤
                ((𝒜.filter           (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
                ((𝒜.filter           (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) :=
              mul_le_mul hp.1 hp.2.1 hηt (le_trans hηt hp.1)
            have h123 := mul_le_mul h12 hp.2.2 hηt (mul_nonneg (le_trans hηt hp.1) (le_trans hηt hp.2.1))
            linarith [show (η * (t : ℝ)) ^ 3 = (η * (t : ℝ)) * (η * (t : ℝ)) * (η * (t : ℝ)) by ring]
        _ ≤ ∑ p ∈ (𝒜           ×ˢ (𝒜           ×ˢ 𝒜          ) : Finset (Fin t × Fin t × Fin t)),
              (((𝒜.filter           (fun cy : Fin t => (p.1, cy, p.2.1) ∈ A x₀ (ψ j.succ) (ψ k.succ))).card : ℝ) *
               ((𝒜.filter           (fun bl : Fin t => (p.1, bl, p.2.2) ∈ A x₀ (ψ j.succ) (ψ l.succ))).card : ℝ) *
               ((𝒜.filter           (fun v : Fin t => (p.2.1, v, p.2.2) ∈ A x₀ (ψ k.succ) (ψ l.succ))).card : ℝ)) := by
            apply 𝓌                                     (𝓉                    _ _)
            intro p _ _
            positivity
    have hconst : ∑ _p ∈ Tris, (η * (t : ℝ)) ^ 3 = (Tris.card : ℝ) * (η * (t : ℝ)) ^ 3 := by
      rw [𝒰               , nsmul_eq_mul]
    rw [hconst] at hge_tris
    have hmul : (ζ * η ^ 3) * (t : ℝ) ^ 6 ≤ (Tris.card : ℝ) * (η * (t : ℝ)) ^ 3 := by
      have hpow : 0 ≤ (η * (t : ℝ)) ^ 3 := pow_nonneg (mul_nonneg hη.le (𝒸               t)) 3
      have hstep : (ζ * (t : ℝ) ^ 3) * (η * (t : ℝ)) ^ 3 ≤ (Tris.card : ℝ) * (η * (t : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right htri hpow
      linarith [show (ζ * (t : ℝ) ^ 3) * (η * (t : ℝ)) ^ 3 = (ζ * η ^ 3) * (t : ℝ) ^ 6 by ring]
    exact hmul.trans hge_tris

theorem main : H1 → H2 → OMA.R_arxiv_2305_11749_R1.H2 := by
  intro h1 h2 m F hT hSix δ hδ
  let ε : ℝ := δ / 2
  let η : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨M₁, ζ, hζ, hM₁⟩ := h1 ε hε
  obtain ⟨M₂, hM₂⟩ := h2 m F hT hSix (ζ * η ^ 3) (mul_pos hζ (pow_pos hη 3))
  obtain ⟨N₁, hN₁⟩ := dense_k4m_from_forward_sq_deg (M_target := M₂) hη hM₁
  obtain ⟨N, hN⟩ := ramsey_ordered_triples N₁ N₁
  refine ⟨N, fun t ht A hA => ?_⟩
  let P_fwd : Fin N → Fin N → Fin N → Prop := fun i j k =>
    ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
      ∑ γ : Fin t, (((𝒜.filter           (fun α : Fin t =>
        η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ A i j k)).card : ℝ))).card : ℝ) ^ 2)
  rcases hN P_fwd with ⟨ψ, hψ, hfwd⟩ | ⟨ψ, hψ, hbwd⟩
  · let A' : Fin N₁ → Fin N₁ → Fin N₁ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k => A (ψ i) (ψ j) (ψ k)
    obtain ⟨ρ, hρ, hK4⟩ := hN₁ t ht A' (fun i j k hij hjk => hfwd i j k hij hjk)
    let A'' : Fin M₂ → Fin M₂ → Fin M₂ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k => A' (ρ i) (ρ j) (ρ k)
    have hemb := hM₂ t ht A'' hK4
    exact embed_of_sub_embed (hψ.comp hρ) hemb
  · let A_rev : Fin N₁ → Fin N₁ → Fin N₁ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k =>
        (A (ψ k.rev) (ψ j.rev) (ψ i.rev)).image (fun p => (p.2.1, p.1, p.2.2))
    have hmem_rev : ∀ (i j k : Fin N₁) (α β γ : Fin t),
        (α, β, γ) ∈ A_rev i j k ↔ (β, α, γ) ∈ A (ψ k.rev) (ψ j.rev) (ψ i.rev) := by
      intro i j k α β γ
      simp only [A_rev, 𝒢               ]
      constructor
      · rintro ⟨⟨a, b, c⟩, hmem, heq⟩
        have h1 : b = α := congrArg Prod.fst heq
        have h2 : a = β := congrArg (fun x => x.2.1) heq
        have h3 : c = γ := congrArg (fun x => x.2.2) heq
        rwa [← h1, ← h2, ← h3]
      · intro hmem
        exact ⟨(β, α, γ), hmem, rfl⟩
    have hA_rev : ∀ i j k : Fin N₁, i < j → j < k →
        ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
          ∑ γ : Fin t, (((𝒜.filter           (fun α : Fin t =>
            η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ A_rev i j k)).card : ℝ))).card : ℝ) ^ 2) := by
      intro i j k hij hjk
      have hkj' : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
      have hji' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hnot := hbwd k.rev j.rev i.rev hkj' hji'
      have hdens : (((1 : ℝ) / 4 + ε) + 2 * η) * (t : ℝ) ^ 3 ≤
          ((A (ψ k.rev) (ψ j.rev) (ψ i.rev)).card : ℝ) := by
        have h := hA (ψ k.rev) (ψ j.rev) (ψ i.rev) (hψ hkj') (hψ hji')
        have heq : ((1 : ℝ) / 4 + ε) + 2 * η = (1 : ℝ) / 4 + δ := by
          dsimp only [ε, η]; ring
        rw [heq]
        exact h
      rcases triple_amgm_dichotomy (A (ψ k.rev) (ψ j.rev) (ψ i.rev)) hη hdens with hf | hb
      · exact False.elim (hnot hf)
      · refine hb.trans_eq ?_
        apply 𝒬                rfl
        intro γ _
        have hfeq : 𝒜.filter           (fun β : Fin t =>
              η * (t : ℝ) ≤ ((𝒜.filter           (fun α : Fin t => (α, β, γ) ∈ A (ψ k.rev) (ψ j.rev) (ψ i.rev))).card : ℝ)) =
            𝒜.filter           (fun α : Fin t =>
              η * (t : ℝ) ≤ ((𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ A_rev i j k)).card : ℝ)) := by
          ext α
          simp only [𝒞                , 𝒥              , true_and]
          have hfeq' : 𝒜.filter           (fun β : Fin t => (β, α, γ) ∈ A (ψ k.rev) (ψ j.rev) (ψ i.rev)) =
              𝒜.filter           (fun β : Fin t => (α, β, γ) ∈ A_rev i j k) := by
            ext β
            simp only [𝒞                , 𝒥              , true_and]
            exact (hmem_rev i j k α β γ).symm
          rw [hfeq']
        rw [hfeq]
    obtain ⟨ρ, hρ, hK4⟩ := hN₁ t ht A_rev hA_rev
    let A'' : Fin M₂ → Fin M₂ → Fin M₂ → Finset (Fin t × Fin t × Fin t) :=
      fun i j k => A_rev (ρ i) (ρ j) (ρ k)
    obtain ⟨e, φ, c, hφ, hmem⟩ := hM₂ t ht A'' hK4
    refine embed_of_rev_embed hψ ⟨e, fun i => ρ (φ i), c, hρ.comp hφ, ?_⟩
    intro i j k hij hjk hF
    exact (hmem_rev (ρ (φ i)) (ρ (φ j)) (ρ (φ k)) (c i j) (c j k) (c i k)).mp (hmem i j k hij hjk hF)

end QuarterDensityH2.Core

namespace QuarterDensityH2.Mantel

lemma card_fin_le_real {t : ℕ} (X : Finset (Fin t)) : (X.card : ℝ) ≤ (t : ℝ) := by
  have h : X.card ≤ 𝒪            (Fin t) := 𝓅                   X
  simpa using (𝓈           (α := ℝ)).mpr h

lemma mantel_poly_bound {a ε γ η₁ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 3 / 4)
    (hγ : γ = ε / 32) (hη₁ : η₁ = ε / 32) (ha_half : (1 : ℝ) / 2 ≤ a) (ha_le1 : a ≤ 1) :
    (a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2 ≤ (1 : ℝ) / 4 + ε / 2 := by
  have hsq1 : a * (1 - a) ≤ (1 : ℝ) / 4 := by nlinarith [sq_nonneg (a - (1 : ℝ) / 2)]
  have h1ma : (1 - a) ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith
  have h1ma_le : 1 - a ≤ (1 : ℝ) / 2 := by linarith
  have h1ma_nn : 0 ≤ 1 - a := by linarith
  have hγ4 : γ * (1 - a) ^ 2 ≤ ε / 128 := by nlinarith
  have haε : (1 - a) * (a * (ε / 2)) ≤ ε / 8 := by nlinarith
  have hε2 : (1 - a) * (ε ^ 2 / 16) ≤ 3 * ε / 128 := by nlinarith
  have hexp : (a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2 =
      a * (1 - a) + γ * (1 - a) ^ 2 + 2 * η₁ +
      (1 - a) * (a * (ε / 2)) + (1 - a) * (ε ^ 2 / 16) := by ring
  linarith

def szRec (C : ℕ) : ℕ → ℕ
  | 0 => 2
  | d + 1 => C * szRec C d + 1

lemma szRec_ge_two {C : ℕ} (hC : 1 ≤ C) : ∀ d : ℕ, 2 ≤ szRec C d := by
  intro d
  induction d with
  | zero => simp [szRec]
  | succ d ih =>
    simp only [szRec]
    nlinarith

lemma sq_le_sq_add_two_mul {d c x t : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t)
    (hc0 : 0 ≤ c) (hct : c ≤ t) (hx0 : 0 ≤ x) (h : d ≤ c + x) :
    d ^ 2 ≤ c ^ 2 + 2 * t * x := by
  by_cases hdc : d ≤ c
  · have hsq : d ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith
  · push Not at hdc
    nlinarith

lemma exists_max_bucket {α : Type*} [DecidableEq α] (I : Finset α) (K : ℕ) (hK : 0 < K)
    (f : α → ℕ) (hf : ∀ x ∈ I, f x < K) {m : ℕ} (hm : K * m ≤ I.card) :
    ∃ b < K, m ≤ (I.filter (fun x => f x = b)).card := by
  by_contra hnone
  push Not at hnone
  have hsum : I.card = ∑ b ∈ 𝓺            K, (I.filter (fun x => f x = b)).card := by
    rw [𝒽                      , ← 𝓇                               (t := 𝓺            K) (g := f)]
    · apply 𝒬                rfl
      intro b _
      rw [𝒽                      ]
    · intro x hx
      exact 𝔒.mpr                (hf x hx)
  have hlt : ∑ b ∈ 𝓺            K, (I.filter (fun x => f x = b)).card < ∑ _b ∈ 𝓺            K, m := by
    apply 𝓥                             (𝔯.mpr                         hK.ne')
    intro b hb
    exact hnone b (𝔒.mp                hb)
  rw [𝒰               , 𝔵                , smul_eq_mul] at hlt
  omega

lemma count_tris_eq_sum_pairs {t : ℕ} (E1 E2 E3 : Finset (Fin t × Fin t)) :
    (((𝒜           ×ˢ (𝒜           ×ˢ 𝒜          )).filter
      (fun p : Fin t × Fin t × Fin t =>
        (p.1, p.2.1) ∈ E1 ∧ (p.1, p.2.2) ∈ E2 ∧ (p.2.1, p.2.2) ∈ E3)).card : ℕ) =
    ∑ w : Fin t,
      (E1.filter (fun p : Fin t × Fin t => (p.1, w) ∈ E2 ∧ (p.2, w) ∈ E3)).card := by
  rw [𝒽                      , ← 𝓇                               (t := 𝒜          )
    (g := fun p : Fin t × Fin t × Fin t => p.2.2)]
  · apply 𝒬                rfl
    intro w _
    rw [← 𝒽                      ]
    apply 𝓨               (fun p _ => (p.1, p.2.1))
    · intro p hp
      simp only [𝒞                , 𝒯                 , 𝒥              , true_and] at hp ⊢
      rcases p with ⟨u, v, w'⟩
      dsimp only at hp ⊢
      rw [← hp.2]
      exact hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [𝒞                ] at hp₁ hp₂
      rcases p₁ with ⟨u₁, v₁, w₁⟩
      rcases p₂ with ⟨u₂, v₂, w₂⟩
      dsimp only at hp₁ hp₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      rw [h1, h2, hp₁.2, hp₂.2]
    · intro p hp
      simp only [𝒞                ] at hp
      refine ⟨(p.1, p.2, w), ?_, rfl⟩
      simp [hp.1, hp.2.1, hp.2.2]
  · intro _ _; exact 𝒥               _

lemma sum_deg_in_subset_eq {t : ℕ} (E : Finset (Fin t × Fin t)) (A B : Finset (Fin t)) :
    ∑ w ∈ B, (A.filter (fun u : Fin t => (u, w) ∈ E)).card =
      (E.filter (fun p : Fin t × Fin t => p.1 ∈ A ∧ p.2 ∈ B)).card := by
  symm
  rw [𝒽                      , ← 𝓇                               (t := B) (g := Prod.snd)]
  · apply 𝒬                rfl
    intro w hw
    rw [← 𝒽                      ]
    apply 𝓨               (fun p _ => p.1)
    · intro p hp
      simp only [𝒞                ] at hp ⊢
      exact ⟨hp.1.2.1, hp.2 ▸ hp.1.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [𝒞                ] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    · intro u hu
      simp only [𝒞                ] at hu
      refine ⟨(u, w), ?_, rfl⟩
      simp [hu.1, hu.2, hw]
  · intro p hp
    simp only [𝒞                ] at hp
    exact hp.2.2

lemma deg_le_inter_add_compl {t : ℕ} (E : Finset (Fin t × Fin t)) (A : Finset (Fin t)) (w : Fin t) :
    (𝒜.filter           (fun u : Fin t => (u, w) ∈ E)).card ≤
      (A.filter (fun u : Fin t => (u, w) ∈ E)).card + (t - A.card) := by
  have hsub : 𝒜.filter           (fun u : Fin t => (u, w) ∈ E) ⊆
      A.filter (fun u : Fin t => (u, w) ∈ E) ∪ (𝒜           \ A) := by
    intro u hu
    simp only [𝒴               , 𝒞                , 𝓁               , 𝒥              , true_and] at hu ⊢
    by_cases hA : u ∈ A
    · exact Or.inl ⟨hA, hu⟩
    · exact Or.inr hA
  calc (𝒜.filter           (fun u : Fin t => (u, w) ∈ E)).card
      ≤ (A.filter (fun u : Fin t => (u, w) ∈ E) ∪ (𝒜           \ A)).card := 𝓆                   hsub
    _ ≤ (A.filter (fun u : Fin t => (u, w) ∈ E)).card + (𝒜           \ A).card := 𝓣                    _ _
    _ = (A.filter (fun u : Fin t => (u, w) ∈ E)).card + (t - A.card) := by
        rw [𝔏                , 𝔎                , 𝓂               , 𝒻               ]

private lemma mantel_step_S_large {M t : ℕ} (ht : 0 < t)
    (G : Fin M → Fin M → Finset (Fin t × Fin t))
    {ε γ η₁ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 3 / 4)
    (hγ : γ = ε / 32) (hη₁ : η₁ = ε / 32)
    {j l : Fin M}
    (hG_jl : ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
      ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) ^ 2))
    {A : Fin M → Finset (Fin t)} {a : ℝ} {r : ℕ}
    (ha_le1 : a ≤ 1)
    (ha_low : r = 0 → A l = ∅)
    (ha_pos : 1 ≤ r → (1 : ℝ) / 2 ≤ a)
    (hAj_ge : a * (t : ℝ) ≤ ((A j).card : ℝ))
    (hAl_bounds : a * (t : ℝ) ≤ ((A l).card : ℝ) ∧ ((A l).card : ℝ) ≤ (a + γ) * (t : ℝ))
    (hA_indep_jl : (((G j l).filter (fun p : Fin t × Fin t => p.1 ∈ A j ∧ p.2 ∈ A l)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) :
    (ε / 2) * (t : ℝ) ≤
      (((𝒜           \ A l).filter (fun w : Fin t =>
        (if r = 0 then (1 : ℝ) / 2 + ε / 4 else a + ε / 4) * (t : ℝ) ≤
          ((𝒜.filter           (fun u : Fin t => (u, w) ∈ G j l)).card : ℝ))).card : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
  let B_l : Finset (Fin t) := 𝒜           \ A l
  let θ : ℝ := if r = 0 then (1 : ℝ) / 2 + ε / 4 else a + ε / 4
  let deg : Fin t → ℕ := fun w => (𝒜.filter           (fun u : Fin t => (u, w) ∈ G j l)).card
  let Sj : Finset (Fin t) := B_l.filter (fun w : Fin t => θ * (t : ℝ) ≤ (deg w : ℝ))
  have hpart : ∑ v : Fin t, ((deg v : ℝ) ^ 2) =
      ∑ v ∈ A l, ((deg v : ℝ) ^ 2) + ∑ v ∈ B_l, ((deg v : ℝ) ^ 2) := by
    have hunion : (𝒜           : Finset (Fin t)) = A l ∪ B_l := by
      ext v; simp [B_l]
    have hdisj : Disjoint (A l) B_l := 𝓵                    
    conv_lhs => rw [hunion]
    exact 𝓢                hdisj
  have hBl_split : ∑ v ∈ B_l, ((deg v : ℝ) ^ 2) ≤
      (Sj.card : ℝ) * (t : ℝ) ^ 2 + ((B_l \ Sj).card : ℝ) * (θ * (t : ℝ)) ^ 2 := by
    have hunion : B_l = Sj ∪ (B_l \ Sj) := by
      ext v; simp only [Sj, 𝒴               , 𝓁               , 𝒞                ]; tauto
    have hdisj : Disjoint Sj (B_l \ Sj) := 𝓵                    
    conv_lhs => rw [hunion]
    rw [𝓢                hdisj]
    apply add_le_add
    · calc ∑ v ∈ Sj, ((deg v : ℝ) ^ 2)
          ≤ ∑ _v ∈ Sj, (t : ℝ) ^ 2 := by
            apply 𝒱                
            intro v _
            exact pow_le_pow_left₀ (𝒸               _) (card_fin_le_real _) 2
        _ = (Sj.card : ℝ) * (t : ℝ) ^ 2 := by rw [𝒰               , nsmul_eq_mul]
    · calc ∑ v ∈ B_l \ Sj, ((deg v : ℝ) ^ 2)
          ≤ ∑ _v ∈ B_l \ Sj, (θ * (t : ℝ)) ^ 2 := by
            apply 𝒱                
            intro v hv
            simp only [Sj, 𝓁               , 𝒞                , not_and, not_le] at hv
            have hlt : (deg v : ℝ) < θ * (t : ℝ) := hv.2 hv.1
            exact pow_le_pow_left₀ (𝒸               _) (le_of_lt hlt) 2
        _ = ((B_l \ Sj).card : ℝ) * (θ * (t : ℝ)) ^ 2 := by rw [𝒰               , nsmul_eq_mul]
  by_cases hr0 : r = 0
  · have hAl0 : A l = ∅ := ha_low hr0
    have hsumA0 : ∑ v ∈ A l, ((deg v : ℝ) ^ 2) = 0 := by rw [hAl0, 𝔫               ]
    have hBl_card : ((B_l \ Sj).card : ℝ) ≤ (t : ℝ) := card_fin_le_real (B_l \ Sj)
    have hθ0 : θ = (1 : ℝ) / 2 + ε / 4 := if_pos hr0
    rw [hθ0] at hBl_split
    have h1 : ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
        (Sj.card : ℝ) * (t : ℝ) ^ 2 + (t : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 := by
      have hnonneg : 0 ≤ (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 := sq_nonneg _
      have hstep : ((B_l \ Sj).card : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 ≤
          (t : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hBl_card hnonneg
      linarith
    have h2 : (ε / 2) * (t : ℝ) ^ 3 ≤ (Sj.card : ℝ) * (t : ℝ) ^ 2 := by
      have hpoly : ((1 : ℝ) / 2 + ε / 4) ^ 2 ≤ (1 : ℝ) / 4 + ε / 2 := by nlinarith
      have h3 : (t : ℝ) * (((1 : ℝ) / 2 + ε / 4) * (t : ℝ)) ^ 2 =
          ((1 : ℝ) / 2 + ε / 4) ^ 2 * (t : ℝ) ^ 3 := by ring
      have h4 : ((1 : ℝ) / 2 + ε / 4) ^ 2 * (t : ℝ) ^ 3 ≤ ((1 : ℝ) / 4 + ε / 2) * (t : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hpoly (pow_nonneg ht_pos.le 3)
      linarith
    have h2' : (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 ≤ (Sj.card : ℝ) * (t : ℝ) ^ 2 := by
      linarith [show (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 = (ε / 2) * (t : ℝ) ^ 3 by ring]
    exact le_of_mul_le_mul_right h2' (pow_pos ht_pos 2)
  · have hr1 : 1 ≤ r := 𝓰                  hr0
    have ha_half : (1 : ℝ) / 2 ≤ a := ha_pos hr1
    have hθ1 : θ = a + ε / 4 := if_neg hr0
    rw [hθ1] at hBl_split
    have hsumA : ∑ v ∈ A l, ((deg v : ℝ) ^ 2) ≤
        ((a + γ) * (1 - a) ^ 2 + 2 * η₁) * (t : ℝ) ^ 3 := by
      have hpt : ∀ v ∈ A l, ((deg v : ℝ) ^ 2) ≤
          ((1 - a) * (t : ℝ)) ^ 2 +
          2 * (t : ℝ) * (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) := by
        intro v _
        have hdeg_le : (deg v : ℝ) ≤ (t : ℝ) := card_fin_le_real _
        have hstep1 : deg v ≤ ((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card + (t - (A j).card) :=
          deg_le_inter_add_compl (G j l) (A j) v
        have hAj_le_t : (A j).card ≤ t := by simpa using 𝓅                   (A j)
        have hstep1r : (deg v : ℝ) ≤
            (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) + ((t : ℝ) - ((A j).card : ℝ)) := by
          have hcast : (deg v : ℝ) ≤
              (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ) + ((t - (A j).card : ℕ) : ℝ) := by
            exact_mod_cast hstep1
          rw [𝔙            hAj_le_t] at hcast
          exact hcast
        have h1ma_nn : 0 ≤ (1 - a) * (t : ℝ) := mul_nonneg (by linarith) ht_pos.le
        have h1ma_le : (1 - a) * (t : ℝ) ≤ (t : ℝ) := by nlinarith
        apply sq_le_sq_add_two_mul (𝒸               _) hdeg_le h1ma_nn h1ma_le (𝒸               _)
        linarith
      calc ∑ v ∈ A l, ((deg v : ℝ) ^ 2)
          ≤ ∑ v ∈ A l, (((1 - a) * (t : ℝ)) ^ 2 +
              2 * (t : ℝ) * (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ)) :=
            𝒱                 hpt
        _ = ((A l).card : ℝ) * ((1 - a) * (t : ℝ)) ^ 2 +
            2 * (t : ℝ) * (∑ v ∈ A l, (((A j).filter (fun u : Fin t => (u, v) ∈ G j l)).card : ℝ)) := by
            rw [𝓒                     , 𝒰               , nsmul_eq_mul, ← 𝓠             ]
        _ = ((A l).card : ℝ) * ((1 - a) * (t : ℝ)) ^ 2 +
            2 * (t : ℝ) * ((((G j l).filter (fun p => p.1 ∈ A j ∧ p.2 ∈ A l)).card : ℝ)) := by
            congr 2
            rw [← 𝓘           , sum_deg_in_subset_eq]
        _ ≤ ((a + γ) * (t : ℝ)) * ((1 - a) * (t : ℝ)) ^ 2 + 2 * (t : ℝ) * (η₁ * (t : ℝ) ^ 2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hAl_bounds.2 (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_left hA_indep_jl (by positivity)
        _ = ((a + γ) * (1 - a) ^ 2 + 2 * η₁) * (t : ℝ) ^ 3 := by ring
    have hBl_card : ((B_l \ Sj).card : ℝ) ≤ (1 - a) * (t : ℝ) := by
      have h1 : (B_l \ Sj).card ≤ B_l.card := 𝓆                   𝔮                  
      have hAl_le_t : (A l).card ≤ t := by simpa using 𝓅                   (A l)
      have h2 : B_l.card = t - (A l).card := by
        rw [𝔏                , 𝔎                , 𝓂               , 𝒻               ]
      have h3 : ((B_l \ Sj).card : ℝ) ≤ (t : ℝ) - ((A l).card : ℝ) := by
        have hcast : ((B_l \ Sj).card : ℝ) ≤ ((t - (A l).card : ℕ) : ℝ) := by
          exact_mod_cast (h1.trans_eq h2)
        rw [𝔙            hAl_le_t] at hcast
        exact hcast
      have hAl_ge := hAl_bounds.1
      linarith
    have h1 : ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
        ((a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2) * (t : ℝ) ^ 3 +
        (Sj.card : ℝ) * (t : ℝ) ^ 2 := by
      have hstep : ((B_l \ Sj).card : ℝ) * ((a + ε / 4) * (t : ℝ)) ^ 2 ≤
          ((1 - a) * (t : ℝ)) * ((a + ε / 4) * (t : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hBl_card (sq_nonneg _)
      have halg : ((1 - a) * (t : ℝ)) * ((a + ε / 4) * (t : ℝ)) ^ 2 =
          (1 - a) * (a + ε / 4) ^ 2 * (t : ℝ) ^ 3 := by ring
      linarith
    have hpoly := mantel_poly_bound hε hε_le hγ hη₁ ha_half ha_le1
    have hpoly_mul : ((a + γ) * (1 - a) ^ 2 + 2 * η₁ + (1 - a) * (a + ε / 4) ^ 2) * (t : ℝ) ^ 3 ≤
        ((1 : ℝ) / 4 + ε / 2) * (t : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hpoly (pow_nonneg ht_pos.le 3)
    have h2' : (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 ≤ (Sj.card : ℝ) * (t : ℝ) ^ 2 := by
      linarith [show (ε / 2 * (t : ℝ)) * (t : ℝ) ^ 2 = (ε / 2) * (t : ℝ) ^ 3 by ring]
    exact le_of_mul_le_mul_right h2' (pow_pos ht_pos 2)

private lemma mantel_step_BadAll_card {M t : ℕ} (ht : 0 < t) (hM_pos : 0 < M)
    (G : Fin M → Fin M → Finset (Fin t × Fin t))
    {ε η₁ ζ : ℝ} (hε : 0 < ε) (hη₁_pos : 0 < η₁)
    (hζ : ζ = ε * η₁ / (16 * (M : ℝ) ^ 2))
    (hnoTri : ∀ j k l : Fin M, j < k → k < l →
      (((𝒜           ×ˢ (𝒜           ×ˢ 𝒜          )).filter
        (fun p : Fin t × Fin t × Fin t =>
          (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ) <
      ζ * (t : ℝ) ^ 3)
    (I_prev : Finset (Fin M)) (l : Fin M) (hI_prev_lt : ∀ j ∈ I_prev, j < l) :
    ((((I_prev ×ˢ I_prev).filter (fun p : Fin M × Fin M => p.1 < p.2)).biUnion (fun p =>
      𝒜.filter           (fun w : Fin t =>
        η₁ * (t : ℝ) ^ 2 < (((G p.1 p.2).filter (fun q : Fin t × Fin t => (q.1, w) ∈ G p.1 l ∧ (q.2, w) ∈ G p.2 l)).card : ℝ)))).card : ℝ) ≤
      (ε / 16) * (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
  let BadPair : Fin M → Fin M → Finset (Fin t) := fun j k =>
    𝒜.filter           (fun w : Fin t =>
      η₁ * (t : ℝ) ^ 2 < (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ))
  have hBadPair_card : ∀ j ∈ I_prev, ∀ k ∈ I_prev, j < k →
      ((BadPair j k).card : ℝ) ≤ (ζ / η₁) * (t : ℝ) := by
    intro j _ k hk hjk
    have htri := hnoTri j k l hjk (hI_prev_lt k hk)
    rw [count_tris_eq_sum_pairs] at htri
    have hsum : ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2) ≤
        ∑ w : Fin t, (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ) := by
      calc ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2)
          = ∑ _w ∈ BadPair j k, η₁ * (t : ℝ) ^ 2 := by rw [𝒰               , nsmul_eq_mul]
        _ ≤ ∑ w ∈ BadPair j k,
              (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ) := by
            apply 𝒱                
            intro w hw
            simp only [BadPair, 𝒞                , 𝒥              , true_and] at hw
            exact le_of_lt hw
        _ ≤ ∑ w : Fin t,
              (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ) := by
            apply 𝔩                               
            intro w
            exact 𝒸               _
    rw [𝓘           ] at htri
    have hlt : ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2) ≤ ζ * (t : ℝ) ^ 3 := hsum.trans (le_of_lt htri)
    have hmul : ((BadPair j k).card : ℝ) * η₁ ≤ ζ * (t : ℝ) := by
      have h1 : (((BadPair j k).card : ℝ) * η₁) * (t : ℝ) ^ 2 ≤ (ζ * (t : ℝ)) * (t : ℝ) ^ 2 := by
        linarith [show (((BadPair j k).card : ℝ) * η₁) * (t : ℝ) ^ 2 = ((BadPair j k).card : ℝ) * (η₁ * (t : ℝ) ^ 2) by ring,
                  show (ζ * (t : ℝ)) * (t : ℝ) ^ 2 = ζ * (t : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right h1 (pow_pos ht_pos 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hη₁_pos]
    exact hmul
  let BadPairs := (I_prev ×ˢ I_prev).filter (fun p : Fin M × Fin M => p.1 < p.2)
  let BadAll : Finset (Fin t) := BadPairs.biUnion (fun p => BadPair p.1 p.2)
  have h1 : BadAll.card ≤ ∑ p ∈ BadPairs, (BadPair p.1 p.2).card := 𝔷                     
  have h1r : (BadAll.card : ℝ) ≤ ∑ p ∈ BadPairs, ((BadPair p.1 p.2).card : ℝ) := by
    exact_mod_cast h1
  have h2 : ∑ p ∈ BadPairs, ((BadPair p.1 p.2).card : ℝ) ≤
      ∑ _p ∈ BadPairs, (ζ / η₁) * (t : ℝ) := by
    apply 𝒱                
    intro p hp
    simp only [BadPairs, 𝒞                , 𝒯                 ] at hp
    exact hBadPair_card p.1 hp.1.1 p.2 hp.1.2 hp.2
  rw [𝒰               , nsmul_eq_mul] at h2
  have hBP_le : (BadPairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hsub : BadPairs ⊆ (𝒜           : Finset (Fin M)) ×ˢ 𝒜           := by
      intro p _; simp
    have hc : BadPairs.card ≤ M * M := by
      calc BadPairs.card ≤ ((𝒜           : Finset (Fin M)) ×ˢ 𝒜          ).card := 𝓆                   hsub
        _ = M * M := by simp
    have hcr : (BadPairs.card : ℝ) ≤ (M : ℝ) * (M : ℝ) := by exact_mod_cast hc
    linarith [show (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) by ring]
  have hζ_simp : (M : ℝ) ^ 2 * ((ζ / η₁) * (t : ℝ)) = (ε / 16) * (t : ℝ) := by
    rw [hζ]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hηne : η₁ ≠ 0 := hη₁_pos.ne'
    field_simp [hMne, hηne]
  have hnn : 0 ≤ (ζ / η₁) * (t : ℝ) := by
    have hζ_pos : 0 < ζ := by
      rw [hζ]
      have hM_r : (0 : ℝ) < (M : ℝ) := 𝒶.mpr            hM_pos
      positivity
    positivity
  calc (BadAll.card : ℝ) ≤ (BadPairs.card : ℝ) * ((ζ / η₁) * (t : ℝ)) := h1r.trans h2
    _ ≤ (M : ℝ) ^ 2 * ((ζ / η₁) * (t : ℝ)) := mul_le_mul_of_nonneg_right hBP_le hnn
    _ = (ε / 16) * (t : ℝ) := hζ_simp

private lemma mantel_step_exists_good_w {M t : ℕ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε)
    (B_l BadAll : Finset (Fin t)) (I_prev : Finset (Fin M)) (S : Fin M → Finset (Fin t))
    (hIp_pos : 0 < I_prev.card)
    (hS_sub : ∀ j ∈ I_prev, S j ⊆ B_l)
    (hS_large : ∀ j ∈ I_prev, (ε / 2) * (t : ℝ) ≤ ((S j).card : ℝ))
    (hBadAll_card : (BadAll.card : ℝ) ≤ (ε / 16) * (t : ℝ)) :
    ∃ w ∈ B_l \ BadAll, (ε / 4) * (I_prev.card : ℝ) ≤ ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
  let GoodW : Finset (Fin t) := B_l \ BadAll
  have hGood_sum : (ε / 4) * (I_prev.card : ℝ) * (t : ℝ) <
      ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
    have htot : ∑ w ∈ B_l, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) =
        ∑ j ∈ I_prev, ((S j).card : ℝ) := by
      rw [← 𝓘           , ← 𝓘           ]
      congr 1
      simp only [𝒷                 ]
      rw [𝓦              ]
      apply 𝒬                rfl
      intro j hj
      rw [← 𝒷                 ]
      congr 1
      ext w
      simp only [𝒞                ]
      exact ⟨fun h => h.2, fun h => ⟨hS_sub j hj h, h⟩⟩
    have htot_ge : (I_prev.card : ℝ) * ((ε / 2) * (t : ℝ)) ≤
        ∑ w ∈ B_l, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
      rw [htot]
      calc (I_prev.card : ℝ) * ((ε / 2) * (t : ℝ))
          = ∑ _j ∈ I_prev, (ε / 2) * (t : ℝ) := by rw [𝒰               , nsmul_eq_mul]
        _ ≤ ∑ j ∈ I_prev, ((S j).card : ℝ) := 𝒱                 hS_large
    have hB_split : ∑ w ∈ B_l, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) =
        ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) +
        ∑ w ∈ B_l ∩ BadAll, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) := by
      have hunion : B_l = GoodW ∪ (B_l ∩ BadAll) := by
        ext w; simp only [GoodW, 𝒴               , 𝓁               , 𝔓               ]; tauto
      have hdisj : Disjoint GoodW (B_l ∩ BadAll) := by
        rw [𝒿                   ]
        intro w hw1 hw2
        simp only [GoodW, 𝓁               , 𝔓               ] at hw1 hw2
        exact hw1.2 hw2.2
      conv_lhs => rw [hunion]
      exact 𝓢                hdisj
    have hbad_le : ∑ w ∈ B_l ∩ BadAll, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) ≤
        ((ε / 16) * (t : ℝ)) * (I_prev.card : ℝ) := by
      calc ∑ w ∈ B_l ∩ BadAll, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ)
          ≤ ∑ _w ∈ B_l ∩ BadAll, (I_prev.card : ℝ) := by
            apply 𝒱                
            intro w _
            exact_mod_cast 𝔶                     I_prev _
        _ = ((B_l ∩ BadAll).card : ℝ) * (I_prev.card : ℝ) := by rw [𝒰               , nsmul_eq_mul]
        _ ≤ (BadAll.card : ℝ) * (I_prev.card : ℝ) := by
            have hle : ((B_l ∩ BadAll).card : ℝ) ≤ (BadAll.card : ℝ) :=
              𝓈.mpr           (𝓆                   𝔲                        )
            exact mul_le_mul_of_nonneg_right hle (𝒸               _)
        _ ≤ ((ε / 16) * (t : ℝ)) * (I_prev.card : ℝ) :=
            mul_le_mul_of_nonneg_right hBadAll_card (𝒸               _)
    have hIp_rpos : (0 : ℝ) < (I_prev.card : ℝ) := 𝒶.mpr            hIp_pos
    have hgap : (0 : ℝ) < (3 * ε / 16) * (I_prev.card : ℝ) * (t : ℝ) :=
      mul_pos (mul_pos (by linarith) hIp_rpos) ht_pos
    linarith [show (I_prev.card : ℝ) * ((ε / 2) * (t : ℝ)) - ((ε / 16) * (t : ℝ)) * (I_prev.card : ℝ) =
        (ε / 4) * (I_prev.card : ℝ) * (t : ℝ) + (3 * ε / 16) * (I_prev.card : ℝ) * (t : ℝ) by ring]
  by_contra hnone
  push Not at hnone
  have hsum_le : ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ) ≤
      (GoodW.card : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) := by
    calc ∑ w ∈ GoodW, ((I_prev.filter (fun j => w ∈ S j)).card : ℝ)
        ≤ ∑ _w ∈ GoodW, (ε / 4) * (I_prev.card : ℝ) :=
          𝒱                 (fun w hw => le_of_lt (hnone w hw))
      _ = (GoodW.card : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) := by rw [𝒰               , nsmul_eq_mul]
  have hGood_le : (GoodW.card : ℝ) ≤ (t : ℝ) := card_fin_le_real GoodW
  have hnn : 0 ≤ (ε / 4) * (I_prev.card : ℝ) := mul_nonneg (by linarith) (𝒸               _)
  have hbound : (GoodW.card : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) ≤ (t : ℝ) * ((ε / 4) * (I_prev.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hGood_le hnn
  linarith

lemma mantel_step_bound {M t : ℕ} (ht : 0 < t)
    (G : Fin M → Fin M → Finset (Fin t × Fin t))
    {ε γ η₁ ζ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 3 / 4)
    (hγ : γ = ε / 32) (hη₁ : η₁ = ε / 32)
    (hζ : ζ = ε * η₁ / (16 * (M : ℝ) ^ 2))
    (hG : ∀ j k : Fin M, j < k →
      ((1 : ℝ) / 4 + ε) * (t : ℝ) ^ 3 ≤
        ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G j k)).card : ℝ) ^ 2))
    (hnoTri : ∀ j k l : Fin M, j < k → k < l →
      (((𝒜           ×ˢ (𝒜           ×ˢ 𝒜          )).filter
        (fun p : Fin t × Fin t × Fin t =>
          (p.1, p.2.1) ∈ G j k ∧ (p.1, p.2.2) ∈ G j l ∧ (p.2.1, p.2.2) ∈ G k l)).card : ℝ) <
      ζ * (t : ℝ) ^ 3)
    {I : Finset (Fin M)} {A : Fin M → Finset (Fin t)} {a : ℝ} {r : ℕ}
    (hI2 : 2 ≤ I.card)
    (ha_low : r = 0 → a = 0 ∧ ∀ j ∈ I, A j = ∅)
    (ha_pos : 1 ≤ r → (1 : ℝ) / 2 ≤ a)
    (hA_bounds : ∀ j ∈ I, a * (t : ℝ) ≤ ((A j).card : ℝ) ∧ ((A j).card : ℝ) ≤ (a + γ) * (t : ℝ))
    (hA_indep : ∀ j ∈ I, ∀ k ∈ I, j < k →
      (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A j ∧ p.2 ∈ A k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) :
    let K : ℕ := 𝓋        (1 / γ) + 1
    ∀ {m_next : ℕ}, 1 ≤ m_next →
      (K : ℝ) * (m_next : ℝ) ≤ (ε / 4) * ((I.card - 1 : ℕ) : ℝ) →
      ∃ (I' : Finset (Fin M)) (A' : Fin M → Finset (Fin t)) (a' : ℝ),
        m_next ≤ I'.card ∧
        (r = 0 → (1 : ℝ) / 2 ≤ a') ∧
        (1 ≤ r → a + ε / 8 ≤ a') ∧
        (∀ j ∈ I', a' * (t : ℝ) ≤ ((A' j).card : ℝ) ∧ ((A' j).card : ℝ) ≤ (a' + γ) * (t : ℝ)) ∧
        (∀ j ∈ I', ∀ k ∈ I', j < k →
          (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A' j ∧ p.2 ∈ A' k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) := by
  intro K m_next hm_pos hsz
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
  have hγ_pos : 0 < γ := by linarith
  have hη₁_pos : 0 < η₁ := by linarith
  have hM_pos : 0 < M := by
    have hne : I.Nonempty := 𝓧.mp               (by omega)
    rcases hne with ⟨x, _⟩
    exact 𝓰                  (fun h0 => Fin.elim0 (h0 ▸ x))
  have hI_ne : I.Nonempty := 𝓧.mp               (by omega)
  let l : Fin M := I.max' hI_ne
  have hl_mem : l ∈ I := 𝔔               I hI_ne
  let I_prev : Finset (Fin M) := I.erase l
  have hI_prev_card : I_prev.card = I.card - 1 := 𝓱                        hl_mem
  have hI_prev_lt : ∀ j ∈ I_prev, j < l := by
    intro j hj
    have hj_mem : j ∈ I := 𝓛                       hj
    have hj_ne : j ≠ l := 𝓴                      hj
    exact lt_of_le_of_ne (𝓿              I j hj_mem) hj_ne
  have ha_le1 : a ≤ 1 := by
    have h1 := (hA_bounds l hl_mem).1
    have h2 : ((A l).card : ℝ) ≤ (t : ℝ) := by
      simpa using (𝓈           (α := ℝ)).mpr (𝓅                   (A l))
    nlinarith
  let B_l : Finset (Fin t) := 𝒜           \ A l
  let θ : ℝ := if r = 0 then (1 : ℝ) / 2 + ε / 4 else a + ε / 4
  let deg : Fin M → Fin t → ℕ := fun j w =>
    (𝒜.filter           (fun u : Fin t => (u, w) ∈ G j l)).card
  let S : Fin M → Finset (Fin t) := fun j =>
    B_l.filter (fun w : Fin t => θ * (t : ℝ) ≤ (deg j w : ℝ))
  have hS_large : ∀ j ∈ I_prev, (ε / 2) * (t : ℝ) ≤ ((S j).card : ℝ) := by
    intro j hj
    have hj_mem : j ∈ I := 𝓛                       hj
    have hjl : j < l := hI_prev_lt j hj
    exact mantel_step_S_large ht G hε hε_le hγ hη₁ (hG j l hjl) ha_le1
      (fun hr0 => (ha_low hr0).2 l hl_mem) ha_pos (hA_bounds j hj_mem).1
      (hA_bounds l hl_mem) (hA_indep j hj_mem l hl_mem hjl)
  let BadPair : Fin M → Fin M → Finset (Fin t) := fun j k =>
    𝒜.filter           (fun w : Fin t =>
      η₁ * (t : ℝ) ^ 2 < (((G j k).filter (fun p : Fin t × Fin t => (p.1, w) ∈ G j l ∧ (p.2, w) ∈ G k l)).card : ℝ))
  let BadPairs := (I_prev ×ˢ I_prev).filter (fun p : Fin M × Fin M => p.1 < p.2)
  let BadAll : Finset (Fin t) := BadPairs.biUnion (fun p => BadPair p.1 p.2)
  have hBadAll_card : (BadAll.card : ℝ) ≤ (ε / 16) * (t : ℝ) :=
    mantel_step_BadAll_card ht hM_pos G hε hη₁_pos hζ hnoTri I_prev l hI_prev_lt
  obtain ⟨w, hwGood, hwCard⟩ :=
    mantel_step_exists_good_w ht hε B_l BadAll I_prev S (by omega)
      (fun j _ => 𝓉                    _ _) hS_large hBadAll_card
  let I_mid : Finset (Fin M) := I_prev.filter (fun j => w ∈ S j)
  let A' : Fin M → Finset (Fin t) := fun j => 𝒜.filter           (fun u : Fin t => (u, w) ∈ G j l)
  let bucket : Fin M → ℕ := fun j => 𝔟         (((A' j).card : ℝ) / (γ * (t : ℝ)))
  have hK_pos : 0 < K := 𝓗            _
  have hbucket_lt : ∀ j ∈ I_mid, bucket j < K := by
    intro j _
    have hle1 : ((A' j).card : ℝ) / (γ * (t : ℝ)) ≤ 1 / γ := by
      have hcard : ((A' j).card : ℝ) ≤ (t : ℝ) := card_fin_le_real (A' j)
      rw [div_le_div_iff₀ (mul_pos hγ_pos ht_pos) hγ_pos]
      have hmul := mul_le_mul_of_nonneg_right hcard hγ_pos.le
      linarith [show 1 * (γ * (t : ℝ)) = (t : ℝ) * γ by ring]
    have hfloor_le : bucket j ≤ 𝓋        (1 / γ) := by
      have h1 : (bucket j : ℝ) ≤ ((A' j).card : ℝ) / (γ * (t : ℝ)) :=
        𝔘            (div_nonneg (𝒸               _) (mul_pos hγ_pos ht_pos).le)
      have h2 : ((A' j).card : ℝ) / (γ * (t : ℝ)) ≤ (𝓋        (1 / γ) : ℝ) :=
        hle1.trans (𝓲           _)
      exact_mod_cast h1.trans h2
    omega
  have hKm_le : K * m_next ≤ I_mid.card := by
    have hreal : ((K * m_next : ℕ) : ℝ) ≤ (I_mid.card : ℝ) := by
      push_cast
      rw [hI_prev_card] at hwCard
      exact hsz.trans hwCard
    exact_mod_cast hreal
  obtain ⟨b, _, hbCard⟩ := exists_max_bucket I_mid K hK_pos bucket hbucket_lt hKm_le
  let I' : Finset (Fin M) := I_mid.filter (fun j => bucket j = b)
  let a' : ℝ := (b : ℝ) * γ
  have hA'_bounds : ∀ j ∈ I', a' * (t : ℝ) ≤ ((A' j).card : ℝ) ∧ ((A' j).card : ℝ) ≤ (a' + γ) * (t : ℝ) := by
    intro j hj
    simp only [I', 𝒞                ] at hj
    have hfloor : 𝔟         (((A' j).card : ℝ) / (γ * (t : ℝ))) = b := hj.2
    have hge : (b : ℝ) ≤ ((A' j).card : ℝ) / (γ * (t : ℝ)) := by
      rw [← hfloor]
      exact 𝔘            (div_nonneg (𝒸               _) (mul_pos hγ_pos ht_pos).le)
    have hlt : ((A' j).card : ℝ) / (γ * (t : ℝ)) < (b : ℝ) + 1 := by
      rw [← hfloor]
      exact Nat.lt_floor_add_one _
    have h1 := (le_div_iff₀ (mul_pos hγ_pos ht_pos)).mp hge
    have h2 := (div_lt_iff₀ (mul_pos hγ_pos ht_pos)).mp hlt
    constructor
    · linarith [show a' * (t : ℝ) = (b : ℝ) * (γ * (t : ℝ)) by dsimp only [a']; ring]
    · linarith [show (a' + γ) * (t : ℝ) = ((b : ℝ) + 1) * (γ * (t : ℝ)) by dsimp only [a']; ring]
  have ha'_step : ∀ j ∈ I', θ - γ ≤ a' := by
    intro j hj
    have h1 := (hA'_bounds j hj).2
    simp only [I', I_mid, S, 𝒞                ] at hj
    have h2 : θ * (t : ℝ) ≤ ((A' j).card : ℝ) := hj.1.2.2
    have h3 : (θ - γ) * (t : ℝ) ≤ a' * (t : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 ht_pos
  have hA'_indep : ∀ j ∈ I', ∀ k ∈ I', j < k →
      (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A' j ∧ p.2 ∈ A' k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2 := by
    intro j hj k hk hjk
    simp only [I', I_mid, 𝒞                ] at hj hk
    have hwNotBad : w ∉ BadAll := (𝓁.mp                hwGood).2
    have hpair_mem : (j, k) ∈ BadPairs := by
      simp only [BadPairs, 𝒞                , 𝒯                 ]
      exact ⟨⟨hj.1.1, hk.1.1⟩, hjk⟩
    have hwNotBP : w ∉ BadPair j k := fun h => hwNotBad (𝔰.mpr                  ⟨(j, k), hpair_mem, h⟩)
    simp only [BadPair, 𝒞                , 𝒥              , true_and, not_lt] at hwNotBP
    refine le_trans ?_ hwNotBP
    apply 𝓈.mpr          
    apply 𝓆                  
    intro p hp
    simp only [A', 𝒞                , 𝒥              , true_and] at hp ⊢
    exact hp
  have hI'_ne : I'.Nonempty := 𝓧.mp               (lt_of_lt_of_le hm_pos hbCard)
  rcases hI'_ne with ⟨j₀, hj₀⟩
  have hθγ := ha'_step j₀ hj₀
  refine ⟨I', A', a', hbCard, ?_, ?_, hA'_bounds, hA'_indep⟩
  · intro hr0
    have hθ0 : θ = (1 : ℝ) / 2 + ε / 4 := if_pos hr0
    linarith
  · intro hr1
    have hθ1 : θ = a + ε / 4 := if_neg (by omega)
    linarith

end QuarterDensityH2.Mantel

theorem QuarterDensityH2.Mantel.prove_H1 : QuarterDensityH2.Core.H1 := by
  intro ε hε
  by_cases hbig : (3 : ℝ) / 4 < ε
  · refine ⟨2, 1, by norm_num, fun t ht G hG => ?_⟩
    exfalso
    have h01 := hG 0 1 (by decide)
    have hle : ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G 0 1)).card : ℝ) ^ 2) ≤
        (t : ℝ) ^ 3 := by
      calc ∑ v : Fin t, (((𝒜.filter           (fun u : Fin t => (u, v) ∈ G 0 1)).card : ℝ) ^ 2)
          ≤ ∑ _v : Fin t, (t : ℝ) ^ 2 := by
            apply 𝒱                
            intro v _
            have h1 : ((𝒜.filter           (fun u : Fin t => (u, v) ∈ G 0 1)).card : ℝ) ≤ (t : ℝ) :=
              QuarterDensityH2.Mantel.card_fin_le_real _
            exact pow_le_pow_left₀ (𝒸               _) h1 2
        _ = (t : ℝ) * (t : ℝ) ^ 2 := by
            rw [𝒰               , 𝓂               , 𝒻               , nsmul_eq_mul]
        _ = (t : ℝ) ^ 3 := by ring
    have ht3 : (0 : ℝ) < (t : ℝ) ^ 3 := pow_pos (𝒶.mpr            ht) 3
    nlinarith
  · push Not at hbig
    let γ : ℝ := ε / 32
    let η₁ : ℝ := ε / 32
    let K : ℕ := 𝓋        (1 / γ) + 1
    let C : ℕ := 𝓋        (4 * (K : ℝ) / ε) + 1
    have hC1 : 1 ≤ C := 𝓗            _
    let R : ℕ := 𝓋        (8 / ε) + 2
    let M : ℕ := QuarterDensityH2.Mantel.szRec C R
    have hM_ge2 : 2 ≤ M := QuarterDensityH2.Mantel.szRec_ge_two hC1 R
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    let ζ : ℝ := ε * η₁ / (16 * (M : ℝ) ^ 2)
    have hζ_pos : 0 < ζ := by
      have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; linarith
      positivity
    refine ⟨M, ζ, hζ_pos, fun t ht G hG => ?_⟩
    by_contra hnoTri
    push Not at hnoTri
    have hind : ∀ r ≤ R, ∃ (I : Finset (Fin M)) (A : Fin M → Finset (Fin t)) (a : ℝ),
        QuarterDensityH2.Mantel.szRec C (R - r) ≤ I.card ∧
        (r = 0 → a = 0 ∧ ∀ j ∈ I, A j = ∅) ∧
        (1 ≤ r → (1 : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) * (ε / 8) ≤ a) ∧
        (∀ j ∈ I, a * (t : ℝ) ≤ ((A j).card : ℝ) ∧ ((A j).card : ℝ) ≤ (a + γ) * (t : ℝ)) ∧
        (∀ j ∈ I, ∀ k ∈ I, j < k →
          (((G j k).filter (fun p : Fin t × Fin t => p.1 ∈ A j ∧ p.2 ∈ A k)).card : ℝ) ≤ η₁ * (t : ℝ) ^ 2) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨𝒜          , fun _ => ∅, 0, by simp [M], fun _ => ⟨rfl, fun _ _ => rfl⟩,
          fun h => by omega, ?_, ?_⟩
        · intro _ _
          simp only [𝓻                , 𝔀            , zero_mul, le_refl, zero_add, true_and]
          have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith
          exact mul_nonneg hγ_nn (𝒸               t)
        · intro j _ k _ _
          have hemp : (G j k).filter (fun p : Fin t × Fin t => p.1 ∈ (∅ : Finset (Fin t)) ∧ p.2 ∈ (∅ : Finset (Fin t))) = ∅ := by
            ext p; simp
          rw [hemp, 𝓻                , 𝔀            ]
          have hη₁_nn : 0 ≤ η₁ := by dsimp only [η₁]; linarith
          exact mul_nonneg hη₁_nn (sq_nonneg _)
      | succ r ih =>
        intro hrR
        obtain ⟨I, A, a, hIcard, ha0, ha1, hAb, hAi⟩ := ih (Nat.le_of_succ_le hrR)
        have hsub : R - r = (R - (r + 1)) + 1 := by omega
        have hI2 : 2 ≤ I.card := le_trans (QuarterDensityH2.Mantel.szRec_ge_two hC1 (R - r)) hIcard
        have hsz_step : QuarterDensityH2.Mantel.szRec C (R - r) =
            C * QuarterDensityH2.Mantel.szRec C (R - (r + 1)) + 1 := by
          rw [hsub]
          rfl
        have hKm : (K : ℝ) * ((QuarterDensityH2.Mantel.szRec C (R - (r + 1)) : ℕ) : ℝ) ≤
            (ε / 4) * ((I.card - 1 : ℕ) : ℝ) := by
          have h1 : C * QuarterDensityH2.Mantel.szRec C (R - (r + 1)) ≤ I.card - 1 := by omega
          have h1r : (C : ℝ) * ((QuarterDensityH2.Mantel.szRec C (R - (r + 1)) : ℕ) : ℝ) ≤
              ((I.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast h1
          have hCge : 4 * (K : ℝ) / ε ≤ (C : ℝ) := by
            have hceil : 4 * (K : ℝ) / ε ≤ (𝓋        (4 * (K : ℝ) / ε) : ℝ) := 𝓲           _
            have hsucc : 𝓋        (4 * (K : ℝ) / ε) ≤ C := Nat.le_succ _
            exact hceil.trans (𝓈.mpr           hsucc)
          have hK_le : (K : ℝ) ≤ (ε / 4) * (C : ℝ) := by
            have hmul := (div_le_iff₀ hε).mp hCge
            linarith
          calc (K : ℝ) * ((QuarterDensityH2.Mantel.szRec C (R - (r + 1)) : ℕ) : ℝ)
              ≤ ((ε / 4) * (C : ℝ)) * ((QuarterDensityH2.Mantel.szRec C (R - (r + 1)) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hK_le (𝒸               _)
            _ = (ε / 4) * ((C : ℝ) * ((QuarterDensityH2.Mantel.szRec C (R - (r + 1)) : ℕ) : ℝ)) := by ring
            _ ≤ (ε / 4) * ((I.card - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left h1r (by linarith)
        have hha_pos : 1 ≤ r → (1 : ℝ) / 2 ≤ a := by
          intro hr1
          have h := ha1 hr1
          have hnn : 0 ≤ ((r - 1 : ℕ) : ℝ) * (ε / 8) := by positivity
          linarith
        have hm_next_pos : 1 ≤ QuarterDensityH2.Mantel.szRec C (R - (r + 1)) := by
          have := QuarterDensityH2.Mantel.szRec_ge_two hC1 (R - (r + 1))
          omega
        obtain ⟨I', A', a', hI'card, ha'0, ha'1, hA'b, hA'i⟩ :=
          QuarterDensityH2.Mantel.mantel_step_bound ht G hε hbig rfl rfl rfl
            hG hnoTri hI2 ha0 hha_pos hAb hAi hm_next_pos hKm
        refine ⟨I', A', a', hI'card, fun h => by omega, ?_, hA'b, hA'i⟩
        intro _
        by_cases hr0 : r = 0
        · subst hr0
          simpa using ha'0 rfl
        · have hr1 : 1 ≤ r := 𝓰                  hr0
          have hprev := ha1 hr1
          have hstep := ha'1 hr1
          have hcast : ((r + 1 - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
            have : r + 1 - 1 = (r - 1) + 1 := by omega
            rw [this, 𝔛           , 𝔚           ]
          rw [hcast]
          linarith
    obtain ⟨I, A, a, hIcard, _, haR, hAb, _⟩ := hind R le_rfl
    have hIpos : 0 < I.card := by
      have h2 : 2 ≤ QuarterDensityH2.Mantel.szRec C (R - R) :=
        QuarterDensityH2.Mantel.szRec_ge_two hC1 (R - R)
      omega
    obtain ⟨j, hj⟩ := 𝓧.mp               hIpos
    have h1 := (hAb j hj).1
    have h2 : ((A j).card : ℝ) ≤ (t : ℝ) := by
      simpa using (𝓈           (α := ℝ)).mpr (𝓅                   (A j))
    have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
    have ha_le1 : a ≤ 1 := by nlinarith
    have ha_gt1 : 1 < a := by
      have hRge : 1 ≤ R := by dsimp only [R]; omega
      have h3 := haR hRge
      have hceil : (8 / ε : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
        have hc : (8 / ε : ℝ) ≤ (𝓋        (8 / ε) : ℝ) := 𝓲           _
        have hs : 𝓋        (8 / ε) ≤ R - 1 := by dsimp only [R]; omega
        exact hc.trans (𝓈.mpr           hs)
      have hmul : 1 ≤ ((R - 1 : ℕ) : ℝ) * (ε / 8) := by
        have h := (div_le_iff₀ hε).mp hceil
        linarith
      linarith
    linarith

namespace QuarterDensityH2.Embedding

open OMA.S_arxiv_2305_11749
open QuarterDensityH2.Core

/-!
### Section 1: Ordered 3-graphs, coloring density, and ordered hypergraph Ramsey
-/

abbrev Triples (k : ℕ) := Finset (Fin k × Fin k × Fin k)

def IsOrdered {k : ℕ} (H : Triples k) : Prop :=
  ∀ e ∈ H, e.1 < e.2.1 ∧ e.2.1 < e.2.2

def H2Hyp {M t : ℕ} (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (θ : ℝ) : Prop :=
  ∀ i j k l : Fin M, i < j → j < k → k < l →
    θ * (t : ℝ) ^ 6 ≤
      ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
        (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A i j k)).card : ℝ) *
         ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A i j l)).card : ℝ) *
         ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A i k l)).card : ℝ))

def tripleValid {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (φ : Fin k → Fin M) (c : (Fin k × Fin k) → Fin t)
    (e : Fin k × Fin k × Fin k) : Prop :=
  (c (e.1, e.2.1), c (e.2.1, e.2.2), c (e.1, e.2.2)) ∈ A (φ e.1) (φ e.2.1) (φ e.2.2)

instance {k M t : ℕ} (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (φ : Fin k → Fin M) (c : (Fin k × Fin k) → Fin t) (e : Fin k × Fin k × Fin k) :
    Decidable (tripleValid A φ c e) := by
  unfold tripleValid
  infer_instance

noncomputable def validCount {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples k) (φ : Fin k → Fin M) : ℕ :=
  (𝒜.filter           (fun c : (Fin k × Fin k) → Fin t =>
    ∀ e ∈ H, tripleValid A φ c e)).card

noncomputable def validDens {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples k) (φ : Fin k → Fin M) : ℝ :=
  (validCount A H φ : ℝ) / ((t : ℝ) ^ (k * k))

def HasDenseCopies {k : ℕ} (H : Triples k) : Prop :=
  ∀ θ : ℝ, 0 < θ →
    ∃ η : ℝ, 0 < η ∧ ∀ M' : ℕ, ∃ M : ℕ,
      ∀ (t : ℕ), 0 < t →
        ∀ A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t),
          H2Hyp A θ →
          ∃ ψ : Fin M' → Fin M, StrictMono ψ ∧
            ∀ φ : Fin k → Fin M', StrictMono φ →
              η ≤ validDens A H (ψ ∘ φ)

lemma strictMono_unique_of_image_eq {k N : ℕ} {f g : Fin k → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : 𝒜.image           f = 𝒜.image           g) : f = g := by
  have hmem : ∀ i : Fin k, ∃ j : Fin k, f i = g j := by
    intro i
    have hi : f i ∈ 𝒜.image           g := by
      rw [← him]
      exact 𝒢.mpr                ⟨i, 𝒥               i, rfl⟩
    rcases 𝒢.mp                hi with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  have hmem' : ∀ j : Fin k, ∃ i : Fin k, g j = f i := by
    intro j
    have hj : g j ∈ 𝒜.image           f := by
      rw [him]
      exact 𝒢.mpr                ⟨j, 𝒥               j, rfl⟩
    rcases 𝒢.mp                hj with ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  have hval : ∀ n (hn : n < k), f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
    intro n
    induction n using 𝔂                       with
    | h n ih =>
      intro hn
      rcases hmem ⟨n, hn⟩ with ⟨j, hj⟩
      rcases hmem' ⟨n, hn⟩ with ⟨i, hi⟩
      by_cases h1 : j.val < n
      · have heq := ih j.val h1 j.isLt
        have hlt : f ⟨j.val, j.isLt⟩ < f ⟨n, hn⟩ := hf (Fin.mk_lt_mk.mpr h1)
        rw [heq, Fin.eta] at hlt
        exact False.elim ((ne_of_lt hlt) hj.symm)
      · by_cases h2 : i.val < n
        · have heq := ih i.val h2 i.isLt
          have hlt : g ⟨i.val, i.isLt⟩ < g ⟨n, hn⟩ := hg (Fin.mk_lt_mk.mpr h2)
          rw [← heq, Fin.eta] at hlt
          exact False.elim ((ne_of_lt hlt) hi.symm)
        · have hjge : n ≤ j.val := by omega
          have hige : n ≤ i.val := by omega
          have hle1 : g ⟨n, hn⟩ ≤ f ⟨n, hn⟩ := by
            rw [hj]
            exact hg.monotone (Fin.mk_le_mk.mpr hjge)
          have hle2 : f ⟨n, hn⟩ ≤ g ⟨n, hn⟩ := by
            rw [hi]
            exact hf.monotone (Fin.mk_le_mk.mpr hige)
          exact le_antisymm hle2 hle1
  funext x
  exact hval x.val x.isLt

lemma ramsey_ordered_k (k a b : ℕ) :
    ∃ N : ℕ, ∀ P : (Fin k → Fin N) → Prop,
      (∃ ψ : Fin a → Fin N, StrictMono ψ ∧ ∀ φ : Fin k → Fin a, StrictMono φ → P (ψ ∘ φ)) ∨
      (∃ ψ : Fin b → Fin N, StrictMono ψ ∧ ∀ φ : Fin k → Fin b, StrictMono φ → ¬ P (ψ ∘ φ)) := by
  classical
  obtain ⟨N, hN⟩ := ramsey_hypergraph k a b
  refine ⟨N, fun P => ?_⟩
  let c : Finset (Fin N) → Bool := fun s =>
    if hs : s.card = k then
      decide (P (fun i : Fin k => (s.orderIsoOfFin hs i).val))
    else false
  rcases hN c with ⟨S, hScard, hStrue⟩ | ⟨S, hScard, hSfalse⟩
  · left
    let o : Fin a ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro φ hφ
    let f : Fin k → Fin N := fun i => (o (φ i)).val
    have hf : StrictMono f := fun i j hij => o.strictMono (hφ hij)
    let s : Finset (Fin N) := 𝒜.image           f
    have hs_sub : s ⊆ S := by
      intro x hx
      rcases 𝒢.mp                hx with ⟨i, _, rfl⟩
      exact (o (φ i)).property
    have hs_card : s.card = k := by
      rw [𝒵                              _ hf.injective, 𝓂               , 𝒻               ]
    have hctrue := hStrue s hs_sub hs_card
    simp only [c, hs_card, dite_true, decide_eq_true_eq] at hctrue
    let g : Fin k → Fin N := fun i => (s.orderIsoOfFin hs_card i).val
    have hg : StrictMono g := fun i j hij => (s.orderIsoOfFin hs_card).strictMono hij
    have him : 𝒜.image           f = 𝒜.image           g := by
      ext x
      simp only [𝒢               , 𝒥              , true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : f i ∈ s := 𝒢.mpr                ⟨i, 𝒥               i, rfl⟩
        let j := (s.orderIsoOfFin hs_card).symm ⟨f i, hx⟩
        refine ⟨j, ?_⟩
        change ((s.orderIsoOfFin hs_card) j).val = f i
        simp [j]
      · rintro ⟨j, rfl⟩
        have hx : g j ∈ s := (s.orderIsoOfFin hs_card j).property
        rcases 𝒢.mp                hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
    have hfg : f = g := strictMono_unique_of_image_eq hf hg him
    change P g at hctrue
    rw [← hfg] at hctrue
    exact hctrue
  · right
    let o : Fin b ≃o S := S.orderIsoOfFin hScard
    refine ⟨fun i => (o i).val, fun i j hij => o.strictMono hij, ?_⟩
    intro φ hφ
    let f : Fin k → Fin N := fun i => (o (φ i)).val
    have hf : StrictMono f := fun i j hij => o.strictMono (hφ hij)
    let s : Finset (Fin N) := 𝒜.image           f
    have hs_sub : s ⊆ S := by
      intro x hx
      rcases 𝒢.mp                hx with ⟨i, _, rfl⟩
      exact (o (φ i)).property
    have hs_card : s.card = k := by
      rw [𝒵                              _ hf.injective, 𝓂               , 𝒻               ]
    have hcfalse := hSfalse s hs_sub hs_card
    simp only [c, hs_card, dite_true, decide_eq_false_iff_not] at hcfalse
    let g : Fin k → Fin N := fun i => (s.orderIsoOfFin hs_card i).val
    have hg : StrictMono g := fun i j hij => (s.orderIsoOfFin hs_card).strictMono hij
    have him : 𝒜.image           f = 𝒜.image           g := by
      ext x
      simp only [𝒢               , 𝒥              , true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hx : f i ∈ s := 𝒢.mpr                ⟨i, 𝒥               i, rfl⟩
        let j := (s.orderIsoOfFin hs_card).symm ⟨f i, hx⟩
        refine ⟨j, ?_⟩
        change ((s.orderIsoOfFin hs_card) j).val = f i
        simp [j]
      · rintro ⟨j, rfl⟩
        have hx : g j ∈ s := (s.orderIsoOfFin hs_card j).property
        rcases 𝒢.mp                hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
    have hfg : f = g := strictMono_unique_of_image_eq hf hg him
    change ¬ P g at hcfalse
    rw [← hfg] at hcfalse
    exact hcfalse

/-!
### Section 2: Finite function splitting and Fubini helpers
-/

def splitFun {α β : Type*} [Fintype α] [DecidableEq α] (U : Finset α) :
    (α → β) ≃ (↥U → β) × (↥Uᶜ → β) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun p a :=
    if h : a ∈ U then p.1 ⟨a, h⟩ else p.2 ⟨a, 𝒹.mpr                h⟩
  left_inv f := by
    funext a
    by_cases h : a ∈ U <;> simp [h]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext x
    · simp [x.2]
    · have hx : x.1 ∉ U := 𝒹.mp                x.2
      simp [hx]

def splitDisj {α β : Type*} [DecidableEq α] {U V : Finset α} (hUV : Disjoint U V) :
    (↥(U ∪ V) → β) ≃ (↥U → β) × (↥V → β) where
  toFun f := (fun x => f ⟨x.1, 𝒩                     V x.2⟩,
              fun x => f ⟨x.1, 𝒦                      U x.2⟩)
  invFun p x :=
    if h : x.1 ∈ U then p.1 ⟨x.1, h⟩
    else p.2 ⟨x.1, (𝒴.mp                x.2).resolve_left h⟩
  left_inv f := by
    funext x
    by_cases h : x.1 ∈ U <;> simp [h]
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext x
    · simp [x.2]
    · have hx : x.1 ∉ U := 𝓶.mp                     hUV x.2
      simp [hx]

lemma card_filter_split {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Finset α) (P : (α → β) → Prop) [DecidablePred P] :
    (𝒜.filter           P).card =
      ∑ f₁ : ↥U → β, (𝒜.filter           (fun f₂ : ↥Uᶜ → β =>
        P ((splitFun U).symm (f₁, f₂)))).card := by
  classical
  have h1 : (𝒜.filter           P).card =
      ∑ f : α → β, if P f then 1 else 0 := by
    rw [𝒷                 ]
  rw [h1]
  rw [← Equiv.sum_comp (splitFun U).symm]
  rw [𝓓                    ]
  apply 𝒬                rfl
  intro f₁ _
  rw [𝒷                 ]

lemma card_filter_split_prod {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Finset α) (P₁ : (↥U → β) → Prop) (P₂ : (↥Uᶜ → β) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    (𝒜.filter           (fun f : α → β => P₁ (fun x => f x.1) ∧ P₂ (fun x => f x.1))).card =
      (𝒜.filter           P₁).card * (𝒜.filter           P₂).card := by
  classical
  rw [card_filter_split U]
  have hstep : ∀ f₁ : ↥U → β,
      (𝒜.filter           (fun f₂ : ↥Uᶜ → β =>
        P₁ (fun x => (splitFun U).symm (f₁, f₂) x.1) ∧
        P₂ (fun x => (splitFun U).symm (f₁, f₂) x.1))).card =
      if P₁ f₁ then (𝒜.filter           P₂).card else 0 := by
    intro f₁
    have hp1 : ∀ f₂ : ↥Uᶜ → β, (fun x : ↥U => (splitFun U).symm (f₁, f₂) x.1) = f₁ := by
      intro f₂; funext x; simp [splitFun, x.2]
    have hp2 : ∀ f₂ : ↥Uᶜ → β, (fun x : ↥Uᶜ => (splitFun U).symm (f₁, f₂) x.1) = f₂ := by
      intro f₂; funext x
      have hx : x.1 ∉ U := 𝒹.mp                x.2
      simp [splitFun, hx]
    by_cases h : P₁ f₁
    · simp only [h, ite_true, hp1, hp2, true_and]
    · simp only [h, ite_false, hp1, hp2, false_and, 𝔴                  , 𝓻                ]
  simp_rw [hstep]
  rw [𝓾             , 𝓡                    , add_zero, 𝒰               , smul_eq_mul]

lemma card_filter_disj_prod {α β : Type*} [DecidableEq α] [Fintype β]
    {U V : Finset α} (hUV : Disjoint U V)
    (P₁ : (↥U → β) → Prop) (P₂ : (↥V → β) → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    (𝒜.filter           (fun f : ↥(U ∪ V) → β =>
      P₁ (fun x => f ⟨x.1, 𝒩                     V x.2⟩) ∧
      P₂ (fun x => f ⟨x.1, 𝒦                      U x.2⟩))).card =
      (𝒜.filter           P₁).card * (𝒜.filter           P₂).card := by
  classical
  have h1 : (𝒜.filter           (fun f : ↥(U ∪ V) → β =>
      P₁ (fun x => f ⟨x.1, 𝒩                     V x.2⟩) ∧
      P₂ (fun x => f ⟨x.1, 𝒦                      U x.2⟩))).card =
      ∑ f : ↥(U ∪ V) → β,
        if P₁ (fun x => f ⟨x.1, 𝒩                     V x.2⟩) ∧
           P₂ (fun x => f ⟨x.1, 𝒦                      U x.2⟩) then 1 else 0 := by
    rw [𝒷                 ]
  rw [h1, ← Equiv.sum_comp (splitDisj hUV).symm, 𝓓                    ]
  have h2 : ∀ f₁ : ↥U → β, ∀ f₂ : ↥V → β,
      (fun x : ↥U => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒩                     V x.2⟩) = f₁ ∧
      (fun x : ↥V => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒦                      U x.2⟩) = f₂ := by
    intro f₁ f₂
    constructor
    · funext x; simp [splitDisj, x.2]
    · funext x
      have hx : x.1 ∉ U := 𝓶.mp                     hUV x.2
      simp [splitDisj, hx]
  have h3 : (∑ f₁ : ↥U → β, ∑ f₂ : ↥V → β,
      if P₁ (fun x => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒩                     V x.2⟩) ∧
         P₂ (fun x => (splitDisj hUV).symm (f₁, f₂) ⟨x.1, 𝒦                      U x.2⟩)
      then 1 else 0) =
      ∑ f₁ : ↥U → β, ∑ f₂ : ↥V → β, if P₁ f₁ ∧ P₂ f₂ then 1 else 0 := by
    apply 𝒬                rfl
    intro f₁ _
    apply 𝒬                rfl
    intro f₂ _
    rw [(h2 f₁ f₂).1, (h2 f₁ f₂).2]
  rw [h3]
  have h4 : ∀ f₁ : ↥U → β,
      (∑ f₂ : ↥V → β, if P₁ f₁ ∧ P₂ f₂ then (1 : ℕ) else 0) =
      (if P₁ f₁ then (1 : ℕ) else 0) * (𝒜.filter           P₂).card := by
    intro f₁
    by_cases h : P₁ f₁
    · simp only [h, true_and, ite_true, one_mul]
      rw [← 𝒷                 ]
    · simp only [h, false_and, ite_false, zero_mul, 𝓡                    ]
  simp_rw [h4, ← 𝓽             , ← 𝒷                 ]

lemma card_filter_equiv_domain {α₁ α₂ β : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β]
    (e : α₁ ≃ α₂) (P₁ : (α₁ → β) → Prop) (P₂ : (α₂ → β) → Prop)
    [DecidablePred P₁] [DecidablePred P₂]
    (hiff : ∀ f : α₂ → β, P₁ (f ∘ e) ↔ P₂ f) :
    (𝒜.filter           P₁).card = (𝒜.filter           P₂).card := by
  classical
  let eF : (α₂ → β) ≃ (α₁ → β) := Equiv.arrowCongr e.symm (Equiv.refl β)
  rw [𝒷                 , 𝒷                 ]
  rw [← Equiv.sum_comp eF]
  apply 𝒬                rfl
  intro f _
  have hfe : eF f = f ∘ e := by
    funext x
    simp [eF]
  rw [hfe]
  simp [hiff f]

lemma card_filter_restrict_sub {α β : Type*} [DecidableEq α] [Fintype β]
    {U V : Finset α} (hUV : U ⊆ V)
    (P : (↥U → β) → Prop) [DecidablePred P] :
    (𝒜.filter           (fun f : ↥V → β =>
      P (fun x => f ⟨x.1, hUV x.2⟩))).card =
      (𝒜.filter           P).card * (𝒪            β) ^ (V \ U).card := by
  classical
  have hdisj : Disjoint U (V \ U) := 𝓵                    
  have hunion : U ∪ (V \ U) = V := 𝔣                            hUV
  let eUV : ↥(U ∪ (V \ U)) ≃ ↥V :=
    { toFun := fun x => ⟨x.1, by
        rcases 𝒴.mp                x.2 with h | h
        · exact hUV h
        · exact (𝓁.mp                h).1⟩
      invFun := fun x => ⟨x.1, by
        by_cases h : x.1 ∈ U
        · exact 𝒩                     (V \ U) h
        · exact 𝒦                      U (𝓁.mpr                ⟨x.2, h⟩)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hcard : (𝒜.filter           (fun f : ↥V → β =>
      P (fun x => f ⟨x.1, hUV x.2⟩))).card =
      (𝒜.filter           (fun f : ↥(U ∪ (V \ U)) → β =>
        P (fun x => f ⟨x.1, 𝒩                     (V \ U) x.2⟩) ∧ True)).card := by
    symm
    apply card_filter_equiv_domain eUV
    intro f
    simp [eUV]
  rw [hcard, card_filter_disj_prod hdisj P (fun _ => True)]
  simp only [𝔉                 , 𝓂               , 𝓔               , 𝓖               ]

lemma card_filter_restrict_univ {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (U : Finset α) (P : (↥U → β) → Prop) [DecidablePred P] :
    (𝒜.filter           (fun f : α → β => P (fun x => f x.1))).card =
      (𝒜.filter           P).card * (𝒪            β) ^ Uᶜ.card := by
  classical
  have h := card_filter_split_prod U P (fun (_ : ↥Uᶜ → β) => True)
  simp only [and_true, 𝔉                 , 𝓂               , 𝓔               ,
    𝓖               ] at h
  exact h

lemma dens_restrict_univ {k t : ℕ} (ht : 0 < t)
    (U : Finset (Fin k × Fin k)) (P : (↥U → Fin t) → Prop) [DecidablePred P] :
    ((𝒜.filter           (fun f : (Fin k × Fin k) → Fin t => P (fun x => f x.1))).card : ℝ) /
        ((t : ℝ) ^ (k * k)) =
      ((𝒜.filter           P).card : ℝ) / ((t : ℝ) ^ U.card) := by
  rw [card_filter_restrict_univ U P]
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
  have hcard_sum : U.card + Uᶜ.card = k * k := by
    have h := 𝓭                          U
    simp only [𝓜                , 𝒻               ] at h
    exact h
  rw [← hcard_sum, pow_add, 𝓼           , 𝔃           , 𝒻               ]
  have hne : (t : ℝ) ^ Uᶜ.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  rw [mul_div_mul_right _ _ hne]

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := 𝔨                              s (fun _ => (1 : ℝ)) f
  simpa using h

/-!
### Section 3: Base case H_0, monotonicity, vertex restriction, and interval cloning
-/

def H0 : Triples 4 :=
  {(0, 1, 2), (0, 1, 3), (0, 2, 3)}

lemma hasDenseCopies_H0 : HasDenseCopies H0 := by
  classical
  intro θ hθ
  refine ⟨min θ 1, lt_min hθ zero_lt_one, fun M' => ⟨M', fun t ht A hA => ?_⟩⟩
  refine ⟨id, strictMono_id, fun φ hφ => ?_⟩
  have h01 : φ 0 < φ 1 := hφ (by decide)
  have h12 : φ 1 < φ 2 := hφ (by decide)
  have h23 : φ 2 < φ 3 := hφ (by decide)
  have hK4 := hA (φ 0) (φ 1) (φ 2) (φ 3) h01 h12 h23
  let U0 : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hU0_card : U0.card = 6 := by decide
  let P0 : (↥U0 → Fin t) → Prop := fun c =>
    (c ⟨(0, 1), by decide⟩, c ⟨(1, 2), by decide⟩, c ⟨(0, 2), by decide⟩) ∈ A (φ 0) (φ 1) (φ 2) ∧
    (c ⟨(0, 1), by decide⟩, c ⟨(1, 3), by decide⟩, c ⟨(0, 3), by decide⟩) ∈ A (φ 0) (φ 1) (φ 3) ∧
    (c ⟨(0, 2), by decide⟩, c ⟨(2, 3), by decide⟩, c ⟨(0, 3), by decide⟩) ∈ A (φ 0) (φ 2) (φ 3)
  have hEq : validDens A H0 (id ∘ φ) = ((𝒜.filter           P0).card : ℝ) / ((t : ℝ) ^ 6) := by
    unfold validDens validCount
    have hfilt : 𝒜.filter           (fun c : (Fin 4 × Fin 4) → Fin t =>
        ∀ e ∈ H0, tripleValid A (id ∘ φ) c e) =
      𝒜.filter           (fun c : (Fin 4 × Fin 4) → Fin t => P0 (fun x => c x.1)) := by
      ext c
      simp only [𝒞                , 𝒥              , true_and, H0, 𝒲                ,
        𝒳                   , forall_eq_or_imp, forall_eq, tripleValid, 𝒾                  ,
        id_eq, P0]
    rw [hfilt, dens_restrict_univ ht U0 P0, hU0_card]
  rw [hEq]
  let e6 : Fin 6 ≃ ↥U0 :=
    { toFun := fun i =>
        match i with
        | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
        | ⟨1, _⟩ => ⟨(0, 2), by decide⟩
        | ⟨2, _⟩ => ⟨(0, 3), by decide⟩
        | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
        | ⟨4, _⟩ => ⟨(1, 3), by decide⟩
        | ⟨5, _⟩ => ⟨(2, 3), by decide⟩
      invFun := fun x =>
        if x.1 = (0, 1) then ⟨0, by decide⟩
        else if x.1 = (0, 2) then ⟨1, by decide⟩
        else if x.1 = (0, 3) then ⟨2, by decide⟩
        else if x.1 = (1, 2) then ⟨3, by decide⟩
        else if x.1 = (1, 3) then ⟨4, by decide⟩
        else ⟨5, by decide⟩
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        rintro ⟨x, hx⟩
        fin_cases hx <;> rfl }
  let tupEquiv : (Fin t × Fin t × Fin t × Fin t × Fin t × Fin t) ≃ (↥U0 → Fin t) :=
    { toFun := fun p x =>
        match e6.symm x with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2.1
        | ⟨3, _⟩ => p.2.2.2.1
        | ⟨4, _⟩ => p.2.2.2.2.1
        | ⟨5, _⟩ => p.2.2.2.2.2
      invFun := fun c =>
        (c (e6 ⟨0, by decide⟩), c (e6 ⟨1, by decide⟩), c (e6 ⟨2, by decide⟩),
         c (e6 ⟨3, by decide⟩), c (e6 ⟨4, by decide⟩), c (e6 ⟨5, by decide⟩))
      left_inv := by
        rintro ⟨g, b, r, cy, bl, v⟩
        simp [e6]
      right_inv := by
        intro c
        funext x
        rcases x with ⟨x, hx⟩
        fin_cases hx <;> rfl }
  have hcard_eq :
      ((𝒜.filter           P0).card : ℝ) =
        ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
          (((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card : ℝ) *
           ((𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card : ℝ) *
           ((𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card : ℝ)) := by
    have hnat : (𝒜.filter           P0).card =
        ∑ g : Fin t, ∑ b : Fin t, ∑ r : Fin t,
          ((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card *
           (𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card *
           (𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card) := by
      rw [𝒷                 , ← Equiv.sum_comp tupEquiv]
      simp only [𝓓                    ]
      apply 𝒬                rfl; intro g _
      apply 𝒬                rfl; intro b _
      apply 𝒬                rfl; intro r _
      have hinner : ∀ cy bl v : Fin t,
          (if P0 (tupEquiv (g, b, r, cy, bl, v)) then (1 : ℕ) else 0) =
          (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then 1 else 0) *
          (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
          (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0) := by
        intro cy bl v
        have hP : P0 (tupEquiv (g, b, r, cy, bl, v)) ↔
            (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) ∧
            (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) ∧
            (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) := by
          dsimp only [P0, tupEquiv, e6]
          rfl
        rw [if_congr hP rfl rfl]
        by_cases h1 : (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) <;>
        by_cases h2 : (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) <;>
        by_cases h3 : (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) <;>
        simp [h1, h2, h3]
      have hsum_inner :
          (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
            if P0 (tupEquiv (g, b, r, cy, bl, v)) then (1 : ℕ) else 0) =
          (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
            (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then 1 else 0) *
            (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
            (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0)) := by
        apply 𝒬                rfl; intro cy _
        apply 𝒬                rfl; intro bl _
        apply 𝒬                rfl; intro v _
        exact hinner cy bl v
      rw [hsum_inner]
      have hfactor :
          (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
            (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
            (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
            (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0)) =
          (𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card *
          (𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card *
          (𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
        calc (∑ cy : Fin t, ∑ bl : Fin t, ∑ v : Fin t,
              (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
              (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0) *
              (if (b, v, r) ∈ A (φ 0) (φ 2) (φ 3) then 1 else 0))
            = ∑ cy : Fin t, ∑ bl : Fin t,
              ((if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
               (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0)) *
              (𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
              apply 𝒬                rfl; intro cy _
              apply 𝒬                rfl; intro bl _
              rw [← 𝓠             , ← 𝒷                 ]
          _ = (∑ cy : Fin t, ∑ bl : Fin t,
                (if (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2) then (1 : ℕ) else 0) *
                (if (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3) then 1 else 0)) *
              (𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
              simp_rw [← 𝓽             ]
          _ = ((𝒜.filter           (fun cy : Fin t => (g, cy, b) ∈ A (φ 0) (φ 1) (φ 2))).card *
               (𝒜.filter           (fun bl : Fin t => (g, bl, r) ∈ A (φ 0) (φ 1) (φ 3))).card) *
              (𝒜.filter           (fun v : Fin t => (b, v, r) ∈ A (φ 0) (φ 2) (φ 3))).card := by
              rw [← 𝔇                 , ← 𝒷                 , ← 𝒷                 ]
      exact hfactor
    rw [hnat]
    push_cast
    rfl
  rw [hcard_eq]
  have ht6 : (0 : ℝ) < (t : ℝ) ^ 6 := pow_pos (𝒶.mpr            ht) 6
  rw [le_div_iff₀ ht6]
  have hmin : min θ 1 * (t : ℝ) ^ 6 ≤ θ * (t : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_right (min_le_left θ 1) ht6.le
  exact hmin.trans hK4

lemma hasDenseCopies_mono {k : ℕ} {H' H : Triples k} (hsub : H' ⊆ H)
    (hH : HasDenseCopies H) : HasDenseCopies H' := by
  intro θ hθ
  obtain ⟨η, hη, hM⟩ := hH θ hθ
  refine ⟨η, hη, fun M' => ?_⟩
  obtain ⟨M, hM'⟩ := hM M'
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ, hψ, hdens⟩ := hM' t ht A hA
  refine ⟨ψ, hψ, fun φ hφ => (hdens φ hφ).trans ?_⟩
  unfold validDens validCount
  have ht_pos : (0 : ℝ) < (t : ℝ) ^ (k * k) := pow_pos (𝒶.mpr            ht) _
  apply div_le_div_of_nonneg_right _ ht_pos.le
  exact 𝓈.mpr           (𝓆                   (fun c hc => by
    simp only [𝒞                , 𝒥              , true_and] at hc ⊢
    intro e he
    exact hc e (hsub he)))

def mapTriple {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (e : Fin k₁ × Fin k₁ × Fin k₁) :
    Fin k₂ × Fin k₂ × Fin k₂ :=
  (f e.1, f e.2.1, f e.2.2)

lemma validDens_image_strictMono {k₁ k₂ M t : ℕ} (ht : 0 < t)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (f : Fin k₁ → Fin k₂) (hf : StrictMono f)
    (H₁ : Triples k₁) (φ : Fin k₂ → Fin M) :
    validDens A (H₁.image (mapTriple f)) φ = validDens A H₁ (φ ∘ f) := by
  classical
  let fp : Fin k₁ × Fin k₁ → Fin k₂ × Fin k₂ := fun p => (f p.1, f p.2)
  have hfp_inj : 𝓫                  fp := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [fp, Prod.mk.injEq] at h
    exact Prod.ext (hf.injective h.1) (hf.injective h.2)
  let U : Finset (Fin k₂ × Fin k₂) := 𝒜.image           fp
  have hU_card : U.card = k₁ * k₁ := by
    rw [𝒵                              _ hfp_inj, 𝓂               , 𝓜                ,
      𝒻               ]
  let eU : Fin k₁ × Fin k₁ ≃ ↥U :=
    Equiv.ofBijective (fun p => ⟨fp p, 𝒢.mpr                ⟨p, 𝒥               p, rfl⟩⟩)
      ⟨fun p q h => hfp_inj (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         rcases 𝒢.mp                hy with ⟨p, _, rfl⟩
         exact ⟨p, rfl⟩⟩
  let P_U : (↥U → Fin t) → Prop := fun c =>
    ∀ e ∈ H₁,
      (c (eU (e.1, e.2.1)), c (eU (e.2.1, e.2.2)), c (eU (e.1, e.2.2))) ∈
        A (φ (f e.1)) (φ (f e.2.1)) (φ (f e.2.2))
  have h1 : validDens A (H₁.image (mapTriple f)) φ =
      ((𝒜.filter           P_U).card : ℝ) / ((t : ℝ) ^ U.card) := by
    unfold validDens validCount
    have hfilt : 𝒜.filter           (fun c : (Fin k₂ × Fin k₂) → Fin t =>
        ∀ e ∈ H₁.image (mapTriple f), tripleValid A φ c e) =
      𝒜.filter           (fun c : (Fin k₂ × Fin k₂) → Fin t => P_U (fun x => c x.1)) := by
      apply 𝓩                  
      intro c _
      constructor
      · intro hall e he
        have h := hall (mapTriple f e) (𝒢.mpr                ⟨e, he, rfl⟩)
        exact h
      · intro hall e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        exact hall e₀ he₀
    rw [hfilt, dens_restrict_univ ht U P_U]
  rw [h1, hU_card]
  unfold validDens validCount
  congr 1
  congr 1
  symm
  apply card_filter_equiv_domain eU
  intro c
  simp only [tripleValid, 𝒾                  , P_U]

lemma extend_strictMono_along {k₁ k₂ M' : ℕ} (f : Fin k₁ → Fin k₂) (hf : StrictMono f)
    (φ : Fin k₁ → Fin M') (hφ : StrictMono φ) :
    ∃ φ' : Fin k₂ → Fin ((k₂ + 1) * (M' + 1)), StrictMono φ' ∧
      ∀ i : Fin k₁, (φ' (f i)).val = (k₂ + 1) * ((φ i).val + 1) := by
  classical
  let s : Fin k₂ → Finset (Fin k₁) := fun y => 𝒜.filter           (fun i => f i ≤ y)
  let valFn : Fin k₂ → ℕ := fun y =>
    if h : (s y).Nonempty then
      let i := (s y).max' h
      (k₂ + 1) * ((φ i).val + 1) + (y.val - (f i).val)
    else y.val
  have hlt : ∀ y : Fin k₂, valFn y < (k₂ + 1) * (M' + 1) := by
    intro y
    dsimp only [valFn]
    split_ifs with h
    · set i := (s y).max' h
      have hφi : (φ i).val + 1 ≤ M' := 𝓊                 (φ i).isLt
      have hdiff : y.val - (f i).val < k₂ + 1 := by omega
      calc (k₂ + 1) * ((φ i).val + 1) + (y.val - (f i).val)
          < (k₂ + 1) * ((φ i).val + 1) + (k₂ + 1) := 𝔐                   hdiff _
        _ = (k₂ + 1) * (((φ i).val + 1) + 1) := by ring
        _ ≤ (k₂ + 1) * (M' + 1) := 𝓑                   _ (𝔍                    hφi 1)
    · have hy : y.val < k₂ + 1 := 𝔖                 y.isLt
      have h1 : 1 ≤ M' + 1 := 𝓗            M'
      calc y.val < k₂ + 1 := hy
        _ = (k₂ + 1) * 1 := (𝔞           _).symm
        _ ≤ (k₂ + 1) * (M' + 1) := 𝓑                   _ h1
  let φ' : Fin k₂ → Fin ((k₂ + 1) * (M' + 1)) := fun y => ⟨valFn y, hlt y⟩
  have hsm : StrictMono φ' := by
    intro y₁ y₂ hy
    change valFn y₁ < valFn y₂
    dsimp only [valFn]
    have hsub : s y₁ ⊆ s y₂ := fun i hi => by
      simp only [s, 𝒞                , 𝒥              , true_and] at hi ⊢
      exact hi.trans hy.le
    by_cases h₁ : (s y₁).Nonempty
    · have h₂ : (s y₂).Nonempty := h₁.mono hsub
      rw [dif_pos h₁, dif_pos h₂]
      set i₁ := (s y₁).max' h₁
      set i₂ := (s y₂).max' h₂
      have hi₁_mem : i₁ ∈ s y₁ := 𝔔               (s y₁) h₁
      have hi₁_le_y₁ : f i₁ ≤ y₁ := (𝒞.mp                 hi₁_mem).2
      have hi₁_le_i₂ : i₁ ≤ i₂ := 𝓿              (s y₂) i₁ (hsub hi₁_mem)
      rcases lt_or_eq_of_le hi₁_le_i₂ with hlt_i | heq_i
      · have hφ_lt : (φ i₁).val + 1 ≤ (φ i₂).val := 𝓊                 (hφ hlt_i)
        have hdiff : y₁.val - (f i₁).val < k₂ + 1 := by omega
        calc (k₂ + 1) * ((φ i₁).val + 1) + (y₁.val - (f i₁).val)
            < (k₂ + 1) * ((φ i₁).val + 1) + (k₂ + 1) := 𝔐                   hdiff _
          _ = (k₂ + 1) * (((φ i₁).val + 1) + 1) := by ring
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) := 𝓑                   _ (𝔍                    hφ_lt 1)
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) + (y₂.val - (f i₂).val) := 𝔗                _ _
      · rw [← heq_i]
        have hfy₁ : (f i₁).val ≤ y₁.val := hi₁_le_y₁
        have hy_val : y₁.val < y₂.val := hy
        omega
    · rw [dif_neg h₁]
      by_cases h₂ : (s y₂).Nonempty
      · rw [dif_pos h₂]
        set i₂ := (s y₂).max' h₂
        have hy₁ : y₁.val < k₂ + 1 := 𝔖                 y₁.isLt
        have hpos : 1 ≤ (φ i₂).val + 1 := 𝓗            _
        calc y₁.val < k₂ + 1 := hy₁
          _ = (k₂ + 1) * 1 := (𝔞           _).symm
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) := 𝓑                   _ hpos
          _ ≤ (k₂ + 1) * ((φ i₂).val + 1) + (y₂.val - (f i₂).val) := 𝔗                _ _
      · rw [dif_neg h₂]
        exact hy
  refine ⟨φ', hsm, fun i => ?_⟩
  change valFn (f i) = (k₂ + 1) * ((φ i).val + 1)
  dsimp only [valFn]
  have hne : (s (f i)).Nonempty := ⟨i, 𝒞.mpr                 ⟨𝒥               i, le_rfl⟩⟩
  rw [dif_pos hne]
  have hmax : (s (f i)).max' hne = i := by
    apply le_antisymm
    · apply 𝔱             
      intro j hj
      exact hf.le_iff_le.mp (𝒞.mp                 hj).2
    · exact 𝓿              (s (f i)) i (𝒞.mpr                 ⟨𝒥               i, le_rfl⟩)
  rw [hmax, Nat.sub_self, add_zero]

lemma hasDenseCopies_restrict {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : StrictMono f)
    {H₁ : Triples k₁} {H₂ : Triples k₂}
    (hsub : H₁.image (mapTriple f) ⊆ H₂) (hH₂ : HasDenseCopies H₂) :
    HasDenseCopies H₁ := by
  intro θ hθ
  obtain ⟨η, hη, hM⟩ := hH₂ θ hθ
  refine ⟨η, hη, fun M' => ?_⟩
  obtain ⟨M, hM'⟩ := hM ((k₂ + 1) * (M' + 1))
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ, hψ, hdens⟩ := hM' t ht A hA
  let shift : Fin M' → Fin ((k₂ + 1) * (M' + 1)) := fun x =>
    ⟨(k₂ + 1) * (x.val + 1), by
      have hx : x.val + 1 ≤ M' := 𝓊                 x.isLt
      have h1 : (k₂ + 1) * (x.val + 1) ≤ (k₂ + 1) * M' := 𝓑                   _ hx
      have h2 : (k₂ + 1) * M' < (k₂ + 1) * M' + (k₂ + 1) := Nat.lt_add_of_pos_right (𝓗            k₂)
      linarith [show (k₂ + 1) * (M' + 1) = (k₂ + 1) * M' + (k₂ + 1) by ring]⟩
  have hshift : StrictMono shift := by
    intro x y hxy
    change (k₂ + 1) * (x.val + 1) < (k₂ + 1) * (y.val + 1)
    exact Nat.mul_lt_mul_of_pos_left (𝔊                    hxy 1) (𝓗            k₂)
  refine ⟨ψ ∘ shift, hψ.comp hshift, fun φ hφ => ?_⟩
  obtain ⟨φ', hφ', hφ'_eq⟩ := extend_strictMono_along f hf φ hφ
  have hcomp : (ψ ∘ φ') ∘ f = (ψ ∘ shift) ∘ φ := by
    funext i
    simp only [𝒾                  ]
    congr 1
    exact Fin.ext (hφ'_eq i)
  have h1 := hdens φ' hφ'
  have h2 : validDens A H₂ (ψ ∘ φ') ≤ validDens A (H₁.image (mapTriple f)) (ψ ∘ φ') := by
    unfold validDens validCount
    have ht_pos : (0 : ℝ) < (t : ℝ) ^ (k₂ * k₂) := pow_pos (𝒶.mpr            ht) _
    apply div_le_div_of_nonneg_right _ ht_pos.le
    exact 𝓈.mpr           (𝓆                   (fun c hc => by
      simp only [𝒞                , 𝒥              , true_and] at hc ⊢
      intro e he
      exact hc e (hsub he)))
  rw [validDens_image_strictMono ht A f hf H₁ (ψ ∘ φ'), hcomp] at h2
  exact h1.trans h2

/-!
### Section 3b: Contiguous interval cloning (Cauchy-Schwarz + hypergraph Ramsey)
-/

def cloneEmb1 (k lo hi : ℕ) (_hlo : lo ≤ hi) (_hhi : hi ≤ k) :
    Fin k → Fin (k + (hi - lo)) := fun x =>
  if _h : x.val < hi then ⟨x.val, by omega⟩
  else ⟨x.val + (hi - lo), by omega⟩

def cloneEmb2 (k lo hi : ℕ) (_hlo : lo ≤ hi) (_hhi : hi ≤ k) :
    Fin k → Fin (k + (hi - lo)) := fun x =>
  if _h : x.val < lo then ⟨x.val, by omega⟩
  else ⟨x.val + (hi - lo), by omega⟩

lemma cloneEmb1_val {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) (x : Fin k) :
    (cloneEmb1 k lo hi hlo hhi x).val = if x.val < hi then x.val else x.val + (hi - lo) := by
  dsimp only [cloneEmb1]
  split_ifs <;> rfl

lemma cloneEmb2_val {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) (x : Fin k) :
    (cloneEmb2 k lo hi hlo hhi x).val = if x.val < lo then x.val else x.val + (hi - lo) := by
  dsimp only [cloneEmb2]
  split_ifs <;> rfl

lemma cloneEmb1_strictMono {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    StrictMono (cloneEmb1 k lo hi hlo hhi) := by
  intro x y hxy
  change (cloneEmb1 k lo hi hlo hhi x).val < (cloneEmb1 k lo hi hlo hhi y).val
  rw [cloneEmb1_val, cloneEmb1_val]
  split_ifs <;> omega

lemma cloneEmb2_strictMono {k lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    StrictMono (cloneEmb2 k lo hi hlo hhi) := by
  intro x y hxy
  change (cloneEmb2 k lo hi hlo hhi x).val < (cloneEmb2 k lo hi hlo hhi y).val
  rw [cloneEmb2_val, cloneEmb2_val]
  split_ifs <;> omega

def cloneInterval {k : ℕ} (H : Triples k) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    Triples (k + (hi - lo)) :=
  H.image (mapTriple (cloneEmb1 k lo hi hlo hhi)) ∪
  H.image (mapTriple (cloneEmb2 k lo hi hlo hhi))

lemma sq_sum_fin (B : ℕ) (x : Fin B → ℝ) :
    (∑ p : Fin B, x p) ^ 2 =
      (∑ p : Fin B, (x p) ^ 2) +
      2 * ∑ q ∈ (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter
        (fun r => r.1 < r.2), x q.1 * x q.2 := by
  let Slt := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.1 < r.2)
  let Sgt := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.2 < r.1)
  let Seq := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.1 = r.2)
  have hpart : (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)) = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, b⟩
    simp only [Seq, Slt, Sgt, 𝒴               , 𝒞                , 𝒯                 ,
      𝒥              , true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [𝒿                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Seq, Slt, Sgt, 𝒴               , 𝒞                , 𝒯                 ,
      𝒥              , true_and] at h1 h2
    rcases h2 with hlt | hgt <;> subst h1 <;> exact lt_irrefl _ (by assumption)
  have hd2 : Disjoint Slt Sgt := by
    rw [𝒿                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, 𝒞                , 𝒯                 , 𝒥              , true_and] at h1 h2
    exact lt_asymm h1 h2
  have hsq : (∑ p : Fin B, x p) ^ 2 =
      ∑ q ∈ (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)), x q.1 * x q.2 := by
    rw [sq, 𝔇                 , ← 𝔥                  ]
  rw [hpart, 𝓢                hd1, 𝓢                hd2] at hsq
  have heq_sum : ∑ q ∈ Seq, x q.1 * x q.2 = ∑ p : Fin B, (x p) ^ 2 := by
    have hmap : Seq = 𝒜.image           (fun p : Fin B => (p, p)) := by
      ext ⟨a, b⟩
      simp only [Seq, 𝒞                , 𝒯                 , 𝒥              , true_and,
        𝒢               , Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨a, rfl, rfl⟩
      · rintro ⟨p, rfl, rfl⟩; rfl
    rw [hmap, 𝔑                (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
    apply 𝒬                rfl
    intro p _
    ring
  have hgt_sum : ∑ q ∈ Sgt, x q.1 * x q.2 = ∑ q ∈ Slt, x q.1 * x q.2 := by
    have hmap : Sgt = Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Sgt, Slt, 𝒞                , 𝒯                 , 𝒥              , true_and,
        𝒢               , Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨b, a, h, rfl, rfl⟩
      · rintro ⟨c, d, h, rfl, rfl⟩; exact h
    rw [hmap, 𝔑                (by intro p _ q _ h; exact Prod.swap_injective h)]
    apply 𝒬                rfl
    intro q _
    simp [mul_comm]
  change (∑ p : Fin B, x p) ^ 2 = (∑ p : Fin B, (x p) ^ 2) + 2 * ∑ q ∈ Slt, x q.1 * x q.2
  rw [hsq, heq_sum, hgt_sum]
  ring

lemma card_pairs_lt_fin (B : ℕ) :
    2 * ((𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter
      (fun r => r.1 < r.2)).card + B = B * B := by
  let Slt := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.1 < r.2)
  let Sgt := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.2 < r.1)
  let Seq := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.1 = r.2)
  have hpart : (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)) = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, b⟩
    simp only [Seq, Slt, Sgt, 𝒴               , 𝒞                , 𝒯                 ,
      𝒥              , true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [𝒿                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Seq, Slt, Sgt, 𝒴               , 𝒞                , 𝒯                 ,
      𝒥              , true_and] at h1 h2
    rcases h2 with hlt | hgt <;> subst h1 <;> exact lt_irrefl _ (by assumption)
  have hd2 : Disjoint Slt Sgt := by
    rw [𝒿                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, 𝒞                , 𝒯                 , 𝒥              , true_and] at h1 h2
    exact lt_asymm h1 h2
  have htot : (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).card = B * B := by
    simp
  have hseq : Seq.card = B := by
    have hmap : Seq = 𝒜.image           (fun p : Fin B => (p, p)) := by
      ext ⟨a, b⟩
      simp only [Seq, 𝒞                , 𝒯                 , 𝒥              , true_and,
        𝒢               , Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨a, rfl, rfl⟩
      · rintro ⟨p, rfl, rfl⟩; rfl
    rw [hmap, 𝒵                              _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  have hsgt : Sgt.card = Slt.card := by
    have hmap : Sgt = Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Sgt, Slt, 𝒞                , 𝒯                 , 𝒥              , true_and,
        𝒢               , Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨b, a, h, rfl, rfl⟩
      · rintro ⟨c, d, h, rfl, rfl⟩; exact h
    rw [hmap, 𝒵                              _ Prod.swap_injective]
  rw [hpart, 𝓀                             hd1, 𝓀                             hd2,
    hseq, hsgt] at htot
  change 2 * Slt.card + B = B * B
  omega

lemma clone_validDens_factor {k lo hi M t : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ k) (ht : 0 < t)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples k) (ψ_pq : Fin (k + (hi - lo)) → Fin M) :
    let U_S : Finset (Fin k × Fin k) :=
      𝒜.filter           (fun p => (p.1.val < lo ∨ hi ≤ p.1.val) ∧ (p.2.val < lo ∨ hi ≤ p.2.val))
    let extFrac : (Fin k → Fin M) → (↥U_S → Fin t) → ℝ := fun ψ c_S =>
      ((𝒜.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
        ∀ e ∈ H, tripleValid A ψ ((splitFun U_S).symm (c_S, c_T)) e)).card : ℝ) /
      ((t : ℝ) ^ U_Sᶜ.card)
    validDens A (cloneInterval H lo hi hlo hhi) ψ_pq =
      (∑ c_S : ↥U_S → Fin t,
        extFrac (ψ_pq ∘ cloneEmb1 k lo hi hlo hhi) c_S *
        extFrac (ψ_pq ∘ cloneEmb2 k lo hi hlo hhi) c_S) / ((t : ℝ) ^ U_S.card) := by
  classical
  let len := hi - lo
  let k' := k + len
  let ι₁ := cloneEmb1 k lo hi hlo hhi
  let ι₂ := cloneEmb2 k lo hi hlo hhi
  have hι₁ : StrictMono ι₁ := cloneEmb1_strictMono hlo hhi
  have hι₂ : StrictMono ι₂ := cloneEmb2_strictMono hlo hhi
  let U_S : Finset (Fin k × Fin k) :=
    𝒜.filter           (fun p => (p.1.val < lo ∨ hi ≤ p.1.val) ∧ (p.2.val < lo ∨ hi ≤ p.2.val))
  let U_S' : Finset (Fin k' × Fin k') :=
    𝒜.filter           (fun p =>
      (p.1.val < lo ∨ hi + len ≤ p.1.val) ∧ (p.2.val < lo ∨ hi + len ≤ p.2.val))
  have hι_eq_S : ∀ x : Fin k, (x.val < lo ∨ hi ≤ x.val) → ι₁ x = ι₂ x := by
    intro x hx
    apply Fin.ext
    dsimp only [ι₁, ι₂, cloneEmb1, cloneEmb2]
    rcases hx with hlt | hge
    · have h1 : x.val < hi := lt_of_lt_of_le hlt hlo
      simp [hlt, h1]
    · have h1 : ¬ x.val < hi := not_lt.mpr hge
      have h2 : ¬ x.val < lo := not_lt.mpr (le_trans hlo hge)
      simp [h1, h2]
  have hι₁_mem_S' : ∀ x : Fin k, (x.val < lo ∨ hi ≤ x.val) →
      ((ι₁ x).val < lo ∨ hi + len ≤ (ι₁ x).val) := by
    intro x hx
    dsimp only [ι₁, cloneEmb1]
    rcases hx with hlt | hge
    · have h1 : x.val < hi := lt_of_lt_of_le hlt hlo
      simp [h1, hlt]
    · have h1 : ¬ x.val < hi := not_lt.mpr hge
      simp only [h1, dite_false]
      right; omega
  let mapP₁ : Fin k × Fin k → Fin k' × Fin k' := fun p => (ι₁ p.1, ι₁ p.2)
  let mapP₂ : Fin k × Fin k → Fin k' × Fin k' := fun p => (ι₂ p.1, ι₂ p.2)
  have hmapP₁_inj : 𝓫                  mapP₁ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [mapP₁, Prod.mk.injEq] at h
    exact Prod.ext (hι₁.injective h.1) (hι₁.injective h.2)
  have hmapP₂_inj : 𝓫                  mapP₂ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [mapP₂, Prod.mk.injEq] at h
    exact Prod.ext (hι₂.injective h.1) (hι₂.injective h.2)
  have hS'_eq : U_S' = U_S.image mapP₁ := by
    ext ⟨a, b⟩
    simp only [U_S', U_S, 𝒞                , 𝒥              , true_and, 𝒢               ,
      mapP₁, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb⟩
      let x : Fin k := if h : a.val < lo then ⟨a.val, by omega⟩ else ⟨a.val - len, by omega⟩
      let y : Fin k := if h : b.val < lo then ⟨b.val, by omega⟩ else ⟨b.val - len, by omega⟩
      have hx_val : x.val = if a.val < lo then a.val else a.val - len := by
        dsimp only [x]; split_ifs <;> rfl
      have hy_val : y.val = if b.val < lo then b.val else b.val - len := by
        dsimp only [y]; split_ifs <;> rfl
      refine ⟨x, y, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hx_val]; split_ifs <;> omega
      · rw [hy_val]; split_ifs <;> omega
      · apply Fin.ext
        change (cloneEmb1 k lo hi hlo hhi x).val = a.val
        rw [cloneEmb1_val, hx_val]
        split_ifs <;> omega
      · apply Fin.ext
        change (cloneEmb1 k lo hi hlo hhi y).val = b.val
        rw [cloneEmb1_val, hy_val]
        split_ifs <;> omega
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
      exact ⟨hι₁_mem_S' x hx, hι₁_mem_S' y hy⟩
  have hU_S'_card : U_S'.card = U_S.card := by
    rw [hS'_eq, 𝒵                              _ hmapP₁_inj]
  let eS : ↥U_S ≃ ↥U_S' :=
    Equiv.ofBijective
      (fun p => ⟨mapP₁ p.1, by rw [hS'_eq]; exact 𝒢.mpr                ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h => Subtype.ext (hmapP₁_inj (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
         rw [hS'_eq] at hq
         rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let V₁ : Finset (Fin k' × Fin k') := U_Sᶜ.image mapP₁
  let V₂ : Finset (Fin k' × Fin k') := U_Sᶜ.image mapP₂
  have hV₁_sub : V₁ ⊆ U_S'ᶜ := by
    intro q hq
    rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
    simp only [𝒹               , U_S, U_S', 𝒞                , 𝒥              , true_and] at hp ⊢
    intro h
    apply hp
    constructor
    · have h1 := h.1
      change (cloneEmb1 k lo hi hlo hhi p.1).val < lo ∨ hi + len ≤ (cloneEmb1 k lo hi hlo hhi p.1).val at h1
      rw [cloneEmb1_val] at h1
      split_ifs at h1 <;> omega
    · have h2 := h.2
      change (cloneEmb1 k lo hi hlo hhi p.2).val < lo ∨ hi + len ≤ (cloneEmb1 k lo hi hlo hhi p.2).val at h2
      rw [cloneEmb1_val] at h2
      split_ifs at h2 <;> omega
  have hV₂_sub : V₂ ⊆ U_S'ᶜ := by
    intro q hq
    rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
    simp only [𝒹               , U_S, U_S', 𝒞                , 𝒥              , true_and] at hp ⊢
    intro h
    apply hp
    constructor
    · have h1 := h.1
      change (cloneEmb2 k lo hi hlo hhi p.1).val < lo ∨ hi + len ≤ (cloneEmb2 k lo hi hlo hhi p.1).val at h1
      rw [cloneEmb2_val] at h1
      split_ifs at h1 <;> omega
    · have h2 := h.2
      change (cloneEmb2 k lo hi hlo hhi p.2).val < lo ∨ hi + len ≤ (cloneEmb2 k lo hi hlo hhi p.2).val at h2
      rw [cloneEmb2_val] at h2
      split_ifs at h2 <;> omega
  have hV_disj : Disjoint V₁ V₂ := by
    rw [𝒿                   ]
    intro q h1 h2
    rcases 𝒢.mp                h1 with ⟨p₁, hp₁, rfl⟩
    rcases 𝒢.mp                h2 with ⟨p₂, hp₂, heq⟩
    simp only [𝒹               , U_S, 𝒞                , 𝒥              , true_and] at hp₁
    simp only [mapP₁, mapP₂, Prod.mk.injEq] at heq
    have h1v : (cloneEmb2 k lo hi hlo hhi p₂.1).val = (cloneEmb1 k lo hi hlo hhi p₁.1).val :=
      congrArg Fin.val heq.1
    have h2v : (cloneEmb2 k lo hi hlo hhi p₂.2).val = (cloneEmb1 k lo hi hlo hhi p₁.2).val :=
      congrArg Fin.val heq.2
    rw [cloneEmb1_val, cloneEmb2_val] at h1v h2v
    split_ifs at h1v h2v <;> omega
  have hV₁_card : V₁.card = U_Sᶜ.card := 𝒵                              _ hmapP₁_inj
  have hV₂_card : V₂.card = U_Sᶜ.card := 𝒵                              _ hmapP₂_inj
  let eV₁ : ↥U_Sᶜ ≃ ↥V₁ :=
    Equiv.ofBijective (fun p => ⟨mapP₁ p.1, 𝒢.mpr                ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h => Subtype.ext (hmapP₁_inj (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
         rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let eV₂ : ↥U_Sᶜ ≃ ↥V₂ :=
    Equiv.ofBijective (fun p => ⟨mapP₂ p.1, 𝒢.mpr                ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q h => Subtype.ext (hmapP₂_inj (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
         rcases 𝒢.mp                hq with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let extCount : (Fin k → Fin M) → (↥U_S → Fin t) → ℕ := fun ψ c_S =>
    (𝒜.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
      ∀ e ∈ H, tripleValid A ψ ((splitFun U_S).symm (c_S, c_T)) e)).card
  have hmain_count : validCount A (cloneInterval H lo hi hlo hhi) ψ_pq =
      (∑ c_S : ↥U_S → Fin t, extCount (ψ_pq ∘ ι₁) c_S * extCount (ψ_pq ∘ ι₂) c_S) *
        t ^ (U_S'ᶜ \ (V₁ ∪ V₂)).card := by
    unfold validCount
    rw [card_filter_split U_S']
    let eSF : (↥U_S → Fin t) ≃ (↥U_S' → Fin t) := Equiv.arrowCongr eS (Equiv.refl (Fin t))
    rw [← Equiv.sum_comp eSF, 𝓽             ]
    apply 𝒬                rfl
    intro c_S _
    let c_S' : ↥U_S' → Fin t := eSF c_S
    have hcS'_eq : ∀ p : ↥U_S, c_S' (eS p) = c_S p := fun p => by
      simp [c_S', eSF]
    let Q₁ : (↥V₁ → Fin t) → Prop := fun g₁ =>
      ∀ e ∈ H, tripleValid A (ψ_pq ∘ ι₁) ((splitFun U_S).symm (c_S, g₁ ∘ eV₁)) e
    let Q₂ : (↥V₂ → Fin t) → Prop := fun g₂ =>
      ∀ e ∈ H, tripleValid A (ψ_pq ∘ ι₂) ((splitFun U_S).symm (c_S, g₂ ∘ eV₂)) e
    let Q₁₂ : (↥(V₁ ∪ V₂) → Fin t) → Prop := fun g =>
      Q₁ (fun x => g ⟨x.1, 𝒩                     V₂ x.2⟩) ∧
      Q₂ (fun x => g ⟨x.1, 𝒦                      V₁ x.2⟩)
    have hfilt_eq :
        𝒜.filter           (fun c_T' : ↥U_S'ᶜ → Fin t =>
          ∀ e ∈ cloneInterval H lo hi hlo hhi,
            tripleValid A ψ_pq ((splitFun U_S').symm (c_S', c_T')) e) =
        𝒜.filter           (fun c_T' : ↥U_S'ᶜ → Fin t =>
          Q₁₂ (fun x => c_T' ⟨x.1, 𝓹                   hV₁_sub hV₂_sub x.2⟩)) := by
      ext c_T'
      simp only [𝒞                , 𝒥              , true_and, cloneInterval, 𝒴               ,
        𝒢               ]
      have hval₁ : ∀ p : Fin k × Fin k,
          (splitFun U_S').symm (c_S', c_T') (mapP₁ p) =
            (splitFun U_S).symm (c_S, (fun x : ↥V₁ => c_T' ⟨x.1, hV₁_sub x.2⟩) ∘ eV₁) p := by
        intro p
        by_cases hp : p ∈ U_S
        · have hp' : mapP₁ p ∈ U_S' := by rw [hS'_eq]; exact 𝒢.mpr                ⟨p, hp, rfl⟩
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_true]
          exact hcS'_eq ⟨p, hp⟩
        · have hp' : mapP₁ p ∉ U_S' := by
            intro hmem
            rw [hS'_eq] at hmem
            rcases 𝒢.mp                hmem with ⟨q, hq, heq⟩
            exact hp (hmapP₁_inj heq ▸ hq)
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_false, 𝒾                  , eV₁]
          rfl
      have hval₂ : ∀ p : Fin k × Fin k,
          (splitFun U_S').symm (c_S', c_T') (mapP₂ p) =
            (splitFun U_S).symm (c_S, (fun x : ↥V₂ => c_T' ⟨x.1, hV₂_sub x.2⟩) ∘ eV₂) p := by
        intro p
        by_cases hp : p ∈ U_S
        · have hpS := (𝒞.mp                 hp).2
          have hmap_eq : mapP₂ p = mapP₁ p :=
            Prod.ext (hι_eq_S p.1 hpS.1).symm (hι_eq_S p.2 hpS.2).symm
          have hp' : mapP₂ p ∈ U_S' := by
            rw [hmap_eq, hS'_eq]; exact 𝒢.mpr                ⟨p, hp, rfl⟩
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_true]
          have hsub : (⟨mapP₂ p, hp'⟩ : ↥U_S') = eS ⟨p, hp⟩ := Subtype.ext hmap_eq
          rw [hsub]
          exact hcS'_eq ⟨p, hp⟩
        · have hp' : mapP₂ p ∉ U_S' := by
            have hmemV₂ : mapP₂ p ∈ V₂ := 𝒢.mpr                ⟨p, 𝒹.mpr                hp, rfl⟩
            exact 𝒹.mp                (hV₂_sub hmemV₂)
          simp only [splitFun, Equiv.coe_fn_symm_mk, hp, hp', dite_false, 𝒾                  , eV₂]
          rfl
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · intro e he
          have h := hall (mapTriple ι₁ e) (Or.inl ⟨e, he, rfl⟩)
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒾                  ] at h ⊢
          rw [← hval₁ (e.1, e.2.1), ← hval₁ (e.2.1, e.2.2), ← hval₁ (e.1, e.2.2)]
          exact h
        · intro e he
          have h := hall (mapTriple ι₂ e) (Or.inr ⟨e, he, rfl⟩)
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒾                  ] at h ⊢
          rw [← hval₂ (e.1, e.2.1), ← hval₂ (e.2.1, e.2.2), ← hval₂ (e.1, e.2.2)]
          exact h
      · rintro ⟨h1, h2⟩ e (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩)
        · have h := h1 e₀ he₀
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒾                  ] at h ⊢
          rw [hval₁ (e₀.1, e₀.2.1), hval₁ (e₀.2.1, e₀.2.2), hval₁ (e₀.1, e₀.2.2)]
          exact h
        · have h := h2 e₀ he₀
          unfold tripleValid at h ⊢
          simp only [mapTriple, 𝒾                  ] at h ⊢
          rw [hval₂ (e₀.1, e₀.2.1), hval₂ (e₀.2.1, e₀.2.2), hval₂ (e₀.1, e₀.2.2)]
          exact h
    rw [hfilt_eq, card_filter_restrict_sub (𝓹                   hV₁_sub hV₂_sub) Q₁₂,
      card_filter_disj_prod hV_disj Q₁ Q₂, 𝒻               ]
    have hQ₁ : (𝒜.filter           Q₁).card = extCount (ψ_pq ∘ ι₁) c_S := by
      symm
      exact card_filter_equiv_domain eV₁ _ Q₁ (fun _ => Iff.rfl)
    have hQ₂ : (𝒜.filter           Q₂).card = extCount (ψ_pq ∘ ι₂) c_S := by
      symm
      exact card_filter_equiv_domain eV₂ _ Q₂ (fun _ => Iff.rfl)
    rw [hQ₁, hQ₂]
  have hexp_eq :
      U_S.card + U_Sᶜ.card + U_Sᶜ.card + (U_S'ᶜ \ (V₁ ∪ V₂)).card = k' * k' := by
    have h1 : (V₁ ∪ V₂).card + (U_S'ᶜ \ (V₁ ∪ V₂)).card = U_S'ᶜ.card := by
      rw [add_comm]
      exact 𝓚                                  (𝓹                   hV₁_sub hV₂_sub)
    have h2 : (V₁ ∪ V₂).card = U_Sᶜ.card + U_Sᶜ.card := by
      rw [𝓀                             hV_disj, hV₁_card, hV₂_card]
    have h3 : U_S'.card + U_S'ᶜ.card = k' * k' := by
      have h := 𝓭                          U_S'
      simp only [𝓜                , 𝒻               ] at h
      exact h
    omega
  dsimp only
  unfold validDens
  rw [hmain_count]
  have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
  have hne1 : (t : ℝ) ^ (U_S'ᶜ \ (V₁ ∪ V₂)).card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  have hne2 : (t : ℝ) ^ U_Sᶜ.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  have hne3 : (t : ℝ) ^ U_S.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
  push_cast
  have hpow : (t : ℝ) ^ (k' * k') =
      ((t : ℝ) ^ U_S.card * ((t : ℝ) ^ U_Sᶜ.card * (t : ℝ) ^ U_Sᶜ.card)) *
        (t : ℝ) ^ (U_S'ᶜ \ (V₁ ∪ V₂)).card := by
    rw [← hexp_eq, pow_add, pow_add, pow_add]
    ring
  rw [hpow, mul_div_mul_right _ _ hne1]
  have hsum_div :
      (∑ c_S : ↥U_S → Fin t,
        ((extCount (ψ_pq ∘ ι₁) c_S : ℝ) / (t : ℝ) ^ U_Sᶜ.card) *
        ((extCount (ψ_pq ∘ ι₂) c_S : ℝ) / (t : ℝ) ^ U_Sᶜ.card)) =
      (∑ c_S : ↥U_S → Fin t, (extCount (ψ_pq ∘ ι₁) c_S : ℝ) * (extCount (ψ_pq ∘ ι₂) c_S : ℝ)) /
        ((t : ℝ) ^ U_Sᶜ.card * (t : ℝ) ^ U_Sᶜ.card) := by
    rw [𝓸             ]
    apply 𝒬                rfl
    intro c_S _
    ring
  rw [hsum_div, div_div, mul_comm ((t : ℝ) ^ U_S.card)]

lemma hasDenseCopies_clone_interval {k : ℕ} (H : Triples k)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ k)
    (hH : HasDenseCopies H) :
    HasDenseCopies (cloneInterval H lo hi hlo hhi) := by
  classical
  let len := hi - lo
  let k' := k + len
  intro θ hθ
  obtain ⟨η, hη, hM_H⟩ := hH θ hθ
  let η' : ℝ := η ^ 2 / 2
  have hη' : 0 < η' := by positivity
  let B : ℕ := max 2 (𝓋        (2 / η ^ 2) + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_gt : (2 / η ^ 2 : ℝ) < (B : ℝ) := by
    have h1 : (2 / η ^ 2 : ℝ) ≤ (𝓋        (2 / η ^ 2) : ℝ) := 𝓲           _
    have h2 : 𝓋        (2 / η ^ 2) + 1 ≤ B := le_max_right _ _
    have h3 : (𝓋        (2 / η ^ 2) : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h2
    linarith
  let N_bad : ℕ := (k - len) + B * len
  refine ⟨η', hη', fun M' => ?_⟩
  obtain ⟨N_ram, hRam⟩ := ramsey_ordered_k k' M' N_bad
  obtain ⟨M, hM⟩ := hM_H N_ram
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ_ram, hψ_ram, hH_dens⟩ := hM t ht A hA
  let P : (Fin k' → Fin N_ram) → Prop := fun φ =>
    η' ≤ validDens A (cloneInterval H lo hi hlo hhi) (ψ_ram ∘ φ)
  rcases hRam P with ⟨ρ, hρ, hgood⟩ | ⟨ρ, hρ, hbad⟩
  · refine ⟨ψ_ram ∘ ρ, hψ_ram.comp hρ, fun φ hφ => ?_⟩
    simpa [P, 𝔁                  ] using hgood φ hφ
  · exfalso
    -- Construct B single embeddings ψ_p and pair embeddings ψ_pq inside Fin N_bad
    let ψ_p : Fin B → Fin k → Fin N_bad := fun p x =>
      if h1 : x.val < lo then ⟨x.val, by omega⟩
      else if h2 : x.val < hi then
        ⟨lo + p.val * len + (x.val - lo), by
          have hp : p.val + 1 ≤ B := 𝓊                 p.isLt
          have hmul : (p.val + 1) * len ≤ B * len := 𝓎                    len hp
          have hexp : (p.val + 1) * len = p.val * len + len := by ring
          omega⟩
      else
        ⟨x.val + (B - 1) * len, by
          have hmul : B * len = (B - 1) * len + len := by
            have hB1 : 1 ≤ B := by omega
            calc B * len = ((B - 1) + 1) * len := by rw [𝓯                  hB1]
              _ = (B - 1) * len + len := by ring
          omega⟩
    have hψ_p_val : ∀ p x, (ψ_p p x).val =
        if x.val < lo then x.val
        else if x.val < hi then lo + p.val * len + (x.val - lo)
        else x.val + (B - 1) * len := by
      intro p x
      dsimp only [ψ_p]
      split_ifs <;> rfl
    have hψ_p_sm : ∀ p : Fin B, StrictMono (ψ_p p) := by
      intro p x y hxy
      change (ψ_p p x).val < (ψ_p p y).val
      rw [hψ_p_val, hψ_p_val]
      have hp : p.val + 1 ≤ B := 𝓊                 p.isLt
      have hmul1 : p.val * len + len ≤ B * len := by
        have h := 𝓎                    len hp
        linarith [show (p.val + 1) * len = p.val * len + len by ring]
      have hmul2 : B * len = (B - 1) * len + len := by
        have hB1 : 1 ≤ B := by omega
        calc B * len = ((B - 1) + 1) * len := by rw [𝓯                  hB1]
          _ = (B - 1) * len + len := by ring
      split_ifs <;> omega
    let ψ_pq : ∀ p q : Fin B, p < q → Fin k' → Fin N_bad := fun p q hpq y =>
      if h1 : y.val < lo then ⟨y.val, by omega⟩
      else if h2 : y.val < hi then
        ⟨lo + p.val * len + (y.val - lo), by
          have hp : p.val + 1 ≤ B := 𝓊                 p.isLt
          have hmul : (p.val + 1) * len ≤ B * len := 𝓎                    len hp
          have hexp : (p.val + 1) * len = p.val * len + len := by ring
          omega⟩
      else if h3 : y.val < hi + len then
        ⟨lo + q.val * len + (y.val - hi), by
          have hq : q.val + 1 ≤ B := 𝓊                 q.isLt
          have hmul : (q.val + 1) * len ≤ B * len := 𝓎                    len hq
          have hexp : (q.val + 1) * len = q.val * len + len := by ring
          omega⟩
      else
        ⟨y.val + (B - 2) * len, by
          have hmul : B * len = (B - 2) * len + 2 * len := by
            calc B * len = ((B - 2) + 2) * len := by rw [𝓯                  hB2]
              _ = (B - 2) * len + 2 * len := by ring
          omega⟩
    have hψ_pq_val : ∀ p q hpq y, (ψ_pq p q hpq y).val =
        if y.val < lo then y.val
        else if y.val < hi then lo + p.val * len + (y.val - lo)
        else if y.val < hi + len then lo + q.val * len + (y.val - hi)
        else y.val + (B - 2) * len := by
      intro p q hpq y
      dsimp only [ψ_pq]
      split_ifs <;> rfl
    have hψ_pq_sm : ∀ (p q : Fin B) (hpq : p < q), StrictMono (ψ_pq p q hpq) := by
      intro p q hpq x y hxy
      change (ψ_pq p q hpq x).val < (ψ_pq p q hpq y).val
      rw [hψ_pq_val p q hpq, hψ_pq_val p q hpq]
      have hpmul : p.val * len + len ≤ q.val * len := by
        have h1 : p.val + 1 ≤ q.val := 𝓊                 hpq
        have h2 := 𝓎                    len h1
        linarith [show (p.val + 1) * len = p.val * len + len by ring]
      have hqmul : q.val * len + len ≤ B * len := by
        have h1 : q.val + 1 ≤ B := 𝓊                 q.isLt
        have h2 := 𝓎                    len h1
        linarith [show (q.val + 1) * len = q.val * len + len by ring]
      have hBmul : B * len = (B - 2) * len + 2 * len := by
        calc B * len = ((B - 2) + 2) * len := by rw [𝓯                  hB2]
          _ = (B - 2) * len + 2 * len := by ring
      split_ifs <;> omega
    have hcomp1 : ∀ (p q : Fin B) (hpq : p < q),
        ψ_pq p q hpq ∘ cloneEmb1 k lo hi hlo hhi = ψ_p p := by
      intro p q hpq
      funext x
      apply Fin.ext
      change (ψ_pq p q hpq (cloneEmb1 k lo hi hlo hhi x)).val = (ψ_p p x).val
      rw [hψ_pq_val p q hpq, hψ_p_val, cloneEmb1_val]
      have hBmul1 : (B - 1) * len = len + (B - 2) * len := by
        have h1 : B - 1 = 1 + (B - 2) := by omega
        rw [h1]; ring
      split_ifs <;> omega
    have hcomp2 : ∀ (p q : Fin B) (hpq : p < q),
        ψ_pq p q hpq ∘ cloneEmb2 k lo hi hlo hhi = ψ_p q := by
      intro p q hpq
      funext x
      apply Fin.ext
      change (ψ_pq p q hpq (cloneEmb2 k lo hi hlo hhi x)).val = (ψ_p q x).val
      rw [hψ_pq_val p q hpq, hψ_p_val, cloneEmb2_val]
      have hBmul1 : (B - 1) * len = len + (B - 2) * len := by
        have h1 : B - 1 = 1 + (B - 2) := by omega
        rw [h1]; ring
      split_ifs <;> omega
    let U_S : Finset (Fin k × Fin k) :=
      𝒜.filter           (fun p => (p.1.val < lo ∨ hi ≤ p.1.val) ∧ (p.2.val < lo ∨ hi ≤ p.2.val))
    let f : Fin B → (↥U_S → Fin t) → ℝ := fun p c_S =>
      ((𝒜.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
        ∀ e ∈ H, tripleValid A (ψ_ram ∘ ρ ∘ ψ_p p) ((splitFun U_S).symm (c_S, c_T)) e)).card : ℝ) /
      ((t : ℝ) ^ U_Sᶜ.card)
    have hf_le1 : ∀ p c_S, f p c_S ≤ 1 := by
      intro p c_S
      dsimp only [f]
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ U_Sᶜ.card := pow_pos (𝒶.mpr            ht) _
      rw [div_le_one ht_pos]
      have hc : (𝒜.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
          ∀ e ∈ H, tripleValid A (ψ_ram ∘ ρ ∘ ψ_p p) ((splitFun U_S).symm (c_S, c_T)) e)).card ≤
          t ^ U_Sᶜ.card := by
        have h := 𝓅                   (𝒜.filter           (fun c_T : ↥U_Sᶜ → Fin t =>
          ∀ e ∈ H, tripleValid A (ψ_ram ∘ ρ ∘ ψ_p p) ((splitFun U_S).symm (c_S, c_T)) e))
        rw [𝓔               , 𝓖               , 𝒻               ] at h
        exact h
      exact_mod_cast hc
    have hf_nn : ∀ p c_S, 0 ≤ f p c_S := fun p c_S => by
      dsimp only [f]; positivity
    have hdens_p : ∀ p : Fin B,
        (∑ c_S : ↥U_S → Fin t, f p c_S) / ((t : ℝ) ^ U_S.card) =
          validDens A H (ψ_ram ∘ ρ ∘ ψ_p p) := by
      intro p
      unfold validDens validCount
      rw [card_filter_split U_S]
      have hcard_sum : U_S.card + U_Sᶜ.card = k * k := by
        have h := 𝓭                          U_S
        simp only [𝓜                , 𝒻               ] at h
        exact h
      rw [← hcard_sum, pow_add, 𝓘           ]
      simp only [f, ← 𝓸             , div_div, mul_comm ((t : ℝ) ^ U_S.card)]
    have hmean : (B : ℝ) * η * (t : ℝ) ^ U_S.card ≤
        ∑ c_S : ↥U_S → Fin t, ∑ p : Fin B, f p c_S := by
      rw [𝓦              ]
      have hterm : ∀ p : Fin B, η * (t : ℝ) ^ U_S.card ≤ ∑ c_S : ↥U_S → Fin t, f p c_S := by
        intro p
        have h1 : η ≤ validDens A H (ψ_ram ∘ (ρ ∘ ψ_p p)) := hH_dens (ρ ∘ ψ_p p) (hρ.comp (hψ_p_sm p))
        have h2 : ψ_ram ∘ (ρ ∘ ψ_p p) = ψ_ram ∘ ρ ∘ ψ_p p := rfl
        rw [h2, ← hdens_p p] at h1
        have ht_pos : (0 : ℝ) < (t : ℝ) ^ U_S.card := pow_pos (𝒶.mpr            ht) _
        exact (le_div_iff₀ ht_pos).mp h1
      calc (B : ℝ) * η * (t : ℝ) ^ U_S.card
          = ∑ _p : Fin B, η * (t : ℝ) ^ U_S.card := by
            rw [𝒰               , 𝓂               , 𝒻               , nsmul_eq_mul]; ring
        _ ≤ ∑ p : Fin B, ∑ c_S : ↥U_S → Fin t, f p c_S :=
            𝒱                 (fun p _ => hterm p)
    have hCS : ((B : ℝ) * η * (t : ℝ) ^ U_S.card) ^ 2 ≤
        ((t : ℝ) ^ U_S.card) * ∑ c_S : ↥U_S → Fin t, (∑ p : Fin B, f p c_S) ^ 2 := by
      have hcard : ((𝒜           : Finset (↥U_S → Fin t)).card : ℝ) = (t : ℝ) ^ U_S.card := by
        rw [𝓂               , 𝓔               , 𝓖               , 𝒻               , 𝔃           ]
      have hsq := sq_sum_le_card_mul_sum_sq (𝒜           : Finset (↥U_S → Fin t))
        (fun c_S => ∑ p : Fin B, f p c_S)
      rw [hcard] at hsq
      have hnn : 0 ≤ (B : ℝ) * η * (t : ℝ) ^ U_S.card := by positivity
      exact (pow_le_pow_left₀ hnn hmean 2).trans hsq
    let Slt := (𝒜           ×ˢ 𝒜           : Finset (Fin B × Fin B)).filter (fun r => r.1 < r.2)
    have hexp_sum :
        ∑ c_S : ↥U_S → Fin t, (∑ p : Fin B, f p c_S) ^ 2 ≤
          (B : ℝ) * (t : ℝ) ^ U_S.card +
          2 * ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S := by
      have h1 : ∀ c_S : ↥U_S → Fin t,
          (∑ p : Fin B, f p c_S) ^ 2 ≤
            (B : ℝ) + 2 * ∑ q ∈ Slt, f q.1 c_S * f q.2 c_S := by
        intro c_S
        rw [sq_sum_fin B (fun p => f p c_S)]
        have hdiag : ∑ p : Fin B, (f p c_S) ^ 2 ≤ (B : ℝ) := by
          calc ∑ p : Fin B, (f p c_S) ^ 2
              ≤ ∑ _p : Fin B, (1 : ℝ) := by
                apply 𝒱                
                intro p _
                have hle := hf_le1 p c_S
                have hnn := hf_nn p c_S
                nlinarith
            _ = (B : ℝ) := by simp
        linarith
      calc ∑ c_S : ↥U_S → Fin t, (∑ p : Fin B, f p c_S) ^ 2
          ≤ ∑ c_S : ↥U_S → Fin t, ((B : ℝ) + 2 * ∑ q ∈ Slt, f q.1 c_S * f q.2 c_S) :=
            𝒱                 (fun c_S _ => h1 c_S)
        _ = (∑ _c_S : ↥U_S → Fin t, (B : ℝ)) +
            2 * ∑ c_S : ↥U_S → Fin t, ∑ q ∈ Slt, f q.1 c_S * f q.2 c_S := by
            rw [𝓒                     , ← 𝓠             ]
        _ = (B : ℝ) * (t : ℝ) ^ U_S.card +
            2 * ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S := by
            rw [𝒰               , 𝓂               , 𝓔               , 𝓖               ,
              𝒻               , nsmul_eq_mul, 𝔃           , mul_comm ((t : ℝ) ^ U_S.card)]
            congr 2
            exact 𝓦              
    have hbad_pair : ∀ q ∈ Slt,
        ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S < η' * (t : ℝ) ^ U_S.card := by
      intro q hq
      have hlt : q.1 < q.2 := (𝒞.mp                 hq).2
      have hnot := hbad (ψ_pq q.1 q.2 hlt) (hψ_pq_sm q.1 q.2 hlt)
      dsimp only [P] at hnot
      push Not at hnot
      have hfac := clone_validDens_factor hlo hhi ht A H (ψ_ram ∘ (ρ ∘ ψ_pq q.1 q.2 hlt))
      have hc1 : (ψ_ram ∘ (ρ ∘ ψ_pq q.1 q.2 hlt)) ∘ cloneEmb1 k lo hi hlo hhi =
          ψ_ram ∘ ρ ∘ ψ_p q.1 := by
        change ψ_ram ∘ ρ ∘ (ψ_pq q.1 q.2 hlt ∘ cloneEmb1 k lo hi hlo hhi) = ψ_ram ∘ ρ ∘ ψ_p q.1
        rw [hcomp1 q.1 q.2 hlt]
      have hc2 : (ψ_ram ∘ (ρ ∘ ψ_pq q.1 q.2 hlt)) ∘ cloneEmb2 k lo hi hlo hhi =
          ψ_ram ∘ ρ ∘ ψ_p q.2 := by
        change ψ_ram ∘ ρ ∘ (ψ_pq q.1 q.2 hlt ∘ cloneEmb2 k lo hi hlo hhi) = ψ_ram ∘ ρ ∘ ψ_p q.2
        rw [hcomp2 q.1 q.2 hlt]
      dsimp only at hfac
      rw [hc1, hc2] at hfac
      rw [hfac] at hnot
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ U_S.card := pow_pos (𝒶.mpr            ht) _
      exact (div_lt_iff₀ ht_pos).mp hnot
    have hSlt_ne : Slt.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [Slt]
    have hsum_bad :
        ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S <
          (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card) := by
      calc ∑ q ∈ Slt, ∑ c_S : ↥U_S → Fin t, f q.1 c_S * f q.2 c_S
          < ∑ _q ∈ Slt, η' * (t : ℝ) ^ U_S.card := 𝓥                             hSlt_ne hbad_pair
        _ = (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card) := by
            rw [𝒰               , nsmul_eq_mul]
    have htU_pos : (0 : ℝ) < (t : ℝ) ^ U_S.card := pow_pos (𝒶.mpr            ht) _
    have hcomb : (B : ℝ) ^ 2 * η ^ 2 * (t : ℝ) ^ U_S.card <
        (B : ℝ) * (t : ℝ) ^ U_S.card + 2 * (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card) := by
      have h1 : ((B : ℝ) * η * (t : ℝ) ^ U_S.card) ^ 2 <
          ((t : ℝ) ^ U_S.card) *
            ((B : ℝ) * (t : ℝ) ^ U_S.card + 2 * (Slt.card : ℝ) * (η' * (t : ℝ) ^ U_S.card)) := by
        apply lt_of_le_of_lt hCS
        apply mul_lt_mul_of_pos_left _ htU_pos
        linarith
      have h2 : ((B : ℝ) * η * (t : ℝ) ^ U_S.card) ^ 2 =
          ((t : ℝ) ^ U_S.card) * ((B : ℝ) ^ 2 * η ^ 2 * (t : ℝ) ^ U_S.card) := by ring
      rw [h2] at h1
      exact lt_of_mul_lt_mul_left h1 htU_pos.le
    have hdiv : (B : ℝ) ^ 2 * η ^ 2 < (B : ℝ) + 2 * (Slt.card : ℝ) * η' := by
      have h1 : ((B : ℝ) ^ 2 * η ^ 2) * (t : ℝ) ^ U_S.card <
          ((B : ℝ) + 2 * (Slt.card : ℝ) * η') * (t : ℝ) ^ U_S.card := by
        linarith
      exact lt_of_mul_lt_mul_right h1 htU_pos.le
    have hSlt_card : 2 * (Slt.card : ℝ) ≤ (B : ℝ) ^ 2 := by
      have h := card_pairs_lt_fin B
      have hr : (2 : ℝ) * (Slt.card : ℝ) + (B : ℝ) = (B : ℝ) * (B : ℝ) := by exact_mod_cast h
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := 𝒸               B
      nlinarith
    have hfinal : (B : ℝ) ^ 2 * (η ^ 2 / 2) < (B : ℝ) := by
      have hη'_eq : η' = η ^ 2 / 2 := rfl
      have h1 : 2 * (Slt.card : ℝ) * η' ≤ (B : ℝ) ^ 2 * (η ^ 2 / 2) := by
        rw [hη'_eq]
        exact mul_le_mul_of_nonneg_right hSlt_card (by positivity)
      linarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB_lt : (B : ℝ) * (η ^ 2 / 2) < 1 := by
      have h1 : (B : ℝ) * ((B : ℝ) * (η ^ 2 / 2)) < (B : ℝ) * 1 := by linarith
      exact lt_of_mul_lt_mul_left h1 hB_pos.le
    have hcontra : 1 < (B : ℝ) * (η ^ 2 / 2) := by
      have hη2 : 0 < η ^ 2 := pow_pos hη 2
      have h1 := (div_lt_iff₀ hη2).mp hB_gt
      linarith
    linarith

/-!
### Section 4: Constructing the universal 3-partite link K3m and multi-left Um
-/

def K3m (m : ℕ) : Triples (3 * m + 1) :=
  𝒜.filter           (fun e : Fin (3 * m + 1) × Fin (3 * m + 1) × Fin (3 * m + 1) =>
    e.1.val = 0 ∧ 0 < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
    (e.2.1.val - 1) % 3 < (e.2.2.val - 1) % 3)

lemma K3m_one_eq_H0 : K3m 1 = H0 := by
  decide

lemma hasDenseCopies_K3m : ∀ m : ℕ, 1 ≤ m → HasDenseCopies (K3m m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [K3m_one_eq_H0]
      exact hasDenseCopies_H0
    · have hm1 : 1 ≤ m := 𝓰                  hm0
      have hPrev : HasDenseCopies (K3m m) := ih hm1
      -- Step A: clone the last vertex 3*m (lo = 3*m, hi = 3*m + 1)
      have hloA : 3 * m ≤ 3 * m + 1 := by omega
      have hhiA : 3 * m + 1 ≤ 3 * m + 1 := le_rfl
      let HA := cloneInterval (K3m m) (3 * m) (3 * m + 1) hloA hhiA
      have hHA : HasDenseCopies HA :=
        hasDenseCopies_clone_interval (K3m m) (3 * m) (3 * m + 1) hloA hhiA hPrev
      -- Step B: clone [3*m - 1, 3*m + 1) inside HA, then restrict to 3*m + 3
      have hloB : 3 * m - 1 ≤ 3 * m + 1 := by omega
      have hhiB : 3 * m + 1 ≤ 3 * m + 1 + (3 * m + 1 - 3 * m) := by omega
      let HB_raw := cloneInterval HA (3 * m - 1) (3 * m + 1) hloB hhiB
      have hHB_raw : HasDenseCopies HB_raw :=
        hasDenseCopies_clone_interval HA (3 * m - 1) (3 * m + 1) hloB hhiB hHA
      let roleB : ℕ → ℕ := fun x =>
        if x ≤ 3 * m then (x - 1) % 3
        else if x = 3 * m + 1 then 1
        else 2
      let HB : Triples (3 * m + 3) :=
        𝒜.filter           (fun e : Fin (3 * m + 3) × Fin (3 * m + 3) × Fin (3 * m + 3) =>
          e.1.val = 0 ∧ 0 < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
          roleB e.2.1.val < roleB e.2.2.val)
      let fB : Fin (3 * m + 3) →
          Fin ((3 * m + 1 + (3 * m + 1 - 3 * m)) + ((3 * m + 1) - (3 * m - 1))) := fun x =>
        if h : x.val < 3 * m + 2 then ⟨x.val, by omega⟩
        else ⟨x.val + 1, by omega⟩
      have hfB_val : ∀ x, (fB x).val = if x.val < 3 * m + 2 then x.val else x.val + 1 := by
        intro x; dsimp only [fB]; split_ifs <;> rfl
      have hfB_sm : StrictMono fB := by
        intro x y hxy
        change (fB x).val < (fB y).val
        rw [hfB_val, hfB_val]
        split_ifs <;> omega
      have hHB_sub : HB.image (mapTriple fB) ⊆ HB_raw := by
        intro e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        rcases e₀ with ⟨a, b, c⟩
        simp only [HB, 𝒞                , 𝒥              , true_and] at he₀
        rcases he₀ with ⟨ha0, hbpos, hbc, hrole⟩
        dsimp only [HB_raw, cloneInterval]
        by_cases hc_le : c.val ≤ 3 * m
        · apply 𝒩                    
          refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩), ?_, ?_⟩
          · dsimp only [HA, cloneInterval]
            apply 𝒩                    
            refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩), ?_, ?_⟩
            · simp only [K3m, 𝒞                , 𝒥              , true_and]
              have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
              have hrc : roleB c.val = (c.val - 1) % 3 := by dsimp only [roleB]; split_ifs; omega
              omega
            · simp only [mapTriple, Prod.mk.injEq]
              refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                (rw [cloneEmb1_val]; dsimp only; split_ifs <;> omega)
          · simp only [mapTriple, Prod.mk.injEq]
            refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
              (rw [cloneEmb1_val, hfB_val]; dsimp only; split_ifs <;> omega)
        · by_cases hc1 : c.val = 3 * m + 1
          · have hrb0 : (b.val - 1) % 3 = 0 := by
              have hrc : roleB c.val = 1 := by dsimp only [roleB]; split_ifs; omega
              have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
              omega
            have hble : b.val ≤ 3 * m - 2 := by omega
            apply 𝒦                     
            refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m - 1, by omega⟩), ?_, ?_⟩
            · dsimp only [HA, cloneInterval]
              apply 𝒩                    
              refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m - 1, by omega⟩), ?_, ?_⟩
              · simp only [K3m, 𝒞                , 𝒥              , true_and]
                have hmod : (3 * m - 1 - 1) % 3 = 1 := by omega
                omega
              · simp only [mapTriple, Prod.mk.injEq]
                refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                  (rw [cloneEmb1_val]; dsimp only; split_ifs <;> omega)
            · simp only [mapTriple, Prod.mk.injEq]
              refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                (rw [cloneEmb2_val, hfB_val]; dsimp only; split_ifs <;> omega)
          · have hc2 : c.val = 3 * m + 2 := by omega
            by_cases hb1 : b.val = 3 * m + 1
            · apply 𝒦                     
              refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨3 * m - 1, by omega⟩, ⟨3 * m + 1, by omega⟩), ?_, ?_⟩
              · dsimp only [HA, cloneInterval]
                apply 𝒦                     
                refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨3 * m - 1, by omega⟩, ⟨3 * m, by omega⟩), ?_, ?_⟩
                · simp only [K3m, 𝒞                , 𝒥              , true_and]
                  omega
                · simp only [mapTriple, Prod.mk.injEq]
                  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                    (rw [cloneEmb2_val]; dsimp only; split_ifs <;> omega)
              · simp only [mapTriple, Prod.mk.injEq]
                refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                  (rw [cloneEmb2_val, hfB_val]; dsimp only; split_ifs <;> omega)
            · have hblt : b.val < 3 * m := by
                have hrc : roleB c.val = 2 := by dsimp only [roleB]; split_ifs; omega
                have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
                omega
              apply 𝒩                    
              refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m + 1, by omega⟩), ?_, ?_⟩
              · dsimp only [HA, cloneInterval]
                apply 𝒦                     
                refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨b.val, by omega⟩, ⟨3 * m, by omega⟩), ?_, ?_⟩
                · simp only [K3m, 𝒞                , 𝒥              , true_and]
                  have hrc : roleB c.val = 2 := by dsimp only [roleB]; split_ifs; omega
                  have hrb : roleB b.val = (b.val - 1) % 3 := by dsimp only [roleB]; split_ifs <;> omega
                  omega
                · simp only [mapTriple, Prod.mk.injEq]
                  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                    (rw [cloneEmb2_val]; dsimp only; split_ifs <;> omega)
              · simp only [mapTriple, Prod.mk.injEq]
                refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
                  (rw [cloneEmb1_val, hfB_val]; dsimp only; split_ifs <;> omega)
      have hHB : HasDenseCopies HB := hasDenseCopies_restrict fB hfB_sm hHB_sub hHB_raw
      -- Step C: clone [1, 3*m + 1) inside HB (size 3*m + 3 -> 6*m + 3), then restrict to K3m (m + 1)
      have hloC : 1 ≤ 3 * m + 1 := by omega
      have hhiC : 3 * m + 1 ≤ 3 * m + 3 := by omega
      let HC_raw := cloneInterval HB 1 (3 * m + 1) hloC hhiC
      have hHC_raw : HasDenseCopies HC_raw :=
        hasDenseCopies_clone_interval HB 1 (3 * m + 1) hloC hhiC hHB
      let fC : Fin (3 * (m + 1) + 1) → Fin ((3 * m + 3) + ((3 * m + 1) - 1)) := fun x =>
        if h : x.val ≤ 3 * m + 1 then ⟨x.val, by omega⟩
        else ⟨x.val + (3 * m - 1), by omega⟩
      have hfC_val : ∀ x, (fC x).val = if x.val ≤ 3 * m + 1 then x.val else x.val + (3 * m - 1) := by
        intro x; dsimp only [fC]; split_ifs <;> rfl
      have hfC_sm : StrictMono fC := by
        intro x y hxy
        change (fC x).val < (fC y).val
        rw [hfC_val, hfC_val]
        split_ifs <;> omega
      have hHC_sub : (K3m (m + 1)).image (mapTriple fC) ⊆ HC_raw := by
        intro e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        rcases e₀ with ⟨a, b, c⟩
        simp only [K3m, 𝒞                , 𝒥              , true_and] at he₀
        rcases he₀ with ⟨ha0, hbpos, hbc, hmod⟩
        dsimp only [HC_raw, cloneInterval]
        by_cases hb_new : b.val = 3 * m + 1
        · apply 𝒦                     
          refine 𝒢.mpr                ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨c.val - 1, by omega⟩), ?_, ?_⟩
          · simp only [HB, 𝒞                , 𝒥              , true_and]
            refine ⟨by omega, by omega, ?_⟩
            dsimp only [roleB]
            split_ifs <;> omega
          · simp only [mapTriple, Prod.mk.injEq]
            refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
              (rw [cloneEmb2_val, hfC_val]; dsimp only; split_ifs <;> omega)
        · have hc_ne : c.val ≠ 3 * m + 1 := by omega
          let b' : Fin (3 * m + 3) :=
            if h : b.val ≤ 3 * m then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
          let c' : Fin (3 * m + 3) :=
            if h : c.val ≤ 3 * m then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩
          have hb'_val : b'.val = if b.val ≤ 3 * m then b.val else b.val - 1 := by
            dsimp only [b']; split_ifs <;> rfl
          have hc'_val : c'.val = if c.val ≤ 3 * m then c.val else c.val - 1 := by
            dsimp only [c']; split_ifs <;> rfl
          apply 𝒩                    
          refine 𝒢.mpr                ⟨(⟨0, by omega⟩, b', c'), ?_, ?_⟩
          · simp only [HB, 𝒞                , 𝒥              , true_and]
            refine ⟨?_, ?_, ?_⟩
            · rw [hb'_val]; split_ifs <;> omega
            · rw [hb'_val, hc'_val]; split_ifs <;> omega
            · dsimp only [roleB]; rw [hb'_val, hc'_val]; split_ifs <;> omega
          · simp only [mapTriple, Prod.mk.injEq]
            refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
            · rw [cloneEmb1_val, hfC_val]; dsimp only; split_ifs <;> omega
            · rw [cloneEmb1_val, hfC_val, hb'_val]; split_ifs <;> omega
            · rw [cloneEmb1_val, hfC_val, hc'_val]; split_ifs <;> omega
      exact hasDenseCopies_restrict fC hfC_sm hHC_sub hHC_raw

def roleW (s x : ℕ) : ℕ :=
  if x = 0 then 3
  else if x ≤ 4 * s then (x - 1) % 4
  else (x - 4 * s - 1) % 3

def Wm (m s : ℕ) : Triples (1 + 3 * m + s) :=
  𝒜.filter           (fun e : Fin (1 + 3 * m + s) × Fin (1 + 3 * m + s) × Fin (1 + 3 * m + s) =>
    roleW s e.1.val = 3 ∧
    e.1.val < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
    roleW s e.2.1.val < roleW s e.2.2.val ∧ roleW s e.2.2.val < 3)

lemma hasDenseCopies_Wm (m : ℕ) (hm : 1 ≤ m) :
    ∀ s : ℕ, s ≤ m → HasDenseCopies (Wm m s) := by
  intro s hs
  induction s with
  | zero =>
    let e0 : Fin (1 + 3 * m + 0) → Fin (3 * m + 1) := fun x => ⟨x.val, by omega⟩
    have he0_sm : StrictMono e0 := fun x y hxy => hxy
    have hsub : (Wm m 0).image (mapTriple e0) ⊆ K3m m := by
      intro e he
      rcases 𝒢.mp                he with ⟨⟨a, b, c⟩, hmem, rfl⟩
      unfold Wm at hmem
      rw [𝒞                ] at hmem
      have hmem' := hmem.2
      dsimp only [roleW] at hmem'
      unfold K3m
      rw [𝒞                ]
      refine ⟨𝒥               _, ?_⟩
      dsimp only [mapTriple, e0]
      split_ifs at hmem' <;> omega
    exact hasDenseCopies_restrict e0 he0_sm hsub (hasDenseCopies_K3m m hm)
  | succ s ih =>
    have hs_lt : s < m := by omega
    have hPrev : HasDenseCopies (Wm m s) := ih (by omega)
    have hlo : 0 ≤ 4 * s + 4 := 𝔜           _
    have hhi : 4 * s + 4 ≤ 1 + 3 * m + s := by omega
    let W_raw := cloneInterval (Wm m s) 0 (4 * s + 4) hlo hhi
    have hW_raw : HasDenseCopies W_raw :=
      hasDenseCopies_clone_interval (Wm m s) 0 (4 * s + 4) hlo hhi hPrev
    let fS : Fin (1 + 3 * m + (s + 1)) → Fin ((1 + 3 * m + s) + (4 * s + 4 - 0)) := fun x =>
      if h : x.val ≤ 4 * s + 4 then ⟨x.val, by omega⟩
      else ⟨x.val + (4 * s + 3), by omega⟩
    have hfS_val : ∀ x, (fS x).val = if x.val ≤ 4 * s + 4 then x.val else x.val + (4 * s + 3) := by
      intro x; dsimp only [fS]; split_ifs <;> rfl
    have hfS_sm : StrictMono fS := by
      intro x y hxy
      change (fS x).val < (fS y).val
      rw [hfS_val, hfS_val]
      split_ifs <;> omega
    have hW_sub : (Wm m (s + 1)).image (mapTriple fS) ⊆ W_raw := by
      intro e he
      rcases 𝒢.mp                he with ⟨⟨a, b, c⟩, hmem, rfl⟩
      unfold Wm at hmem
      rw [𝒞                ] at hmem
      have hmem2 := hmem.2
      dsimp only at hmem2
      rcases hmem2 with ⟨ha3, hab, hbc, hrbc, hrc3⟩
      dsimp only [W_raw, cloneInterval]
      have hb_ne : b.val ≠ 4 * s + 4 := by
        intro heq
        have hr : roleW (s + 1) b.val = 3 := by dsimp only [roleW]; rw [heq]; split_ifs <;> omega
        omega
      have hc_ne : c.val ≠ 4 * s + 4 := by
        intro heq
        have hr : roleW (s + 1) c.val = 3 := by dsimp only [roleW]; rw [heq]; split_ifs <;> omega
        omega
      by_cases ha_new : a.val = 4 * s + 4
      · apply 𝒦                     
        refine 𝒢.mpr               
          ⟨(⟨0, by omega⟩, ⟨b.val - 1, by omega⟩, ⟨c.val - 1, by omega⟩), ?_, ?_⟩
        · unfold Wm
          rw [𝒞                ]
          refine ⟨𝒥               _, ?_⟩
          dsimp only
          refine ⟨by dsimp only [roleW]; simp, by omega, by omega, ?_, ?_⟩
          · dsimp only [roleW] at hrbc hrc3 ⊢; split_ifs at hrbc hrc3 ⊢ <;> omega
          · dsimp only [roleW] at hrc3 ⊢; split_ifs at hrc3 ⊢ <;> omega
        · simp only [mapTriple, Prod.mk.injEq]
          refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
            (rw [cloneEmb2_val, hfS_val]; dsimp only; split_ifs <;> omega)
      · have ha_lt : a.val < 4 * s + 4 := by
          dsimp only [roleW] at ha3
          split_ifs at ha3 <;> omega
        let b' : Fin (1 + 3 * m + s) :=
          if h : b.val < 4 * s + 4 then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
        let c' : Fin (1 + 3 * m + s) :=
          if h : c.val < 4 * s + 4 then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩
        have hb'_val : b'.val = if b.val < 4 * s + 4 then b.val else b.val - 1 := by
          dsimp only [b']; split_ifs <;> rfl
        have hc'_val : c'.val = if c.val < 4 * s + 4 then c.val else c.val - 1 := by
          dsimp only [c']; split_ifs <;> rfl
        have hr_a : roleW s a.val = 3 := by
          dsimp only [roleW] at ha3 ⊢
          split_ifs at ha3 ⊢ <;> omega
        have hr_b : roleW s b'.val = roleW (s + 1) b.val := by
          dsimp only [roleW]; rw [hb'_val]; split_ifs <;> omega
        have hr_c : roleW s c'.val = roleW (s + 1) c.val := by
          dsimp only [roleW]; rw [hc'_val]; split_ifs <;> omega
        apply 𝒩                    
        refine 𝒢.mpr                ⟨(⟨a.val, by omega⟩, b', c'), ?_, ?_⟩
        · unfold Wm
          rw [𝒞                ]
          refine ⟨𝒥               _, ?_⟩
          dsimp only
          refine ⟨hr_a, ?_, ?_, ?_, ?_⟩
          · rw [hb'_val]; split_ifs <;> omega
          · rw [hb'_val, hc'_val]; split_ifs <;> omega
          · rw [hr_b, hr_c]; exact hrbc
          · rw [hr_c]; exact hrc3
        · simp only [mapTriple, Prod.mk.injEq]
          refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
          · rw [cloneEmb1_val, hfS_val]; dsimp only; split_ifs <;> omega
          · rw [cloneEmb1_val, hfS_val, hb'_val]; split_ifs <;> omega
          · rw [cloneEmb1_val, hfS_val, hc'_val]; split_ifs <;> omega
    exact hasDenseCopies_restrict fS hfS_sm hW_sub hW_raw

def Um (m : ℕ) : Triples (4 * m) :=
  𝒜.filter           (fun e : Fin (4 * m) × Fin (4 * m) × Fin (4 * m) =>
    e.1.val % 4 = 3 ∧
    e.1.val < e.2.1.val ∧ e.2.1.val < e.2.2.val ∧
    e.2.1.val % 4 < e.2.2.val % 4 ∧ e.2.2.val % 4 < 3)

lemma hasDenseCopies_Um (m : ℕ) (hm : 1 ≤ m) : HasDenseCopies (Um m) := by
  let f : Fin (4 * m) → Fin (1 + 3 * m + m) := fun x => ⟨x.val + 1, by omega⟩
  have hf : StrictMono f := fun x y hxy => 𝔊                    hxy 1
  have hsub : (Um m).image (mapTriple f) ⊆ Wm m m := by
    intro e he
    rcases 𝒢.mp                he with ⟨⟨a, b, c⟩, hmem, rfl⟩
    unfold Um at hmem
    rw [𝒞                ] at hmem
    rcases hmem.2 with ⟨ha3, hab, hbc, hrbc, hrc3⟩
    dsimp only at ha3 hab hbc hrbc hrc3
    unfold Wm
    rw [𝒞                ]
    refine ⟨𝒥               _, ?_⟩
    dsimp only [mapTriple, f, roleW]
    have ha0 : a.val + 1 ≠ 0 := by omega
    have haM : a.val + 1 ≤ 4 * m := by omega
    have hb0 : b.val + 1 ≠ 0 := by omega
    have hbM : b.val + 1 ≤ 4 * m := by omega
    have hc0 : c.val + 1 ≠ 0 := by omega
    have hcM : c.val + 1 ≤ 4 * m := by omega
    simp only [ha0, haM, hb0, hbM, hc0, hcM, ite_false, ite_true]
    omega
  exact hasDenseCopies_restrict f hf hsub (hasDenseCopies_Wm m hm m le_rfl)

/-!
### Section 5: Diagonal Matrix Lemma (greedy disjoint-mass deletion)
-/

lemma card_pairs_lt_finset {α : Type*} [LinearOrder α] (I : Finset α) :
    2 * ((I ×ˢ I).filter (fun r : α × α => r.1 < r.2)).card + I.card = I.card * I.card := by
  let Slt := (I ×ˢ I).filter (fun r : α × α => r.1 < r.2)
  let Sgt := (I ×ˢ I).filter (fun r : α × α => r.2 < r.1)
  let Seq := (I ×ˢ I).filter (fun r : α × α => r.1 = r.2)
  have hpart : I ×ˢ I = Seq ∪ (Slt ∪ Sgt) := by
    ext ⟨a, b⟩
    simp only [Seq, Slt, Sgt, 𝒴               , 𝒞                , 𝒯                 ]
    constructor
    · intro hab
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inr (Or.inl ⟨hab, h⟩)
      · exact Or.inl ⟨hab, h⟩
      · exact Or.inr (Or.inr ⟨hab, h⟩)
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  have hd1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [𝒿                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Seq, Slt, Sgt, 𝒴               , 𝒞                ] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · rw [h1.2] at hlt; exact lt_irrefl _ hlt
    · rw [h1.2] at hgt; exact lt_irrefl _ hgt
  have hd2 : Disjoint Slt Sgt := by
    rw [𝒿                   ]
    intro ⟨a, b⟩ h1 h2
    simp only [Slt, Sgt, 𝒞                ] at h1 h2
    exact lt_asymm h1.2 h2.2
  have htot : (I ×ˢ I).card = I.card * I.card := 𝓪                   I I
  have hseq : Seq.card = I.card := by
    have hmap : Seq = I.image (fun p : α => (p, p)) := by
      ext ⟨a, b⟩
      simp only [Seq, 𝒞                , 𝒯                 , 𝒢               , Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨p, hp, rfl, rfl⟩; exact ⟨⟨hp, hp⟩, rfl⟩
    rw [hmap, 𝒵                              _ (fun a b h => (Prod.mk.inj h).1)]
  have hsgt : Sgt.card = Slt.card := by
    have hmap : Sgt = Slt.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Sgt, Slt, 𝒞                , 𝒯                 , 𝒢               , Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
      · rintro ⟨c, d, ⟨⟨hc, hd⟩, h⟩, rfl, rfl⟩; exact ⟨⟨hd, hc⟩, h⟩
    rw [hmap, 𝒵                              _ Prod.swap_injective]
  rw [hpart, 𝓀                             hd1, 𝓀                             hd2,
    hseq, hsgt] at htot
  change 2 * Slt.card + I.card = I.card * I.card
  omega

lemma sum_filter_pair_eq {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
    [Fintype Y₁] [DecidableEq Y₁]
    (G : Finset (Y₀ × Y₁)) (A : Finset Y₀) (B : Finset Y₁) (Z : Finset Y₁) :
    (∑ y₀ : Y₀,
      if y₀ ∈ A then ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B)).card : ℝ) else 0) =
    ((G.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B)).card : ℝ) := by
  have hnat :
      (∑ y₀ : Y₀,
        if y₀ ∈ A then (Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B)).card else 0) =
      (G.filter (fun p => p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B)).card := by
    have h1 : ∀ y₀ : Y₀,
        (if y₀ ∈ A then (Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B)).card else 0) =
        ∑ y₁ : Y₁, if (y₀, y₁) ∈ G ∧ y₀ ∈ A ∧ y₁ ∈ Z ∧ y₁ ∈ B then 1 else 0 := by
      intro y₀
      by_cases hy₀ : y₀ ∈ A
      · simp only [hy₀, ite_true, true_and, 𝒷                 ]
        rw [← 𝔪                ]
        have hsum : (∑ y₁ ∈ 𝒜          , if (y₀, y₁) ∈ G ∧ y₁ ∈ Z ∧ y₁ ∈ B then (1 : ℕ) else 0) =
            (𝒜.filter           (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ Z ∧ y₁ ∈ B)).card := by
          rw [𝒷                 ]
        rw [hsum]
        have hfeq : Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ B) =
            𝒜.filter           (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ Z ∧ y₁ ∈ B) := by
          ext y₁
          simp only [𝒞                , 𝒥              , true_and]
          tauto
        rw [hfeq, 𝒰               , smul_eq_mul, mul_one]
      · simp [hy₀]
    simp_rw [h1]
    rw [← 𝓳                     ]
    have h2 : (∑ p : Y₀ × Y₁, if p ∈ G ∧ p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B then (1 : ℕ) else 0) =
        (𝒜.filter           (fun p : Y₀ × Y₁ => p ∈ G ∧ p.1 ∈ A ∧ p.2 ∈ Z ∧ p.2 ∈ B)).card := by
      rw [𝒷                 ]
    rw [h2]
    congr 1
    ext p
    simp only [𝒞                , 𝒥              , true_and]
  exact_mod_cast hnat

lemma exists_ge_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (hsum : (𝒪            α : ℝ) * c ≤ ∑ a : α, f a) :
    ∃ a : α, c ≤ f a := by
  by_contra h
  push Not at h
  have hlt : ∑ a : α, f a < ∑ _a : α, c :=
    𝓥                             𝔡                    (fun a _ => h a)
  rw [𝒰               , 𝓂               , nsmul_eq_mul] at hlt
  linarith

private lemma diagonal_matrix_pick_y0 {K : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
    [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₀] [Nonempty Y₁]
    (G : Finset (Y₀ × Y₁)) (R₀ : Fin K → Finset Y₀) (R₁ : Fin K → Finset Y₁)
    (hNoDiag : ∀ u : Fin K,
      ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)).card : ℝ) <
        δ * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ))
    (I : Finset (Fin K)) (Z : Finset Y₁) (hN4 : 4 ≤ I.card)
    (hOff_half : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ < u₂ →
      (α / 2) * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
        ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)).card : ℝ)) :
    ∃ y₀ : Y₀,
      let I' : Finset (Fin K) := I.filter (fun u => y₀ ∈ R₀ u)
      let S : Finset Y₁ := Z.filter (fun y₁ => (y₀, y₁) ∈ G)
      (α / 16) * (𝒪            Y₁ : ℝ) ≤ (S.card : ℝ) ∧
      (α / 12) * (I.card : ℝ) ≤ (I'.card : ℝ) ∧
      ∑ u ∈ I', ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) ≤
        (4 * δ / α) * (I.card : ℝ) * (𝒪            Y₁ : ℝ) := by
  let n₀ : ℝ := (𝒪            Y₀ : ℝ)
  let n₁ : ℝ := (𝒪            Y₁ : ℝ)
  have hn₀ : 0 < n₀ := 𝒶.mpr            𝓏               
  have hn₁ : 0 < n₁ := 𝒶.mpr            𝓏               
  let N : ℝ := (I.card : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < I.card by omega)
  let Pairs := (I ×ˢ I).filter (fun q : Fin K × Fin K => q.1 < q.2)
  have hPairs_id : 2 * Pairs.card + I.card = I.card * I.card := card_pairs_lt_finset I
  have hN2_le_3P : N ^ 2 ≤ 3 * (Pairs.card : ℝ) := by
    have hid : 2 * (Pairs.card : ℝ) + N = N * N := by dsimp only [N]; exact_mod_cast hPairs_id
    have hN4r : (4 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN4
    nlinarith
  have hPairs_pos : (0 : ℝ) < (Pairs.card : ℝ) := by nlinarith
  let g : Y₀ → ℝ := fun y₀ =>
    ∑ q ∈ Pairs, if y₀ ∈ R₀ q.1 then
      ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ q.2)).card : ℝ) else 0
  let b : Y₀ → ℝ := fun y₀ =>
    ∑ u ∈ I, if y₀ ∈ R₀ u then
      ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ u)).card : ℝ) else 0
  have hsum_g : (Pairs.card : ℝ) * (α / 2) * n₀ * n₁ ≤ ∑ y₀ : Y₀, g y₀ := by
    calc (Pairs.card : ℝ) * (α / 2) * n₀ * n₁
        = ∑ _q ∈ Pairs, (α / 2) * n₀ * n₁ := by
          rw [𝒰               , nsmul_eq_mul]; ring
      _ ≤ ∑ q ∈ Pairs, ((G.filter (fun p => p.1 ∈ R₀ q.1 ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ q.2)).card : ℝ) := by
          apply 𝒱                
          intro q hq
          simp only [Pairs, 𝒞                , 𝒯                 ] at hq
          exact hOff_half q.1 hq.1.1 q.2 hq.1.2 hq.2
      _ = ∑ q ∈ Pairs, ∑ y₀ : Y₀,
            if y₀ ∈ R₀ q.1 then
              ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ q.2)).card : ℝ) else 0 := by
          apply 𝒬                rfl
          intro q _
          exact (sum_filter_pair_eq G (R₀ q.1) (R₁ q.2) Z).symm
      _ = ∑ y₀ : Y₀, g y₀ := 𝓦              
  have hsum_b : ∑ y₀ : Y₀, b y₀ ≤ N * δ * n₀ * n₁ := by
    calc ∑ y₀ : Y₀, b y₀
        = ∑ u ∈ I, ∑ y₀ : Y₀,
            if y₀ ∈ R₀ u then
              ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ u)).card : ℝ) else 0 := 𝓦              
      _ = ∑ u ∈ I, ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u)).card : ℝ) := by
          apply 𝒬                rfl
          intro u _
          exact sum_filter_pair_eq G (R₀ u) (R₁ u) Z
      _ ≤ ∑ u ∈ I, ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)).card : ℝ) := by
          apply 𝒱                
          intro u _
          exact 𝓈.mpr           (𝓆                   (fun p hp => by
            simp only [𝒞                ] at hp ⊢
            exact ⟨hp.1, hp.2.1, hp.2.2.2⟩))
      _ ≤ ∑ _u ∈ I, δ * n₀ * n₁ := 𝒱                 (fun u _ => (hNoDiag u).le)
      _ = N * δ * n₀ * n₁ := by rw [𝒰               , nsmul_eq_mul]; ring
  let C : ℝ := (Pairs.card : ℝ) * α / (4 * N * δ)
  have hC_pos : 0 < C := by positivity
  have hCb : C * ∑ y₀ : Y₀, b y₀ ≤ (Pairs.card : ℝ) * (α / 4) * n₀ * n₁ := by
    have h1 := mul_le_mul_of_nonneg_left hsum_b hC_pos.le
    have h2 : C * (N * δ * n₀ * n₁) = (Pairs.card : ℝ) * (α / 4) * n₀ * n₁ := by
      dsimp only [C]
      field_simp
    linarith
  have hdiff_sum : n₀ * ((Pairs.card : ℝ) * (α / 4) * n₁) ≤ ∑ y₀ : Y₀, (g y₀ - C * b y₀) := by
    rw [𝔤                     , ← 𝓠             ]
    linarith
  obtain ⟨y₀, hy₀⟩ := exists_ge_avg (fun y => g y - C * b y) ((Pairs.card : ℝ) * (α / 4) * n₁) hdiff_sum
  let I' : Finset (Fin K) := I.filter (fun u => y₀ ∈ R₀ u)
  let S : Finset Y₁ := Z.filter (fun y₁ => (y₀, y₁) ∈ G)
  have hb_nn : 0 ≤ b y₀ := by
    apply 𝔧                
    intro u _
    split_ifs <;> positivity
  have hg_ge : (Pairs.card : ℝ) * (α / 4) * n₁ ≤ g y₀ := by
    have hCb_nn : 0 ≤ C * b y₀ := mul_nonneg hC_pos.le hb_nn
    linarith
  have hg_le_S : g y₀ ≤ (I'.card : ℝ) * N * (S.card : ℝ) := by
    have hterm : ∀ q ∈ Pairs,
        (if y₀ ∈ R₀ q.1 then ((Z.filter (fun y₁ => (y₀, y₁) ∈ G ∧ y₁ ∈ R₁ q.2)).card : ℝ) else 0) ≤
        (if q.1 ∈ I' then (S.card : ℝ) else 0) := by
      intro q hq
      have hq1 : q.1 ∈ I := (𝒯.mp                  (𝒞.mp                 hq).1).1
      by_cases hmem : y₀ ∈ R₀ q.1
      · have hq1' : q.1 ∈ I' := 𝒞.mpr                 ⟨hq1, hmem⟩
        simp only [hmem, hq1', ite_true]
        exact 𝓈.mpr           (𝓆                   (fun y₁ hy₁ => by
          simp only [S, 𝒞                ] at hy₁ ⊢
          exact ⟨hy₁.1, hy₁.2.1⟩))
      · have hq1' : q.1 ∉ I' := fun h => hmem (𝒞.mp                 h).2
        simp [hmem, hq1']
    calc g y₀
        ≤ ∑ q ∈ Pairs, if q.1 ∈ I' then (S.card : ℝ) else 0 := 𝒱                 hterm
      _ ≤ ∑ q ∈ I ×ˢ I, if q.1 ∈ I' then (S.card : ℝ) else 0 :=
          𝓌                                     (𝓉                    _ _) (fun _ _ _ => by split_ifs <;> positivity)
      _ = ((I ×ˢ I).filter (fun q => q.1 ∈ I')).card * (S.card : ℝ) := by
          rw [𝓾             , 𝓡                    , add_zero, 𝒰               , nsmul_eq_mul]
      _ = (I'.card : ℝ) * N * (S.card : ℝ) := by
          have hfeq : (I ×ˢ I).filter (fun q => q.1 ∈ I') = I' ×ˢ I := by
            ext ⟨a, b⟩
            simp only [I', 𝒞                , 𝒯                 ]
            tauto
          rw [hfeq, 𝓪                  , 𝓼           ]
  have hg_le_P : g y₀ ≤ (Pairs.card : ℝ) * n₁ := by
    calc g y₀
        ≤ ∑ _q ∈ Pairs, n₁ := by
          apply 𝒱                
          intro q _
          split_ifs
          · exact 𝓈.mpr           (𝓅                   _)
          · exact hn₁.le
      _ = (Pairs.card : ℝ) * n₁ := by rw [𝒰               , nsmul_eq_mul]
  have hIS : (α / 12) * N * n₁ ≤ (I'.card : ℝ) * (S.card : ℝ) := by
    have h1 : (N ^ 2 / 3) * (α / 4) * n₁ ≤ (Pairs.card : ℝ) * (α / 4) * n₁ := by
      have hnn : 0 ≤ (α / 4) * n₁ := by positivity
      have h := mul_le_mul_of_nonneg_right (show N ^ 2 / 3 ≤ (Pairs.card : ℝ) by linarith) hnn
      linarith
    have h2 : N * ((α / 12) * N * n₁) ≤ N * ((I'.card : ℝ) * (S.card : ℝ)) := by
      have h3 : N * ((α / 12) * N * n₁) = (N ^ 2 / 3) * (α / 4) * n₁ := by ring
      have h4 : N * ((I'.card : ℝ) * (S.card : ℝ)) = (I'.card : ℝ) * N * (S.card : ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_left h2 hN_pos
  have hS_ge : (α / 16) * n₁ ≤ (S.card : ℝ) := by
    have hI'_le : (I'.card : ℝ) ≤ N := 𝓈.mpr           (𝓆                   (𝓉                    _ _))
    have h1 : (I'.card : ℝ) * (S.card : ℝ) ≤ N * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hI'_le (𝒸               _)
    have h2 : N * ((α / 12) * n₁) ≤ N * (S.card : ℝ) := by linarith
    have h3 : (α / 12) * n₁ ≤ (S.card : ℝ) := le_of_mul_le_mul_left h2 hN_pos
    linarith
  have hI'_ge : (α / 12) * N ≤ (I'.card : ℝ) := by
    have hS_le : (S.card : ℝ) ≤ n₁ := 𝓈.mpr           (𝓅                   S)
    have h1 : (I'.card : ℝ) * (S.card : ℝ) ≤ (I'.card : ℝ) * n₁ :=
      mul_le_mul_of_nonneg_left hS_le (𝒸               _)
    have h2 : ((α / 12) * N) * n₁ ≤ (I'.card : ℝ) * n₁ := by linarith
    exact le_of_mul_le_mul_right h2 hn₁
  have hb_le : b y₀ ≤ (4 * δ / α) * N * n₁ := by
    have h1 : C * b y₀ ≤ (Pairs.card : ℝ) * n₁ := by
      have hnn : 0 ≤ (Pairs.card : ℝ) * (α / 4) * n₁ := by positivity
      linarith
    have h2 : (Pairs.card : ℝ) * (α / (4 * N * δ) * b y₀) ≤ (Pairs.card : ℝ) * n₁ := by
      have hCeq : C * b y₀ = (Pairs.card : ℝ) * (α / (4 * N * δ) * b y₀) := by
        dsimp only [C]; ring
      linarith
    have h3 : α / (4 * N * δ) * b y₀ ≤ n₁ := le_of_mul_le_mul_left h2 hPairs_pos
    have h4 : b y₀ ≤ (4 * N * δ / α) * n₁ := by
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * N * δ / α by positivity)
      have h6 : (4 * N * δ / α) * (α / (4 * N * δ) * b y₀) = b y₀ := by field_simp
      linarith
    linarith [show (4 * N * δ / α) * n₁ = (4 * δ / α) * N * n₁ by ring]
  have hb_eq_I' : b y₀ = ∑ u ∈ I', ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) := by
    dsimp only [b]
    rw [𝓾             , 𝓡                    , add_zero]
    apply 𝒬                rfl
    intro u _
    congr 2
    ext y₁
    simp only [S, 𝒞                ]
    tauto
  refine ⟨y₀, hS_ge, hI'_ge, ?_⟩
  rw [← hb_eq_I']
  exact hb_le

private lemma diagonal_matrix_drop_step {K steps factor : ℕ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hsteps_pos : 0 < steps) (hfactor_pos : 0 < factor)
    (hδ_def : δ = α ^ 3 / (4096 * (steps : ℝ)))
    (hfactor_gt : (32 / α : ℝ) < (factor : ℝ))
    {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
    [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₀] [Nonempty Y₁]
    (G : Finset (Y₀ × Y₁)) (R₀ : Fin K → Finset Y₀) (R₁ : Fin K → Finset Y₁)
    (hNoDiag : ∀ u : Fin K,
      ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)).card : ℝ) <
        δ * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ))
    {r : ℕ} (hr_le : r + 1 ≤ steps)
    (I : Finset (Fin K)) (Z : Finset Y₁)
    (hIcard : 4 * factor ^ (steps - r) ≤ I.card)
    (hZcard : (Z.card : ℝ) ≤ (1 - (r : ℝ) * (α / 16)) * (𝒪            Y₁ : ℝ))
    (hIoff : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ < u₂ →
      (α - (r : ℝ) * (96 * δ / α ^ 2)) * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
        ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)).card : ℝ)) :
    ∃ (I_next : Finset (Fin K)) (Z_next : Finset Y₁),
      4 * factor ^ (steps - (r + 1)) ≤ I_next.card ∧
      (Z_next.card : ℝ) ≤ (1 - ((r + 1 : ℕ) : ℝ) * (α / 16)) * (𝒪            Y₁ : ℝ) ∧
      ∀ u₁ ∈ I_next, ∀ u₂ ∈ I_next, u₁ < u₂ →
        (α - ((r + 1 : ℕ) : ℝ) * (96 * δ / α ^ 2)) * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
          ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z_next ∧ p.2 ∈ R₁ u₂)).card : ℝ) := by
  let n₀ : ℝ := (𝒪            Y₀ : ℝ)
  let n₁ : ℝ := (𝒪            Y₁ : ℝ)
  have hn₀ : 0 < n₀ := 𝒶.mpr            𝓏               
  have hn₁ : 0 < n₁ := 𝒶.mpr            𝓏               
  have hpow_ge : 1 ≤ factor ^ (steps - r) := Nat.one_le_pow _ _ hfactor_pos
  have hN4 : 4 ≤ I.card := by
    have h1 : 4 * 1 ≤ 4 * factor ^ (steps - r) := 𝓑                   4 hpow_ge
    omega
  let N : ℝ := (I.card : ℝ)
  have hr_loss : (r : ℝ) * (96 * δ / α ^ 2) ≤ α / 2 := by
    have hr_lt : (r : ℝ) ≤ (steps : ℝ) := by exact_mod_cast (show r ≤ steps by omega)
    have hsteps_rpos : (0 : ℝ) < (steps : ℝ) := 𝒶.mpr            hsteps_pos
    have hval : 96 * δ / α ^ 2 = (96 / 4096) * α / (steps : ℝ) := by
      rw [hδ_def]
      field_simp
    rw [hval]
    have hmul : (r : ℝ) * ((96 / 4096) * α / (steps : ℝ)) ≤
        (steps : ℝ) * ((96 / 4096) * α / (steps : ℝ)) :=
      mul_le_mul_of_nonneg_right hr_lt (by positivity)
    have hsimp : (steps : ℝ) * ((96 / 4096) * α / (steps : ℝ)) = (96 / 4096) * α := by
      field_simp
    linarith
  have hOff_half : ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ < u₂ →
      (α / 2) * n₀ * n₁ ≤
        ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)).card : ℝ) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have h1 := hIoff u₁ hu₁ u₂ hu₂ hlt
    have h2 : (α / 2) * n₀ * n₁ ≤ (α - (r : ℝ) * (96 * δ / α ^ 2)) * n₀ * n₁ := by
      have hnn : 0 ≤ n₀ * n₁ := mul_nonneg hn₀.le hn₁.le
      have h3 := mul_le_mul_of_nonneg_right (show α / 2 ≤ α - (r : ℝ) * (96 * δ / α ^ 2) by linarith) hnn
      linarith
    exact h2.trans h1
  obtain ⟨y₀, hS_ge, hI'_ge, hb_le⟩ :=
    diagonal_matrix_pick_y0 hα hδ G R₀ R₁ hNoDiag I Z hN4 hOff_half
  let I' : Finset (Fin K) := I.filter (fun u => y₀ ∈ R₀ u)
  let S : Finset Y₁ := Z.filter (fun y₁ => (y₀, y₁) ∈ G)
  let τ : ℝ := (96 * δ / α ^ 2) * n₁
  have hτ_pos : 0 < τ := by positivity
  let I_bad : Finset (Fin K) := I'.filter (fun u => τ < ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ))
  have hI_bad_le : (I_bad.card : ℝ) ≤ (α / 24) * N := by
    have h1 : (I_bad.card : ℝ) * τ ≤ ∑ u ∈ I', ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) := by
      calc (I_bad.card : ℝ) * τ
          = ∑ _u ∈ I_bad, τ := by rw [𝒰               , nsmul_eq_mul]
        _ ≤ ∑ u ∈ I_bad, ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) :=
            𝒱                 (fun u hu => (𝒞.mp                 hu).2.le)
        _ ≤ ∑ u ∈ I', ((S.filter (fun y₁ => y₁ ∈ R₁ u)).card : ℝ) :=
            𝓌                                     (𝓉                    _ _)
              (fun _ _ _ => 𝒸               _)
    have h2 : (I_bad.card : ℝ) * τ ≤ ((α / 24) * N) * τ := by
      have heq : ((α / 24) * N) * τ = (4 * δ / α) * N * n₁ := by
        dsimp only [τ]
        field_simp
        ring
      linarith
    exact le_of_mul_le_mul_right h2 hτ_pos
  let I_next : Finset (Fin K) := I' \ I_bad
  let Z_next : Finset Y₁ := Z \ S
  refine ⟨I_next, Z_next, ?_, ?_, ?_⟩
  · have hcard_next : (I_next.card : ℝ) = (I'.card : ℝ) - (I_bad.card : ℝ) := by
      have hsub : I_bad ⊆ I' := 𝓉                    _ _
      have h := 𝓚                                  hsub
      have hr : (I_next.card : ℝ) + (I_bad.card : ℝ) = (I'.card : ℝ) := by exact_mod_cast h
      linarith
    have hnext_ge : (α / 24) * N ≤ (I_next.card : ℝ) := by linarith
    have hstep_pow : (steps - r) = (steps - (r + 1)) + 1 := by omega
    have hN_ge_r : (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * (factor : ℝ) ≤ N := by
      have h1 : (4 * factor ^ (steps - r) : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hIcard
      rw [hstep_pow, pow_succ] at h1
      linarith
    have hmul_fac : (1 : ℝ) ≤ (α / 24) * (factor : ℝ) := by
      have h1 := (div_lt_iff₀ hα).mp hfactor_gt
      linarith
    have htarget_r : (4 * factor ^ (steps - (r + 1)) : ℝ) ≤ (I_next.card : ℝ) := by
      have h1 : (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * ((α / 24) * (factor : ℝ)) ≤ (I_next.card : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hN_ge_r (show 0 ≤ α / 24 by positivity)
        linarith
      have h3 : (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * 1 ≤
          (4 : ℝ) * (factor : ℝ) ^ (steps - (r + 1)) * ((α / 24) * (factor : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul_fac (by positivity)
      linarith
    exact_mod_cast htarget_r
  · have hZsub : S ⊆ Z := 𝓉                    _ _
    have hZnext : (Z_next.card : ℝ) = (Z.card : ℝ) - (S.card : ℝ) := by
      have h := 𝓚                                  hZsub
      have hr : (Z_next.card : ℝ) + (S.card : ℝ) = (Z.card : ℝ) := by exact_mod_cast h
      linarith
    rw [𝔛           , 𝔚           ]
    linarith
  · intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁I : u₁ ∈ I := (𝒞.mp                 (𝓁.mp                hu₁).1).1
    have hu₂I' : u₂ ∈ I' := (𝓁.mp                hu₂).1
    have hu₂I : u₂ ∈ I := (𝒞.mp                 hu₂I').1
    have hu₂_not_bad : u₂ ∉ I_bad := (𝓁.mp                hu₂).2
    have hS_u₂ : ((S.filter (fun y₁ => y₁ ∈ R₁ u₂)).card : ℝ) ≤ τ := by
      by_contra hgt
      push Not at hgt
      exact hu₂_not_bad (𝒞.mpr                 ⟨hu₂I', hgt⟩)
    have hprev := hIoff u₁ hu₁I u₂ hu₂I hlt
    let GoodOld := G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)
    let GoodNew := G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z_next ∧ p.2 ∈ R₁ u₂)
    let Lost := (𝒜           : Finset Y₀) ×ˢ (S.filter (fun y₁ => y₁ ∈ R₁ u₂))
    have hcov : GoodOld ⊆ GoodNew ∪ Lost := by
      intro p hp
      simp only [GoodOld, GoodNew, Lost, Z_next, 𝒴               , 𝒞                ,
        𝓁               , 𝒯                 , 𝒥              , true_and] at hp ⊢
      by_cases hpS : p.2 ∈ S
      · exact Or.inr ⟨hpS, hp.2.2.2⟩
      · exact Or.inl ⟨hp.1, hp.2.1, ⟨hp.2.2.1, hpS⟩, hp.2.2.2⟩
    have hcard_le : GoodOld.card ≤ GoodNew.card + Lost.card :=
      (𝓆                   hcov).trans (𝓣                    _ _)
    have hLost : (Lost.card : ℝ) ≤ n₀ * τ := by
      rw [𝓪                  , 𝓂               , 𝓼           ]
      exact mul_le_mul_of_nonneg_left hS_u₂ hn₀.le
    have hcard_r : (GoodOld.card : ℝ) ≤ (GoodNew.card : ℝ) + (Lost.card : ℝ) := by
      exact_mod_cast hcard_le
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have hτ_mul : n₀ * τ = (96 * δ / α ^ 2) * n₀ * n₁ := by dsimp only [τ]; ring
    linarith

lemma diagonal_matrix_finset {α : ℝ} (hα : 0 < α) (_hα1 : α ≤ 1) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
        [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₀] [Nonempty Y₁]
        (G : Finset (Y₀ × Y₁)) (R₀ : Fin K → Finset Y₀) (R₁ : Fin K → Finset Y₁),
        (∀ u₁ u₂ : Fin K, u₁ < u₂ →
          α * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
            ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ R₁ u₂)).card : ℝ)) →
        ∃ u : Fin K,
          δ * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
            ((G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)).card : ℝ) := by
  let steps : ℕ := 𝓋        (16 / α) + 1
  have hsteps_pos : 0 < steps := 𝓗            _
  have hsteps_gt : (16 / α : ℝ) < (steps : ℝ) := by
    have h1 : (16 / α : ℝ) ≤ (𝓋        (16 / α) : ℝ) := 𝓲           _
    have h2 : (𝓋        (16 / α) : ℝ) + 1 = (steps : ℝ) := by
      dsimp only [steps]; push_cast; rfl
    linarith
  let δ : ℝ := α ^ 3 / (4096 * (steps : ℝ))
  have hδ : 0 < δ := by positivity
  let factor : ℕ := 𝓋        (32 / α) + 1
  have hfactor_pos : 0 < factor := 𝓗            _
  have hfactor_gt : (32 / α : ℝ) < (factor : ℝ) := by
    have h1 : (32 / α : ℝ) ≤ (𝓋        (32 / α) : ℝ) := 𝓲           _
    have h2 : (𝓋        (32 / α) : ℝ) + 1 = (factor : ℝ) := by
      dsimp only [factor]; push_cast; rfl
    linarith
  let K : ℕ := 4 * factor ^ steps
  refine ⟨K, δ, hδ, ?_⟩
  intro Y₀ Y₁ _ _ _ _ _ _ G R₀ R₁ hOff
  let n₀ : ℝ := (𝒪            Y₀ : ℝ)
  let n₁ : ℝ := (𝒪            Y₁ : ℝ)
  have hn₁ : 0 < n₁ := 𝒶.mpr            𝓏               
  by_contra hNoDiag
  push Not at hNoDiag
  have hstep_drop : ∀ r : ℕ, r ≤ steps →
      ∃ (I : Finset (Fin K)) (Z : Finset Y₁),
        4 * factor ^ (steps - r) ≤ I.card ∧
        (Z.card : ℝ) ≤ (1 - (r : ℝ) * (α / 16)) * n₁ ∧
        ∀ u₁ ∈ I, ∀ u₂ ∈ I, u₁ < u₂ →
          (α - (r : ℝ) * (96 * δ / α ^ 2)) * n₀ * n₁ ≤
            ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ Z ∧ p.2 ∈ R₁ u₂)).card : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨𝒜          , 𝒜          , ?_, ?_, ?_⟩
      · simp [K]
      · simp [n₁]
      · intro u₁ _ u₂ _ hlt
        simp only [𝔀            , zero_mul, sub_zero, 𝒥              , true_and]
        exact hOff u₁ u₂ hlt
    | succ r ih =>
      intro hr_le
      obtain ⟨I, Z, hIcard, hZcard, hIoff⟩ := ih (by omega)
      exact diagonal_matrix_drop_step hα hδ hsteps_pos hfactor_pos rfl hfactor_gt
        G R₀ R₁ hNoDiag hr_le I Z hIcard hZcard hIoff
  obtain ⟨_, Z, _, hZcard, _⟩ := hstep_drop steps le_rfl
  have hZnn : (0 : ℝ) ≤ (Z.card : ℝ) := 𝒸               _
  have hneg : (1 - (steps : ℝ) * (α / 16)) * n₁ < 0 := by
    have h1 := (div_lt_iff₀ hα).mp hsteps_gt
    have h2 : 1 - (steps : ℝ) * (α / 16) < 0 := by linarith
    exact mul_neg_of_neg_of_pos h2 hn₁
  linarith

lemma diagonal_matrix_real {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ K : ℕ, ∃ δ' : ℝ, 0 < δ' ∧
      ∀ {Y₀ Y₁ : Type*} [Fintype Y₀] [DecidableEq Y₀]
        [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₀] [Nonempty Y₁]
        (w : Y₀ → Y₁ → ℝ) (f₀ : Fin K → Y₀ → ℝ) (f₁ : Fin K → Y₁ → ℝ),
        (∀ y₀ y₁, 0 ≤ w y₀ y₁ ∧ w y₀ y₁ ≤ 1) →
        (∀ u y₀, 0 ≤ f₀ u y₀ ∧ f₀ u y₀ ≤ 1) →
        (∀ u y₁, 0 ≤ f₁ u y₁ ∧ f₁ u y₁ ≤ 1) →
        (∀ u₁ u₂ : Fin K, u₁ < u₂ →
          η * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
            ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁) →
        ∃ u : Fin K,
          δ' * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
            ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u y₀ * f₁ u y₁ := by
  classical
  have hα : 0 < η / 4 := by positivity
  have hα1 : η / 4 ≤ 1 := by linarith
  obtain ⟨K, δ, hδ, hFin⟩ := diagonal_matrix_finset hα hα1
  refine ⟨K, (η ^ 3 / 128) * δ, by positivity, ?_⟩
  intro Y₀ Y₁ _ _ _ _ _ _ w f₀ f₁ hw hf₀ hf₁ hOff
  let n₀ : ℝ := (𝒪            Y₀ : ℝ)
  let n₁ : ℝ := (𝒪            Y₁ : ℝ)
  let G : Finset (Y₀ × Y₁) := 𝒜.filter           (fun p => η / 8 ≤ w p.1 p.2)
  let R₀ : Fin K → Finset Y₀ := fun u => 𝒜.filter           (fun y₀ => η / 4 ≤ f₀ u y₀)
  let R₁ : Fin K → Finset Y₁ := fun u => 𝒜.filter           (fun y₁ => η / 4 ≤ f₁ u y₁)
  have hOff_fin : ∀ u₁ u₂ : Fin K, u₁ < u₂ →
      (η / 4) * n₀ * n₁ ≤ ((G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ R₁ u₂)).card : ℝ) := by
    intro u₁ u₂ hlt
    have hsum := hOff u₁ u₂ hlt
    let Good := G.filter (fun p => p.1 ∈ R₀ u₁ ∧ p.2 ∈ R₁ u₂)
    have hpt : ∀ p : Y₀ × Y₁,
        w p.1 p.2 * f₀ u₁ p.1 * f₁ u₂ p.2 ≤
          (if p ∈ Good then (1 : ℝ) else 0) + (5 / 8) * η := by
      intro p
      have hwb := hw p.1 p.2
      have hf₀b := hf₀ u₁ p.1
      have hf₁b := hf₁ u₂ p.2
      by_cases hG : η / 8 ≤ w p.1 p.2
      · by_cases h0 : η / 4 ≤ f₀ u₁ p.1
        · by_cases h1 : η / 4 ≤ f₁ u₂ p.2
          · have hmem : p ∈ Good := by
              simp only [Good, G, R₀, R₁, 𝒞                , 𝒥              , true_and]
              exact ⟨hG, h0, h1⟩
            simp only [hmem, ite_true]
            have hle1 : w p.1 p.2 * f₀ u₁ p.1 * f₁ u₂ p.2 ≤ 1 := by
              have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ 1 := by nlinarith
              have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
              nlinarith
            linarith
          · have hnot : p ∉ Good := by
              simp only [Good, G, R₀, R₁, 𝒞                , 𝒥              , true_and]
              intro h; exact h1 h.2.2
            simp only [hnot, ite_false, zero_add]
            have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ 1 := by nlinarith
            have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
            have hf1lt : f₁ u₂ p.2 ≤ η / 4 := le_of_not_ge h1
            nlinarith
        · have hnot : p ∉ Good := by
            simp only [Good, G, R₀, R₁, 𝒞                , 𝒥              , true_and]
            intro h; exact h0 h.2.1
          simp only [hnot, ite_false, zero_add]
          have hf0lt : f₀ u₁ p.1 ≤ η / 4 := le_of_not_ge h0
          have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ η / 4 := by nlinarith
          have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
          nlinarith
      · have hnot : p ∉ Good := by
          simp only [Good, G, R₀, R₁, 𝒞                , 𝒥              , true_and]
          intro h; exact hG h.1
        simp only [hnot, ite_false, zero_add]
        have hwlt : w p.1 p.2 ≤ η / 8 := le_of_not_ge hG
        have h12 : w p.1 p.2 * f₀ u₁ p.1 ≤ η / 8 := by nlinarith
        have h12nn : 0 ≤ w p.1 p.2 * f₀ u₁ p.1 := mul_nonneg hwb.1 hf₀b.1
        nlinarith
    have htot :
        ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁ ≤
          (Good.card : ℝ) + (5 / 8) * η * n₀ * n₁ := by
      rw [← 𝓳                     ]
      calc ∑ p : Y₀ × Y₁, w p.1 p.2 * f₀ u₁ p.1 * f₁ u₂ p.2
          ≤ ∑ p : Y₀ × Y₁, ((if p ∈ Good then (1 : ℝ) else 0) + (5 / 8) * η) :=
            𝒱                 (fun p _ => hpt p)
        _ = (∑ p : Y₀ × Y₁, if p ∈ Good then (1 : ℝ) else 0) +
            (∑ _p : Y₀ × Y₁, (5 / 8) * η) := 𝓒                     
        _ = (Good.card : ℝ) + (5 / 8) * η * n₀ * n₁ := by
            rw [𝔬               , 𝔳                         , 𝔢                ,
              𝒰               , 𝓂               , 𝓜                , nsmul_eq_mul, 𝓼           ]
            ring
    have hnn : 0 ≤ n₀ * n₁ := by positivity
    linarith [show η * n₀ * n₁ - (5 / 8) * η * n₀ * n₁ = (3 / 8) * η * n₀ * n₁ by ring,
      show (η / 4) * n₀ * n₁ ≤ (3 / 8) * η * n₀ * n₁ by nlinarith]
  obtain ⟨u, hu⟩ := hFin G R₀ R₁ hOff_fin
  refine ⟨u, ?_⟩
  let Good := G.filter (fun p => p.1 ∈ R₀ u ∧ p.2 ∈ R₁ u)
  rw [← 𝓳                     ]
  have hlow : (Good.card : ℝ) * (η ^ 3 / 128) ≤
      ∑ p : Y₀ × Y₁, w p.1 p.2 * f₀ u p.1 * f₁ u p.2 := by
    calc (Good.card : ℝ) * (η ^ 3 / 128)
        = ∑ _p ∈ Good, (η ^ 3 / 128) := by rw [𝒰               , nsmul_eq_mul]
      _ ≤ ∑ p ∈ Good, w p.1 p.2 * f₀ u p.1 * f₁ u p.2 := by
          apply 𝒱                
          intro p hp
          simp only [Good, G, R₀, R₁, 𝒞                , 𝒥              , true_and] at hp
          have h12 : (η / 8) * (η / 4) ≤ w p.1 p.2 * f₀ u p.1 :=
            mul_le_mul hp.1 hp.2.1 (by positivity) (by linarith)
          have h123 : ((η / 8) * (η / 4)) * (η / 4) ≤ (w p.1 p.2 * f₀ u p.1) * f₁ u p.2 :=
            mul_le_mul h12 hp.2.2 (by positivity) (mul_nonneg (by linarith) (by linarith))
          linarith [show ((η / 8) * (η / 4)) * (η / 4) = η ^ 3 / 128 by ring]
      _ ≤ ∑ p : Y₀ × Y₁, w p.1 p.2 * f₀ u p.1 * f₁ u p.2 := by
          apply 𝓌                                     (𝔭                  _)
          intro p _ _
          exact mul_nonneg (mul_nonneg (hw p.1 p.2).1 (hf₀ u p.1).1) (hf₁ u p.2).1
  have hmul : ((η ^ 3 / 128) * δ) * n₀ * n₁ ≤ (Good.card : ℝ) * (η ^ 3 / 128) := by
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ η ^ 3 / 128 by positivity)
    linarith [show (δ * n₀ * n₁) * (η ^ 3 / 128) = ((η ^ 3 / 128) * δ) * n₀ * n₁ by ring]
  exact hmul.trans hlow

/-!
### Section 6: Adjacent vertex merging via diagonal matrix lemma and hypergraph Ramsey
-/

lemma card_filter_splitDisj {α β : Type*} [DecidableEq α] [Fintype β]
    {U V : Finset α} (hUV : Disjoint U V)
    (P : (↥(U ∪ V) → β) → Prop) [DecidablePred P] :
    (𝒜.filter           P).card =
      ∑ f₁ : ↥U → β, (𝒜.filter           (fun f₂ : ↥V → β =>
        P ((splitDisj hUV).symm (f₁, f₂)))).card := by
  classical
  rw [𝒷                 , ← Equiv.sum_comp (splitDisj hUV).symm, 𝓓                    ]
  apply 𝒬                rfl
  intro f₁ _
  rw [𝒷                 ]

lemma filter_card_div_le_one {α : Type*} [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (U : Finset α) (P : (↥U → Fin t) → Prop) [DecidablePred P] :
    0 ≤ ((𝒜.filter           P).card : ℝ) / ((t : ℝ) ^ U.card) ∧
    ((𝒜.filter           P).card : ℝ) / ((t : ℝ) ^ U.card) ≤ 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) ^ U.card := pow_pos (𝒶.mpr            ht) _
  constructor
  · positivity
  · rw [div_le_one ht_pos]
    have hle : (𝒜.filter           P).card ≤ t ^ U.card := by
      have h1 : (𝒜.filter           P).card ≤ (𝒜           : Finset (↥U → Fin t)).card :=
        𝓅                   _
      simpa [𝓔               , 𝒻               , 𝓖               ] using h1
    exact_mod_cast hle

def mergeMap {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin (k + 1)) : Fin k :=
  if _h : x.val ≤ a then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩

lemma mergeMap_val {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin (k + 1)) :
    (mergeMap a ha x).val = if x.val ≤ a then x.val else x.val - 1 := by
  dsimp only [mergeMap]; split_ifs <;> rfl

lemma mergeMap_eq_a_iff {k : ℕ} (a : ℕ) (ha : a < k) (y : Fin (k + 1)) :
    (mergeMap a ha y).val = a ↔ y.val = a ∨ y.val = a + 1 := by
  rw [mergeMap_val]
  split_ifs <;> omega

def mergePair {k : ℕ} (a : ℕ) (ha : a < k) (p : Fin (k + 1) × Fin (k + 1)) : Fin k × Fin k :=
  (mergeMap a ha p.1, mergeMap a ha p.2)

def mergeAdjacent {k : ℕ} (H : Triples (k + 1)) (a : ℕ) (ha : a < k) : Triples k :=
  H.image (mapTriple (mergeMap a ha))

def tripleVerts {k : ℕ} (e : Fin k × Fin k × Fin k) : Finset (Fin k) :=
  {e.1, e.2.1, e.2.2}

def triplePairs {k : ℕ} (e : Fin k × Fin k × Fin k) : Finset (Fin k × Fin k) :=
  {(e.1, e.2.1), (e.2.1, e.2.2), (e.1, e.2.2)}

lemma pair_verts_mem {k : ℕ} {e : Fin k × Fin k × Fin k} {p : Fin k × Fin k}
    (hp : p ∈ triplePairs e) : p.1 ∈ tripleVerts e ∧ p.2 ∈ tripleVerts e := by
  simp only [triplePairs, tripleVerts, 𝒲                , 𝒳                   ] at hp ⊢
  rcases hp with rfl | rfl | rfl <;> tauto

def CanMerge {k : ℕ} (H : Triples (k + 1)) (a : ℕ) (ha : a < k) : Prop :=
  let va : Fin (k + 1) := ⟨a, by omega⟩
  let vb : Fin (k + 1) := ⟨a + 1, by omega⟩
  (∀ e ∈ H, ¬ (va ∈ tripleVerts e ∧ vb ∈ tripleVerts e)) ∧
  (∀ e₁ ∈ H, va ∈ tripleVerts e₁ → ∀ e₂ ∈ H, vb ∈ tripleVerts e₂ →
    ∀ p₁ ∈ triplePairs e₁, ∀ p₂ ∈ triplePairs e₂,
      mergePair a ha p₁ ≠ mergePair a ha p₂)

def liftA {k : ℕ} (a : ℕ) (_ha : a < k) (x : Fin k) : Fin (k + 1) :=
  if _h : x.val ≤ a then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩

def liftB {k : ℕ} (a : ℕ) (_ha : a < k) (x : Fin k) : Fin (k + 1) :=
  if _h : x.val < a then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩

lemma liftA_val {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    (liftA a ha x).val = if x.val ≤ a then x.val else x.val + 1 := by
  dsimp only [liftA]; split_ifs <;> rfl

lemma liftB_val {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    (liftB a ha x).val = if x.val < a then x.val else x.val + 1 := by
  dsimp only [liftB]; split_ifs <;> rfl

lemma mergeMap_liftA {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    mergeMap a ha (liftA a ha x) = x := by
  apply Fin.ext
  rw [mergeMap_val, liftA_val]
  split_ifs <;> omega

lemma mergeMap_liftB {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) :
    mergeMap a ha (liftB a ha x) = x := by
  apply Fin.ext
  rw [mergeMap_val, liftB_val]
  split_ifs <;> omega

lemma liftA_mergeMap {k : ℕ} (a : ℕ) (ha : a < k) (y : Fin (k + 1)) (hy : y.val ≠ a + 1) :
    liftA a ha (mergeMap a ha y) = y := by
  apply Fin.ext
  rw [liftA_val, mergeMap_val]
  split_ifs <;> omega

lemma liftB_mergeMap {k : ℕ} (a : ℕ) (ha : a < k) (y : Fin (k + 1)) (hy : y.val ≠ a) :
    liftB a ha (mergeMap a ha y) = y := by
  apply Fin.ext
  rw [liftB_val, mergeMap_val]
  split_ifs <;> omega

lemma liftA_eq_liftB_of_ne {k : ℕ} (a : ℕ) (ha : a < k) (x : Fin k) (hx : x.val ≠ a) :
    liftA a ha x = liftB a ha x := by
  apply Fin.ext
  rw [liftA_val, liftB_val]
  split_ifs <;> omega

def sub1 {k M : ℕ} (a : ℕ) (ψ_base : Fin k → Fin M) (u : Fin M) : Fin k → Fin M :=
  fun x => if x.val = a then u else ψ_base x

def sub2 {k M : ℕ} (a : ℕ) (ha : a < k) (ψ_base : Fin k → Fin M) (u₁ u₂ : Fin M) :
    Fin (k + 1) → Fin M :=
  fun y =>
    if y.val = a then u₁
    else if y.val = a + 1 then u₂
    else ψ_base (mergeMap a ha y)

lemma sub2_of_ne_vb {k M : ℕ} (a : ℕ) (ha : a < k) (ψ_base : Fin k → Fin M)
    (u₁ u₂ : Fin M) (y : Fin (k + 1)) (hy : y.val ≠ a + 1) :
    sub2 a ha ψ_base u₁ u₂ y = sub1 a ψ_base u₁ (mergeMap a ha y) := by
  dsimp only [sub2, sub1]
  have hiff := mergeMap_eq_a_iff a ha y
  by_cases hya : y.val = a
  · have hma : (mergeMap a ha y).val = a := hiff.mpr (Or.inl hya)
    simp [hya, hma]
  · have hma : (mergeMap a ha y).val ≠ a := fun h => by
      rcases hiff.mp h with h1 | h2
      · exact hya h1
      · exact hy h2
    simp [hya, hy, hma]

lemma sub2_of_ne_va {k M : ℕ} (a : ℕ) (ha : a < k) (ψ_base : Fin k → Fin M)
    (u₁ u₂ : Fin M) (y : Fin (k + 1)) (hy : y.val ≠ a) :
    sub2 a ha ψ_base u₁ u₂ y = sub1 a ψ_base u₂ (mergeMap a ha y) := by
  dsimp only [sub2, sub1]
  have hiff := mergeMap_eq_a_iff a ha y
  by_cases hyb : y.val = a + 1
  · have hma : (mergeMap a ha y).val = a := hiff.mpr (Or.inr hyb)
    simp [hyb, hma]
  · have hma : (mergeMap a ha y).val ≠ a := fun h => by
      rcases hiff.mp h with h1 | h2
      · exact hy h1
      · exact hyb h2
    simp [hy, hyb, hma]

lemma sub1_of_ne_a {k M : ℕ} (a : ℕ) (ψ_base : Fin k → Fin M) (u : Fin M)
    (x : Fin k) (hx : x.val ≠ a) :
    sub1 a ψ_base u x = ψ_base x := by
  dsimp only [sub1]
  simp [hx]

lemma tripleValid_congr {k M t : ℕ}
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    {φ₁ φ₂ : Fin k → Fin M} {c₁ c₂ : (Fin k × Fin k) → Fin t}
    {e : Fin k × Fin k × Fin k}
    (hφ : ∀ v ∈ tripleVerts e, φ₁ v = φ₂ v)
    (hc : ∀ p ∈ triplePairs e, c₁ p = c₂ p) :
    tripleValid A φ₁ c₁ e ↔ tripleValid A φ₂ c₂ e := by
  have hv1 : φ₁ e.1 = φ₂ e.1 := hφ e.1 (by simp [tripleVerts])
  have hv2 : φ₁ e.2.1 = φ₂ e.2.1 := hφ e.2.1 (by simp [tripleVerts])
  have hv3 : φ₁ e.2.2 = φ₂ e.2.2 := hφ e.2.2 (by simp [tripleVerts])
  have hp1 : c₁ (e.1, e.2.1) = c₂ (e.1, e.2.1) := hc _ (by simp [triplePairs])
  have hp2 : c₁ (e.2.1, e.2.2) = c₂ (e.2.1, e.2.2) := hc _ (by simp [triplePairs])
  have hp3 : c₁ (e.1, e.2.2) = c₂ (e.1, e.2.2) := hc _ (by simp [triplePairs])
  unfold tripleValid
  rw [hv1, hv2, hv3, hp1, hp2, hp3]

lemma tripleValid_merge_congr {k M t : ℕ} (a : ℕ) (ha : a < k)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    {φ₁ φ₂ : Fin k → Fin M} {c₁ c₂ : (Fin k × Fin k) → Fin t}
    {e : Fin (k + 1) × Fin (k + 1) × Fin (k + 1)}
    (hφ : ∀ v ∈ tripleVerts e, φ₁ (mergeMap a ha v) = φ₂ (mergeMap a ha v))
    (hc : ∀ p ∈ triplePairs e, c₁ (mergePair a ha p) = c₂ (mergePair a ha p)) :
    tripleValid A φ₁ c₁ (mapTriple (mergeMap a ha) e) ↔
      tripleValid A φ₂ c₂ (mapTriple (mergeMap a ha) e) := by
  apply tripleValid_congr
  · intro v hv
    simp only [mapTriple, tripleVerts, 𝒲                , 𝒳                   ] at hv
    rcases hv with rfl | rfl | rfl
    · exact hφ e.1 (by simp [tripleVerts])
    · exact hφ e.2.1 (by simp [tripleVerts])
    · exact hφ e.2.2 (by simp [tripleVerts])
  · intro q hq
    simp only [mapTriple, triplePairs, 𝒲                , 𝒳                   ] at hq
    rcases hq with rfl | rfl | rfl
    · exact hc (e.1, e.2.1) (by simp [triplePairs])
    · exact hc (e.2.1, e.2.2) (by simp [triplePairs])
    · exact hc (e.1, e.2.2) (by simp [triplePairs])

lemma tripleValid_orig_iff_merge {k M t : ℕ} (a : ℕ) (ha : a < k)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    {φ_orig : Fin (k + 1) → Fin M} {φ_merg : Fin k → Fin M}
    {c_orig : (Fin (k + 1) × Fin (k + 1)) → Fin t} {c_merg : (Fin k × Fin k) → Fin t}
    {e : Fin (k + 1) × Fin (k + 1) × Fin (k + 1)}
    (hφ : ∀ v ∈ tripleVerts e, φ_orig v = φ_merg (mergeMap a ha v))
    (hc : ∀ p ∈ triplePairs e, c_orig p = c_merg (mergePair a ha p)) :
    tripleValid A φ_orig c_orig e ↔
      tripleValid A φ_merg c_merg (mapTriple (mergeMap a ha) e) := by
  have hv1 := hφ e.1 (by simp [tripleVerts])
  have hv2 := hφ e.2.1 (by simp [tripleVerts])
  have hv3 := hφ e.2.2 (by simp [tripleVerts])
  have hp1 := hc (e.1, e.2.1) (by simp [triplePairs])
  have hp2 := hc (e.2.1, e.2.2) (by simp [triplePairs])
  have hp3 := hc (e.1, e.2.2) (by simp [triplePairs])
  unfold tripleValid
  simp only [mapTriple]
  rw [hv1, hv2, hv3, hp1, hp2, hp3]
  rfl

lemma merge_validDens_factor {k M t : ℕ} (a : ℕ) (ha : a < k) (ht : 0 < t)
    (A : Fin M → Fin M → Fin M → Finset (Fin t × Fin t × Fin t))
    (H : Triples (k + 1)) (hCan : CanMerge H a ha)
    (ψ_base : Fin k → Fin M) :
    ∃ (Y₀ Y₁ : Type) (_ : Fintype Y₀) (_ : DecidableEq Y₀)
      (_ : Fintype Y₁) (_ : DecidableEq Y₁) (_ : Nonempty Y₀) (_ : Nonempty Y₁)
      (w : Y₀ → Y₁ → ℝ) (f₀ : Fin M → Y₀ → ℝ) (f₁ : Fin M → Y₁ → ℝ),
      (∀ y₀ y₁, 0 ≤ w y₀ y₁ ∧ w y₀ y₁ ≤ 1) ∧
      (∀ u y₀, 0 ≤ f₀ u y₀ ∧ f₀ u y₀ ≤ 1) ∧
      (∀ u y₁, 0 ≤ f₁ u y₁ ∧ f₁ u y₁ ≤ 1) ∧
      (∀ u₁ u₂ : Fin M,
        validDens A H (sub2 a ha ψ_base u₁ u₂) =
          (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁) /
            ((𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ))) ∧
      (∀ u : Fin M,
        validDens A (mergeAdjacent H a ha) (sub1 a ψ_base u) =
          (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u y₀ * f₁ u y₁) /
            ((𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ))) := by
  classical
  let va : Fin (k + 1) := ⟨a, by omega⟩
  let vb : Fin (k + 1) := ⟨a + 1, by omega⟩
  let H_a : Triples (k + 1) := H.filter (fun e => va ∈ tripleVerts e)
  let H_b : Triples (k + 1) := H.filter (fun e => vb ∈ tripleVerts e)
  let H_S : Triples (k + 1) := H.filter (fun e => va ∉ tripleVerts e ∧ vb ∉ tripleVerts e)
  let P_S : Finset (Fin k × Fin k) :=
    𝒜.filter           (fun q => q.1.val ≠ a ∧ q.2.val ≠ a)
  let E_aS : Finset (Fin k × Fin k) :=
    P_S.filter (fun q => ∃ e ∈ H_a, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  let E_bS : Finset (Fin k × Fin k) :=
    P_S.filter (fun q => ∃ e ∈ H_b, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  let E_restS : Finset (Fin k × Fin k) := P_S \ (E_aS ∪ E_bS)
  let E_aPriv : Finset (Fin k × Fin k) :=
    P_Sᶜ.filter (fun q => ∃ e ∈ H_a, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  let E_bPriv : Finset (Fin k × Fin k) :=
    P_Sᶜ.filter (fun q => ∃ e ∈ H_b, ∃ p ∈ triplePairs e, mergePair a ha p = q)
  have hDisj_abS : Disjoint E_aS E_bS := by
    rw [𝒿                   ]
    intro q h1 h2
    rcases (𝒞.mp                 h1).2 with ⟨e₁, he₁, p₁, hp₁, hq₁⟩
    rcases (𝒞.mp                 h2).2 with ⟨e₂, he₂, p₂, hp₂, hq₂⟩
    have he₁' := 𝒞.mp                 he₁
    have he₂' := 𝒞.mp                 he₂
    exact hCan.2 e₁ he₁'.1 he₁'.2 e₂ he₂'.1 he₂'.2 p₁ hp₁ p₂ hp₂ (hq₁.trans hq₂.symm)
  have hDisj_abPriv : Disjoint E_aPriv E_bPriv := by
    rw [𝒿                   ]
    intro q h1 h2
    rcases (𝒞.mp                 h1).2 with ⟨e₁, he₁, p₁, hp₁, hq₁⟩
    rcases (𝒞.mp                 h2).2 with ⟨e₂, he₂, p₂, hp₂, hq₂⟩
    have he₁' := 𝒞.mp                 he₁
    have he₂' := 𝒞.mp                 he₂
    exact hCan.2 e₁ he₁'.1 he₁'.2 e₂ he₂'.1 he₂'.2 p₁ hp₁ p₂ hp₂ (hq₁.trans hq₂.symm)
  have hDisj_rest_priv : Disjoint E_restS (E_aPriv ∪ E_bPriv) := by
    rw [𝒿                   ]
    intro q h1 h2
    have hqS : q ∈ P_S := (𝓁.mp                h1).1
    rcases 𝒴.mp                h2 with h | h
    · exact 𝒹.mp                (𝒞.mp                 h).1 hqS
    · exact 𝒹.mp                (𝒞.mp                 h).1 hqS
  let U_S5 : Finset (Fin k × Fin k) := E_aS ∪ E_bS
  let U_T5 : Finset (Fin k × Fin k) := E_restS ∪ (E_aPriv ∪ E_bPriv)
  let U_M : Finset (Fin k × Fin k) := U_S5 ∪ U_T5
  have hDisj_ST : Disjoint U_S5 U_T5 := by
    rw [𝒿                   ]
    intro q h1 h2
    have hqS : q ∈ P_S := by
      rcases 𝒴.mp                h1 with h | h
      · exact (𝒞.mp                 h).1
      · exact (𝒞.mp                 h).1
    rcases 𝒴.mp                h2 with hr | hp
    · exact (𝓁.mp                hr).2 h1
    · rcases 𝒴.mp                hp with h | h
      · exact 𝒹.mp                (𝒞.mp                 h).1 hqS
      · exact 𝒹.mp                (𝒞.mp                 h).1 hqS
  have hPS_sub_UM : P_S ⊆ U_M := by
    intro q hq
    by_cases h1 : q ∈ U_S5
    · exact 𝒩                     _ h1
    · exact 𝒦                      _ (𝒩                     _ (𝓁.mpr                ⟨hq, h1⟩))
  have hCard_UM :
      U_M.card = E_aS.card + E_bS.card + E_restS.card + E_aPriv.card + E_bPriv.card := by
    rw [𝓀                             hDisj_ST,
      𝓀                             hDisj_abS,
      𝓀                             hDisj_rest_priv,
      𝓀                             hDisj_abPriv]
    ring
  let Y₀ : Type := ↥E_aS → Fin t
  let Y₁ : Type := ↥E_bS → Fin t
  let c0 : Fin t := ⟨0, ht⟩
  have hNe0 : Nonempty Y₀ := ⟨fun _ => c0⟩
  have hNe1 : Nonempty Y₁ := ⟨fun _ => c0⟩
  let extS : Y₀ → Y₁ → (↥E_restS → Fin t) → (Fin k × Fin k) → Fin t := fun y₀ y₁ z q =>
    if h1 : q ∈ E_aS then y₀ ⟨q, h1⟩
    else if h2 : q ∈ E_bS then y₁ ⟨q, h2⟩
    else if h3 : q ∈ E_restS then z ⟨q, h3⟩
    else c0
  let extA : Y₀ → (↥E_aPriv → Fin t) → (Fin k × Fin k) → Fin t := fun y₀ pa q =>
    if h1 : q ∈ E_aS then y₀ ⟨q, h1⟩
    else if h2 : q ∈ E_aPriv then pa ⟨q, h2⟩
    else c0
  let extB : Y₁ → (↥E_bPriv → Fin t) → (Fin k × Fin k) → Fin t := fun y₁ pb q =>
    if h1 : q ∈ E_bS then y₁ ⟨q, h1⟩
    else if h2 : q ∈ E_bPriv then pb ⟨q, h2⟩
    else c0
  let cntS : Y₀ → Y₁ → ℕ := fun y₀ y₁ =>
    (𝒜.filter           (fun z : ↥E_restS → Fin t =>
      ∀ e ∈ H_S, tripleValid A ψ_base (extS y₀ y₁ z) (mapTriple (mergeMap a ha) e))).card
  let cntA : Fin M → Y₀ → ℕ := fun u y₀ =>
    (𝒜.filter           (fun pa : ↥E_aPriv → Fin t =>
      ∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u) (extA y₀ pa) (mapTriple (mergeMap a ha) e))).card
  let cntB : Fin M → Y₁ → ℕ := fun u y₁ =>
    (𝒜.filter           (fun pb : ↥E_bPriv → Fin t =>
      ∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u) (extB y₁ pb) (mapTriple (mergeMap a ha) e))).card
  let w : Y₀ → Y₁ → ℝ := fun y₀ y₁ => (cntS y₀ y₁ : ℝ) / ((t : ℝ) ^ E_restS.card)
  let f₀ : Fin M → Y₀ → ℝ := fun u y₀ => (cntA u y₀ : ℝ) / ((t : ℝ) ^ E_aPriv.card)
  let f₁ : Fin M → Y₁ → ℝ := fun u y₁ => (cntB u y₁ : ℝ) / ((t : ℝ) ^ E_bPriv.card)
  let cExt : (↥U_M → Fin t) → (Fin k × Fin k) → Fin t := fun c q =>
    if h : q ∈ U_M then c ⟨q, h⟩ else c0
  let P_five : Fin M → Fin M → (↥U_M → Fin t) → Prop := fun u₁ u₂ c =>
    (∀ e ∈ H_S, tripleValid A ψ_base (cExt c) (mapTriple (mergeMap a ha) e)) ∧
    (∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u₁) (cExt c) (mapTriple (mergeMap a ha) e)) ∧
    (∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u₂) (cExt c) (mapTriple (mergeMap a ha) e))
  have hpair_S : ∀ e ∈ H_S, ∀ p ∈ triplePairs e, mergePair a ha p ∈ P_S := by
    intro e he p hp
    have hnot := (𝒞.mp                 he).2
    have hv := pair_verts_mem hp
    have hne : ∀ v ∈ tripleVerts e, (mergeMap a ha v).val ≠ a := by
      intro v hvm hma
      rcases (mergeMap_eq_a_iff a ha v).mp hma with h1 | h2
      · exact hnot.1 (by convert hvm; exact Fin.ext h1.symm)
      · exact hnot.2 (by convert hvm; exact Fin.ext h2.symm)
    exact 𝒞.mpr                 ⟨𝒥               _, hne p.1 hv.1, hne p.2 hv.2⟩
  have hpair_a : ∀ e ∈ H_a, ∀ p ∈ triplePairs e,
      mergePair a ha p ∈ E_aS ∨ mergePair a ha p ∈ E_aPriv := by
    intro e he p hp
    by_cases hq : mergePair a ha p ∈ P_S
    · exact Or.inl (𝒞.mpr                 ⟨hq, e, he, p, hp, rfl⟩)
    · exact Or.inr (𝒞.mpr                 ⟨𝒹.mpr                hq, e, he, p, hp, rfl⟩)
  have hpair_b : ∀ e ∈ H_b, ∀ p ∈ triplePairs e,
      mergePair a ha p ∈ E_bS ∨ mergePair a ha p ∈ E_bPriv := by
    intro e he p hp
    by_cases hq : mergePair a ha p ∈ P_S
    · exact Or.inl (𝒞.mpr                 ⟨hq, e, he, p, hp, rfl⟩)
    · exact Or.inr (𝒞.mpr                 ⟨𝒹.mpr                hq, e, he, p, hp, rfl⟩)
  have hPfive_factor : ∀ u₁ u₂ : Fin M,
      ((𝒜.filter           (P_five u₁ u₂)).card : ℝ) / ((t : ℝ) ^ U_M.card) =
        (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁) /
          ((𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ)) := by
    intro u₁ u₂
    have hcount : (𝒜.filter           (P_five u₁ u₂)).card =
        ∑ y₀ : Y₀, ∑ y₁ : Y₁, cntS y₀ y₁ * cntA u₁ y₀ * cntB u₂ y₁ := by
      rw [card_filter_splitDisj hDisj_ST]
      rw [← Equiv.sum_comp (splitDisj hDisj_abS).symm, 𝓓                    ]
      apply 𝒬                rfl; intro y₀ _
      apply 𝒬                rfl; intro y₁ _
      let c_S : ↥U_S5 → Fin t := (splitDisj hDisj_abS).symm (y₀, y₁)
      let QS : (↥E_restS → Fin t) → Prop := fun z =>
        ∀ e ∈ H_S, tripleValid A ψ_base (extS y₀ y₁ z) (mapTriple (mergeMap a ha) e)
      let QA : (↥E_aPriv → Fin t) → Prop := fun pa =>
        ∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u₁) (extA y₀ pa) (mapTriple (mergeMap a ha) e)
      let QB : (↥E_bPriv → Fin t) → Prop := fun pb =>
        ∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u₂) (extB y₁ pb) (mapTriple (mergeMap a ha) e)
      let QAB : (↥(E_aPriv ∪ E_bPriv) → Fin t) → Prop := fun pab =>
        QA (fun q => pab ⟨q.1, 𝒩                     _ q.2⟩) ∧
        QB (fun q => pab ⟨q.1, 𝒦                      _ q.2⟩)
      have hfilt :
          𝒜.filter           (fun c_T : ↥U_T5 → Fin t =>
            P_five u₁ u₂ ((splitDisj hDisj_ST).symm (c_S, c_T))) =
          𝒜.filter           (fun c_T : ↥U_T5 → Fin t =>
            QS (fun q => c_T ⟨q.1, 𝒩                     _ q.2⟩) ∧
            QAB (fun q => c_T ⟨q.1, 𝒦                      _ q.2⟩)) := by
        apply 𝓩                  
        intro c_T _
        let cFull := cExt ((splitDisj hDisj_ST).symm (c_S, c_T))
        have hEqS : ∀ q ∈ P_S,
            cFull q = extS y₀ y₁ (fun x => c_T ⟨x.1, 𝒩                     _ x.2⟩) q := by
          intro q hq
          have hqM : q ∈ U_M := hPS_sub_UM hq
          dsimp only [cFull, cExt, extS]
          rw [dif_pos hqM]
          by_cases h1 : q ∈ E_aS
          · have hqS5 : q ∈ U_S5 := 𝒩                     _ h1
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqS5, h1, c_S, dite_true]
          · by_cases h2 : q ∈ E_bS
            · have hqS5 : q ∈ U_S5 := 𝒦                      _ h2
              simp only [splitDisj, Equiv.coe_fn_symm_mk, hqS5, h1, h2, c_S, dite_true, dite_false]
            · have hqNotS5 : q ∉ U_S5 := fun h => by
                rcases 𝒴.mp                h with ha' | hb'
                · exact h1 ha'
                · exact h2 hb'
              have hqRest : q ∈ E_restS := 𝓁.mpr                ⟨hq, hqNotS5⟩
              simp only [splitDisj, Equiv.coe_fn_symm_mk, hqNotS5, h1, h2, hqRest, dite_false, dite_true]
        have hEqA : ∀ q, q ∈ E_aS ∨ q ∈ E_aPriv →
            cFull q = extA y₀ (fun x => c_T ⟨x.1, 𝒦                      _ (𝒩                     _ x.2)⟩) q := by
          intro q hq
          rcases hq with h1 | h2
          · have hqS5 : q ∈ U_S5 := 𝒩                     _ h1
            have hqM : q ∈ U_M := 𝒩                     _ hqS5
            dsimp only [cFull, cExt, extA]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqS5, h1, c_S, dite_true]
          · have hqNotS5 : q ∉ U_S5 := fun h => by
              have hqS : q ∈ P_S := by
                rcases 𝒴.mp                h with ha' | hb'
                · exact (𝒞.mp                 ha').1
                · exact (𝒞.mp                 hb').1
              exact 𝒹.mp                (𝒞.mp                 h2).1 hqS
            have h1 : q ∉ E_aS := fun h => hqNotS5 (𝒩                     _ h)
            have hqM : q ∈ U_M := 𝒦                      _ (𝒦                      _ (𝒩                     _ h2))
            dsimp only [cFull, cExt, extA]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqNotS5, h1, h2, dite_true, dite_false]
        have hEqB : ∀ q, q ∈ E_bS ∨ q ∈ E_bPriv →
            cFull q = extB y₁ (fun x => c_T ⟨x.1, 𝒦                      _ (𝒦                      _ x.2)⟩) q := by
          intro q hq
          rcases hq with h1 | h2
          · have hqS5 : q ∈ U_S5 := 𝒦                      _ h1
            have hqM : q ∈ U_M := 𝒩                     _ hqS5
            have hnotA : q ∉ E_aS := 𝓶.mp                     hDisj_abS h1
            dsimp only [cFull, cExt, extB]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqS5, h1, hnotA, c_S, dite_true, dite_false]
          · have hqNotS5 : q ∉ U_S5 := fun h => by
              have hqS : q ∈ P_S := by
                rcases 𝒴.mp                h with ha' | hb'
                · exact (𝒞.mp                 ha').1
                · exact (𝒞.mp                 hb').1
              exact 𝒹.mp                (𝒞.mp                 h2).1 hqS
            have h1 : q ∉ E_bS := fun h => hqNotS5 (𝒦                      _ h)
            have hqM : q ∈ U_M := 𝒦                      _ (𝒦                      _ (𝒦                      _ h2))
            dsimp only [cFull, cExt, extB]
            simp only [splitDisj, Equiv.coe_fn_symm_mk, hqM, hqNotS5, h1, h2, dite_true, dite_false]
        have hIffS : (∀ e ∈ H_S, tripleValid A ψ_base cFull (mapTriple (mergeMap a ha) e)) ↔
            QS (fun q => c_T ⟨q.1, 𝒩                     _ q.2⟩) := by
          constructor
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqS _ (hpair_S e he p hp))).mp (hall e he)
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqS _ (hpair_S e he p hp))).mpr (hall e he)
        have hIffA : (∀ e ∈ H_a, tripleValid A (sub1 a ψ_base u₁) cFull (mapTriple (mergeMap a ha) e)) ↔
            QA (fun q => c_T ⟨q.1, 𝒦                      _ (𝒩                     _ q.2)⟩) := by
          constructor
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqA _ (hpair_a e he p hp))).mp (hall e he)
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqA _ (hpair_a e he p hp))).mpr (hall e he)
        have hIffB : (∀ e ∈ H_b, tripleValid A (sub1 a ψ_base u₂) cFull (mapTriple (mergeMap a ha) e)) ↔
            QB (fun q => c_T ⟨q.1, 𝒦                      _ (𝒦                      _ q.2)⟩) := by
          constructor
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqB _ (hpair_b e he p hp))).mp (hall e he)
          · intro hall e he
            exact (tripleValid_merge_congr a ha A (fun _ _ => rfl)
              (fun p hp => hEqB _ (hpair_b e he p hp))).mpr (hall e he)
        dsimp only [P_five, QAB]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hIffS.mp h1, hIffA.mp h2, hIffB.mp h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨hIffS.mpr h1, hIffA.mpr h2, hIffB.mpr h3⟩⟩
      rw [hfilt, card_filter_disj_prod hDisj_rest_priv QS QAB,
        card_filter_disj_prod hDisj_abPriv QA QB]
      dsimp only [cntS, cntA, cntB, QS, QA, QB]
      ring
    rw [hcount]
    have ht_pos : (0 : ℝ) < (t : ℝ) := 𝒶.mpr            ht
    have hY0 : (𝒪            Y₀ : ℝ) = (t : ℝ) ^ E_aS.card := by
      dsimp only [Y₀]; simp
    have hY1 : (𝒪            Y₁ : ℝ) = (t : ℝ) ^ E_bS.card := by
      dsimp only [Y₁]; simp
    rw [hY0, hY1, hCard_UM]
    have hneS : (t : ℝ) ^ E_restS.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
    have hneA : (t : ℝ) ^ E_aPriv.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
    have hneB : (t : ℝ) ^ E_bPriv.card ≠ 0 := pow_ne_zero _ ht_pos.ne'
    have hsum_eq :
        ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ u₁ y₀ * f₁ u₂ y₁ =
        (∑ y₀ : Y₀, ∑ y₁ : Y₁, ((cntS y₀ y₁ : ℝ) * (cntA u₁ y₀ : ℝ) * (cntB u₂ y₁ : ℝ))) /
          ((t : ℝ) ^ E_restS.card * (t : ℝ) ^ E_aPriv.card * (t : ℝ) ^ E_bPriv.card) := by
      rw [𝓸             ]
      apply 𝒬                rfl; intro y₀ _
      rw [𝓸             ]
      apply 𝒬                rfl; intro y₁ _
      dsimp only [w, f₀, f₁]
      ring
    rw [hsum_eq, div_div]
    push_cast
    congr 1
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  have hMerged_eq : ∀ u : Fin M,
      validDens A (mergeAdjacent H a ha) (sub1 a ψ_base u) =
        ((𝒜.filter           (P_five u u)).card : ℝ) / ((t : ℝ) ^ U_M.card) := by
    intro u
    unfold validDens validCount
    have hfilt :
        𝒜.filter           (fun c : (Fin k × Fin k) → Fin t =>
          ∀ e ∈ mergeAdjacent H a ha, tripleValid A (sub1 a ψ_base u) c e) =
        𝒜.filter           (fun c : (Fin k × Fin k) → Fin t => P_five u u (fun q => c q.1)) := by
      apply 𝓩                  
      intro c _
      have hcExt : ∀ q ∈ U_M, cExt (fun x => c x.1) q = c q := fun q hq => by
        dsimp only [cExt]; rw [dif_pos hq]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          have heH : e ∈ H := (𝒞.mp                 he).1
          have h1 := hall (mapTriple (mergeMap a ha) e) (𝒢.mpr                ⟨e, heH, rfl⟩)
          have hnot := (𝒞.mp                 he).2
          refine (tripleValid_merge_congr a ha A ?_ ?_).mp h1
          · intro v hv
            have hne : (mergeMap a ha v).val ≠ a := fun hma => by
              rcases (mergeMap_eq_a_iff a ha v).mp hma with hva | hvb
              · exact hnot.1 (by convert hv; exact Fin.ext hva.symm)
              · exact hnot.2 (by convert hv; exact Fin.ext hvb.symm)
            exact sub1_of_ne_a a ψ_base u _ hne
          · intro p hp
            exact (hcExt _ (hPS_sub_UM (hpair_S e he p hp))).symm
        · intro e he
          have heH : e ∈ H := (𝒞.mp                 he).1
          have h1 := hall (mapTriple (mergeMap a ha) e) (𝒢.mpr                ⟨e, heH, rfl⟩)
          refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp h1
          intro p hp
          rcases hpair_a e he p hp with hq | hq
          · exact (hcExt _ (𝒩                     _ (𝒩                     _ hq))).symm
          · exact (hcExt _ (𝒦                      _ (𝒦                      _ (𝒩                     _ hq)))).symm
        · intro e he
          have heH : e ∈ H := (𝒞.mp                 he).1
          have h1 := hall (mapTriple (mergeMap a ha) e) (𝒢.mpr                ⟨e, heH, rfl⟩)
          refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp h1
          intro p hp
          rcases hpair_b e he p hp with hq | hq
          · exact (hcExt _ (𝒩                     _ (𝒦                      _ hq))).symm
          · exact (hcExt _ (𝒦                      _ (𝒦                      _ (𝒦                      _ hq)))).symm
      · rintro ⟨hS, hA, hB⟩ e he
        rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
        by_cases hva : va ∈ tripleVerts e₀
        · have heA : e₀ ∈ H_a := 𝒞.mpr                 ⟨he₀, hva⟩
          refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp (hA e₀ heA)
          intro p hp
          rcases hpair_a e₀ heA p hp with hq | hq
          · exact hcExt _ (𝒩                     _ (𝒩                     _ hq))
          · exact hcExt _ (𝒦                      _ (𝒦                      _ (𝒩                     _ hq)))
        · by_cases hvb : vb ∈ tripleVerts e₀
          · have heB : e₀ ∈ H_b := 𝒞.mpr                 ⟨he₀, hvb⟩
            refine (tripleValid_merge_congr a ha A (fun _ _ => rfl) ?_).mp (hB e₀ heB)
            intro p hp
            rcases hpair_b e₀ heB p hp with hq | hq
            · exact hcExt _ (𝒩                     _ (𝒦                      _ hq))
            · exact hcExt _ (𝒦                      _ (𝒦                      _ (𝒦                      _ hq)))
          · have heS : e₀ ∈ H_S := 𝒞.mpr                 ⟨he₀, hva, hvb⟩
            refine (tripleValid_merge_congr a ha A ?_ ?_).mp (hS e₀ heS)
            · intro v hv
              have hne : (mergeMap a ha v).val ≠ a := fun hma => by
                rcases (mergeMap_eq_a_iff a ha v).mp hma with h1 | h2
                · exact hva (by convert hv; exact Fin.ext h1.symm)
                · exact hvb (by convert hv; exact Fin.ext h2.symm)
              exact (sub1_of_ne_a a ψ_base u _ hne).symm
            · intro p hp
              exact hcExt _ (hPS_sub_UM (hpair_S e₀ heS p hp))
    rw [hfilt, dens_restrict_univ ht U_M (P_five u u)]
  let liftPairU : Fin k × Fin k → Fin (k + 1) × Fin (k + 1) := fun q =>
    if q ∈ E_bPriv then (liftB a ha q.1, liftB a ha q.2)
    else (liftA a ha q.1, liftA a ha q.2)
  have hmerge_lift : ∀ q : Fin k × Fin k, mergePair a ha (liftPairU q) = q := by
    intro q
    dsimp only [liftPairU, mergePair]
    split_ifs
    · exact Prod.ext (mergeMap_liftB a ha q.1) (mergeMap_liftB a ha q.2)
    · exact Prod.ext (mergeMap_liftA a ha q.1) (mergeMap_liftA a ha q.2)
  have hlift_inj : 𝓫                  liftPairU := fun q₁ q₂ h => by
    have := congrArg (mergePair a ha) h
    rwa [hmerge_lift, hmerge_lift] at this
  let U_orig : Finset (Fin (k + 1) × Fin (k + 1)) := U_M.image liftPairU
  have hUorig_card : U_orig.card = U_M.card := 𝒵                              _ hlift_inj
  let eLift : ↥U_M ≃ ↥U_orig :=
    Equiv.ofBijective
      (fun q => ⟨liftPairU q.1, 𝒢.mpr                ⟨q.1, q.2, rfl⟩⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hlift_inj (congrArg Subtype.val h)),
       fun ⟨p, hp⟩ => by
         rcases 𝒢.mp                hp with ⟨q, hq, rfl⟩
         exact ⟨⟨q, hq⟩, rfl⟩⟩
  have hlift_pair_mem : ∀ e ∈ H, ∀ p ∈ triplePairs e,
      mergePair a ha p ∈ U_M ∧ liftPairU (mergePair a ha p) = p := by
    intro e he p hp
    have hv := pair_verts_mem hp
    by_cases hva : va ∈ tripleVerts e
    · have heA : e ∈ H_a := 𝒞.mpr                 ⟨he, hva⟩
      have hnotb : vb ∉ tripleVerts e := fun h => hCan.1 e he ⟨hva, h⟩
      have hp1 : p.1.val ≠ a + 1 := fun h => hnotb (by convert hv.1; exact Fin.ext h.symm)
      have hp2 : p.2.val ≠ a + 1 := fun h => hnotb (by convert hv.2; exact Fin.ext h.symm)
      rcases hpair_a e heA p hp with hq | hq
      · have hnot : mergePair a ha p ∉ E_bPriv := fun h =>
          𝒹.mp                (𝒞.mp                 h).1 (𝒞.mp                 hq).1
        refine ⟨𝒩                     _ (𝒩                     _ hq), ?_⟩
        dsimp only [liftPairU]
        rw [if_neg hnot]
        dsimp only [mergePair]
        exact Prod.ext (liftA_mergeMap a ha p.1 hp1) (liftA_mergeMap a ha p.2 hp2)
      · have hnot : mergePair a ha p ∉ E_bPriv := 𝒿.mp                    hDisj_abPriv hq
        refine ⟨𝒦                      _ (𝒦                      _ (𝒩                     _ hq)), ?_⟩
        dsimp only [liftPairU]
        rw [if_neg hnot]
        dsimp only [mergePair]
        exact Prod.ext (liftA_mergeMap a ha p.1 hp1) (liftA_mergeMap a ha p.2 hp2)
    · by_cases hvb : vb ∈ tripleVerts e
      · have heB : e ∈ H_b := 𝒞.mpr                 ⟨he, hvb⟩
        have hp1 : p.1.val ≠ a := fun h => hva (by convert hv.1; exact Fin.ext h.symm)
        have hp2 : p.2.val ≠ a := fun h => hva (by convert hv.2; exact Fin.ext h.symm)
        rcases hpair_b e heB p hp with hq | hq
        · have hnot : mergePair a ha p ∉ E_bPriv := fun h =>
            𝒹.mp                (𝒞.mp                 h).1 (𝒞.mp                 hq).1
          have hqPS := (𝒞.mp                 (𝒞.mp                 hq).1).2
          refine ⟨𝒩                     _ (𝒦                      _ hq), ?_⟩
          dsimp only [liftPairU]
          rw [if_neg hnot]
          dsimp only [mergePair] at hqPS ⊢
          rw [liftA_eq_liftB_of_ne a ha _ hqPS.1, liftA_eq_liftB_of_ne a ha _ hqPS.2]
          exact Prod.ext (liftB_mergeMap a ha p.1 hp1) (liftB_mergeMap a ha p.2 hp2)
        · refine ⟨𝒦                      _ (𝒦                      _ (𝒦                      _ hq)), ?_⟩
          dsimp only [liftPairU]
          rw [if_pos hq]
          dsimp only [mergePair]
          exact Prod.ext (liftB_mergeMap a ha p.1 hp1) (liftB_mergeMap a ha p.2 hp2)
      · have heS : e ∈ H_S := 𝒞.mpr                 ⟨he, hva, hvb⟩
        have hqPS : mergePair a ha p ∈ P_S := hpair_S e heS p hp
        have hnot : mergePair a ha p ∉ E_bPriv := fun h =>
          𝒹.mp                (𝒞.mp                 h).1 hqPS
        have hp1 : p.1.val ≠ a + 1 := fun h => hvb (by convert hv.1; exact Fin.ext h.symm)
        have hp2 : p.2.val ≠ a + 1 := fun h => hvb (by convert hv.2; exact Fin.ext h.symm)
        refine ⟨hPS_sub_UM hqPS, ?_⟩
        dsimp only [liftPairU]
        rw [if_neg hnot]
        dsimp only [mergePair]
        exact Prod.ext (liftA_mergeMap a ha p.1 hp1) (liftA_mergeMap a ha p.2 hp2)
  have hOrig_eq : ∀ u₁ u₂ : Fin M,
      validDens A H (sub2 a ha ψ_base u₁ u₂) =
        ((𝒜.filter           (P_five u₁ u₂)).card : ℝ) / ((t : ℝ) ^ U_M.card) := by
    intro u₁ u₂
    let P_orig : (↥U_orig → Fin t) → Prop := fun c =>
      P_five u₁ u₂ (c ∘ eLift)
    have hfilt :
        𝒜.filter           (fun c : (Fin (k + 1) × Fin (k + 1)) → Fin t =>
          ∀ e ∈ H, tripleValid A (sub2 a ha ψ_base u₁ u₂) c e) =
        𝒜.filter           (fun c : (Fin (k + 1) × Fin (k + 1)) → Fin t =>
          P_orig (fun p => c p.1)) := by
      apply 𝓩                  
      intro c _
      have hc_eq : ∀ e ∈ H, ∀ p ∈ triplePairs e,
          c p = cExt ((fun x : ↥U_orig => c x.1) ∘ eLift) (mergePair a ha p) := by
        intro e he p hp
        rcases hlift_pair_mem e he p hp with ⟨hqM, hlift_eq⟩
        dsimp only [cExt, 𝒾                  , eLift]
        rw [dif_pos hqM]
        change c p = c (liftPairU (mergePair a ha p))
        rw [hlift_eq]
      constructor
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          have heH : e ∈ H := (𝒞.mp                 he).1
          have hnot := (𝒞.mp                 he).2
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e heH)).mp (hall e heH)
          intro v hv
          have hv1 : v.val ≠ a := fun h => hnot.1 (by convert hv; exact Fin.ext h.symm)
          have hv2 : v.val ≠ a + 1 := fun h => hnot.2 (by convert hv; exact Fin.ext h.symm)
          have hma : (mergeMap a ha v).val ≠ a := fun h => by
            rcases (mergeMap_eq_a_iff a ha v).mp h with h1 | h2
            · exact hv1 h1
            · exact hv2 h2
          rw [sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2, sub1_of_ne_a a ψ_base u₁ _ hma]
        · intro e he
          have heH : e ∈ H := (𝒞.mp                 he).1
          have hva : va ∈ tripleVerts e := (𝒞.mp                 he).2
          have hnotb : vb ∉ tripleVerts e := fun h => hCan.1 e heH ⟨hva, h⟩
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e heH)).mp (hall e heH)
          intro v hv
          have hv2 : v.val ≠ a + 1 := fun h => hnotb (by convert hv; exact Fin.ext h.symm)
          exact sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2
        · intro e he
          have heH : e ∈ H := (𝒞.mp                 he).1
          have hvb : vb ∈ tripleVerts e := (𝒞.mp                 he).2
          have hnota : va ∉ tripleVerts e := fun h => hCan.1 e heH ⟨h, hvb⟩
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e heH)).mp (hall e heH)
          intro v hv
          have hv1 : v.val ≠ a := fun h => hnota (by convert hv; exact Fin.ext h.symm)
          exact sub2_of_ne_va a ha ψ_base u₁ u₂ v hv1
      · rintro ⟨hS, hA, hB⟩ e he
        by_cases hva : va ∈ tripleVerts e
        · have heA : e ∈ H_a := 𝒞.mpr                 ⟨he, hva⟩
          have hnotb : vb ∉ tripleVerts e := fun h => hCan.1 e he ⟨hva, h⟩
          refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e he)).mpr (hA e heA)
          intro v hv
          have hv2 : v.val ≠ a + 1 := fun h => hnotb (by convert hv; exact Fin.ext h.symm)
          exact sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2
        · by_cases hvb : vb ∈ tripleVerts e
          · have heB : e ∈ H_b := 𝒞.mpr                 ⟨he, hvb⟩
            refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e he)).mpr (hB e heB)
            intro v hv
            have hv1 : v.val ≠ a := fun h => hva (by convert hv; exact Fin.ext h.symm)
            exact sub2_of_ne_va a ha ψ_base u₁ u₂ v hv1
          · have heS : e ∈ H_S := 𝒞.mpr                 ⟨he, hva, hvb⟩
            refine (tripleValid_orig_iff_merge a ha A ?_ (hc_eq e he)).mpr (hS e heS)
            intro v hv
            have hv1 : v.val ≠ a := fun h => hva (by convert hv; exact Fin.ext h.symm)
            have hv2 : v.val ≠ a + 1 := fun h => hvb (by convert hv; exact Fin.ext h.symm)
            have hma : (mergeMap a ha v).val ≠ a := fun h => by
              rcases (mergeMap_eq_a_iff a ha v).mp h with h1 | h2
              · exact hv1 h1
              · exact hv2 h2
            rw [sub2_of_ne_vb a ha ψ_base u₁ u₂ v hv2, sub1_of_ne_a a ψ_base u₁ _ hma]
    unfold validDens validCount
    rw [hfilt, dens_restrict_univ ht U_orig P_orig, hUorig_card]
    congr 1
    congr 1
    symm
    exact card_filter_equiv_domain eLift (P_five u₁ u₂) P_orig (fun _ => Iff.rfl)
  refine ⟨Y₀, Y₁, inferInstance, inferInstance, inferInstance, inferInstance, hNe0, hNe1,
    w, f₀, f₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro y₀ y₁; exact filter_card_div_le_one ht E_restS _
  · intro u y₀; exact filter_card_div_le_one ht E_aPriv _
  · intro u y₁; exact filter_card_div_le_one ht E_bPriv _
  · intro u₁ u₂; rw [hOrig_eq u₁ u₂, hPfive_factor u₁ u₂]
  · intro u; rw [hMerged_eq u, hPfive_factor u u]

lemma hasDenseCopies_merge_adjacent {k : ℕ} (H : Triples (k + 1))
    (a : ℕ) (ha : a < k) (hCan : CanMerge H a ha)
    (hH : HasDenseCopies H) :
    HasDenseCopies (mergeAdjacent H a ha) := by
  classical
  intro θ hθ
  obtain ⟨η, hη, hM_H⟩ := hH θ hθ
  let η₀ : ℝ := min η 1
  have hη₀ : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀1 : η₀ ≤ 1 := min_le_right η 1
  obtain ⟨K, δ', hδ', hDiag⟩ := diagonal_matrix_real hη₀ hη₀1
  let N_bad : ℕ := k + K
  refine ⟨δ', hδ', fun M' => ?_⟩
  obtain ⟨N_ram, hRam⟩ := ramsey_ordered_k k M' N_bad
  obtain ⟨M, hM⟩ := hM_H N_ram
  refine ⟨M, fun t ht A hA => ?_⟩
  obtain ⟨ψ_ram, hψ_ram, hH_dens⟩ := hM t ht A hA
  let P : (Fin k → Fin N_ram) → Prop := fun φ =>
    δ' ≤ validDens A (mergeAdjacent H a ha) (ψ_ram ∘ φ)
  rcases hRam P with ⟨ρ, hρ, hgood⟩ | ⟨ρ, hρ, hbad⟩
  · refine ⟨ψ_ram ∘ ρ, hψ_ram.comp hρ, fun φ hφ => ?_⟩
    simpa [P, 𝔁                  ] using hgood φ hφ
  · exfalso
    let baseBad : Fin k → Fin N_bad := fun x =>
      if _h1 : x.val < a then ⟨x.val, by omega⟩
      else if _h2 : x.val = a then ⟨a, by omega⟩
      else ⟨x.val + K, by omega⟩
    have hbaseBad_val : ∀ x : Fin k, (baseBad x).val =
        if x.val < a then x.val else if x.val = a then a else x.val + K := by
      intro x; dsimp only [baseBad]; split_ifs <;> rfl
    let slot : Fin K → Fin N_bad := fun idx => ⟨a + idx.val, by omega⟩
    let ψ_base : Fin k → Fin M := fun x => ψ_ram (ρ (baseBad x))
    let u_of : Fin K → Fin M := fun idx => ψ_ram (ρ (slot idx))
    obtain ⟨Y₀, Y₁, _, _, _, _, _, _, w, f₀, f₁, hw, hf₀, hf₁, hOrig, hMerg⟩ :=
      merge_validDens_factor a ha ht A H hCan ψ_base
    have hprod_pos : (0 : ℝ) < (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) :=
      mul_pos (𝒶.mpr            𝓏               ) (𝒶.mpr            𝓏               )
    have hOff : ∀ idx₁ idx₂ : Fin K, idx₁ < idx₂ →
        η₀ * (𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ) ≤
          ∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ (u_of idx₁) y₀ * f₁ (u_of idx₂) y₁ := by
      intro idx₁ idx₂ hlt
      let φ₂ : Fin (k + 1) → Fin N_bad := sub2 a ha baseBad (slot idx₁) (slot idx₂)
      have hφ₂_val : ∀ y : Fin (k + 1), (φ₂ y).val =
          if y.val = a then a + idx₁.val
          else if y.val = a + 1 then a + idx₂.val
          else if y.val < a then y.val
          else (y.val - 1) + K := by
        intro y
        dsimp only [φ₂, sub2, slot]
        by_cases h1 : y.val = a
        · simp [h1]
        · by_cases h2 : y.val = a + 1
          · simp [h2]
          · simp only [h1, h2, ite_false]
            rw [hbaseBad_val, mergeMap_val]
            split_ifs <;> omega
      have hφ₂_sm : StrictMono φ₂ := by
        intro x y hxy
        change (φ₂ x).val < (φ₂ y).val
        rw [hφ₂_val, hφ₂_val]
        have hlt_val : idx₁.val < idx₂.val := hlt
        have hidx1 : idx₁.val < K := idx₁.isLt
        have hidx2 : idx₂.val < K := idx₂.isLt
        split_ifs <;> omega
      have hcomp2 : ψ_ram ∘ (ρ ∘ φ₂) = sub2 a ha ψ_base (u_of idx₁) (u_of idx₂) := by
        funext y
        simp only [𝒾                  , φ₂, sub2, ψ_base, u_of]
        split_ifs <;> rfl
      have hd := hH_dens (ρ ∘ φ₂) (hρ.comp hφ₂_sm)
      rw [hcomp2, hOrig (u_of idx₁) (u_of idx₂)] at hd
      have hd' : η₀ ≤ (∑ y₀ : Y₀, ∑ y₁ : Y₁, w y₀ y₁ * f₀ (u_of idx₁) y₀ * f₁ (u_of idx₂) y₁) /
          ((𝒪            Y₀ : ℝ) * (𝒪            Y₁ : ℝ)) :=
        (min_le_left η 1).trans hd
      have hmul := (le_div_iff₀ hprod_pos).mp hd'
      linarith
    obtain ⟨idx, hidx⟩ := hDiag w (fun i => f₀ (u_of i)) (fun i => f₁ (u_of i)) hw
      (fun i y₀ => hf₀ (u_of i) y₀) (fun i y₁ => hf₁ (u_of i) y₁) hOff
    let φ₁ : Fin k → Fin N_bad := sub1 a baseBad (slot idx)
    have hφ₁_val : ∀ x : Fin k, (φ₁ x).val =
        if x.val = a then a + idx.val
        else if x.val < a then x.val
        else x.val + K := by
      intro x
      dsimp only [φ₁, sub1, slot]
      by_cases h1 : x.val = a
      · simp [h1]
      · simp only [h1, ite_false]
        rw [hbaseBad_val]
        split_ifs <;> omega
    have hφ₁_sm : StrictMono φ₁ := by
      intro x y hxy
      change (φ₁ x).val < (φ₁ y).val
      rw [hφ₁_val, hφ₁_val]
      have hidx_lt : idx.val < K := idx.isLt
      split_ifs <;> omega
    have hcomp1 : ψ_ram ∘ (ρ ∘ φ₁) = sub1 a ψ_base (u_of idx) := by
      funext x
      simp only [𝒾                  , φ₁, sub1, ψ_base, u_of]
      split_ifs <;> rfl
    have hge : δ' ≤ validDens A (mergeAdjacent H a ha) (ψ_ram ∘ (ρ ∘ φ₁)) := by
      rw [hcomp1, hMerg (u_of idx), le_div_iff₀ hprod_pos]
      linarith
    exact hbad φ₁ hφ₁_sm hge

/-!
### Section 7: 4-splitting of FitsSixColors 3-graphs, staged merging, and final proof of H2
-/

lemma hasDenseCopies_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) {H₁ : Triples k₁} {H₂ : Triples k₂}
    (hH₁ : HasDenseCopies H₁) (hEq : H₂ = H₁.image (mapTriple (Fin.cast hk))) :
    HasDenseCopies H₂ := by
  subst hk
  have hsub : H₂ ⊆ H₁ := by
    rw [hEq]
    intro e he
    rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
    simpa [mapTriple] using he₀
  exact hasDenseCopies_mono hsub hH₁

lemma hasDenseCopies_merge_step {k₁ k₂ : ℕ} (hk : k₂ + 1 = k₁)
    (H₁ : Triples k₁) (a : ℕ) (ha : a < k₂)
    (hCan : CanMerge (H₁.image (mapTriple (Fin.cast hk.symm))) a ha)
    (hH₁ : HasDenseCopies H₁) :
    HasDenseCopies (H₁.image (mapTriple (fun x => mergeMap a ha (Fin.cast hk.symm x)))) := by
  subst hk
  have h1 : H₁.image (mapTriple (Fin.cast rfl)) = H₁ := by
    ext e
    simp only [𝒢               ]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩; simpa [mapTriple] using he₀
    · intro he; exact ⟨e, he, by simp [mapTriple]⟩
  rw [h1] at hCan
  have h2 : H₁.image (mapTriple (fun x => mergeMap a ha (Fin.cast rfl x))) =
      mergeAdjacent H₁ a ha := rfl
  rw [h2]
  exact hasDenseCopies_merge_adjacent H₁ a ha hCan hH₁

def ValidColorTriple (c₁ c₂ c₃ : Color) : Prop :=
  (c₁, c₂, c₃) = (Color.blue, Color.violet, Color.red) ∨
  (c₁, c₂, c₃) = (Color.green, Color.cyan, Color.blue) ∨
  (c₁, c₂, c₃) = (Color.green, Color.black, Color.red)

def isGreen : Color → Bool
  | Color.green => true
  | _ => false

def isBlue : Color → Bool
  | Color.blue => true
  | _ => false

def firstSlotOfColor : Color → ℕ
  | Color.green => 3
  | Color.blue => 3
  | Color.red => 3
  | Color.cyan => 0
  | Color.black => 0
  | Color.violet => 1

def secondSlotOfColor : Color → ℕ
  | Color.green => 0
  | Color.blue => 1
  | Color.cyan => 1
  | Color.red => 2
  | Color.black => 2
  | Color.violet => 2

def splitTriple {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr : Fin m × Fin m × Fin m) : Fin (4 * m) × Fin (4 * m) × Fin (4 * m) :=
  (⟨4 * tr.1.val + 3, by omega⟩,
   if isGreen (χ tr.1 tr.2.1) then ⟨4 * tr.2.1.val, by omega⟩
   else ⟨4 * tr.2.1.val + 1, by omega⟩,
   if isBlue (χ tr.1 tr.2.2) then ⟨4 * tr.2.2.val + 1, by omega⟩
   else ⟨4 * tr.2.2.val + 2, by omega⟩)

lemma splitTriple_vals {m : ℕ} (χ : Fin m → Fin m → Color) (tr : Fin m × Fin m × Fin m) :
    (splitTriple χ tr).1.val = 4 * tr.1.val + 3 ∧
    (splitTriple χ tr).2.1.val = 4 * tr.2.1.val + (if isGreen (χ tr.1 tr.2.1) then 0 else 1) ∧
    (splitTriple χ tr).2.2.val = 4 * tr.2.2.val + (if isBlue (χ tr.1 tr.2.2) then 1 else 2) := by
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [splitTriple]; cases isGreen (χ tr.1 tr.2.1) <;> simp
  · dsimp only [splitTriple]; cases isBlue (χ tr.1 tr.2.2) <;> simp

lemma splitTriple_mem_Um {m : ℕ} (χ : Fin m → Fin m → Color) (tr : Fin m × Fin m × Fin m)
    (h12 : tr.1 < tr.2.1) (h23 : tr.2.1 < tr.2.2)
    (hcol : ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2)) :
    splitTriple χ tr ∈ Um m := by
  unfold Um
  rw [𝒞                ]
  refine ⟨𝒥               _, ?_⟩
  have hvals := splitTriple_vals χ tr
  have h12v : tr.1.val < tr.2.1.val := h12
  have h23v : tr.2.1.val < tr.2.2.val := h23
  rcases hcol with h | h | h
  · have h1 : χ tr.1 tr.2.1 = Color.blue := congrArg Prod.fst h
    have h3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun p => p.2.2) h
    rw [h1, h3] at hvals
    simp only [isGreen, isBlue, 𝓮                 , ite_false] at hvals
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have h1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have h3 : χ tr.1 tr.2.2 = Color.blue := congrArg (fun p => p.2.2) h
    rw [h1, h3] at hvals
    simp only [isGreen, isBlue, ite_true] at hvals
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have h1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have h3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun p => p.2.2) h
    rw [h1, h3] at hvals
    simp only [isGreen, isBlue, 𝓮                 , ite_true, ite_false] at hvals
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma splitTriple_pair_slots {m : ℕ} (χ : Fin m → Fin m → Color) (tr : Fin m × Fin m × Fin m)
    (hcol : ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2))
    {p : Fin (4 * m) × Fin (4 * m)} (hp : p ∈ triplePairs (splitTriple χ tr)) :
    ∃ (u v : Fin m),
      p.1.val / 4 = u.val ∧ p.2.val / 4 = v.val ∧
      p.1.val % 4 = firstSlotOfColor (χ u v) ∧
      p.2.val % 4 = secondSlotOfColor (χ u v) := by
  have hvals := splitTriple_vals χ tr
  simp only [triplePairs, 𝒲                , 𝒳                   ] at hp
  rcases hcol with h | h | h
  · have hc1 : χ tr.1 tr.2.1 = Color.blue := congrArg Prod.fst h
    have hc2 : χ tr.2.1 tr.2.2 = Color.violet := congrArg (fun q => q.2.1) h
    have hc3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun q => q.2.2) h
    rw [hc1, hc3] at hvals
    simp only [isGreen, isBlue, 𝓮                 , ite_false] at hvals
    rcases hp with rfl | rfl | rfl
    · refine ⟨tr.1, tr.2.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc1]; dsimp only [firstSlotOfColor]; omega
      · rw [hc1]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.2.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc2]; dsimp only [firstSlotOfColor]; omega
      · rw [hc2]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc3]; dsimp only [firstSlotOfColor]; omega
      · rw [hc3]; dsimp only [secondSlotOfColor]; omega
  · have hc1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have hc2 : χ tr.2.1 tr.2.2 = Color.cyan := congrArg (fun q => q.2.1) h
    have hc3 : χ tr.1 tr.2.2 = Color.blue := congrArg (fun q => q.2.2) h
    rw [hc1, hc3] at hvals
    simp only [isGreen, isBlue, ite_true] at hvals
    rcases hp with rfl | rfl | rfl
    · refine ⟨tr.1, tr.2.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc1]; dsimp only [firstSlotOfColor]; omega
      · rw [hc1]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.2.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc2]; dsimp only [firstSlotOfColor]; omega
      · rw [hc2]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc3]; dsimp only [firstSlotOfColor]; omega
      · rw [hc3]; dsimp only [secondSlotOfColor]; omega
  · have hc1 : χ tr.1 tr.2.1 = Color.green := congrArg Prod.fst h
    have hc2 : χ tr.2.1 tr.2.2 = Color.black := congrArg (fun q => q.2.1) h
    have hc3 : χ tr.1 tr.2.2 = Color.red := congrArg (fun q => q.2.2) h
    rw [hc1, hc3] at hvals
    simp only [isGreen, isBlue, 𝓮                 , ite_true, ite_false] at hvals
    rcases hp with rfl | rfl | rfl
    · refine ⟨tr.1, tr.2.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc1]; dsimp only [firstSlotOfColor]; omega
      · rw [hc1]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.2.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc2]; dsimp only [firstSlotOfColor]; omega
      · rw [hc2]; dsimp only [secondSlotOfColor]; omega
    · refine ⟨tr.1, tr.2.2, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · rw [hc3]; dsimp only [firstSlotOfColor]; omega
      · rw [hc3]; dsimp only [secondSlotOfColor]; omega

lemma splitTriple_vert_unique_block {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr : Fin m × Fin m × Fin m) (h12 : tr.1 < tr.2.1) (h23 : tr.2.1 < tr.2.2)
    {x y : Fin (4 * m)} (hx : x ∈ tripleVerts (splitTriple χ tr))
    (hy : y ∈ tripleVerts (splitTriple χ tr)) (hblk : x.val / 4 = y.val / 4) : x = y := by
  have hvals := splitTriple_vals χ tr
  have h12v : tr.1.val < tr.2.1.val := h12
  have h23v : tr.2.1.val < tr.2.2.val := h23
  simp only [tripleVerts, 𝒲                , 𝒳                   ] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (try rfl) <;> (exfalso; split_ifs at hvals <;> omega)

lemma splitTriple_block_set {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr : Fin m × Fin m × Fin m)
    {x : Fin (4 * m)} (hx : x ∈ tripleVerts (splitTriple χ tr)) :
    x.val / 4 = tr.1.val ∨ x.val / 4 = tr.2.1.val ∨ x.val / 4 = tr.2.2.val := by
  have hvals := splitTriple_vals χ tr
  simp only [tripleVerts, 𝒲                , 𝒳                   ] at hx
  rcases hx with rfl | rfl | rfl <;> (split_ifs at hvals <;> omega)

lemma splitTriple_slot_unique {m : ℕ} (χ : Fin m → Fin m → Color)
    (tr₁ tr₂ : Fin m × Fin m × Fin m)
    (h12_1 : tr₁.1 < tr₁.2.1) (h23_1 : tr₁.2.1 < tr₁.2.2)
    (hcol₁ : ValidColorTriple (χ tr₁.1 tr₁.2.1) (χ tr₁.2.1 tr₁.2.2) (χ tr₁.1 tr₁.2.2))
    (h12_2 : tr₂.1 < tr₂.2.1) (h23_2 : tr₂.2.1 < tr₂.2.2)
    (hcol₂ : ValidColorTriple (χ tr₂.1 tr₂.2.1) (χ tr₂.2.1 tr₂.2.2) (χ tr₂.1 tr₂.2.2))
    {x₁ x₂ : Fin (4 * m)}
    (hx₁ : x₁ ∈ tripleVerts (splitTriple χ tr₁))
    (hx₂ : x₂ ∈ tripleVerts (splitTriple χ tr₂))
    (hxb : x₁.val / 4 = x₂.val / 4)
    {p₁ p₂ : Fin (4 * m) × Fin (4 * m)}
    (hp₁ : p₁ ∈ triplePairs (splitTriple χ tr₁))
    (hp₂ : p₂ ∈ triplePairs (splitTriple χ tr₂))
    (hpb1 : p₁.1.val / 4 = p₂.1.val / 4) (hpb2 : p₁.2.val / 4 = p₂.2.val / 4) :
    x₁ = x₂ := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hfs₁, hss₁⟩ := splitTriple_pair_slots χ tr₁ hcol₁ hp₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hfs₂, hss₂⟩ := splitTriple_pair_slots χ tr₂ hcol₂ hp₂
  have hu : u₁ = u₂ := Fin.ext (by omega)
  have hv : v₁ = v₂ := Fin.ext (by omega)
  have hp_eq : p₁ = p₂ := by
    apply Prod.ext
    · apply Fin.ext; subst hu; subst hv; omega
    · apply Fin.ext; subst hu; subst hv; omega
  have hp1_v := pair_verts_mem hp₁
  have hp2_v := pair_verts_mem hp₂
  by_cases h1 : x₁.val / 4 = p₁.1.val / 4
  · have heq1 : x₁ = p₁.1 := splitTriple_vert_unique_block χ tr₁ h12_1 h23_1 hx₁ hp1_v.1 h1
    have heq2 : x₂ = p₂.1 := splitTriple_vert_unique_block χ tr₂ h12_2 h23_2 hx₂ hp2_v.1 (by omega)
    rw [heq1, heq2, hp_eq]
  · by_cases h2 : x₁.val / 4 = p₁.2.val / 4
    · have heq1 : x₁ = p₁.2 := splitTriple_vert_unique_block χ tr₁ h12_1 h23_1 hx₁ hp1_v.2 h2
      have heq2 : x₂ = p₂.2 := splitTriple_vert_unique_block χ tr₂ h12_2 h23_2 hx₂ hp2_v.2 (by omega)
      rw [heq1, heq2, hp_eq]
    · have htr_eq : tr₁ = tr₂ := by
        let w : Fin m := ⟨x₁.val / 4, by omega⟩
        have hwv : w.val = x₁.val / 4 := rfl
        have hne_uv : u₁ ≠ v₁ := by
          have hvals := splitTriple_vals χ tr₁
          have h12v : tr₁.1.val < tr₁.2.1.val := h12_1
          have h23v : tr₁.2.1.val < tr₁.2.2.val := h23_1
          simp only [triplePairs, 𝒲                , 𝒳                   ] at hp₁
          intro heq
          have heqv := congrArg Fin.val heq
          rcases hp₁ with rfl | rfl | rfl <;>
            (dsimp only at hu₁ hv₁; split_ifs at hvals <;> omega)
        have hne_uw : u₁ ≠ w := fun heq => h1 (by have := congrArg Fin.val heq; omega)
        have hne_vw : v₁ ≠ w := fun heq => h2 (by have := congrArg Fin.val heq; omega)
        have hc_uvw : ({u₁, v₁, w} : Finset (Fin m)).card = 3 := by
          rw [𝓃                            (by simp [hne_uv, hne_uw]),
            𝓃                            (by simp [hne_vw]), 𝓷                    ]
        have hS1 : ({tr₁.1, tr₁.2.1, tr₁.2.2} : Finset (Fin m)) = {u₁, v₁, w} := by
          have hsub : ({u₁, v₁, w} : Finset (Fin m)) ⊆ {tr₁.1, tr₁.2.1, tr₁.2.2} := by
            intro z hz
            simp only [𝒲                , 𝒳                   ] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · have hb := splitTriple_block_set χ tr₁ hp1_v.1
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₁ hp1_v.2
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₁ hx₁
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
          have hc2 : ({tr₁.1, tr₁.2.1, tr₁.2.2} : Finset (Fin m)).card = 3 :=
            card_triple_fin h12_1 h23_1
          exact (𝓐                              hsub (by omega)).symm
        have hS2 : ({tr₂.1, tr₂.2.1, tr₂.2.2} : Finset (Fin m)) = {u₁, v₁, w} := by
          have hsub : ({u₁, v₁, w} : Finset (Fin m)) ⊆ {tr₂.1, tr₂.2.1, tr₂.2.2} := by
            intro z hz
            simp only [𝒲                , 𝒳                   ] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · have hb := splitTriple_block_set χ tr₂ hp2_v.1
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₂ hp2_v.2
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
            · have hb := splitTriple_block_set χ tr₂ hx₂
              rcases hb with h | h | h
              · exact Or.inl (Fin.ext (by omega))
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr (Fin.ext (by omega)))
          have hc2 : ({tr₂.1, tr₂.2.1, tr₂.2.2} : Finset (Fin m)).card = 3 :=
            card_triple_fin h12_2 h23_2
          exact (𝓐                              hsub (by omega)).symm
        have hst := sorted_triple_eq h12_1 h23_1 h12_2 h23_2 (hS1.trans hS2.symm)
        exact Prod.ext hst.1 (Prod.ext hst.2.1 hst.2.2)
      subst htr_eq
      exact splitTriple_vert_unique_block χ tr₁ h12_1 h23_1 hx₁ hx₂ hxb

def stageProj (m s : ℕ) (hs : s ≤ 3 * m) (x : Fin (4 * m)) : Fin (4 * m - s) :=
  if _h_end : s = 3 * m then
    ⟨x.val / 4, by omega⟩
  else
    let v := m - 1 - s / 3
    let r := s % 3
    let w := x.val / 4
    let c := x.val % 4
    if _hw1 : w < v then ⟨x.val, by omega⟩
    else if _hw2 : w = v then ⟨4 * v + (if c ≤ r then 0 else c - r), by split_ifs <;> omega⟩
    else ⟨4 * v + (4 - r) + (w - v - 1), by omega⟩

lemma stageProj_val (m s : ℕ) (hs : s ≤ 3 * m) (x : Fin (4 * m)) :
    (stageProj m s hs x).val =
      if s = 3 * m then x.val / 4
      else
        let v := m - 1 - s / 3
        let r := s % 3
        let w := x.val / 4
        let c := x.val % 4
        if w < v then x.val
        else if w = v then 4 * v + (if c ≤ r then 0 else c - r)
        else 4 * v + (4 - r) + (w - v - 1) := by
  dsimp only [stageProj]; split_ifs <;> rfl

lemma stageProj_block (m s : ℕ) (hs : s ≤ 3 * m) (x y : Fin (4 * m))
    (h : stageProj m s hs x = stageProj m s hs y) : x.val / 4 = y.val / 4 := by
  have hv := congrArg Fin.val h
  rw [stageProj_val, stageProj_val] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

lemma stageProj_zero (m : ℕ) (x : Fin (4 * m)) :
    (stageProj m 0 (𝔜           _) x).val = x.val := by
  rw [stageProj_val]
  dsimp only
  split_ifs <;> omega

lemma stageProj_end (m : ℕ) (x : Fin (4 * m)) :
    (stageProj m (3 * m) le_rfl x).val = x.val / 4 := by
  rw [stageProj_val]
  simp

lemma stageProj_step (m s : ℕ) (hs : s < 3 * m) (x : Fin (4 * m)) :
    let v := m - 1 - s / 3
    let hk : (4 * m - (s + 1)) + 1 = 4 * m - s := by omega
    let hv : 4 * v < 4 * m - (s + 1) := by omega
    stageProj m (s + 1) (by omega) x =
      mergeMap (4 * v) hv (Fin.cast hk.symm (stageProj m s (by omega) x)) := by
  intro v hk hv
  apply Fin.ext
  rw [stageProj_val, mergeMap_val, Fin.val_cast, stageProj_val]
  dsimp only
  split_ifs <;> omega

lemma mem_tripleVerts_mapTriple {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    {e : Fin k₁ × Fin k₁ × Fin k₁} {y : Fin k₂}
    (hy : y ∈ tripleVerts (mapTriple f e)) :
    ∃ x ∈ tripleVerts e, f x = y := by
  simp only [mapTriple, tripleVerts, 𝒲                , 𝒳                   ] at hy ⊢
  rcases hy with rfl | rfl | rfl
  · exact ⟨e.1, Or.inl rfl, rfl⟩
  · exact ⟨e.2.1, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨e.2.2, Or.inr (Or.inr rfl), rfl⟩

lemma mem_triplePairs_mapTriple {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂)
    {e : Fin k₁ × Fin k₁ × Fin k₁} {q : Fin k₂ × Fin k₂}
    (hq : q ∈ triplePairs (mapTriple f e)) :
    ∃ p ∈ triplePairs e, (f p.1, f p.2) = q := by
  simp only [mapTriple, triplePairs, 𝒲                , 𝒳                   ] at hq ⊢
  rcases hq with rfl | rfl | rfl
  · exact ⟨(e.1, e.2.1), Or.inl rfl, rfl⟩
  · exact ⟨(e.2.1, e.2.2), Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨(e.1, e.2.2), Or.inr (Or.inr rfl), rfl⟩

lemma hasDenseCopies_of_validColorTriples {m : ℕ} (hm : 1 ≤ m)
    (χ : Fin m → Fin m → Color) (F_ord : Triples m)
    (hOrd : ∀ tr ∈ F_ord, tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
      ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2)) :
    HasDenseCopies F_ord := by
  let F_split : Triples (4 * m) := F_ord.image (splitTriple χ)
  have hSplit_sub : F_split ⊆ Um m := by
    intro e he
    rcases 𝒢.mp                he with ⟨tr, htr, rfl⟩
    rcases hOrd tr htr with ⟨h12, h23, hcol⟩
    exact splitTriple_mem_Um χ tr h12 h23 hcol
  have hSplit_dense : HasDenseCopies F_split :=
    hasDenseCopies_mono hSplit_sub (hasDenseCopies_Um m hm)
  have hStage : ∀ (s : ℕ) (hs : s ≤ 3 * m),
      HasDenseCopies (F_split.image (mapTriple (stageProj m s hs))) := by
    intro s
    induction s with
    | zero =>
      intro hs
      have hEq : F_split.image (mapTriple (stageProj m 0 hs)) =
          F_split.image (mapTriple (Fin.cast (show 4 * m = 4 * m - 0 by omega))) := by
        apply 𝔈                 
        intro e _
        simp only [mapTriple, Prod.mk.injEq]
        exact ⟨Fin.ext (stageProj_zero m e.1), Fin.ext (stageProj_zero m e.2.1),
          Fin.ext (stageProj_zero m e.2.2)⟩
      exact hasDenseCopies_cast (show 4 * m = 4 * m - 0 by omega) hSplit_dense hEq
    | succ s ih =>
      intro hs
      have hs_lt : s < 3 * m := by omega
      let v := m - 1 - s / 3
      let hk : (4 * m - (s + 1)) + 1 = 4 * m - s := by omega
      let hv : 4 * v < 4 * m - (s + 1) := by omega
      let Hs : Triples (4 * m - s) := F_split.image (mapTriple (stageProj m s (by omega)))
      have hHs : HasDenseCopies Hs := ih (by omega)
      let f_cast : Fin (4 * m) → Fin ((4 * m - (s + 1)) + 1) :=
        fun x => Fin.cast hk.symm (stageProj m s (by omega) x)
      have hImg_cast : Hs.image (mapTriple (Fin.cast hk.symm)) =
          F_split.image (mapTriple f_cast) := by
        dsimp only [Hs]
        rw [𝓬                 ]
        rfl
      have hCan : CanMerge (Hs.image (mapTriple (Fin.cast hk.symm))) (4 * v) hv := by
        rw [hImg_cast]
        refine ⟨?_, ?_⟩
        · intro e he ⟨hva, hvb⟩
          rcases 𝒢.mp                he with ⟨e₀, he₀, rfl⟩
          rcases 𝒢.mp                he₀ with ⟨tr, htr, rfl⟩
          rcases hOrd tr htr with ⟨h12, h23, _⟩
          obtain ⟨x₁, hx₁, hfx₁⟩ := mem_tripleVerts_mapTriple f_cast hva
          obtain ⟨x₂, hx₂, hfx₂⟩ := mem_tripleVerts_mapTriple f_cast hvb
          have hstep1 := stageProj_step m s hs_lt x₁
          have hstep2 := stageProj_step m s hs_lt x₂
          have hmeq : stageProj m (s + 1) hs x₁ = stageProj m (s + 1) hs x₂ := by
            rw [hstep1, hstep2]
            change mergeMap (4 * v) hv (f_cast x₁) = mergeMap (4 * v) hv (f_cast x₂)
            rw [hfx₁, hfx₂]
            apply Fin.ext
            rw [mergeMap_val, mergeMap_val]
            dsimp only
            split_ifs <;> omega
          have hblk : x₁.val / 4 = x₂.val / 4 := stageProj_block m (s + 1) hs x₁ x₂ hmeq
          have hx_eq : x₁ = x₂ := splitTriple_vert_unique_block χ tr h12 h23 hx₁ hx₂ hblk
          subst hx_eq
          have hval := congrArg Fin.val (hfx₁.symm.trans hfx₂)
          dsimp only at hval
          omega
        · intro e₁ he₁ hva e₂ he₂ hvb p₁ hp₁ p₂ hp₂ hmeq_p
          rcases 𝒢.mp                he₁ with ⟨e₀₁, he₀₁, rfl⟩
          rcases 𝒢.mp                he₀₁ with ⟨tr₁, htr₁, rfl⟩
          rcases 𝒢.mp                he₂ with ⟨e₀₂, he₀₂, rfl⟩
          rcases 𝒢.mp                he₀₂ with ⟨tr₂, htr₂, rfl⟩
          rcases hOrd tr₁ htr₁ with ⟨h12_1, h23_1, hcol₁⟩
          rcases hOrd tr₂ htr₂ with ⟨h12_2, h23_2, hcol₂⟩
          obtain ⟨x₁, hx₁, hfx₁⟩ := mem_tripleVerts_mapTriple f_cast hva
          obtain ⟨x₂, hx₂, hfx₂⟩ := mem_tripleVerts_mapTriple f_cast hvb
          obtain ⟨q₁, hq₁, hfq₁⟩ := mem_triplePairs_mapTriple f_cast hp₁
          obtain ⟨q₂, hq₂, hfq₂⟩ := mem_triplePairs_mapTriple f_cast hp₂
          have hx_next : stageProj m (s + 1) hs x₁ = stageProj m (s + 1) hs x₂ := by
            rw [stageProj_step m s hs_lt x₁, stageProj_step m s hs_lt x₂]
            change mergeMap (4 * v) hv (f_cast x₁) = mergeMap (4 * v) hv (f_cast x₂)
            rw [hfx₁, hfx₂]
            apply Fin.ext
            rw [mergeMap_val, mergeMap_val]
            dsimp only
            split_ifs <;> omega
          have hxb : x₁.val / 4 = x₂.val / 4 := stageProj_block m (s + 1) hs x₁ x₂ hx_next
          have hq1_next : stageProj m (s + 1) hs q₁.1 = stageProj m (s + 1) hs q₂.1 := by
            rw [stageProj_step m s hs_lt q₁.1, stageProj_step m s hs_lt q₂.1]
            have h1 : f_cast q₁.1 = p₁.1 := congrArg Prod.fst hfq₁
            have h2 : f_cast q₂.1 = p₂.1 := congrArg Prod.fst hfq₂
            change mergeMap (4 * v) hv (f_cast q₁.1) = mergeMap (4 * v) hv (f_cast q₂.1)
            rw [h1, h2]
            exact congrArg Prod.fst hmeq_p
          have hq2_next : stageProj m (s + 1) hs q₁.2 = stageProj m (s + 1) hs q₂.2 := by
            rw [stageProj_step m s hs_lt q₁.2, stageProj_step m s hs_lt q₂.2]
            have h1 : f_cast q₁.2 = p₁.2 := congrArg Prod.snd hfq₁
            have h2 : f_cast q₂.2 = p₂.2 := congrArg Prod.snd hfq₂
            change mergeMap (4 * v) hv (f_cast q₁.2) = mergeMap (4 * v) hv (f_cast q₂.2)
            rw [h1, h2]
            exact congrArg Prod.snd hmeq_p
          have hqb1 : q₁.1.val / 4 = q₂.1.val / 4 := stageProj_block m (s + 1) hs q₁.1 q₂.1 hq1_next
          have hqb2 : q₁.2.val / 4 = q₂.2.val / 4 := stageProj_block m (s + 1) hs q₁.2 q₂.2 hq2_next
          have hx_eq : x₁ = x₂ :=
            splitTriple_slot_unique χ tr₁ tr₂ h12_1 h23_1 hcol₁ h12_2 h23_2 hcol₂
              hx₁ hx₂ hxb hq₁ hq₂ hqb1 hqb2
          subst hx_eq
          have hval := congrArg Fin.val (hfx₁.symm.trans hfx₂)
          dsimp only at hval
          omega
      have hNext := hasDenseCopies_merge_step hk Hs (4 * v) hv hCan hHs
      have hImg_eq : F_split.image (mapTriple (stageProj m (s + 1) hs)) =
          Hs.image (mapTriple (fun x => mergeMap (4 * v) hv (Fin.cast hk.symm x))) := by
        dsimp only [Hs]
        rw [𝓬                  (s := F_split)]
        apply 𝔈                 
        intro e _
        simp only [𝒾                  , mapTriple, Prod.mk.injEq]
        exact ⟨stageProj_step m s hs_lt e.1, stageProj_step m s hs_lt e.2.1,
          stageProj_step m s hs_lt e.2.2⟩
      rw [hImg_eq]
      exact hNext
  have hEnd := hStage (3 * m) le_rfl
  have hEnd_eq : F_ord = (F_split.image (mapTriple (stageProj m (3 * m) le_rfl))).image
      (mapTriple (Fin.cast (show 4 * m - 3 * m = m by omega))) := by
    dsimp only [F_split]
    rw [𝓬                 , 𝓬                 ]
    ext ⟨i, j, k⟩
    simp only [𝒢               , 𝒾                  ]
    constructor
    · intro htr
      refine ⟨(i, j, k), htr, ?_⟩
      have hvals := splitTriple_vals χ (i, j, k)
      dsimp only at hvals
      simp only [mapTriple, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      · rw [Fin.val_cast, stageProj_end]; omega
      · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
      · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
    · rintro ⟨⟨i₀, j₀, k₀⟩, htr₀, heq⟩
      have hvals := splitTriple_vals χ (i₀, j₀, k₀)
      dsimp only at hvals
      have hid : mapTriple (Fin.cast (show 4 * m - 3 * m = m by omega))
          (mapTriple (stageProj m (3 * m) le_rfl) (splitTriple χ (i₀, j₀, k₀))) = (i₀, j₀, k₀) := by
        simp only [mapTriple, Prod.mk.injEq]
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
        · rw [Fin.val_cast, stageProj_end]; omega
        · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
        · rw [Fin.val_cast, stageProj_end]; split_ifs at hvals <;> omega
      rw [hid] at heq
      rwa [← heq]
  exact hasDenseCopies_cast (show 4 * m - 3 * m = m by omega) hEnd hEnd_eq

lemma prove_H2 : QuarterDensityH2.Core.H2 := by
  classical
  intro m F _hT hSix θ hθ
  by_cases hm3 : m < 3
  · refine ⟨m, fun t ht A _hA => ?_⟩
    refine ⟨Equiv.refl (Fin m), id, fun _ _ => ⟨0, ht⟩, strictMono_id, ?_⟩
    intro i j k hij hjk _
    have hi : i.val < j.val := hij
    have hj : j.val < k.val := hjk
    omega
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨e, _cut, χ, hχ⟩ := hSix
    let F_ord : Triples m :=
      𝒜.filter           (fun tr : Fin m × Fin m × Fin m =>
        tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
        ({e tr.1, e tr.2.1, e tr.2.2} : Finset (Fin m)) ∈ F)
    have hOrd : ∀ tr ∈ F_ord, tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 ∧
        ValidColorTriple (χ tr.1 tr.2.1) (χ tr.2.1 tr.2.2) (χ tr.1 tr.2.2) := by
      intro tr htr
      have hm' := (𝒞.mp                 htr).2
      refine ⟨hm'.1, hm'.2.1, ?_⟩
      have hc := hχ tr.1 tr.2.1 tr.2.2 hm'.1 hm'.2.1 hm'.2.2
      rcases hc with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hDense := hasDenseCopies_of_validColorTriples hm1 χ F_ord hOrd
    obtain ⟨η, hη, hM⟩ := hDense θ hθ
    obtain ⟨M, hM'⟩ := hM m
    refine ⟨M, fun t ht A hA => ?_⟩
    obtain ⟨ψ, hψ, hdens⟩ := hM' t ht A hA
    have hge := hdens id strictMono_id
    have hcnt_pos : 0 < validCount A F_ord ψ := by
      have ht_pos : (0 : ℝ) < (t : ℝ) ^ (m * m) := pow_pos (𝒶.mpr            ht) _
      have hreal : (0 : ℝ) < (validCount A F_ord ψ : ℝ) := by
        unfold validDens at hge
        have h1 : η * (t : ℝ) ^ (m * m) ≤ (validCount A F_ord (ψ ∘ id) : ℝ) :=
          (le_div_iff₀ ht_pos).mp hge
        have h2 : 0 < η * (t : ℝ) ^ (m * m) := mul_pos hη ht_pos
        simpa using lt_of_lt_of_le h2 h1
      exact 𝒶.mp            hreal
    unfold validCount at hcnt_pos
    obtain ⟨c, hc⟩ := 𝓧.mp               hcnt_pos
    have hc_valid := (𝒞.mp                 hc).2
    refine ⟨e, ψ, fun i j => c (i, j), hψ, fun i j k hij hjk hmem => ?_⟩
    have htr : (i, j, k) ∈ F_ord :=
      𝒞.mpr                 ⟨𝒥               _, hij, hjk, hmem⟩
    exact hc_valid (i, j, k) htr

end QuarterDensityH2.Embedding

theorem OMA.solution : OMA.R_arxiv_2305_11749_R1.H2 :=
  QuarterDensityH2.Core.main
    QuarterDensityH2.Mantel.prove_H1
    QuarterDensityH2.Embedding.prove_H2
