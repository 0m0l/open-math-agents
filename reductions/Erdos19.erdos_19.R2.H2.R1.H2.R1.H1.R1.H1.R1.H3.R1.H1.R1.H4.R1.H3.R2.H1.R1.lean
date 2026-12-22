import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2

/-!
# Reduction of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R2.H1`

Reduces the `n = 13, chi'(L3) = 6, |W| = 12` leaf to finding a compatible 6-tuple of
matchings `N` with `Delta(R) <= 7`, `|H(R)| <= 1`, and `(u in T7 -> #{s_c >= 4} <= 3)`,
split into:
- `H1`: the 53 aggregate support-size profiles (`prof not in hardProfs5`),
- `H2`: the 5 hard support-size profiles (`prof in hardProfs5`).

Provides all shared analytic bounds, self-contained Vizing Adjacency Lemma,
`color_of_delta7_H_le_1`, and the matching-matroid / `K_{4,6}` / `s = 6` / `s = 7` engine.
-/

namespace E19N13H3H1Priv

private abbrev minCost6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 2 | 4 => 5 | 5 => 9 | 6 => 4 | 7 => 7
  | 8 => 10 | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 8
  | _ => 99

private abbrev minHb6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 2 | 4 => 6 | 5 => 10 | 6 => 4 | 7 => 8
  | 8 => 12 | 9 => 6 | 10 => 10 | 11 => 14 | 12 => 8
  | _ => 99

private abbrev minSharp6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 6 | 7 => 9
  | 8 => 12 | 9 => 9 | 10 => 12 | 11 => 15 | 12 => 12
  | _ => 99

private abbrev maxVc6 (s : ℕ) : ℕ :=
  match s with
  | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 6 | 7 => 3
  | 8 => 3 | 9 => 9 | 10 => 6 | 11 => 6 | 12 => 12
  | _ => 0

private abbrev maxV10Both (prof : List ℕ) : ℕ :=
  let lb1 := (prof.map minHb6).sum
  let lb2 := (prof.map minSharp6).sum
  let hCap := Nat.min 12 (prof.map maxVc6).sum
  let sSum := prof.sum
  (List.range (hCap + 1)).foldl (fun best h =>
    if lb1 ≤ h + (12 - h) * (11 - h) / 2 &&
       lb2 ≤ 2 * h + (12 - h) * (11 - h) / 2 &&
       4 * h + sSum ≤ 60 then h else best) 0

private abbrev sortNatDesc (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x =>
    let rec ins : List ℕ → List ℕ
      | [] => [x]
      | y :: ys => if y ≤ x then x :: y :: ys else y :: ins ys
    ins acc) []

private abbrev hardProfs5 : List (List ℕ) :=
  [[6, 6, 6, 6, 3, 3], [7, 6, 6, 6, 3, 3], [9, 6, 6, 6, 3, 3], [6, 6, 6, 6, 4, 3], [6, 6, 6, 6, 6, 3]]

private lemma color_table_arith : ∀ n5 ≤ 2, ∀ n4 ≤ 3, ∀ n3 ≤ 4,
    3 ≤ n3 * 3 + n4 * 4 + n5 * 5 → n3 * 3 + n4 * 4 + n5 * 5 ≤ 12 →
    minCost6 (n3 * 3 + n4 * 4 + n5 * 5) ≤ n3 * 2 + n4 * 5 + n5 * 9 ∧
    minHb6 (n3 * 3 + n4 * 4 + n5 * 5) ≤ n3 * 2 + n4 * 6 + n5 * 10 ∧
    minSharp6 (n3 * 3 + n4 * 4 + n5 * 5) ≤ n3 * 3 + n4 * 6 + n5 * 10 ∧
    3 * n3 ≤ (if n3 * 3 + n4 * 4 + n5 * 5 = 3 then 3 else maxVc6 (n3 * 3 + n4 * 4 + n5 * 5)) := by
  intro n5 hn5 n4 hn4 n3 hn3
  interval_cases n5 <;> interval_cases n4 <;> interval_cases n3 <;> decide

/- ============================================================================
   SECTION 2: DEFINITIONS, DEGREE IDENTITY, BOUNDS & `sum s_c^2`-MAXIMALITY
   ============================================================================ -/

open Finset
open scoped Classical

noncomputable section

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  have := Finset.card_sdiff_add_card_eq_card h; omega

private abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

private abbrev Wset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (L3 L).biUnion id

private abbrev deg2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (L2 L |>.filter fun e => v ∈ e).card

private abbrev V10 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => deg2 L v = 10

private abbrev V9 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => deg2 L v = 9

private abbrev V8 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => deg2 L v = 8

private abbrev Mset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  V9 L ∪ V8 L

private abbrev tVert (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((L3 L).filter fun b => v ∈ b).card

private abbrev wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 2)

private abbrev colorClass (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : Finset (Finset (Fin 13)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private abbrev supp (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : Finset (Fin 13) :=
  (colorClass L c3 c).biUnion id

private abbrev blockCost (b : Finset (Fin 13)) : ℕ :=
  b.card * (b.card - 1) / 2 - 1

private abbrev colorCost (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCost b

private abbrev Compat (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) : Prop :=
  (∀ c, N c ⊆ L2 L) ∧
  (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))

private abbrev remEdges (L : Finset (Finset (Fin 13)))
    (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L2 L \ Finset.univ.biUnion N

private abbrev degR (L : Finset (Finset (Fin 13)))
    (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((remEdges L N).filter fun e => v ∈ e).card

private abbrev hitsN (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, v ∈ e).card

private abbrev usedCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 6) :=
  Finset.univ.filter fun c => v ∈ supp L c3 c ∨ ∃ e ∈ N c, v ∈ e

private abbrev freeCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 6) :=
  Finset.univ \ usedCols L c3 N v

private abbrev unmC (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (c : Fin 6) : Finset (Fin 13) :=
  Finset.univ.filter fun v => c ∈ freeCols L c3 N v

private abbrev T7 (L : Finset (Finset (Fin 13)))
    (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => degR L N v = 7

private abbrev Hset (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (T7 L N).filter fun v => (freeCols L c3 N v).card ≤ 2

private lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (v : Fin 13) :
    deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = 12 :=
  E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v

private lemma exists_unique_not_mem_W (L : Finset (Finset (Fin 13)))
    (hW12 : (Wset L).card = 12) :
    ∃ u : Fin 13, u ∉ Wset L ∧ Finset.univ \ Wset L = {u} := by
  have hc : (Finset.univ \ Wset L).card = 1 := by
    rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW12]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
  have hum : u ∈ Finset.univ \ Wset L := by rw [hu]; exact Finset.mem_singleton_self u
  exact ⟨u, (Finset.mem_sdiff.mp hum).2, hu⟩

private lemma edge_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (hu : u ∉ Wset L) (huv : u ≠ v) :
    ({u, v} : Finset (Fin 13)) ∈ L2 L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have he2 : e.card = 2 := by
    have hge := hsize e heL
    by_contra hne
    have h3 : 3 ≤ e.card := by omega
    exact hu (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heL, h3⟩, hue⟩)
  have hsub : ({u, v} : Finset (Fin 13)) ⊆ e := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact hue; exact hve
  have heq : ({u, v} : Finset (Fin 13)) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])
  exact heq ▸ Finset.mem_filter.mpr ⟨heL, he2⟩

private lemma deg2_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u : Fin 13} (hu : u ∉ Wset L) : deg2 L u = 12 := by
  have h := deg2_add_sum_L3 L hsize hlin hcov u
  have hemp : (L3 L).filter (fun b => u ∈ b) = ∅ := by
    ext b; simp only [Finset.notMem_empty, iff_false]
    intro hbm; obtain ⟨hb, hub⟩ := Finset.mem_filter.mp hbm
    exact hu (Finset.mem_biUnion.mpr ⟨b, hb, hub⟩)
  rw [hemp, Finset.sum_empty, Nat.add_zero] at h; exact h

private lemma tVert_pos_of_mem_W (L : Finset (Finset (Fin 13))) {v : Fin 13}
    (hv : v ∈ Wset L) : 1 ≤ tVert L v := by
  obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv
  exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩⟩

private lemma tVert_le_wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    tVert L v ≤ wVert L v := by
  calc tVert L v = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 1 := by simp
    _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 2) :=
        Finset.sum_le_sum fun b hb => by
          have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega

private lemma wVert_not_mem_W (L : Finset (Finset (Fin 13))) {u : Fin 13}
    (hu : u ∉ Wset L) : wVert L u = 0 := by
  have hemp : (L3 L).filter (fun b => u ∈ b) = ∅ := by
    ext b; simp only [Finset.notMem_empty, iff_false]
    intro hbm; obtain ⟨hb, hub⟩ := Finset.mem_filter.mp hbm
    exact hu (Finset.mem_biUnion.mpr ⟨b, hb, hub⟩)
  dsimp only [wVert]; rw [hemp, Finset.sum_empty]

private lemma tVert_le_5 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u : Fin 13} (hu : u ∉ Wset L) (v : Fin 13) : tVert L v ≤ 5 := by
  by_cases hvu : v = u
  · subst hvu
    have hemp : (L3 L).filter (fun b => v ∈ b) = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hbm; obtain ⟨hb, hub⟩ := Finset.mem_filter.mp hbm
      exact hu (Finset.mem_biUnion.mpr ⟨b, hb, hub⟩)
    dsimp only [tVert]; rw [hemp, Finset.card_empty]; omega
  · have hdeg1 : 1 ≤ deg2 L v :=
      Finset.card_pos.mpr ⟨{u, v}, Finset.mem_filter.mpr ⟨edge_of_not_mem_W L hsize hcov hu (Ne.symm hvu), Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩⟩
    have hsum := deg2_add_sum_L3 L hsize hlin hcov v
    have h2t : 2 * tVert L v ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
      calc 2 * tVert L v = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) :=
            Finset.sum_le_sum fun b hb => by
              have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
    omega

private lemma mem_supp_iff (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (c : Fin 6) (v : Fin 13) :
    v ∈ supp L c3 c ↔ ∃ A : ↑(L3 L), v ∈ A.1 ∧ c3 A = c := by
  simp only [supp, Finset.mem_biUnion, id]
  exact ⟨fun ⟨b, hbc, hvb⟩ => let ⟨hb, _, hc⟩ := Finset.mem_filter.mp hbc; ⟨⟨b, hb⟩, hvb, hc⟩,
    fun ⟨A, hvA, hc⟩ => ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, hc⟩, hvA⟩⟩

private lemma supp_subset_W (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6) (c : Fin 6) :
    supp L c3 c ⊆ Wset L := by
  intro v hv; obtain ⟨A, hvA, _⟩ := (mem_supp_iff L c3 c v).mp hv
  exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hvA⟩

private lemma colorClass_pairwiseDisjoint (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    ((colorClass L c3 c : Finset (Finset (Fin 13))) : Set (Finset (Fin 13))).PairwiseDisjoint id := by
  intro b₁ h1 b₂ h2 hne
  dsimp only [Function.onFun, id]
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hemp
  obtain ⟨h1L, _, h1c⟩ := Finset.mem_filter.mp h1
  obtain ⟨h2L, _, h2c⟩ := Finset.mem_filter.mp h2
  exact hc3 ⟨b₁, h1L⟩ ⟨b₂, h2L⟩ (fun h => hne (congrArg Subtype.val h))
    (Finset.nonempty_iff_ne_empty.mpr hemp) (h1c.trans h2c.symm)

private lemma card_supp_eq_sum (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (supp L c3 c).card = ∑ b ∈ colorClass L c3 c, b.card :=
  Finset.card_biUnion (colorClass_pairwiseDisjoint L c3 hc3 c)

private lemma card_supp_cols_eq_tVert (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 13) :
    (Finset.univ.filter fun c : Fin 6 => v ∈ supp L c3 c).card = tVert L v := by
  refine Finset.card_bij (fun c hc =>
      (Classical.choose ((mem_supp_iff L c3 c v).mp (Finset.mem_filter.mp hc).2)).1)
    (fun c hc => by
      have hspec := Classical.choose_spec ((mem_supp_iff L c3 c v).mp (Finset.mem_filter.mp hc).2)
      exact Finset.mem_filter.mpr ⟨(Classical.choose ((mem_supp_iff L c3 c v).mp (Finset.mem_filter.mp hc).2)).2, hspec.1⟩)
    (fun c₁ h1 c₂ h2 heq => by
      have hs1 := Classical.choose_spec ((mem_supp_iff L c3 c₁ v).mp (Finset.mem_filter.mp h1).2)
      have hs2 := Classical.choose_spec ((mem_supp_iff L c3 c₂ v).mp (Finset.mem_filter.mp h2).2)
      rw [← hs1.2, ← hs2.2]; exact congrArg c3 (Subtype.ext heq))
    (fun b hb => by
      obtain ⟨hbL, hvb⟩ := Finset.mem_filter.mp hb
      refine ⟨c3 ⟨b, hbL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_supp_iff L c3 _ v).mpr ⟨⟨b, hbL⟩, hvb, rfl⟩⟩, ?_⟩
      set A := Classical.choose ((mem_supp_iff L c3 (c3 ⟨b, hbL⟩) v).mp ((mem_supp_iff L c3 _ v).mpr ⟨⟨b, hbL⟩, hvb, rfl⟩))
      have hspec := Classical.choose_spec ((mem_supp_iff L c3 (c3 ⟨b, hbL⟩) v).mp ((mem_supp_iff L c3 _ v).mpr ⟨⟨b, hbL⟩, hvb, rfl⟩))
      by_contra hne
      exact hc3 A ⟨b, hbL⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨hspec.1, hvb⟩⟩ hspec.2)

private lemma degR_add_hits (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    degR L N v + hitsN N v = deg2 L v := by
  have hsub : Finset.univ.biUnion N ⊆ L2 L := by
    intro e he; obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp he; exact hC.1 c hec
  have hpart : ((L2 L).filter fun e => v ∈ e) =
      ((remEdges L N).filter fun e => v ∈ e) ∪ ((Finset.univ.biUnion N).filter fun e => v ∈ e) := by
    ext e; simp only [Finset.mem_union]
    constructor
    · intro he; obtain ⟨he2, hv⟩ := Finset.mem_filter.mp he
      by_cases h : e ∈ Finset.univ.biUnion N
      · exact Or.inr (Finset.mem_filter.mpr ⟨h, hv⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he2, h⟩, hv⟩)
    · rintro (h | h)
      · obtain ⟨heR, hv⟩ := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp heR).1, hv⟩
      · obtain ⟨heU, hv⟩ := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hsub heU, hv⟩
  have hdj : Disjoint ((remEdges L N).filter fun e => v ∈ e)
      ((Finset.univ.biUnion N).filter fun e => v ∈ e) :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
  have hhits : ((Finset.univ.biUnion N).filter fun e => v ∈ e).card = hitsN N v := by
    refine Finset.card_bij (fun e he =>
        Classical.choose (Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1))
      (fun e he => by
        obtain ⟨heU, hve⟩ := Finset.mem_filter.mp he
        have hs := Classical.choose_spec (Finset.mem_biUnion.mp heU)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hs.2, hve⟩)
      (fun e₁ h1 e₂ h2 heq => by
        obtain ⟨heU1, hv1⟩ := Finset.mem_filter.mp h1
        obtain ⟨heU2, hv2⟩ := Finset.mem_filter.mp h2
        have hs1 := Classical.choose_spec (Finset.mem_biUnion.mp heU1)
        have hs2 := Classical.choose_spec (Finset.mem_biUnion.mp heU2)
        have h2' : e₂ ∈ N (Classical.choose (Finset.mem_biUnion.mp heU1)) := heq ▸ hs2.2
        by_contra hne
        exact Finset.disjoint_left.mp (hC.2.1 _ e₁ hs1.2 e₂ h2' hne) hv1 hv2)
      (fun c hc => by
        obtain ⟨e, hec, hve⟩ := (Finset.mem_filter.mp hc).2
        have heU : e ∈ Finset.univ.biUnion N := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hec⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨heU, hve⟩, ?_⟩
        have hs := Classical.choose_spec (Finset.mem_biUnion.mp heU)
        by_contra hne
        exact Finset.disjoint_left.mp (hC.2.2.2 _ _ hne) hs.2 hec)
  dsimp only [deg2, degR]
  rw [hpart, Finset.card_union_of_disjoint hdj, hhits]

private lemma card_usedCols (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    (usedCols L c3 N v).card = tVert L v + hitsN N v := by
  have hu : usedCols L c3 N v =
      (Finset.univ.filter fun c : Fin 6 => v ∈ supp L c3 c) ∪
      (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, v ∈ e) := by
    ext c; simp [usedCols]
  have hdj : Disjoint (Finset.univ.filter fun c : Fin 6 => v ∈ supp L c3 c)
      (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, v ∈ e) := by
    refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
    obtain ⟨e, hec, hve⟩ := (Finset.mem_filter.mp h2).2
    exact Finset.disjoint_left.mp (hC.2.2.1 c e hec) hve (Finset.mem_filter.mp h1).2
  rw [hu, Finset.card_union_of_disjoint hdj, card_supp_cols_eq_tVert L c3 hc3 v]

/-- **Exact Degree Identity**: For every `v : Fin 13`, `deg_R(v) + w(v) = 6 + |freeCols(v)|`. -/
private lemma degR_exact_identity (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (v : Fin 13) :
    degR L N v + wVert L v = 6 + (freeCols L c3 N v).card := by
  have h1 := deg2_add_sum_L3 L hsize hlin hcov v
  have h2 := degR_add_hits L c3 N hC v
  have h3 := card_usedCols L c3 hc3 N hC v
  have h4 : (freeCols L c3 N v).card + (usedCols L c3 N v).card = 6 := by
    rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : (usedCols L c3 N v).card ≤ 6 := by
      have := Finset.card_le_univ (usedCols L c3 N v); simpa using this
    omega
  have h5 : ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) = wVert L v + tVert L v := by
    dsimp only [wVert, tVert]
    rw [show ((L3 L).filter fun b => v ∈ b).card = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 1 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h3b : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  omega

private lemma sum_degR_exact (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) :
    ∑ v : Fin 13, degR L N v + ∑ v : Fin 13, wVert L v =
      78 + ∑ c : Fin 6, (unmC L c3 N c).card := by
  have hsum : ∑ v : Fin 13, (degR L N v + wVert L v) =
      ∑ v : Fin 13, (6 + (freeCols L c3 N v).card) :=
    Finset.sum_congr rfl fun v _ => degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h78 : (∑ _v : Fin 13, (6 : ℕ)) = 78 := by decide
  rw [h78] at hsum
  have hdc : ∑ v : Fin 13, (freeCols L c3 N v).card = ∑ c : Fin 6, (unmC L c3 N c).card := by
    calc ∑ v : Fin 13, (freeCols L c3 N v).card
        = ∑ v : Fin 13, ∑ c : Fin 6, (if c ∈ freeCols L c3 N v then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]; congr 1; ext c; simp
      _ = ∑ c : Fin 6, ∑ v : Fin 13, (if c ∈ freeCols L c3 N v then 1 else 0) := Finset.sum_comm
      _ = ∑ c : Fin 6, (unmC L c3 N c).card :=
            Finset.sum_congr rfl fun c _ => by rw [← Finset.card_filter]
  rw [hdc] at hsum; exact hsum

private lemma sum_wVert_eq (L : Finset (Finset (Fin 13))) :
    ∑ v : Fin 13, wVert L v = ∑ b ∈ L3 L, b.card * (b.card - 2) := by
  calc ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 2)
      = ∑ v : Fin 13, ∑ b ∈ L3 L, (if v ∈ b then b.card - 2 else 0) :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
    _ = ∑ b ∈ L3 L, ∑ v : Fin 13, (if v ∈ b then b.card - 2 else 0) := Finset.sum_comm
    _ = ∑ b ∈ L3 L, b.card * (b.card - 2) := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 2; ext v; simp

private lemma sum_tVert_eq_sum_supp (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∑ v : Fin 13, tVert L v = ∑ c : Fin 6, (supp L c3 c).card := by
  calc ∑ v : Fin 13, tVert L v
      = ∑ v : Fin 13, (Finset.univ.filter fun c : Fin 6 => v ∈ supp L c3 c).card :=
          Finset.sum_congr rfl fun v _ => (card_supp_cols_eq_tVert L c3 hc3 v).symm
    _ = ∑ v : Fin 13, ∑ c : Fin 6, (if v ∈ supp L c3 c then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
    _ = ∑ c : Fin 6, ∑ v : Fin 13, (if v ∈ supp L c3 c then 1 else 0) := Finset.sum_comm
    _ = ∑ c : Fin 6, (supp L c3 c).card :=
          Finset.sum_congr rfl fun c _ => by rw [← Finset.card_filter]; congr 1; ext v; simp

private lemma sum_wVert_ge_sum_supp (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∑ c : Fin 6, (supp L c3 c).card ≤ ∑ v : Fin 13, wVert L v := by
  rw [← sum_tVert_eq_sum_supp L c3 hc3]
  exact Finset.sum_le_sum fun v _ => tVert_le_wVert L v

private lemma colorClass_nonempty (L : Finset (Finset (Fin 13)))
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 6) : (colorClass L c3 c).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hne : ∀ A : ↑(L3 L), c3 A ≠ c := fun A hEq => by
    have hm : A.1 ∈ colorClass L c3 c := Finset.mem_filter.mpr ⟨A.2, A.2, hEq⟩
    rw [hemp] at hm; exact Finset.notMem_empty _ hm
  let emb : Fin 6 → Fin 5 := fun x =>
    if hlt : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have hinj : ∀ x y : Fin 6, x ≠ c → y ≠ c → emb x = emb y → x = y := fun x y hx hy h => by
    have hx' : x.1 ≠ c.1 := fun he => hx (Fin.ext he)
    have hy' : y.1 ≠ c.1 := fun he => hy (Fin.ext he)
    have hv := congrArg Fin.val h
    by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1 <;>
      simp only [emb, h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
  exact hno5 ⟨fun A => emb (c3 A), fun A B hAB hint heq =>
    hc3 A B hAB hint (hinj _ _ (hne A) (hne B) heq)⟩

private lemma supp_card_bounds (L : Finset (Finset (Fin 13))) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    3 ≤ (supp L c3 c).card ∧ (supp L c3 c).card ≤ 12 := by
  refine ⟨?_, (Finset.card_le_card (supp_subset_W L c3 c)).trans (by omega)⟩
  obtain ⟨b, hb⟩ := colorClass_nonempty L hno5 c3 hc3 c
  have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have hsub : b ⊆ supp L c3 c := fun v hv => Finset.mem_biUnion.mpr ⟨b, hb, hv⟩
  exact h3.trans (Finset.card_le_card hsub)

private lemma color_table_bounds (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    minCost6 (supp L c3 c).card ≤ colorCost L c3 c ∧
    minHb6 (supp L c3 c).card ≤ ∑ b ∈ colorClass L c3 c, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) ∧
    minSharp6 (supp L c3 c).card ≤ ∑ b ∈ colorClass L c3 c, (b.card * (b.card - 1) / 2) ∧
    (3 * ((colorClass L c3 c).filter fun b => b.card = 3).card ≤
      if (supp L c3 c).card = 3 then 3 else maxVc6 (supp L c3 c).card) := by
  set F := colorClass L c3 c
  set n3 := (F.filter fun b => b.card = 3).card
  set n4 := (F.filter fun b => b.card = 4).card
  set n5 := (F.filter fun b => b.card = 5).card
  have h35 : ∀ b ∈ F, b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := fun b hb => by
    have hL := (Finset.mem_filter.mp hb).1
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hL).2
    have h5 : b.card ≤ 5 := hle5 b (Finset.mem_filter.mp hL).1; omega
  have hpart : ∀ (f : Finset (Fin 13) → ℕ) (a3 a4 a5 : ℕ),
      (∀ b ∈ F, b.card = 3 → f b = a3) → (∀ b ∈ F, b.card = 4 → f b = a4) →
      (∀ b ∈ F, b.card = 5 → f b = a5) →
      ∑ b ∈ F, f b = n3 * a3 + n4 * a4 + n5 * a5 := fun f a3 a4 a5 h3 h4 h5 => by
    have hu : F = (F.filter fun b => b.card = 3) ∪ ((F.filter fun b => b.card = 4) ∪ (F.filter fun b => b.card = 5)) := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hb => by rcases h35 b hb with h | h | h; exact Or.inl ⟨hb, h⟩; exact Or.inr (Or.inl ⟨hb, h⟩); exact Or.inr (Or.inr ⟨hb, h⟩),
        fun h => by rcases h with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb⟩
    have hd1 : Disjoint (F.filter fun b => b.card = 3) ((F.filter fun b => b.card = 4) ∪ (F.filter fun b => b.card = 5)) :=
      Finset.disjoint_left.mpr fun b h1 h2 => by
        have := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    have hd2 : Disjoint (F.filter fun b => b.card = 4) (F.filter fun b => b.card = 5) :=
      Finset.disjoint_left.mpr fun b h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd1, Finset.sum_union hd2,
      Finset.sum_congr rfl fun b hb => h3 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2,
      Finset.sum_congr rfl fun b hb => h4 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2,
      Finset.sum_congr rfl fun b hb => h5 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2]
    simp [n3, n4, n5, add_assoc]
  have hs : (supp L c3 c).card = n3 * 3 + n4 * 4 + n5 * 5 := by
    rw [card_supp_eq_sum L c3 hc3 c]
    exact hpart Finset.card 3 4 5 (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
  have hcost : colorCost L c3 c = n3 * 2 + n4 * 5 + n5 * 9 :=
    hpart blockCost 2 5 9 (fun b _ h => by dsimp [blockCost]; rw [h])
      (fun b _ h => by dsimp [blockCost]; rw [h]) (fun b _ h => by dsimp [blockCost]; rw [h])
  have hhb : ∑ b ∈ F, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) = n3 * 2 + n4 * 6 + n5 * 10 :=
    hpart _ 2 6 10 (fun b _ h => by simp [h]) (fun b _ h => by simp [h]) (fun b _ h => by simp [h])
  have hsh : ∑ b ∈ F, (b.card * (b.card - 1) / 2) = n3 * 3 + n4 * 6 + n5 * 10 :=
    hpart _ 3 6 10 (fun b _ h => by rw [h]) (fun b _ h => by rw [h]) (fun b _ h => by rw [h])
  have hbd := supp_card_bounds L hW12 hno5 c3 hc3 c
  rw [hcost, hhb, hsh, hs]
  have hres := color_table_arith n5 (by omega) n4 (by omega) n3 (by omega) (by omega) (by omega)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
  by_cases h3 : n3 * 3 + n4 * 4 + n5 * 5 = 3
  · rw [if_pos h3]; have := hres.2.2.2; rwa [if_pos h3] at this
  · rw [if_neg h3]; have := hres.2.2.2; rwa [if_neg h3] at this

private lemma sum_colorCost_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (c3 : ↑(L3 L) → Fin 6) :
    ∑ c : Fin 6, colorCost L c3 c ≤ 23 := by
  have hdisj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (colorClass L c3) :=
    fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun b h1 h2 => by
      obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
  have hu : (Finset.univ : Finset (Fin 6)).biUnion (colorClass L c3) = L3 L := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colorClass]
    exact ⟨fun ⟨_, hb⟩ => (Finset.mem_filter.mp hb).1,
      fun hb => ⟨c3 ⟨b, hb⟩, Finset.mem_filter.mpr ⟨hb, hb, rfl⟩⟩⟩
  rw [show ∑ c : Fin 6, colorCost L c3 c = ∑ b ∈ L3 L, blockCost b by
    rw [← hu, Finset.sum_biUnion hdisj]]
  exact E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55

private lemma exists_s_eq_3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : Fin 6, (supp L c3 c).card = 3 := by
  by_contra hno
  push Not at hno
  have hge4 : ∀ c : Fin 6, 4 ≤ colorCost L c3 c := fun c => by
    have hbd := supp_card_bounds L hW12 hno5 c3 hc3 c
    have hmc := (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).1
    have hne := hno c
    have hs4 : 4 ≤ (supp L c3 c).card := by omega
    have h12 : (supp L c3 c).card ≤ 12 := hbd.2
    interval_cases hsc : (supp L c3 c).card <;> simp [minCost6] at hmc <;> omega
  have h24 : 24 ≤ ∑ c : Fin 6, colorCost L c3 c := by
    calc 24 = ∑ _c : Fin 6, 4 := by decide
      _ ≤ ∑ c : Fin 6, colorCost L c3 c := Finset.sum_le_sum fun c _ => hge4 c
  have h23 := sum_colorCost_le_23 L hsize hlin hcov h55 c3; omega

private lemma unique_block_of_deg2_ge_9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ Wset L) (hd9 : 9 ≤ deg2 L v) :
    ∃ B ∈ L3 L, v ∈ B ∧ (∀ B' ∈ L3 L, v ∈ B' → B' = B) ∧
      (deg2 L v = 10 → B.card = 3) ∧ (deg2 L v = 9 → B.card = 4) := by
  have hsum := deg2_add_sum_L3 L hsize hlin hcov v
  have h2t : 2 * tVert L v ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
    calc 2 * tVert L v = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) :=
          Finset.sum_le_sum fun b hb => by
            have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  have ht1 : tVert L v = 1 := by have := tVert_pos_of_mem_W L hvW; omega
  obtain ⟨B, hBeq⟩ := Finset.card_eq_one.mp ht1
  have hBm : B ∈ (L3 L).filter (fun b => v ∈ b) := by rw [hBeq]; exact Finset.mem_singleton_self B
  obtain ⟨hBL, hvB⟩ := Finset.mem_filter.mp hBm
  rw [hBeq, Finset.sum_singleton] at hsum
  refine ⟨B, hBL, hvB, fun B' hB'L hvB' => ?_, fun h10 => by omega, fun h9 => by omega⟩
  have hB'm : B' ∈ (L3 L).filter (fun b => v ∈ b) := Finset.mem_filter.mpr ⟨hB'L, hvB'⟩
  rw [hBeq] at hB'm; exact Finset.mem_singleton.mp hB'm

private lemma V10_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    V10 L ⊆ Wset L := by
  intro v hv
  have hd : deg2 L v = 10 := (Finset.mem_filter.mp hv).2
  by_contra hnotW
  have := deg2_not_mem_W L hsize hlin hcov hnotW; omega

private lemma Mset_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    Mset L ⊆ Wset L := by
  intro v hv
  by_contra hnotW
  have h12 := deg2_not_mem_W L hsize hlin hcov hnotW
  rcases Finset.mem_union.mp hv with h9 | h8 <;>
    have := (Finset.mem_filter.mp (by assumption)).2 <;> omega

private lemma tVert_le_2_of_mem_M (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hv : v ∈ Mset L) : tVert L v ≤ 2 := by
  have hd8 : 8 ≤ deg2 L v := by
    rcases Finset.mem_union.mp hv with h9 | h8
    · have := (Finset.mem_filter.mp h9).2; omega
    · have := (Finset.mem_filter.mp h8).2; omega
  have hsum := deg2_add_sum_L3 L hsize hlin hcov v
  have h2t : 2 * tVert L v ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
    calc 2 * tVert L v = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) :=
          Finset.sum_le_sum fun b hb => by
            have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  omega

private lemma max_vc_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) :
    (V10 L ∩ supp L c3 c).card ≤ maxVc6 (supp L c3 c).card := by
  have h3sub : V10 L ∩ supp L c3 c ⊆ ((colorClass L c3 c).filter fun b => b.card = 3).biUnion id := by
    intro v hv
    obtain ⟨hv10, hvs⟩ := Finset.mem_inter.mp hv
    obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 c v).mp hvs
    have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
    obtain ⟨B, _, _, huniq, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov hv10) (by omega)
    have hA3 : A.1.card = 3 := (huniq A.1 A.2 hvA).symm ▸ hB3 hd10
    exact Finset.mem_biUnion.mpr ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨A.2, A.2, hAc⟩, hA3⟩, hvA⟩
  have hle3 : (V10 L ∩ supp L c3 c).card ≤ 3 * ((colorClass L c3 c).filter fun b => b.card = 3).card := by
    calc (V10 L ∩ supp L c3 c).card
        ≤ (((colorClass L c3 c).filter fun b => b.card = 3).biUnion id).card := Finset.card_le_card h3sub
      _ ≤ ∑ b ∈ (colorClass L c3 c).filter (fun b => b.card = 3), b.card := Finset.card_biUnion_le
      _ = ∑ _b ∈ (colorClass L c3 c).filter (fun b => b.card = 3), 3 :=
            Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2
      _ = 3 * ((colorClass L c3 c).filter fun b => b.card = 3).card := by simp [mul_comm]
  by_cases hs3 : (supp L c3 c).card = 3
  · rw [hs3]; change (V10 L ∩ supp L c3 c).card ≤ 1
    by_contra hgt; push Not at hgt
    obtain ⟨u, hu_notW, _⟩ := exists_unique_not_mem_W L hW12
    obtain ⟨B, hBc⟩ := colorClass_nonempty L hno5 c3 hc3 c
    have hBL := (Finset.mem_filter.mp hBc).1
    have hB3 : B.card = 3 := by
      have h3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL).2
      have hle : B.card ≤ (supp L c3 c).card := Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr ⟨B, hBc, hv⟩
      omega
    have hBsub : B ⊆ supp L c3 c := fun v hv => Finset.mem_biUnion.mpr ⟨B, hBc, hv⟩
    have hBeq : supp L c3 c = B :=
      (Finset.eq_of_subset_of_card_le hBsub (by omega)).symm
    have hcc_eq : colorClass L c3 c = {B} := by
      ext b; simp only [Finset.mem_singleton]; constructor
      · intro hb; by_contra hne
        have hdj : Disjoint B b := colorClass_pairwiseDisjoint L c3 hc3 c hBc hb (Ne.symm hne)
        have hsub : B ∪ b ⊆ supp L c3 c := Finset.union_subset
          (fun v hv => Finset.mem_biUnion.mpr ⟨B, hBc, hv⟩) (fun v hv => Finset.mem_biUnion.mpr ⟨b, hb, hv⟩)
        have h3b : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
        have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdj] at this; omega
      · rintro rfl; exact hBc
    -- At least 2 vertices of B are in V10, so at most 1 vertex w in B \ V10 can meet other L3 blocks!
    have hnot10 : (B \ V10 L).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_inter B (V10 L)
      have h2 : (B ∩ V10 L).card = (V10 L ∩ supp L c3 c).card := by rw [Finset.inter_comm, hBeq]
      omega
    -- Count colors c' != c whose support intersects B: every such intersection lies in B \ V10!
    set badCols := (Finset.univ.erase c).filter fun c' => (B ∩ supp L c3 c').Nonempty
    have hbad_le4 : badCols.card ≤ 4 := by
      by_cases hemp : B \ V10 L = ∅
      · have : badCols = ∅ := by
          ext c'; simp only [badCols, Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hne, _⟩ ⟨v, hv⟩
          obtain ⟨hvB, hvs'⟩ := Finset.mem_inter.mp hv
          have hv10 : v ∈ V10 L := by by_contra h; exact Finset.notMem_empty v (hemp ▸ Finset.mem_sdiff.mpr ⟨hvB, h⟩)
          obtain ⟨A', hvA', hA'c⟩ := (mem_supp_iff L c3 c' v).mp hvs'
          obtain ⟨_, _, _, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov hv10)
            (by have := (Finset.mem_filter.mp hv10).2; omega)
          have hAB : A'.1 = B := (huniq A'.1 A'.2 hvA').trans (huniq B hBL hvB).symm
          obtain ⟨_, _, hBc_eq⟩ := Finset.mem_filter.mp hBc
          exact hne (hA'c.symm.trans ((congrArg c3 (Subtype.ext hAB : A' = ⟨B, hBL⟩)).trans hBc_eq))
        rw [this, Finset.card_empty]; omega
      · have h1 : (B \ V10 L).card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp); omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
        have hwB : w ∈ B := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
        have hsub_w : badCols ⊆ (Finset.univ.filter fun c' : Fin 6 => w ∈ supp L c3 c').erase c := by
          intro c' hc'
          obtain ⟨hc'e, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hc'
          obtain ⟨hc'ne, _⟩ := Finset.mem_erase.mp hc'e
          obtain ⟨hvB, hvs'⟩ := Finset.mem_inter.mp hv
          have hvw : v = w := by
            by_contra hne
            have hv10 : v ∈ V10 L := by
              by_contra hnot
              exact hne (Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hvB, hnot⟩))
            obtain ⟨A', hvA', hA'c⟩ := (mem_supp_iff L c3 c' v).mp hvs'
            obtain ⟨_, _, _, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov hv10)
              (by have := (Finset.mem_filter.mp hv10).2; omega)
            have hAB : A'.1 = B := (huniq A'.1 A'.2 hvA').trans (huniq B hBL hvB).symm
            obtain ⟨_, _, hBc_eq⟩ := Finset.mem_filter.mp hBc
            exact hc'ne (hA'c.symm.trans ((congrArg c3 (Subtype.ext hAB : A' = ⟨B, hBL⟩)).trans hBc_eq))
          exact Finset.mem_erase.mpr ⟨hc'ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw ▸ hvs'⟩⟩
        have hcw : c ∈ Finset.univ.filter fun c' : Fin 6 => w ∈ supp L c3 c' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨B, hBc, hwB⟩⟩
        have ht5 := tVert_le_5 L hsize hlin hcov hu_notW w
        have hcard := Finset.card_le_card hsub_w
        rw [Finset.card_erase_of_mem hcw, card_supp_cols_eq_tVert L c3 hc3 w] at hcard; omega
    have hgood : ((Finset.univ.erase c) \ badCols).Nonempty := by
      have hcard : ((Finset.univ.erase c) \ badCols).card = 5 - badCols.card := by
        rw [card_sdiff_sub (Finset.filter_subset _ _), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c', hc'⟩ := hgood
    obtain ⟨hc'e, hc'nb⟩ := Finset.mem_sdiff.mp hc'
    have hc'ne : c' ≠ c := (Finset.mem_erase.mp hc'e).1
    have hdjB : Disjoint B (supp L c3 c') := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hne; exact hc'nb (Finset.mem_filter.mpr ⟨hc'e, hne⟩)
    -- Recolor B from c to c', leaving color c empty -> contradicts hno5!
    let c3' : ↑(L3 L) → Fin 6 := fun A => if A.1 = B then c' else c3 A
    have hc3' : ∀ A₁ A₂ : ↑(L3 L), A₁ ≠ A₂ → (A₁.1 ∩ A₂.1).Nonempty → c3' A₁ ≠ c3' A₂ := by
      intro A₁ A₂ hne hint heq
      dsimp only [c3'] at heq; split_ifs at heq with h1 h2 h2
      · exact hne (Subtype.ext (h1.trans h2.symm))
      · obtain ⟨v, hv⟩ := hint; obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
        exact Finset.disjoint_left.mp hdjB (h1 ▸ hv1) ((mem_supp_iff L c3 c' v).mpr ⟨A₂, hv2, heq.symm⟩)
      · obtain ⟨v, hv⟩ := hint; obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
        exact Finset.disjoint_left.mp hdjB (h2 ▸ hv2) ((mem_supp_iff L c3 c' v).mpr ⟨A₁, hv1, heq⟩)
      · exact hc3 A₁ A₂ hne hint heq
    have hemp' : colorClass L c3' c = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hbm; obtain ⟨hb, _, hbc⟩ := Finset.mem_filter.mp hbm
      dsimp only [c3'] at hbc; split_ifs at hbc with hB
      · exact hc'ne hbc
      · have hbm0 : b ∈ colorClass L c3 c := Finset.mem_filter.mpr ⟨hb, hb, hbc⟩
        rw [hcc_eq] at hbm0; exact hB (Finset.mem_singleton.mp hbm0)
    exact (Finset.not_nonempty_iff_eq_empty.mpr hemp') (colorClass_nonempty L hno5 c3' hc3' c)
  · have h4 := (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).2.2.2
    rw [if_neg hs3] at h4; exact hle3.trans h4

private lemma sum_supp_V10_M_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    4 * (V10 L).card + 3 * (Mset L).card + ∑ c : Fin 6, (supp L c3 c).card ≤ 60 := by
  obtain ⟨u, hu_notW, _⟩ := exists_unique_not_mem_W L hW12
  rw [← sum_tVert_eq_sum_supp L c3 hc3]
  have hsumW : ∑ v : Fin 13, tVert L v = ∑ v ∈ Wset L, tVert L v := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hemp : (L3 L).filter (fun b => v ∈ b) = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hbm; obtain ⟨hb, hvb⟩ := Finset.mem_filter.mp hbm
      exact hv (Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩)
    dsimp only [tVert]; rw [hemp, Finset.card_empty]
  rw [hsumW]
  have hdj : Disjoint (V10 L) (Mset L) := Finset.disjoint_left.mpr fun v h1 h2 => by
    have h10 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h9 | h8 <;> have := (Finset.mem_filter.mp (by assumption)).2 <;> omega
  have hsub : V10 L ∪ Mset L ⊆ Wset L :=
    Finset.union_subset (V10_subset_W L hsize hlin hcov) (Mset_subset_W L hsize hlin hcov)
  have hsp := Finset.sum_sdiff hsub (f := tVert L)
  have hle1 : ∑ v ∈ V10 L, tVert L v = (V10 L).card := by
    calc ∑ v ∈ V10 L, tVert L v = ∑ _v ∈ V10 L, 1 := Finset.sum_congr rfl fun v hv => by
          obtain ⟨B, hBL, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov hv)
            (by have := (Finset.mem_filter.mp hv).2; omega)
          have : (L3 L).filter (fun b => v ∈ b) = {B} := by
            ext b; simp only [Finset.mem_singleton]
            exact ⟨fun h => let ⟨h1, h2⟩ := Finset.mem_filter.mp h; huniq b h1 h2,
              fun h => h ▸ Finset.mem_filter.mpr ⟨hBL, hvB⟩⟩
          dsimp only [tVert]; rw [this, Finset.card_singleton]
      _ = (V10 L).card := by simp
  have hle2 : ∑ v ∈ Mset L, tVert L v ≤ 2 * (Mset L).card := by
    calc ∑ v ∈ Mset L, tVert L v ≤ ∑ _v ∈ Mset L, 2 :=
          Finset.sum_le_sum fun v hv => tVert_le_2_of_mem_M L hsize hlin hcov hv
      _ = 2 * (Mset L).card := by simp [mul_comm]
  have hle3 : ∑ v ∈ Wset L \ (V10 L ∪ Mset L), tVert L v ≤ 5 * (Wset L \ (V10 L ∪ Mset L)).card := by
    calc ∑ v ∈ Wset L \ (V10 L ∪ Mset L), tVert L v ≤ ∑ _v ∈ Wset L \ (V10 L ∪ Mset L), 5 :=
          Finset.sum_le_sum fun v _ => tVert_le_5 L hsize hlin hcov hu_notW v
      _ = 5 * (Wset L \ (V10 L ∪ Mset L)).card := by simp [mul_comm]
  have hcard : (Wset L \ (V10 L ∪ Mset L)).card = 12 - ((V10 L).card + (Mset L).card) := by
    rw [card_sdiff_sub hsub, Finset.card_union_of_disjoint hdj, hW12]
  have hleW : (V10 L).card + (Mset L).card ≤ 12 := by
    rw [← Finset.card_union_of_disjoint hdj]; exact (Finset.card_le_card hsub).trans (by omega)
  rw [Finset.sum_union hdj] at hsp; omega

private lemma sharp_and_hb_V10_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12) :
    (∑ b ∈ L3 L, (if b.card = 3 then 2 else b.card * (b.card - 1) / 2)) ≤
      (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 ∧
    (∑ b ∈ L3 L, (b.card * (b.card - 1) / 2)) ≤
      2 * (V10 L).card + (12 - (V10 L).card) * (11 - (V10 L).card) / 2 := by
  set R := Wset L \ V10 L
  have hV10W := V10_subset_W L hsize hlin hcov
  have hR_card : R.card = 12 - (V10 L).card := by rw [card_sdiff_sub hV10W, hW12]
  have hV10_le12 : (V10 L).card ≤ 12 := (Finset.card_le_card hV10W).trans (by omega)
  -- Pairs inside R covered by blocks of L3 are pairwise disjoint across blocks (by linearity)!
  have hdisj : ((L3 L : Finset (Finset (Fin 13))) : Set (Finset (Fin 13))).PairwiseDisjoint
      (fun b => (b ∩ R).powersetCard 2) := by
    intro b₁ h1 b₂ h2 hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hs2, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ b₁ ∩ b₂ := Finset.subset_inter
      (hs1.trans Finset.inter_subset_left) (hs2.trans Finset.inter_subset_left)
    have := hlin b₁ (Finset.mem_filter.mp h1).1 b₂ (Finset.mem_filter.mp h2).1 hne
    have := Finset.card_le_card hsub; omega
  have hsum_R : ∑ b ∈ L3 L, (b ∩ R).card * ((b ∩ R).card - 1) / 2 ≤ R.card * (R.card - 1) / 2 := by
    have hsub : (L3 L).biUnion (fun b => (b ∩ R).powersetCard 2) ⊆ R.powersetCard 2 :=
      Finset.biUnion_subset.mpr fun b _ => Finset.powersetCard_mono Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Nat.choose_two_right] at hle
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => by rw [Finset.card_powersetCard, Nat.choose_two_right]).symm) hle
  have hsum_V10 : ∑ b ∈ L3 L, (b ∩ V10 L).card = (V10 L).card := by
    calc ∑ b ∈ L3 L, (b ∩ V10 L).card
        = ∑ b ∈ L3 L, ∑ v ∈ V10 L, (if v ∈ b then 1 else 0) :=
            Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
      _ = ∑ v ∈ V10 L, ∑ b ∈ L3 L, (if v ∈ b then 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ V10 L, tVert L v := Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
      _ = ∑ _v ∈ V10 L, 1 := Finset.sum_congr rfl fun v hv => by
            obtain ⟨B, hBL, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10W hv)
              (by have := (Finset.mem_filter.mp hv).2; omega)
            have : (L3 L).filter (fun b => v ∈ b) = {B} := by
              ext b; simp only [Finset.mem_singleton]
              exact ⟨fun h => let ⟨h1, h2⟩ := Finset.mem_filter.mp h; huniq b h1 h2,
                fun h => h ▸ Finset.mem_filter.mpr ⟨hBL, hvB⟩⟩
            dsimp only [tVert]; rw [this, Finset.card_singleton]
      _ = (V10 L).card := by simp
  have hper_b : ∀ b ∈ L3 L,
      ((if b.card = 3 then 2 else b.card * (b.card - 1) / 2) ≤ (b ∩ V10 L).card + (b ∩ R).card * ((b ∩ R).card - 1) / 2) ∧
      (b.card * (b.card - 1) / 2 ≤ 2 * (b ∩ V10 L).card + (b ∩ R).card * ((b ∩ R).card - 1) / 2) := fun b hb => by
    have hbW : b ⊆ Wset L := fun v hv => Finset.mem_biUnion.mpr ⟨b, hb, hv⟩
    have hsplit : b.card = (b ∩ V10 L).card + (b ∩ R).card := by
      have hu : b = (b ∩ V10 L) ∪ (b ∩ R) := by
        ext v; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun hv => by by_cases h : v ∈ V10 L; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, hbW hv, h⟩,
          fun h => by rcases h with ⟨hv, _⟩ | ⟨hv, _⟩ <;> exact hv⟩
      have hdj : Disjoint (b ∩ V10 L) (b ∩ R) :=
        Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hu]
      exact Finset.card_union_of_disjoint hdj
    by_cases h3 : b.card = 3
    · rw [if_pos h3, h3]
      have ha : (b ∩ V10 L).card ≤ 3 := by omega
      have h2 : (b ∩ R).card = 3 - (b ∩ V10 L).card := by omega
      rw [h2]; interval_cases (b ∩ V10 L).card <;> norm_num
    · have h4 : 4 ≤ b.card := by have := (Finset.mem_filter.mp hb).2; omega
      have h0 : (b ∩ V10 L).card = 0 := by
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨hvb, hv10⟩ := Finset.mem_inter.mp hv
        have hd10 := (Finset.mem_filter.mp hv10).2
        obtain ⟨B, _, _, huniq, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hV10W hv10) (by omega)
        have := (huniq b hb hvb).symm ▸ hB3 hd10; omega
      rw [if_neg h3, h0]; have hr : (b ∩ R).card = b.card := by omega
      rw [hr]; omega
  have h1 := Finset.sum_le_sum fun b hb => (hper_b b hb).1
  have h2 := Finset.sum_le_sum fun b hb => (hper_b b hb).2
  rw [Finset.sum_add_distrib, hsum_V10] at h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_V10] at h2
  rw [hR_card, show 12 - (V10 L).card - 1 = 11 - (V10 L).card by omega] at hsum_R
  exact ⟨h1.trans (Nat.add_le_add_left hsum_R _), h2.trans (Nat.add_le_add_left hsum_R _)⟩

private lemma exists_max_sum_sq_c3 (L : Finset (Finset (Fin 13)))
    (h6col : ∃ c3 : ↑(L3 L) → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c3 : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∀ c3' : ↑(L3 L) → Fin 6,
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
        ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2 := by
  let Valid := (Finset.univ : Finset (↑(L3 L) → Fin 6)).filter fun c3 =>
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  have hne : Valid.Nonempty := by
    obtain ⟨c3, hc3⟩ := h6col; exact ⟨c3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩⟩
  obtain ⟨c3, hc3m, hmax⟩ := Finset.exists_max_image Valid (fun f => ∑ c : Fin 6, (supp L f c).card ^ 2) hne
  exact ⟨c3, (Finset.mem_filter.mp hc3m).2, fun c3' hc3' => hmax c3' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3'⟩)⟩

private lemma max_sq_move_block (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (A : ↑(L3 L)) (c : Fin 6) (hc_ne : c ≠ c3 A) (hdj : Disjoint A.1 (supp L c3 c)) :
    (supp L c3 c).card + A.1.card ≤ (supp L c3 (c3 A)).card := by
  set c0 := c3 A
  let c3' : ↑(L3 L) → Fin 6 := fun X => if X = A then c else c3 X
  have hc3' : ∀ X Y : ↑(L3 L), X ≠ Y → (X.1 ∩ Y.1).Nonempty → c3' X ≠ c3' Y := by
    intro X Y hne hint heq; dsimp only [c3'] at heq; split_ifs at heq with hX hY hY
    · exact hne (hX.trans hY.symm)
    · subst hX; obtain ⟨v, hv⟩ := hint; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
      exact Finset.disjoint_left.mp hdj h1 ((mem_supp_iff L c3 c v).mpr ⟨Y, h2, heq.symm⟩)
    · subst hY; obtain ⟨v, hv⟩ := hint; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
      exact Finset.disjoint_left.mp hdj h2 ((mem_supp_iff L c3 c v).mpr ⟨X, h1, heq⟩)
    · exact hc3 X Y hne hint heq
  have hle := hmax c3' hc3'
  have hs_other : ∀ k : Fin 6, k ≠ c0 → k ≠ c → supp L c3' k = supp L c3 k := fun k h1 h2 => by
    ext v; rw [mem_supp_iff, mem_supp_iff]; constructor
    · rintro ⟨X, hvX, hXk⟩; dsimp only [c3'] at hXk; split_ifs at hXk with hXA
      · exact (h2 hXk.symm).elim
      · exact ⟨X, hvX, hXk⟩
    · rintro ⟨X, hvX, hXk⟩; refine ⟨X, hvX, ?_⟩; dsimp only [c3']
      rw [if_neg (fun h => h1 (hXk.symm.trans (congrArg c3 h)))]; exact hXk
  have hs_c : supp L c3' c = supp L c3 c ∪ A.1 := by
    ext v; rw [Finset.mem_union, mem_supp_iff, mem_supp_iff]; constructor
    · rintro ⟨X, hvX, hXc⟩; dsimp only [c3'] at hXc; split_ifs at hXc with hXA
      · exact Or.inr (hXA ▸ hvX)
      · exact Or.inl ⟨X, hvX, hXc⟩
    · rintro (⟨X, hvX, hXc⟩ | hvA)
      · refine ⟨X, hvX, ?_⟩; dsimp only [c3']
        rw [if_neg (fun h => hc_ne (hXc.symm.trans (congrArg c3 h)))]; exact hXc
      · exact ⟨A, hvA, by simp [c3']⟩
  have hs_c0 : supp L c3' c0 = supp L c3 c0 \ A.1 := by
    ext v; rw [Finset.mem_sdiff, mem_supp_iff, mem_supp_iff]; constructor
    · rintro ⟨X, hvX, hX0⟩; dsimp only [c3'] at hX0; split_ifs at hX0 with hXA
      · exact (hc_ne hX0).elim
      · refine ⟨⟨X, hvX, hX0⟩, fun hvA => hc3 X A hXA ⟨v, Finset.mem_inter.mpr ⟨hvX, hvA⟩⟩ hX0⟩
    · rintro ⟨⟨X, hvX, hX0⟩, hvA⟩; refine ⟨X, hvX, ?_⟩; dsimp only [c3']
      rw [if_neg (fun h : X = A => hvA (h ▸ hvX))]; exact hX0
  have hsubA : A.1 ⊆ supp L c3 c0 := fun v hv => (mem_supp_iff L c3 c0 v).mpr ⟨A, hv, rfl⟩
  have hcc : (supp L c3' c).card = (supp L c3 c).card + A.1.card := by
    rw [hs_c, Finset.card_union_of_disjoint hdj.symm]
  have hcc0 : (supp L c3' c0).card = (supp L c3 c0).card - A.1.card := by
    rw [hs_c0, card_sdiff_sub hsubA]
  have hA_le : A.1.card ≤ (supp L c3 c0).card := Finset.card_le_card hsubA
  have hdiff : ∀ f : Fin 6 → ℕ, ∑ k : Fin 6, f k = f c0 + f c + ∑ k ∈ (Finset.univ.erase c0).erase c, f k := fun f => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ c0),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩), add_assoc]
  rw [hdiff (fun k => (supp L c3' k).card ^ 2), hdiff (fun k => (supp L c3 k).card ^ 2)] at hle
  have hrest : ∑ k ∈ (Finset.univ.erase c0).erase c, (supp L c3' k).card ^ 2 =
      ∑ k ∈ (Finset.univ.erase c0).erase c, (supp L c3 k).card ^ 2 :=
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hkc, hke⟩ := Finset.mem_erase.mp hk; rw [hs_other k (Finset.mem_erase.mp hke).1 hkc]
  rw [hrest, hcc, hcc0] at hle
  have hpos : 3 ≤ A.1.card := (Finset.mem_filter.mp A.2).2
  set d := (supp L c3 c0).card - A.1.card
  have hd : (supp L c3 c0).card = d + A.1.card := by omega
  rw [hd] at hle ⊢
  nlinarith

private lemma max_sq_bonus_v10 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    {v : Fin 13} (hv10 : v ∈ V10 L) (B : ↑(L3 L)) (hvB : v ∈ B.1)
    (c : Fin 6) (hc_ne : c ≠ c3 B) (hle : (supp L c3 (c3 B)).card ≤ (supp L c3 c).card + 2) :
    (B.1 ∩ supp L c3 c).Nonempty := by
  have hd10 : deg2 L v = 10 := (Finset.mem_filter.mp hv10).2
  obtain ⟨B0, _, _, huniq, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (V10_subset_W L hsize hlin hcov hv10) (by omega)
  have hcard3 : B.1.card = 3 := (huniq B.1 B.2 hvB).symm ▸ hB3 hd10
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
  have := max_sq_move_block L c3 hc3 hmax B c hc_ne hemp; omega

private lemma max_sq_no5_in_W (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (hs_le10 : ∀ k : Fin 6, (supp L c3 k).card ≤ 10)
    (c : Fin 6) (hs6 : 6 ≤ (supp L c3 c).card) (B : ↑(L3 L)) (hB5 : B.1.card = 5) :
    (B.1 ∩ supp L c3 c).Nonempty := by
  by_cases heq : c = c3 B
  · subst heq; obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.1.card)
    exact ⟨v, Finset.mem_inter.mpr ⟨hv, (mem_supp_iff L c3 _ v).mpr ⟨B, hv, rfl⟩⟩⟩
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
    have h1 := max_sq_move_block L c3 hc3 hmax B c heq hemp
    have h2 := hs_le10 (c3 B); omega

private lemma pair_mem_L2_of_not_mem_unique_block (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v w : Fin 13} {B : Finset (Fin 13)}
    (huniq : ∀ B' ∈ L3 L, v ∈ B' → B' = B) (hvB : v ∈ B) (hwNotB : w ∉ B) :
    ({v, w} : Finset (Fin 13)) ∈ L2 L := by
  have hne : v ≠ w := fun h => hwNotB (h ▸ hvB)
  obtain ⟨e, heL, hve, hwe⟩ := hcov v w hne
  have he2 : e.card = 2 := by
    have hge := hsize e heL; by_contra hne2
    have h3 : 3 ≤ e.card := by omega
    have hBeq := huniq e (Finset.mem_filter.mpr ⟨heL, h3⟩) hve
    exact hwNotB (hBeq ▸ hwe)
  have hsub : ({v, w} : Finset (Fin 13)) ⊆ e := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hve; exact hwe
  have heq : ({v, w} : Finset (Fin 13)) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, he2])
  exact heq ▸ Finset.mem_filter.mpr ⟨heL, he2⟩

private lemma max_sq_s9_c0 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : (Wset L).card = 12) (u : Fin 13) (hu_notW : u ∉ Wset L)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (c0 : Fin 6) (hs9 : (supp L c3 c0).card = 9) (hs_max : ∀ k : Fin 6, (supp L c3 k).card ≤ 9)
    {a : Fin 13} (ha10 : a ∈ V10 L) (ha_notS : a ∉ supp L c3 c0) :
    ∃ e₁ e₂ : Finset (Fin 13), e₁ ∈ L2 L ∧ e₂ ∈ L2 L ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ (supp L c3 c0) ∧ Disjoint e₂ (supp L c3 c0) := by
  have hd10 : deg2 L a = 10 := (Finset.mem_filter.mp ha10).2
  have haW : a ∈ Wset L := V10_subset_W L hsize hlin hcov ha10
  obtain ⟨B, hBL, haB, huniq, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov haW (by omega)
  have hBcard : B.card = 3 := hB3 hd10
  have hcB_ne : c0 ≠ c3 ⟨B, hBL⟩ := fun h => ha_notS ((mem_supp_iff L c3 c0 a).mpr ⟨⟨B, hBL⟩, haB, h.symm⟩)
  have hint := max_sq_bonus_v10 L hsize hlin hcov c3 hc3 hmax ha10 ⟨B, hBL⟩ haB c0 hcB_ne (by have := hs_max (c3 ⟨B, hBL⟩); omega)
  obtain ⟨w0, hw0⟩ := hint
  obtain ⟨hw0B, hw0S⟩ := Finset.mem_inter.mp hw0
  -- |W \ supp c0| = 3, contains a; since w0 in B cap supp c0, |B cap (W \ supp c0)| <= 2,
  -- so there exists b in (W \ supp c0) \ B!
  set W0 := Wset L \ supp L c3 c0
  have hW0_card : W0.card = 3 := by rw [card_sdiff_sub (supp_subset_W L c3 c0), hW12, hs9]
  have haW0 : a ∈ W0 := Finset.mem_sdiff.mpr ⟨haW, ha_notS⟩
  have hBW0_le2 : (B ∩ W0).card ≤ 2 := by
    have hsub : B ∩ W0 ⊆ B.erase w0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (h ▸ hw0S), (Finset.mem_inter.mp hx).1⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw0B, hBcard])
  have hW0sB_pos : 0 < (W0 \ B).card := by
    have := Finset.card_sdiff_add_card_inter W0 B; rw [Finset.inter_comm] at this; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hW0sB_pos
  obtain ⟨hbW0, hbNotB⟩ := Finset.mem_sdiff.mp hb
  have hab : a ≠ b := fun h => hbNotB (h ▸ haB)
  have hrem : (W0 \ {a, b}).card = 1 := by
    rw [card_sdiff_sub (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact haW0; exact hbW0),
      Finset.card_pair hab, hW0_card]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem
  have hzW0 : z ∈ W0 := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
  have hzna : z ≠ a := fun h => (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2 (by simp [h])
  have hznb : z ≠ b := fun h => (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2 (by simp [h])
  have huz : u ≠ z := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hzW0).1)
  have hua : u ≠ a := fun h => hu_notW (h ▸ haW)
  have hub : u ≠ b := fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hbW0).1)
  refine ⟨{a, b}, {u, z}, pair_mem_L2_of_not_mem_unique_block L hsize hcov huniq haB hbNotB,
    edge_of_not_mem_W L hsize hcov hu_notW huz, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      first | exact hua h.symm | exact hub h.symm | exact hzna h.symm | exact hznb h.symm
  · refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl; exact ha_notS h2; exact (Finset.mem_sdiff.mp hbW0).2 h2
  · refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl; exact hu_notW (supp_subset_W L c3 c0 h2); exact (Finset.mem_sdiff.mp hzW0).2 h2

/- ============================================================================
   SECTION 3: SELF-CONTAINED VIZING ADJACENCY LEMMA (`Delta <= 7`)
   ============================================================================ -/

private def IsPropCol7 (E : Finset (Finset (Fin 13))) (col : Fin 13 → Fin 13 → Option (Fin 7)) : Prop :=
  (∀ a b, col a b = col b a) ∧
  (∀ a b, (col a b).isSome ↔ ({a, b} : Finset (Fin 13)) ∈ E) ∧
  (∀ a b₁ b₂ c, col a b₁ = some c → col a b₂ = some c → b₁ = b₂)

private abbrev miss7 (col : Fin 13 → Fin 13 → Option (Fin 7)) (v : Fin 13) : Finset (Fin 7) :=
  Finset.univ.filter fun c => ∀ w, col v w ≠ some c

private lemma card_miss7_add_deg {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {col : Fin 13 → Fin 13 → Option (Fin 7)}
    (hp : IsPropCol7 E col) (v : Fin 13) :
    (miss7 col v).card + (E.filter fun e => v ∈ e).card = 7 := by
  have hused : (Finset.univ \ miss7 col v).card = (E.filter fun e => v ∈ e).card := by
    refine Finset.card_bij (fun c hc =>
        {v, Classical.choose (by
          have h1 := (Finset.mem_sdiff.mp hc).2
          simp only [miss7, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h1
          exact h1)})
      (fun c hc => by
        have hex : ∃ w, col v w = some c := by
          have h1 := (Finset.mem_sdiff.mp hc).2
          simp only [miss7, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h1
          exact h1
        have hw := Classical.choose_spec hex
        exact Finset.mem_filter.mpr ⟨(hp.2.1 v _).mp (by simp [hw]), Finset.mem_insert_self _ _⟩)
      (fun c₁ h1 c₂ h2 heq => by
        have hex1 : ∃ w, col v w = some c₁ := by
          have := (Finset.mem_sdiff.mp h1).2
          simp only [miss7, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at this; exact this
        have hex2 : ∃ w, col v w = some c₂ := by
          have := (Finset.mem_sdiff.mp h2).2
          simp only [miss7, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at this; exact this
        set w₁ := Classical.choose hex1; set w₂ := Classical.choose hex2
        have hw1 : col v w₁ = some c₁ := Classical.choose_spec hex1
        have hw2 : col v w₂ = some c₂ := Classical.choose_spec hex2
        have hne1 : v ≠ w₁ := fun h => by
          have := hE2 _ ((hp.2.1 v w₁).mp (by simp [hw1])); rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        have hw1m : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1m
        have hw12 : w₁ = w₂ := hw1m.resolve_left hne1.symm
        exact Option.some.inj (hw1.symm.trans (hw12 ▸ hw2)))
      (fun e he => by
        obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e heE)
        have hexw : ∃ w, w ≠ v ∧ ({v, w} : Finset (Fin 13)) = {a, b} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl; exact ⟨b, hab.symm, rfl⟩; exact ⟨a, hab, Finset.pair_comm _ _⟩
        obtain ⟨w, hwv, hvw_eq⟩ := hexw
        have hsome : (col v w).isSome := (hp.2.1 v w).mpr (hvw_eq.symm ▸ heE)
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
        have hcU : c ∈ Finset.univ \ miss7 col v := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_filter.mp hm).2 w hc⟩
        refine ⟨c, hcU, ?_⟩
        have hex : ∃ w', col v w' = some c := ⟨w, hc⟩
        have hweq : Classical.choose hex = w := hp.2.2 v _ w c (Classical.choose_spec hex) hc
        rw [hweq, hvw_eq])
  rw [← hused, card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : (miss7 col v).card ≤ 7 := by have := Finset.card_le_univ (miss7 col v); simpa using this
  omega

private def KAdj (col : Fin 13 → Fin 13 → Option (Fin 7)) (α β : Fin 7) (a b : Fin 13) : Prop :=
  col a b = some α ∨ col a b = some β

private def KReach (col : Fin 13 → Fin 13 → Option (Fin 7)) (α β : Fin 7) : Fin 13 → Fin 13 → Prop :=
  Relation.ReflTransGen (KAdj col α β)

private lemma kReach_symm {E : Finset (Finset (Fin 13))} {col : Fin 13 → Fin 13 → Option (Fin 7)}
    (hp : IsPropCol7 E col) {α β : Fin 7} {a b : Fin 13} (h : KReach col α β a b) :
    KReach col α β b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (by rcases hstep with h1 | h1; exact Or.inl (hp.1 _ _ ▸ h1); exact Or.inr (hp.1 _ _ ▸ h1)) ih

private def kSwap (col : Fin 13 → Fin 13 → Option (Fin 7)) (α β : Fin 7) (v₀ : Fin 13) :
    Fin 13 → Fin 13 → Option (Fin 7) := fun a b =>
  if KReach col α β v₀ a then
    if col a b = some α then some β else if col a b = some β then some α else col a b
  else col a b

private lemma isPropCol7_kSwap {E : Finset (Finset (Fin 13))} {col : Fin 13 → Fin 13 → Option (Fin 7)}
    (hp : IsPropCol7 E col) (α β : Fin 7) (v₀ : Fin 13) :
    IsPropCol7 E (kSwap col α β v₀) := by
  have hkr : ∀ a b, (col a b = some α ∨ col a b = some β) → (KReach col α β v₀ a ↔ KReach col α β v₀ b) :=
    fun a b hab => ⟨fun h => Relation.ReflTransGen.tail h hab,
      fun h => Relation.ReflTransGen.tail h (by rcases hab with h1 | h1; exact Or.inl (hp.1 _ _ ▸ h1); exact Or.inr (hp.1 _ _ ▸ h1))⟩
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b₁ b₂ c h1 h2 => ?_⟩
  · dsimp only [kSwap]
    by_cases hα : col a b = some α
    · have hα' : col b a = some α := (hp.1 a b).symm.trans hα
      have hiff := hkr a b (Or.inl hα)
      by_cases hr : KReach col α β v₀ a
      · rw [if_pos hr, if_pos (hiff.mp hr), if_pos hα, if_pos hα']
      · rw [if_neg hr, if_neg (mt hiff.mpr hr), hp.1 a b]
    · by_cases hβ : col a b = some β
      · have hβ' : col b a = some β := (hp.1 a b).symm.trans hβ
        have hiff := hkr a b (Or.inr hβ)
        by_cases hr : KReach col α β v₀ a
        · rw [if_pos hr, if_pos (hiff.mp hr), if_neg hα, if_pos hβ, if_neg (by rw [hp.1 b a]; exact hα), if_pos hβ']
        · rw [if_neg hr, if_neg (mt hiff.mpr hr), hp.1 a b]
      · have hα' : col b a ≠ some α := by rw [hp.1 b a]; exact hα
        have hβ' : col b a ≠ some β := by rw [hp.1 b a]; exact hβ
        simp only [hα, hβ, hα', hβ', ↓reduceIte]; split_ifs <;> exact hp.1 a b
  · dsimp only [kSwap]
    by_cases hr : KReach col α β v₀ a
    · rw [if_pos hr]; split_ifs with hα hβ
      · simp [← hp.2.1 a b, hα]
      · simp [← hp.2.1 a b, hβ]
      · exact hp.2.1 a b
    · rw [if_neg hr]; exact hp.2.1 a b
  · dsimp only [kSwap] at h1 h2
    by_cases hr : KReach col α β v₀ a
    · rw [if_pos hr] at h1 h2
      by_cases hαβ : α = β
      · subst hαβ
        have hid : ∀ z, (if col a z = some α then some α else if col a z = some α then some α else col a z) = col a z := fun z => by
          by_cases hz : col a z = some α <;> simp [hz]
        rw [hid b₁] at h1; rw [hid b₂] at h2
        exact hp.2.2 a b₁ b₂ c h1 h2
      · split_ifs at h1 <;> split_ifs at h2
        all_goals
          first | exact hp.2.2 a b₁ b₂ _ (by assumption) (by assumption)
                | (cases h1; cases h2; exact absurd rfl hαβ)
                | (cases h1; cases h2; exact absurd rfl (Ne.symm hαβ))
                | (cases h1; exact absurd h2 (by assumption))
                | (cases h2; exact absurd h1 (by assumption))
    · rw [if_neg hr] at h1 h2; exact hp.2.2 a b₁ b₂ c h1 h2

private lemma miss7_kSwap_outside {col : Fin 13 → Fin 13 → Option (Fin 7)} {α β : Fin 7} {v₀ w : Fin 13}
    (hout : ¬ KReach col α β v₀ w) : miss7 (kSwap col α β v₀) w = miss7 col w := by
  ext c; simp only [miss7, kSwap, if_neg hout, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma miss7_kSwap_inside {col : Fin 13 → Fin 13 → Option (Fin 7)} {α β : Fin 7} (hne : α ≠ β)
    {v₀ w : Fin 13} (hin : KReach col α β v₀ w) :
    (α ∈ miss7 (kSwap col α β v₀) w ↔ β ∈ miss7 col w) ∧
    (β ∈ miss7 (kSwap col α β v₀) w ↔ α ∈ miss7 col w) ∧
    (∀ c, c ≠ α → c ≠ β → (c ∈ miss7 (kSwap col α β v₀) w ↔ c ∈ miss7 col w)) := by
  simp only [miss7, kSwap, if_pos hin, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨fun h z hz => h z (by rw [if_neg (by rw [hz]; exact Option.some_injective _ |>.ne hne.symm), if_pos hz]),
    fun h z hz => by split_ifs at hz with h1 h2; exact hne (Option.some.inj hz.symm); exact h z h2; exact h1 hz⟩,
    ⟨fun h z hz => h z (by rw [if_pos hz]),
    fun h z hz => by split_ifs at hz with h1 h2; exact h z h1; exact hne (Option.some.inj hz); exact h2 hz⟩,
    fun c hcα hcβ => ⟨fun h z hz => h z (by rw [if_neg (by rw [hz]; exact Option.some_injective _ |>.ne hcα),
      if_neg (by rw [hz]; exact Option.some_injective _ |>.ne hcβ)]; exact hz),
    fun h z hz => by split_ifs at hz with h1 h2; exact hcβ (Option.some.inj hz.symm); exact hcα (Option.some.inj hz.symm); exact h z hz⟩⟩

/-- In a proper 7-coloring, an `alpha-beta` component containing `v₀` (with `alpha` missing at `v₀`)
has at most ONE vertex `w != v₀` that misses `alpha` or `beta`. -/
private lemma kComp_unique_other_leaf {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {col : Fin 13 → Fin 13 → Option (Fin 7)}
    (hp : IsPropCol7 E col) {α β : Fin 7} (hne : α ≠ β)
    {v₀ : Fin 13} (hα0 : α ∈ miss7 col v₀)
    {w₁ w₂ : Fin 13} (hr1 : KReach col α β v₀ w₁) (hr2 : KReach col α β v₀ w₂)
    (hw1_ne : w₁ ≠ v₀) (hw2_ne : w₂ ≠ v₀)
    (hm1 : α ∈ miss7 col w₁ ∨ β ∈ miss7 col w₁)
    (hm2 : α ∈ miss7 col w₂ ∨ β ∈ miss7 col w₂) : w₁ = w₂ := by
  have hcol_ne : ∀ a b c, col a b = some c → a ≠ b := fun a b c h hab => by
    have := hE2 _ ((hp.2.1 a b).mp (by simp [h])); rw [hab, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
  -- Build the unique alternating walk from v₀: step 0 uses β, step 1 uses α, step 2 uses β, ...
  let stepCol (k : ℕ) : Fin 7 := if k % 2 = 0 then β else α
  let nextV (v : Fin 13) (c : Fin 7) : Fin 13 :=
    if h : ∃ u, col v u = some c then Classical.choose h else v
  let walk : ℕ → Fin 13 := Nat.rec v₀ fun k cur => nextV cur (stepCol k)
  -- Check if walk stops at some k <= 13!
  have hex_stop : ∃ m ≤ 13, ∀ u, col (walk m) u ≠ some (stepCol m) := by
    by_contra hno; push Not at hno
    -- If it never stops for k <= 13, then walk 0..13 (14 values in Fin 13) has a repeat i < j <= 13!
    have hstep : ∀ k ≤ 13, col (walk k) (walk (k + 1)) = some (stepCol k) := fun k hk => by
      obtain ⟨u, hu⟩ := hno k hk
      have hex : ∃ u, col (walk k) u = some (stepCol k) := ⟨u, hu⟩
      change col (walk k) (nextV (walk k) (stepCol k)) = some (stepCol k)
      dsimp only [nextV]; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hback : ∀ k ≤ 13, col (walk (k + 1)) (walk k) = some (stepCol k) :=
      fun k hk => (hp.1 _ _).trans (hstep k hk)
    -- Walk is injective on 0..13! Proof by minimal j where walk i = walk j (i < j <= 13):
    have hinj : ∀ j ≤ 13, ∀ i < j, walk i ≠ walk j := by
      intro j
      induction j with
      | zero => intro _ i hi; omega
      | succ k ih =>
          intro hk13 i hi heq
          by_cases hi0 : i = 0
          · subst hi0
            -- walk (k + 1) = v₀; since α ∈ miss col v₀, stepCol k cannot be α!
            have hck : stepCol k = β := by
              have hb := hback k (by omega); rw [← heq] at hb
              dsimp only [stepCol] at hb ⊢
              by_cases hp2 : k % 2 = 0
              · rw [if_pos hp2]
              · rw [if_neg hp2] at hb; exact ((Finset.mem_filter.mp hα0).2 (walk k) hb).elim
            have h0 : col v₀ (walk 1) = some β := hstep 0 (by omega)
            have hk_eq : col v₀ (walk k) = some β := by
              change v₀ = walk (k + 1) at heq; rw [heq, ← hck]; exact hback k (by omega)
            have hw1k : walk 1 = walk k := hp.2.2 v₀ _ _ β h0 hk_eq
            by_cases hk1 : k = 1
            · subst hk1; simp [stepCol] at hck; exact hne hck
            · by_cases hk0 : k = 0
              · subst hk0; exact hcol_ne _ _ _ (hstep 0 (by omega)) heq
              · exact ih (by omega) 1 (by omega) hw1k
          · -- i >= 1: walk i = walk (k + 1)
            have hci : stepCol (i - 1) = stepCol k ∨ stepCol (i - 1) ≠ stepCol k := em _
            rcases hci with hsame | hdiff
            · have h1 := hback (i - 1) (by omega)
              rw [show i - 1 + 1 = i by omega] at h1
              have h2 := hback k (by omega)
              rw [← heq, ← hsame] at h2
              have hw_eq : walk (i - 1) = walk k := hp.2.2 (walk i) _ _ _ h1 h2
              exact ih (by omega) (i - 1) (by omega) hw_eq
            · -- Different parities: stepCol i = stepCol k!
              have hsame2 : stepCol i = stepCol k := by
                dsimp only [stepCol] at hdiff ⊢
                by_cases h1 : (i - 1) % 2 = 0 <;> by_cases h2 : k % 2 = 0
                · rw [if_pos h1, if_pos h2] at hdiff; exact (hdiff rfl).elim
                · rw [if_neg (by omega), if_neg h2]
                · rw [if_pos (by omega), if_pos h2]
                · rw [if_neg h1, if_neg h2] at hdiff; exact (hdiff rfl).elim
              have h1 := hstep i (by omega)
              have h2 := hback k (by omega)
              rw [← heq, ← hsame2] at h2
              have hw_eq : walk (i + 1) = walk k := hp.2.2 (walk i) _ _ _ h1 h2
              by_cases hlt : i + 1 < k
              · exact ih (by omega) (i + 1) hlt hw_eq
              · by_cases hki : k = i
                · rw [hki] at heq; exact hcol_ne _ _ _ (hstep i (by omega)) heq
                · have heqk : k = i + 1 := by omega
                  subst heqk; dsimp only [stepCol] at hsame2
                  by_cases hi2 : i % 2 = 0
                  · rw [if_pos hi2, if_neg (by omega)] at hsame2; exact hne hsame2.symm
                  · rw [if_neg hi2, if_pos (by omega)] at hsame2; exact hne hsame2
    have hcard : ((Finset.range 14).image walk).card = 14 := by
      rw [Finset.card_image_of_injOn (fun a ha b hb h => by
        have ha' : a ≤ 13 := by have := Finset.mem_range.mp ha; omega
        have hb' : b ≤ 13 := by have := Finset.mem_range.mp hb; omega
        by_contra hne_ab; rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hlt
        exact hinj b hb' a hlt h; exact hinj a ha' b hlt h.symm), Finset.card_range]
    have hle13 : ((Finset.range 14).image walk).card ≤ 13 := by
      have := Finset.card_le_univ ((Finset.range 14).image walk); simpa using this
    omega
  -- Pick minimal m where walk stops!
  let stopSet := (Finset.range 14).filter fun m => ∀ u, col (walk m) u ≠ some (stepCol m)
  have hne_stop : stopSet.Nonempty := by
    obtain ⟨m, hm13, hm⟩ := hex_stop
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
  set m := stopSet.min' hne_stop
  have hm_mem : m ∈ stopSet := Finset.min'_mem stopSet hne_stop
  have hm_stop : ∀ u, col (walk m) u ≠ some (stepCol m) := (Finset.mem_filter.mp hm_mem).2
  have hlt_go : ∀ k < m, col (walk k) (walk (k + 1)) = some (stepCol k) := fun k hk => by
    have hnot : k ∉ stopSet := fun h => by have := Finset.min'_le stopSet k h; omega
    have hk14 : k < 14 := lt_trans hk (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hex : ∃ u, col (walk k) u = some (stepCol k) := by
      by_contra hno; push Not at hno
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk14, hno⟩)
    change col (walk k) (nextV (walk k) (stepCol k)) = some (stepCol k)
    dsimp only [nextV]; rw [dif_pos hex]; exact Classical.choose_spec hex
  -- The set S = {walk k | k <= m} is closed under KAdj!
  have hclosed : ∀ k ≤ m, ∀ u, KAdj col α β (walk k) u → ∃ j ≤ m, walk j = u := fun k hk u hadj => by
    rcases hadj with hα | hβ
    · by_cases hk0 : k = 0
      · subst hk0; exact ((Finset.mem_filter.mp hα0).2 u hα).elim
      · by_cases hodd : (k - 1) % 2 = 1
        · have hprev : col (walk k) (walk (k - 1)) = some α := by
            have := (hp.1 _ _).trans (hlt_go (k - 1) (by omega))
            rw [show k - 1 + 1 = k by omega] at this
            simpa [stepCol, show (k - 1) % 2 ≠ 0 by omega] using this
          exact ⟨k - 1, by omega, hp.2.2 _ _ _ α hprev hα⟩
        · have hke : k % 2 = 1 := by omega
          have hltm : k < m := by
            by_contra hge
            have heqm : k = m := by omega
            rw [heqm] at hα
            exact hm_stop u (by simpa [stepCol, show m % 2 ≠ 0 by omega] using hα)
          have hnxt : col (walk k) (walk (k + 1)) = some α := by
            simpa [stepCol, show k % 2 ≠ 0 by omega] using hlt_go k hltm
          exact ⟨k + 1, by omega, hp.2.2 _ _ _ α hnxt hα⟩
    · by_cases hev : k % 2 = 0
      · have hltm : k < m := by
          by_contra hge
          have heqm : k = m := by omega
          rw [heqm] at hβ
          exact hm_stop u (by simpa [stepCol, show m % 2 = 0 by omega] using hβ)
        have hnxt : col (walk k) (walk (k + 1)) = some β := by simpa [stepCol, hev] using hlt_go k hltm
        exact ⟨k + 1, by omega, hp.2.2 _ _ _ β hnxt hβ⟩
      · have hkpos : 1 ≤ k := by omega
        have hprev : col (walk k) (walk (k - 1)) = some β := by
          have := (hp.1 _ _).trans (hlt_go (k - 1) (by omega))
          rw [show k - 1 + 1 = k by omega] at this
          simpa [stepCol, show (k - 1) % 2 = 0 by omega] using this
        exact ⟨k - 1, by omega, hp.2.2 _ _ _ β hprev hβ⟩
  have hreach_in : ∀ w, KReach col α β v₀ w → ∃ k ≤ m, walk k = w := fun w hr => by
    induction hr with
    | refl => exact ⟨0, Nat.zero_le _, rfl⟩
    | tail _ hstep ih => obtain ⟨k, hk, rfl⟩ := ih; exact hclosed k hk _ hstep
  -- Every internal vertex walk k (0 < k < m) has BOTH α and β present!
  have hnot_mid : ∀ k, 0 < k → k < m → ¬ (α ∈ miss7 col (walk k) ∨ β ∈ miss7 col (walk k)) := fun k hk0 hkm hmiss => by
    have h1 := hlt_go k hkm
    have h2 := (hp.1 _ _).trans (hlt_go (k - 1) (by omega))
    rw [show k - 1 + 1 = k by omega] at h2
    dsimp only [stepCol] at h1 h2
    rcases hmiss with hαm | hβm
    · by_cases hev : k % 2 = 0
      · rw [if_neg (by omega)] at h2; exact (Finset.mem_filter.mp hαm).2 _ h2
      · rw [if_neg hev] at h1; exact (Finset.mem_filter.mp hαm).2 _ h1
    · by_cases hev : k % 2 = 0
      · rw [if_pos hev] at h1; exact (Finset.mem_filter.mp hβm).2 _ h1
      · rw [if_pos (by omega)] at h2; exact (Finset.mem_filter.mp hβm).2 _ h2
  obtain ⟨k1, hk1, rfl⟩ := hreach_in w₁ hr1
  obtain ⟨k2, hk2, rfl⟩ := hreach_in w₂ hr2
  have hk1_m : k1 = m := by
    by_contra hne1
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk0 : k1 = 0 := by omega
      exact hw1_ne (by rw [hk0]; rfl)
    exact hnot_mid k1 hk1_pos (by omega) hm1
  have hk2_m : k2 = m := by
    by_contra hne2
    have hk2_pos : 0 < k2 := by
      by_contra h0
      have hk0 : k2 = 0 := by omega
      exact hw2_ne (by rw [hk0]; rfl)
    exact hnot_mid k2 hk2_pos (by omega) hm2
  rw [hk1_m, hk2_m]

private inductive Fan7 (col : Fin 13 → Fin 13 → Option (Fin 7)) (x y : Fin 13) : List (Fin 13) → Prop
  | base : Fan7 col x y [y]
  | snoc {L : List (Fin 13)} {w w' : Fin 13} {c : Fin 7} :
      Fan7 col x y L → L.getLast? = some w → w' ∉ L → w' ≠ x →
      col x w' = some c → c ∈ miss7 col w → Fan7 col x y (L ++ [w'])

private lemma fan7_mem_H {H : Finset (Finset (Fin 13))} {x y : Fin 13} (hxy : x ≠ y)
    (hxyH : ({x, y} : Finset (Fin 13)) ∈ H)
    {col : Fin 13 → Fin 13 → Option (Fin 7)} (hp : IsPropCol7 (H.erase {x, y}) col)
    {L : List (Fin 13)} (hF : Fan7 col x y L) :
    ∀ w ∈ L, w ≠ x ∧ ({x, w} : Finset (Fin 13)) ∈ H ∧ (w ≠ y → (col x w).isSome) := by
  induction hF with
  | base =>
      intro w hw; simp at hw; subst hw; exact ⟨hxy.symm, hxyH, fun h => (h rfl).elim⟩
  | @snoc L w w' c _ _ _ hw'x hcol _ ih =>
      intro z hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hzL | rfl
      · exact ih z hzL
      · exact ⟨hw'x, Finset.mem_of_mem_erase ((hp.2.1 x z).mp (by simp [hcol])), fun _ => by simp [hcol]⟩

private lemma fan7_prefix_to {col : Fin 13 → Fin 13 → Option (Fin 7)} {x y : Fin 13}
    {L : List (Fin 13)} (hF : Fan7 col x y L) {u : Fin 13} (hu : u ∈ L) :
    ∃ L', Fan7 col x y L' ∧ L'.getLast? = some u ∧ (∀ z ∈ L', z ∈ L) := by
  induction hF with
  | base => simp at hu; rw [hu]; exact ⟨[y], Fan7.base, rfl, fun _ h => h⟩
  | @snoc L w w' c hF' hlast hnot hx hcol hmiss ih =>
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with huL | rfl
      · obtain ⟨L', h1, h2, h3⟩ := ih huL
        exact ⟨L', h1, h2, fun z hz => List.mem_append_left _ (h3 z hz)⟩
      · exact ⟨L ++ [u], Fan7.snoc hF' hlast hnot hx hcol hmiss, by simp, fun _ h => h⟩

private lemma fan7_extend {H : Finset (Finset (Fin 13))} (hH2 : ∀ e ∈ H, e.card = 2)
    {x y : Fin 13} (hxy : x ≠ y) (hxyH : ({x, y} : Finset (Fin 13)) ∈ H)
    {col : Fin 13 → Fin 13 → Option (Fin 7)} (hp : IsPropCol7 (H.erase {x, y}) col)
    {L : List (Fin 13)} (hF : Fan7 col x y L) {w : Fin 13} (hlast : L.getLast? = some w)
    {c : Fin 7} (hcx : c ∈ miss7 col x) (hcw : c ∈ miss7 col w) :
    ∃ col' : Fin 13 → Fin 13 → Option (Fin 7), IsPropCol7 H col' := by
  suffices hgen : ∀ n (L : List (Fin 13)), L.length = n →
      ∀ (col : Fin 13 → Fin 13 → Option (Fin 7)), IsPropCol7 (H.erase {x, y}) col →
      Fan7 col x y L → ∀ (w : Fin 13), L.getLast? = some w →
      ∀ (c : Fin 7), c ∈ miss7 col x → c ∈ miss7 col w →
      ∃ col' : Fin 13 → Fin 13 → Option (Fin 7), IsPropCol7 H col' from
    hgen L.length L rfl col hp hF w hlast c hcx hcw
  intro n; induction n with
  | zero =>
      intro L hlen _ _ hF _ _ _ _ _
      cases hF <;> simp at hlen
  | succ n ih =>
      intro L hlen col hp hF w hlast c hcx hcw
      cases hF with
      | base =>
          simp at hlast; subst hlast
          let col' : Fin 13 → Fin 13 → Option (Fin 7) := fun a b =>
            if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then some c else col a b
          refine ⟨col', fun a b => ?_, fun a b => ?_, fun a b₁ b₂ d h1 h2 => ?_⟩
          · dsimp only [col']; split_ifs with h1 h2 h2
            · rfl
            · exfalso; exact h2 (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
            · exfalso; exact h1 (by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
            · exact hp.1 a b
          · dsimp only [col']; split_ifs with h1
            · simp only [Option.isSome_some, true_iff]
              rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxyH; rwa [Finset.pair_comm]
            · rw [hp.2.1 a b, Finset.mem_erase]
              refine ⟨And.right, fun hab => ⟨?_, hab⟩⟩
              intro heq; apply h1
              have h1m : a ∈ ({x, y} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_self _ _
              have h2m : b ∈ ({x, y} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hab_ne : a ≠ b := fun h => by
                have := hH2 _ hab; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
              rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl <;> first | exact (hab_ne rfl).elim | tauto
          · dsimp only [col'] at h1 h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
            · rcases hc1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hc2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
              · rw [hb1, hb2]
              · exact (hxy (ha1.symm.trans ha2)).elim
              · exact (hxy (ha2.symm.trans ha1)).elim
              · rw [hb1, hb2]
            · cases h1; rcases hc1 with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · rw [ha1] at h2; exact ((Finset.mem_filter.mp hcx).2 b₂ h2).elim
              · rw [ha1] at h2; exact ((Finset.mem_filter.mp hcw).2 b₂ h2).elim
            · cases h2; rcases hc2 with ⟨ha2, _⟩ | ⟨ha2, _⟩
              · rw [ha2] at h1; exact ((Finset.mem_filter.mp hcx).2 b₁ h1).elim
              · rw [ha2] at h1; exact ((Finset.mem_filter.mp hcw).2 b₁ h1).elim
            · exact hp.2.2 a b₁ b₂ d h1 h2
      | @snoc L u w' d hF' hlast' hnot hw'x hcol_d hd_miss =>
          have hlen' : L.length = n := by simp at hlen; omega
          simp at hlast; subst hlast
          have hd_ne_c : d ≠ c := fun h => (Finset.mem_filter.mp hcx).2 w' (h ▸ hcol_d)
          let col1 : Fin 13 → Fin 13 → Option (Fin 7) := fun a b =>
            if (a = x ∧ b = w') ∨ (a = w' ∧ b = x) then some c else col a b
          have hp1 : IsPropCol7 (H.erase {x, y}) col1 := by
            refine ⟨fun a b => ?_, fun a b => ?_, fun a b₁ b₂ e h1 h2 => ?_⟩
            · dsimp only [col1]; split_ifs with h1 h2 h2
              · rfl
              · exfalso; exact h2 (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
              · exfalso; exact h1 (by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
              · exact hp.1 a b
            · dsimp only [col1]; split_ifs with h1
              · simp only [Option.isSome_some, true_iff]
                have hxw : ({x, w'} : Finset (Fin 13)) ∈ H.erase {x, y} := (hp.2.1 x w').mp (by simp [hcol_d])
                rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · rw [ha, hb]; exact hxw
                · rw [ha, hb]; exact Finset.pair_comm x w' ▸ hxw
              · exact hp.2.1 a b
            · dsimp only [col1] at h1 h2; split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
              · rcases hc1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hc2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
                · rw [hb1, hb2]
                · exact (hw'x (ha2.symm.trans ha1)).elim
                · exact (hw'x (ha1.symm.trans ha2)).elim
                · rw [hb1, hb2]
              · cases h1; rcases hc1 with ⟨ha1, _⟩ | ⟨ha1, _⟩
                · rw [ha1] at h2; exact ((Finset.mem_filter.mp hcx).2 b₂ h2).elim
                · rw [ha1] at h2; exact ((Finset.mem_filter.mp hcw).2 b₂ h2).elim
              · cases h2; rcases hc2 with ⟨ha2, _⟩ | ⟨ha2, _⟩
                · rw [ha2] at h1; exact ((Finset.mem_filter.mp hcx).2 b₁ h1).elim
                · rw [ha2] at h1; exact ((Finset.mem_filter.mp hcw).2 b₁ h1).elim
              · exact hp.2.2 a b₁ b₂ e h1 h2
          have hF1 : Fan7 col1 x y L := by
            have hpres : ∀ M, Fan7 col x y M → (∀ z ∈ M, z ≠ w') → Fan7 col1 x y M := by
              intro M hFM; induction hFM with
              | base => intro _; exact Fan7.base
              | @snoc M v v' e hM hMl hMn hv'x hce he_m ihM =>
                  intro hneM
                  have hv'_ne : v' ≠ w' := hneM v' (by simp)
                  have hv_ne : v ≠ w' := hneM v (List.mem_append_left _ (List.mem_of_getLast? hMl))
                  have he_ne_c : e ≠ c := fun h => (Finset.mem_filter.mp hcx).2 v' (h ▸ hce)
                  refine Fan7.snoc (c := e) (ihM fun z hz => hneM z (List.mem_append_left _ hz)) hMl hMn hv'x ?_ ?_
                  · dsimp only [col1]; rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hv'_ne h; exact hw'x h.symm)]; exact hce
                  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
                    dsimp only [col1] at hz; split_ifs at hz with h1
                    · exact he_ne_c (Option.some.inj hz.symm)
                    · exact (Finset.mem_filter.mp he_m).2 z hz
            exact hpres L hF' (fun z hz hzw => hnot (hzw ▸ hz))
          have hdx1 : d ∈ miss7 col1 x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
            dsimp only [col1] at hz; split_ifs at hz with h1
            · exact hd_ne_c (Option.some.inj hz.symm)
            · have hzw' : z = w' := hp.2.2 x z w' d hz hcol_d
              exact h1 (Or.inl ⟨rfl, hzw'⟩)⟩
          have hdu1 : d ∈ miss7 col1 u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by
            dsimp only [col1] at hz; split_ifs at hz with h1
            · exact hd_ne_c (Option.some.inj hz.symm)
            · exact (Finset.mem_filter.mp hd_miss).2 z hz⟩
          exact ih L hlen' col1 hp1 hF1 u hlast' d hdx1 hdu1

private lemma fan7_preserved_swap_x {E : Finset (Finset (Fin 13))} {col : Fin 13 → Fin 13 → Option (Fin 7)}
    (hp : IsPropCol7 E col) {x y : Fin 13} {α c : Fin 7} (hαc : α ≠ c) (hαx : α ∈ miss7 col x)
    {L : List (Fin 13)} (hF : Fan7 col x y L) (hno_c : ∀ u ∈ L, col x u ≠ some c) :
    Fan7 (kSwap col α c x) x y L := by
  induction hF with
  | base => exact Fan7.base
  | @snoc L u u' d hF' hlast hnot hu'x hcol_d hd_miss ih =>
      have hu'_in : u' ∈ L ++ [u'] := by simp
      have hd_ne_c : d ≠ c := fun h => hno_c u' hu'_in (h ▸ hcol_d)
      have hd_ne_α : d ≠ α := fun h => (Finset.mem_filter.mp hαx).2 u' (h ▸ hcol_d)
      refine Fan7.snoc (c := d) (ih fun z hz => hno_c z (List.mem_append_left _ hz)) hlast hnot hu'x ?_ ?_
      · have hrx : KReach col α c x x := Relation.ReflTransGen.refl
        dsimp only [kSwap]; rw [if_pos hrx,
          if_neg (by rw [hcol_d]; exact Option.some_injective _ |>.ne hd_ne_α),
          if_neg (by rw [hcol_d]; exact Option.some_injective _ |>.ne hd_ne_c)]; exact hcol_d
      · by_cases hr : KReach col α c x u
        · exact ((miss7_kSwap_inside hαc hr).2.2 d hd_ne_α hd_ne_c).mpr hd_miss
        · rw [miss7_kSwap_outside hr]; exact hd_miss

private lemma fan7_preserved_swap_outside {E : Finset (Finset (Fin 13))} {col : Fin 13 → Fin 13 → Option (Fin 7)}
    (hp : IsPropCol7 E col) {x y v₀ : Fin 13} {α c : Fin 7} (hαc : α ≠ c) (hαx : α ∈ miss7 col x)
    (hx_out : ¬ KReach col α c v₀ x)
    {L : List (Fin 13)} (hF : Fan7 col x y L)
    (hpred_out : ∀ u u', u ∈ L → u' ∈ L → col x u' = some c → c ∈ miss7 col u →
      (∃ M, Fan7 col x y M ∧ M.getLast? = some u ∧ u' ∉ M) → ¬ KReach col α c v₀ u) :
    Fan7 (kSwap col α c v₀) x y L := by
  induction hF with
  | base => exact Fan7.base
  | @snoc L u u' d hF' hlast hnot hu'x hcol_d hd_miss ih =>
      have hF_ih : Fan7 (kSwap col α c v₀) x y L :=
        ih fun a b ha hb hc hm hex => hpred_out a b (List.mem_append_left _ ha) (List.mem_append_left _ hb) hc hm hex
      have hcol1 : kSwap col α c v₀ x u' = some d := by dsimp only [kSwap]; rw [if_neg hx_out]; exact hcol_d
      have hd_ne_α : d ≠ α := fun h => (Finset.mem_filter.mp hαx).2 u' (h ▸ hcol_d)
      refine Fan7.snoc hF_ih hlast hnot hu'x hcol1 ?_
      by_cases hdc : d = c
      · subst hdc
        have hu_out : ¬ KReach col α d v₀ u :=
          hpred_out u u' (List.mem_append_left _ (List.mem_of_getLast? hlast)) (by simp) hcol_d hd_miss ⟨L, hF', hlast, hnot⟩
        rw [miss7_kSwap_outside hu_out]; exact hd_miss
      · by_cases hr : KReach col α c v₀ u
        · exact ((miss7_kSwap_inside hαc hr).2.2 d hd_ne_α hdc).mpr hd_miss
        · rw [miss7_kSwap_outside hr]; exact hd_miss

/-- **Vizing's Adjacency Lemma (VAL) for simple graphs with `Delta <= 7`**:
If `H` is not 7-edge-colorable, `{x, y} ∈ H`, and `H.erase {x, y}` is 7-edge-colorable,
then `x` has at least `8 - deg_H(y)` neighbors `z != y` in `H` with `deg_H(z) = 7`. -/
private theorem vizing_adjacency_lemma {H : Finset (Finset (Fin 13))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hdeg7 : ∀ v : Fin 13, (H.filter fun e => v ∈ e).card ≤ 7)
    (hno7 : ¬ ∃ col : Fin 13 → Fin 13 → Option (Fin 7), IsPropCol7 H col)
    {x y : Fin 13} (hxy : x ≠ y) (hxyH : ({x, y} : Finset (Fin 13)) ∈ H)
    {col : Fin 13 → Fin 13 → Option (Fin 7)} (hp : IsPropCol7 (H.erase {x, y}) col) :
    8 - (H.filter fun e => y ∈ e).card ≤
      (Finset.univ.filter fun z : Fin 13 =>
        z ≠ y ∧ ({x, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7).card := by
  have hE2 : ∀ e ∈ H.erase {x, y}, e.card = 2 := fun e he => hH2 e (Finset.mem_of_mem_erase he)
  have hdegE_x : ((H.erase {x, y}).filter fun e => x ∈ e).card + 1 = (H.filter fun e => x ∈ e).card := by
    have h1 : (H.filter fun e => x ∈ e).erase {x, y} = (H.erase {x, y}).filter fun e => x ∈ e := by
      ext e; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    have hmem : ({x, y} : Finset (Fin 13)) ∈ H.filter (fun e => x ∈ e) :=
      Finset.mem_filter.mpr ⟨hxyH, Finset.mem_insert_self _ _⟩
    rw [← h1, Finset.card_erase_of_mem hmem]
    have : 0 < (H.filter fun e => x ∈ e).card := Finset.card_pos.mpr ⟨{x, y}, hmem⟩
    omega
  have hdegE_y : ((H.erase {x, y}).filter fun e => y ∈ e).card + 1 = (H.filter fun e => y ∈ e).card := by
    have h1 : (H.filter fun e => y ∈ e).erase {x, y} = (H.erase {x, y}).filter fun e => y ∈ e := by
      ext e; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    have hmem : ({x, y} : Finset (Fin 13)) ∈ H.filter (fun e => y ∈ e) :=
      Finset.mem_filter.mpr ⟨hxyH, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    rw [← h1, Finset.card_erase_of_mem hmem]
    have : 0 < (H.filter fun e => y ∈ e).card := Finset.card_pos.mpr ⟨{x, y}, hmem⟩
    omega
  have hmx_pos : 0 < (miss7 col x).card := by
    have := card_miss7_add_deg hE2 hp x; have := hdeg7 x; omega
  obtain ⟨α, hαx⟩ := Finset.card_pos.mp hmx_pos
  set W : Finset (Fin 13) := Finset.univ.filter fun w => ∃ L, Fan7 col x y L ∧ L.getLast? = some w
  have hyW : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [y], Fan7.base, rfl⟩
  have hW_props : ∀ w ∈ W, w ≠ x ∧ ({x, w} : Finset (Fin 13)) ∈ H ∧ (w ≠ y → (col x w).isSome) := fun w hw => by
    obtain ⟨L, hF, hlast⟩ := (Finset.mem_filter.mp hw).2
    exact fan7_mem_H hxy hxyH hp hF w (List.mem_of_getLast? hlast)
  have hdisj_miss : ∀ w ∈ W, ∀ c ∈ miss7 col w, c ∉ miss7 col x := fun w hw c hcw hcx => by
    obtain ⟨L, hF, hlast⟩ := (Finset.mem_filter.mp hw).2
    exact hno7 (fan7_extend hH2 hxy hxyH hp hF hlast hcx hcw)
  let edgeCol : Fin 13 → Fin 7 := fun w =>
    if h : ∃ c, col x w = some c then Classical.choose h else α
  have hedgeCol_spec : ∀ w ∈ W.erase y, col x w = some (edgeCol w) := fun w hw => by
    obtain ⟨hwy, hwW⟩ := Finset.mem_erase.mp hw
    have hex : ∃ c, col x w = some c := Option.isSome_iff_exists.mp ((hW_props w hwW).2.2 hwy)
    dsimp only [edgeCol]; rw [dif_pos hex]; exact Classical.choose_spec hex
  set CF : Finset (Fin 7) := (W.erase y).image edgeCol
  have hedgeCol_inj : Set.InjOn edgeCol (W.erase y : Set (Fin 13)) := fun w₁ h1 w₂ h2 heq =>
    hp.2.2 x w₁ w₂ (edgeCol w₂) (heq ▸ hedgeCol_spec w₁ h1) (hedgeCol_spec w₂ h2)
  have hCF_card : CF.card = (W.erase y).card := Finset.card_image_of_injOn hedgeCol_inj
  have hmiss_sub : ∀ w ∈ W, miss7 col w ⊆ CF := fun w hw c hcw => by
    have hnotx := hdisj_miss w hw c hcw
    simp only [miss7, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnotx
    obtain ⟨w', hw'c⟩ := hnotx
    have hw'x : w' ≠ x := fun h => by
      have := hE2 _ ((hp.2.1 x w').mp (by simp [hw'c])); rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    have hw'y : w' ≠ y := fun h => by
      have := (hp.2.1 x w').mp (by simp [hw'c]); rw [h] at this; exact (Finset.mem_erase.mp this).1 rfl
    have hw'W : w' ∈ W := by
      obtain ⟨L, hF, hlast⟩ := (Finset.mem_filter.mp hw).2
      by_cases hm : w' ∈ L
      · obtain ⟨L', hF', hlast', _⟩ := fan7_prefix_to hF hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L', hF', hlast'⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L ++ [w'], Fan7.snoc hF hlast hm hw'x hw'c hcw, by simp⟩
    have hw'e : w' ∈ W.erase y := Finset.mem_erase.mpr ⟨hw'y, hw'W⟩
    exact Finset.mem_image.mpr ⟨w', hw'e, Option.some.inj ((hedgeCol_spec w' hw'e).symm.trans hw'c)⟩
  -- For every c ∈ CF, at most 1 vertex w ∈ W misses c!
  have hWc_le1 : ∀ c ∈ CF, (W.filter fun w => c ∈ miss7 col w).card ≤ 1 := fun c hcCF => by
    obtain ⟨wc, hwc_er, rfl⟩ := Finset.mem_image.mp hcCF
    set c := edgeCol wc
    have hwc_col : col x wc = some c := hedgeCol_spec wc hwc_er
    have hα_ne_c : α ≠ c := fun h => (Finset.mem_filter.mp hαx).2 wc (h ▸ hwc_col)
    have hStepA : ∀ w ∈ W, c ∈ miss7 col w →
        (∃ L, Fan7 col x y L ∧ L.getLast? = some w ∧ wc ∉ L) → KReach col α c x w := by
      intro w hw hcw ⟨L, hF, hlast, hnowc⟩
      by_contra hw_out
      have hno_c : ∀ u ∈ L, col x u ≠ some c := fun u hu hcu =>
        hnowc ((hp.2.2 x u wc c hcu hwc_col) ▸ hu)
      let col1 := kSwap col α c x
      have hp1 : IsPropCol7 (H.erase {x, y}) col1 := isPropCol7_kSwap hp α c x
      have hF1 : Fan7 col1 x y L := fan7_preserved_swap_x hp hα_ne_c hαx hF hno_c
      have hcx1 : c ∈ miss7 col1 x := (miss7_kSwap_inside hα_ne_c Relation.ReflTransGen.refl).2.1.mpr hαx
      have hcw1 : c ∈ miss7 col1 w := by rw [miss7_kSwap_outside hw_out]; exact hcw
      exact hno7 (fan7_extend hH2 hxy hxyH hp1 hF1 hlast hcx1 hcw1)
    have hStepB : ∀ w ∈ W, c ∈ miss7 col w → KReach col α c x w := fun w hw hcw => by
      obtain ⟨L, hF, hlast⟩ := (Finset.mem_filter.mp hw).2
      by_cases hmem : wc ∈ L
      · by_contra hw_out
        have hx_out : ¬ KReach col α c w x := fun h => hw_out (kReach_symm hp h)
        let col1 := kSwap col α c w
        have hp1 : IsPropCol7 (H.erase {x, y}) col1 := isPropCol7_kSwap hp α c w
        have hF1 : Fan7 col1 x y L := by
          apply fan7_preserved_swap_outside hp hα_ne_c hαx hx_out hF
          intro u u' _ _ hu'c hcu ⟨M, hFM, hMlast, hu'notM⟩ hu_in_w
          have hu'_eq : u' = wc := hp.2.2 x u' wc c hu'c hwc_col
          subst hu'_eq
          have huW : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M, hFM, hMlast⟩
          exact hw_out (Relation.ReflTransGen.trans (hStepA u huW hcu ⟨M, hFM, hMlast, hu'notM⟩) (kReach_symm hp hu_in_w))
        have hαx1 : α ∈ miss7 col1 x := by rw [miss7_kSwap_outside hx_out]; exact hαx
        have hαw1 : α ∈ miss7 col1 w := (miss7_kSwap_inside hα_ne_c Relation.ReflTransGen.refl).1.mpr hcw
        exact hno7 (fan7_extend hH2 hxy hxyH hp1 hF1 hlast hαx1 hαw1)
      · exact hStepA w hw hcw ⟨L, hF, hlast, hmem⟩
    refine Finset.card_le_one.mpr fun w₁ h1 w₂ h2 => ?_
    obtain ⟨hw1W, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hw2W, hc2⟩ := Finset.mem_filter.mp h2
    exact kComp_unique_other_leaf hE2 hp hα_ne_c hαx
      (hStepB w₁ hw1W hc1) (hStepB w₂ hw2W hc2) (hW_props w₁ hw1W).1 (hW_props w₂ hw2W).1
      (Or.inr hc1) (Or.inr hc2)
  -- Double count ∑ w ∈ W, |miss7 col w| <= |CF| = |W.erase y|!
  have hsum_le : ∑ w ∈ W, (miss7 col w).card ≤ (W.erase y).card := by
    calc ∑ w ∈ W, (miss7 col w).card
        = ∑ w ∈ W, ∑ c ∈ CF, (if c ∈ miss7 col w then 1 else 0) := Finset.sum_congr rfl fun w hw => by
            rw [← Finset.card_filter, show CF.filter (fun c => c ∈ miss7 col w) = miss7 col w by
              ext c; exact ⟨fun hc => (Finset.mem_filter.mp hc).2, fun hc => Finset.mem_filter.mpr ⟨hmiss_sub w hw hc, hc⟩⟩]
      _ = ∑ c ∈ CF, ∑ w ∈ W, (if c ∈ miss7 col w then 1 else 0) := Finset.sum_comm
      _ = ∑ c ∈ CF, (W.filter fun w => c ∈ miss7 col w).card := Finset.sum_congr rfl fun c _ => by rw [← Finset.card_filter]
      _ ≤ ∑ _c ∈ CF, 1 := Finset.sum_le_sum hWc_le1
      _ = (W.erase y).card := by simp [hCF_card]
  rw [← Finset.add_sum_erase _ _ hyW] at hsum_le
  set Z := (W.erase y).filter fun w => (miss7 col w).card = 0
  have hpos_sum : ((W.erase y) \ Z).card ≤ ∑ w ∈ W.erase y, (miss7 col w).card := by
    calc ((W.erase y) \ Z).card = ∑ _w ∈ (W.erase y) \ Z, 1 := by simp
      _ ≤ ∑ w ∈ (W.erase y) \ Z, (miss7 col w).card := Finset.sum_le_sum fun w hw => by
            have hne0 : (miss7 col w).card ≠ 0 := fun h0 =>
              (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h0⟩)
            omega
      _ ≤ ∑ w ∈ W.erase y, (miss7 col w).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hZ_split : ((W.erase y) \ Z).card + Z.card = (W.erase y).card := by
    have hZsub : Z ⊆ W.erase y := Finset.filter_subset _ _
    rw [card_sdiff_sub hZsub]
    have := Finset.card_le_card hZsub; omega
  have hmy : (miss7 col y).card = 8 - (H.filter fun e => y ∈ e).card := by
    have := card_miss7_add_deg hE2 hp y; omega
  have hZ_sub : Z ⊆ Finset.univ.filter fun z : Fin 13 =>
      z ≠ y ∧ ({x, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7 := by
    intro z hz
    obtain ⟨hzer, hm0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzy, hzW⟩ := Finset.mem_erase.mp hzer
    have hzx := (hW_props z hzW).1
    have hxzH := (hW_props z hzW).2.1
    have hdegEz : ((H.erase {x, y}).filter fun e => z ∈ e).card = (H.filter fun e => z ∈ e).card := by
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨?_, h1⟩, h2⟩⟩
      rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      exact h2.elim hzx hzy
    have hdeg7z : (H.filter fun e => z ∈ e).card = 7 := by
      have := card_miss7_add_deg hE2 hp z; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy, hxzH, hdeg7z⟩
  have hleZ := Finset.card_le_card hZ_sub; omega

/- ============================================================================
   SECTION 4: UNIVERSAL COLORING THEOREM `color_of_delta7_H_le_1`
   ============================================================================ -/

private lemma color_of_IsPropCol7 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N)
    (col7 : Fin 13 → Fin 13 → Option (Fin 7)) (hp7 : IsPropCol7 (remEdges L N) col7) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  let col : L → Fin 13 := fun e =>
    if h3 : 3 ≤ e.1.card then
      ⟨(c3 ⟨e.1, Finset.mem_filter.mpr ⟨e.2, h3⟩⟩).1, by omega⟩
    else if hN : ∃ c : Fin 6, e.1 ∈ N c then
      ⟨(Classical.choose hN).1, by omega⟩
    else
      have he2 : e.1.card = 2 := by have := hsize e.1 e.2; omega
      have heR : e.1 ∈ remEdges L N := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨e.2, he2⟩, by
        intro hm; obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hN ⟨c, hc⟩⟩
      let ab := Classical.choose (Finset.card_eq_two.mp he2)
      let b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp he2))
      have hspec := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp he2))
      have hsome : (col7 ab b).isSome := (hp7.2.1 ab b).mpr (hspec.2 ▸ heR)
      ⟨6 + (Option.get _ hsome).1, by omega⟩
  refine ⟨col, fun A B hAB hint heq => ?_⟩
  have hval := congrArg Fin.val heq
  dsimp only [col] at hval
  by_cases hA3 : 3 ≤ A.1.card <;> by_cases hB3 : 3 ≤ B.1.card
  · rw [dif_pos hA3, dif_pos hB3] at hval
    exact hc3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩
      (fun h => hAB (Subtype.ext (congrArg (fun x : ↑(L3 L) => x.1) h))) hint (Fin.ext hval)
  · rw [dif_pos hA3, dif_neg hB3] at hval
    split_ifs at hval with hBN
    · have hc_eq : c3 ⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩ = Classical.choose hBN := Fin.ext hval
      obtain ⟨v, hv⟩ := hint; obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
      have hvS : v ∈ supp L c3 (Classical.choose hBN) :=
        (mem_supp_iff L c3 _ v).mpr ⟨⟨A.1, Finset.mem_filter.mpr ⟨A.2, hA3⟩⟩, hvA, hc_eq⟩
      exact Finset.disjoint_left.mp (hC.2.2.1 _ B.1 (Classical.choose_spec hBN)) hvB hvS
    · dsimp only at hval; omega
  · rw [dif_neg hA3, dif_pos hB3] at hval
    split_ifs at hval with hAN
    · have hc_eq : Classical.choose hAN = c3 ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩ := Fin.ext hval
      obtain ⟨v, hv⟩ := hint; obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
      have hvS : v ∈ supp L c3 (Classical.choose hAN) :=
        (mem_supp_iff L c3 _ v).mpr ⟨⟨B.1, Finset.mem_filter.mpr ⟨B.2, hB3⟩⟩, hvB, hc_eq.symm⟩
      exact Finset.disjoint_left.mp (hC.2.2.1 _ A.1 (Classical.choose_spec hAN)) hvA hvS
    · dsimp only at hval; omega
  · rw [dif_neg hA3, dif_neg hB3] at hval
    split_ifs at hval with hAN hBN hBN
    · have hc_eq : Classical.choose hAN = Classical.choose hBN := Fin.ext hval
      have hAm : A.1 ∈ N (Classical.choose hAN) := Classical.choose_spec hAN
      have hBm : B.1 ∈ N (Classical.choose hAN) := hc_eq ▸ Classical.choose_spec hBN
      obtain ⟨v, hv⟩ := hint; obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
      exact Finset.disjoint_left.mp (hC.2.1 _ A.1 hAm B.1 hBm (fun h => hAB (Subtype.ext h))) hvA hvB
    · dsimp only at hval; omega
    · dsimp only at hval; omega
    · have hA2 : A.1.card = 2 := by have := hsize A.1 A.2; omega
      have hB2 : B.1.card = 2 := by have := hsize B.1 B.2; omega
      have hAR : A.1 ∈ remEdges L N := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨A.2, hA2⟩, fun hm => by
        obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hAN ⟨c, hc⟩⟩
      have hBR : B.1 ∈ remEdges L N := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨B.2, hB2⟩, fun hm => by
        obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm; exact hBN ⟨c, hc⟩⟩
      set a₁ := Classical.choose (Finset.card_eq_two.mp hA2)
      set a₂ := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hA2))
      have ha_sp := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hA2))
      set b₁ := Classical.choose (Finset.card_eq_two.mp hB2)
      set b₂ := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hB2))
      have hb_sp := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hB2))
      have hAsome : (col7 a₁ a₂).isSome := (hp7.2.1 a₁ a₂).mpr (ha_sp.2 ▸ hAR)
      have hBsome : (col7 b₁ b₂).isSome := (hp7.2.1 b₁ b₂).mpr (hb_sp.2 ▸ hBR)
      have hc_eq : Option.get _ hAsome = Option.get _ hBsome := by
        change 6 + (Option.get _ hAsome).1 = 6 + (Option.get _ hBsome).1 at hval
        exact Fin.ext (by omega)
      set γ := Option.get _ hAsome
      have hcolA : col7 a₁ a₂ = some γ := Option.some_get hAsome |>.symm
      have hcolB : col7 b₁ b₂ = some γ := hc_eq ▸ (Option.some_get hBsome |>.symm)
      obtain ⟨v, hv⟩ := hint; obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
      rw [ha_sp.2] at hvA; rw [hb_sp.2] at hvB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvA hvB
      have hEqAB : A.1 = B.1 := by
        rw [ha_sp.2, hb_sp.2]
        rcases hvA with hA | hA <;> rcases hvB with hB | hB
        · have heq1 : a₁ = b₁ := hA.symm.trans hB
          have h2 := hp7.2.2 a₁ a₂ b₂ γ hcolA (heq1 ▸ hcolB)
          exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 13))) heq1 h2
        · have heq1 : a₁ = b₂ := hA.symm.trans hB
          have h2 := hp7.2.2 a₁ a₂ b₁ γ hcolA (heq1 ▸ (hp7.1 _ _).trans hcolB)
          exact (congrArg₂ (fun x y => ({x, y} : Finset (Fin 13))) heq1 h2).trans (Finset.pair_comm _ _)
        · have heq1 : a₂ = b₁ := hA.symm.trans hB
          have h2 := hp7.2.2 a₂ a₁ b₂ γ ((hp7.1 _ _).trans hcolA) (heq1 ▸ hcolB)
          exact (Finset.pair_comm _ _).trans (congrArg₂ (fun x y => ({x, y} : Finset (Fin 13))) heq1 h2)
        · have heq1 : a₂ = b₂ := hA.symm.trans hB
          have h2 := hp7.2.2 a₂ a₁ b₁ γ ((hp7.1 _ _).trans hcolA) (heq1 ▸ (hp7.1 _ _).trans hcolB)
          exact congrArg₂ (fun x y => ({x, y} : Finset (Fin 13))) h2 heq1
      exact hAB (Subtype.ext hEqAB)

private lemma degR_sum_pair_le_of_no_aug3 (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13))) (hC : Compat L c3 N) (c : Fin 6)
    (hno1 : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) ∈ remEdges L N → Disjoint (freeCols L c3 N x) (freeCols L c3 N y))
    (hno3 : ∀ x z : Fin 13, x ≠ z → x ∈ unmC L c3 N c → z ∈ unmC L c3 N c →
      ∀ a b : Fin 13, ({a, b} : Finset (Fin 13)) ∈ N c →
        ¬ (({x, a} : Finset (Fin 13)) ∈ remEdges L N ∧ ({z, b} : Finset (Fin 13)) ∈ remEdges L N))
    {x z : Fin 13} (hxz : x ≠ z) (hx : x ∈ unmC L c3 N c) (hz : z ∈ unmC L c3 N c) :
    degR L N x + degR L N z + (unmC L c3 N c).card ≤ 13 + (supp L c3 c).card := by
  have hdeg_nbr : ∀ v : Fin 13, degR L N v = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ remEdges L N).card := fun v => by
    have hex : ∀ e ∈ (remEdges L N).filter fun e => v ∈ e, ∃ w, w ≠ v ∧ ({v, w} : Finset (Fin 13)) = e := fun e he => by
      obtain ⟨heR, hve⟩ := Finset.mem_filter.mp he
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, hab.symm, rfl⟩
      · exact ⟨a, hab, Finset.pair_comm _ _⟩
    refine Finset.card_bij (fun e he => Classical.choose (hex e he))
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hex e he)).2.symm ▸ (Finset.mem_filter.mp he).1⟩)
      (fun e₁ h1 e₂ h2 heq => by
        have hsp1 := Classical.choose_spec (hex e₁ h1)
        have hsp2 := Classical.choose_spec (hex e₂ h2)
        rw [← hsp1.2, ← hsp2.2, heq])
      (fun w hw => by
        have hwR : ({v, w} : Finset (Fin 13)) ∈ remEdges L N := (Finset.mem_filter.mp hw).2
        have hw2 : ({v, w} : Finset (Fin 13)).card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).2
        have hvw : w ≠ v := fun h => by rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hw2; omega
        have hmem : ({v, w} : Finset (Fin 13)) ∈ (remEdges L N).filter fun e => v ∈ e :=
          Finset.mem_filter.mpr ⟨hwR, Finset.mem_insert_self _ _⟩
        refine ⟨{v, w}, hmem, ?_⟩
        have hsp := Classical.choose_spec (hex {v, w} hmem)
        have hm : Classical.choose (hex {v, w} hmem) ∈ ({v, w} : Finset (Fin 13)) := by
          have h : Classical.choose (hex {v, w} hmem) ∈ ({v, Classical.choose (hex {v, w} hmem)} : Finset (Fin 13)) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rwa [hsp.2] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left hsp.1)
  rw [hdeg_nbr x, hdeg_nbr z]
  set VN := (N c).biUnion id
  -- Partition Finset.univ = supp c ⊔ unmC c ⊔ VN!
  have hpart_u : Finset.univ = supp L c3 c ∪ (unmC L c3 N c ∪ VN) := by
    ext v; simp only [Finset.mem_univ, true_iff, Finset.mem_union]
    by_cases h1 : v ∈ supp L c3 c
    · exact Or.inl h1
    · by_cases h2 : ∃ e ∈ N c, v ∈ e
      · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr h2))
      · refine Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩))
        simp only [usedCols, Finset.mem_filter, Finset.mem_univ, true_and, not_or]; exact ⟨h1, h2⟩
  have hdj1 : Disjoint (supp L c3 c) (unmC L c3 N c ∪ VN) :=
    Finset.disjoint_left.mpr fun v hv h2 => by
      rcases Finset.mem_union.mp h2 with hu | hvn
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩)
      · obtain ⟨e, heN, hve⟩ := Finset.mem_biUnion.mp hvn
        exact Finset.disjoint_left.mp (hC.2.2.1 c e heN) hve hv
  have hdj2 : Disjoint (unmC L c3 N c) VN :=
    Finset.disjoint_left.mpr fun v hu hvn => by
      obtain ⟨e, heN, hve⟩ := Finset.mem_biUnion.mp hvn
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e, heN, hve⟩⟩)
  have hcard13 : (supp L c3 c).card + (unmC L c3 N c).card + VN.card = 13 := by
    have h1 : (Finset.univ : Finset (Fin 13)).card = 13 := by decide
    rw [hpart_u, Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hdj2] at h1; omega
  have hpd_Nc : ((N c : Finset _) : Set (Finset (Fin 13))).PairwiseDisjoint id :=
    fun e₁ h1 e₂ h2 hne => hC.2.1 c e₁ h1 e₂ h2 hne
  have hVN_eq : VN.card = 2 * (N c).card := by
    dsimp only [VN]
    rw [Finset.card_biUnion hpd_Nc,
      Finset.sum_congr rfl fun e he => show (id e).card = 2 from (Finset.mem_filter.mp (hC.1 c he)).2]
    simp [mul_comm]
  let f (w : Fin 13) : ℕ :=
    (if ({x, w} : Finset (Fin 13)) ∈ remEdges L N then 1 else 0) +
    (if ({z, w} : Finset (Fin 13)) ∈ remEdges L N then 1 else 0)
  have hsum_f : (Finset.univ.filter fun w : Fin 13 => ({x, w} : Finset (Fin 13)) ∈ remEdges L N).card +
      (Finset.univ.filter fun w : Fin 13 => ({z, w} : Finset (Fin 13)) ∈ remEdges L N).card = ∑ w : Fin 13, f w := by
    rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
  rw [hsum_f]
  have hsum_split : ∑ w : Fin 13, f w = ∑ w ∈ supp L c3 c, f w + ∑ w ∈ unmC L c3 N c, f w + ∑ w ∈ VN, f w := by
    conv_lhs => rw [hpart_u]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2, add_assoc]
  have hS_le : ∑ w ∈ supp L c3 c, f w ≤ 2 * (supp L c3 c).card := by
    calc ∑ w ∈ supp L c3 c, f w ≤ ∑ _w ∈ supp L c3 c, 2 := Finset.sum_le_sum fun w _ => by dsimp [f]; split_ifs <;> omega
      _ = 2 * (supp L c3 c).card := by simp [mul_comm]
  have hU_0 : ∑ w ∈ unmC L c3 N c, f w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    dsimp only [f]
    have hx_no : ({x, w} : Finset (Fin 13)) ∉ remEdges L N := fun hR =>
      Finset.disjoint_left.mp (hno1 x w hR) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hw).2
    have hz_no : ({z, w} : Finset (Fin 13)) ∉ remEdges L N := fun hR =>
      Finset.disjoint_left.mp (hno1 z w hR) (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hw).2
    simp [hx_no, hz_no]
  have hVN_le : ∑ w ∈ VN, f w ≤ 2 * (N c).card := by
    dsimp only [VN]
    rw [Finset.sum_biUnion hpd_Nc]
    calc ∑ e ∈ N c, ∑ w ∈ e, f w ≤ ∑ _e ∈ N c, 2 := Finset.sum_le_sum fun e he => by
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (hC.1 c he)).2
          rw [Finset.sum_pair hab]; dsimp only [f]
          have h1 := hno3 x z hxz hx hz a b he
          have h2 := hno3 x z hxz hx hz b a (Finset.pair_comm a b ▸ he)
          split_ifs <;> first | omega | exact (h1 ⟨by assumption, by assumption⟩).elim | exact (h2 ⟨by assumption, by assumption⟩).elim
      _ = 2 * (N c).card := by simp [mul_comm]
  omega

set_option maxHeartbeats 1600000 in
/-- **Universal Coloring Theorem (`color_of_delta7_H_le_1`)**:
Given a proper 6-coloring `c3` of `L3` and ANY compatible 6-tuple `N₀` such that:
1. `Delta(R₀) <= 7`,
2. `|H(R₀)| <= 1`, where `H(R) = {v ∈ T_7(R) : |freeCols(v)| <= 2}`,
3. `u ∈ T_7(R₀) -> #{c : Fin 6 | 4 <= (supp c).card} <= 3`,
the linear hypergraph `L` is 13-edge-colorable. -/
private theorem color_of_delta7_H_le_1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ b ∈ L, b.card ≤ 5) (hW12 : (Wset L).card = 12)
    (u : Fin 13) (hu_notW : u ∉ Wset L)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N₀ : Fin 6 → Finset (Finset (Fin 13))) (hC0 : Compat L c3 N₀)
    (hD0 : ∀ v : Fin 13, degR L N₀ v ≤ 7) (hH0 : (Hset L c3 N₀).card ≤ 1)
    (hu0 : u ∈ T7 L N₀ → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  -- Step 1: Choose N maximizing ∑_c |N c| among compatible 6-tuples preserving (Δ ≤ 7, |H| ≤ 1, hu).
  let GoodN (N : Fin 6 → Finset (Finset (Fin 13))) : Prop :=
    Compat L c3 N ∧ (∀ v, degR L N v ≤ 7) ∧ (Hset L c3 N).card ≤ 1 ∧
    (u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3)
  let AllN : Finset (Fin 6 → Finset (Finset (Fin 13))) :=
    (Fintype.piFinset fun _ : Fin 6 => (L2 L).powerset).filter GoodN
  have hN0_mem : N₀ ∈ AllN := Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun c => Finset.mem_powerset.mpr (hC0.1 c), hC0, hD0, hH0, hu0⟩
  obtain ⟨N, hNm, hNmax⟩ := Finset.exists_max_image AllN (fun M => ∑ c : Fin 6, (M c).card) ⟨N₀, hN0_mem⟩
  obtain ⟨hC, hD7, hH1, hu_cond⟩ := (Finset.mem_filter.mp hNm).2
  -- Helper: any compatible N' with hitsN N' v >= hitsN N v for all v and strictly larger ∑|N' c| contradicts hNmax!
  have hno_inc : ∀ N' : Fin 6 → Finset (Finset (Fin 13)),
      Compat L c3 N' → (∀ v, hitsN N v ≤ hitsN N' v) →
      (∀ v, degR L N' v = 7 → degR L N v = 7 ∧ (freeCols L c3 N' v).card = (freeCols L c3 N v).card) →
      ∑ c : Fin 6, (N' c).card ≤ ∑ c : Fin 6, (N c).card := fun N' hC' hhits_ge hT7_eq => by
    apply hNmax N'
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c => Finset.mem_powerset.mpr (hC'.1 c), hC', ?_, ?_, ?_⟩
    · intro v; have := degR_add_hits L c3 N hC v; have := degR_add_hits L c3 N' hC' v; have := hhits_ge v; have := hD7 v; omega
    · refine (Finset.card_le_card ?_).trans hH1
      intro v hv; obtain ⟨h7, hf⟩ := Finset.mem_filter.mp hv
      have h7' := hT7_eq v (Finset.mem_filter.mp h7).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7'.1⟩, by omega⟩
    · intro hu7; exact hu_cond (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT7_eq u (Finset.mem_filter.mp hu7).2).1⟩)
  -- Property (a): No 1-add!
  have hno1 : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) ∈ remEdges L N →
      Disjoint (freeCols L c3 N x) (freeCols L c3 N y) := by
    intro x y hR; refine Finset.disjoint_left.mpr fun c hx hy => ?_
    have hxy : x ≠ y := fun h => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    let N' : Fin 6 → Finset (Finset (Fin 13)) := fun k => if k = c then insert {x, y} (N c) else N k
    have hnot_bi : ({x, y} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp hR).2
    have hnot_Nc : ({x, y} : Finset (Fin 13)) ∉ N c := fun h => hnot_bi (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h⟩)
    have hC' : Compat L c3 N' := by
      refine ⟨fun k => ?_, fun k e₁ h1 e₂ h2 hne => ?_, fun k e he => ?_, fun k₁ k₂ hne => ?_⟩
      · dsimp only [N']; split_ifs; exact Finset.insert_subset (Finset.mem_sdiff.mp hR).1 (hC.1 c); exact hC.1 k
      · dsimp only [N'] at h1 h2; split_ifs at h1 h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e₂, h2', hv2⟩⟩)
            · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e₂, h2', hv2⟩⟩)
          · refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl
            · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e₁, h1', hv1⟩⟩)
            · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e₁, h1', hv1⟩⟩)
          · exact hC.2.1 c e₁ h1' e₂ h2' hne
        · exact hC.2.1 k e₁ h1 e₂ h2 hne
      · dsimp only [N'] at he; split_ifs at he with hk
        · subst k; rcases Finset.mem_insert.mp he with rfl | he'
          · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with hv1 | hv1 <;> rw [hv1] at hv2
            · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv2⟩)
            · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv2⟩)
          · exact hC.2.2.1 c e he'
        · exact hC.2.2.1 k e he
      · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hk1 hk2
        · exact hne (hk1.trans hk2.symm)
        · subst k₁; rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hnot_bi (Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_univ _, h2⟩)
          · exact Finset.disjoint_left.mp (hC.2.2.2 c k₂ hne) h1' h2
        · subst k₂; rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact hnot_bi (Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ _, h1⟩)
          · exact Finset.disjoint_left.mp (hC.2.2.2 k₁ c hne) h1 h2'
        · exact Finset.disjoint_left.mp (hC.2.2.2 k₁ k₂ hne) h1 h2
    have hhits_ge : ∀ v, hitsN N v ≤ hitsN N' v := fun v =>
      Finset.card_le_card fun k hk => by
        obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ?_, hve⟩
        dsimp only [N']; split_ifs with hkc; subst hkc; exact Finset.mem_insert_of_mem he; exact he
    have hT7_eq : ∀ v, degR L N' v = 7 → degR L N v = 7 ∧ (freeCols L c3 N' v).card = (freeCols L c3 N v).card := fun v hv7 => by
      have h1 := degR_add_hits L c3 N hC v; have h2 := degR_add_hits L c3 N' hC' v
      have h3 := hhits_ge v; have h4 := hD7 v
      have heq_h : hitsN N' v = hitsN N v := by omega
      have h5 := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
      have h6 := degR_exact_identity L hsize hlin hcov c3 hc3 N' hC' v
      exact ⟨by omega, by omega⟩
    have hsum_le := hno_inc N' hC' hhits_ge hT7_eq
    have hsum_gt : ∑ k : Fin 6, (N' k).card = (∑ k : Fin 6, (N k).card) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hrest : ∑ k ∈ Finset.univ.erase c, (N' k).card = ∑ k ∈ Finset.univ.erase c, (N k).card :=
        Finset.sum_congr rfl fun k hk => by dsimp only [N']; rw [if_neg (Finset.mem_erase.mp hk).1]
      rw [hrest]; dsimp only [N']; rw [if_pos rfl, Finset.card_insert_of_notMem hnot_Nc]; omega
    omega
  -- Property (b): No length-3 augmenting path!
  have hno3 : ∀ c : Fin 6, ∀ x z : Fin 13, x ≠ z → x ∈ unmC L c3 N c → z ∈ unmC L c3 N c →
      ∀ a b : Fin 13, ({a, b} : Finset (Fin 13)) ∈ N c →
        ¬ (({x, a} : Finset (Fin 13)) ∈ remEdges L N ∧ ({z, b} : Finset (Fin 13)) ∈ remEdges L N) := by
    intro c x z hxz hx hz a b hab ⟨hxa, hzb⟩
    have hx_fr : c ∈ freeCols L c3 N x := (Finset.mem_filter.mp hx).2
    have hz_fr : c ∈ freeCols L c3 N z := (Finset.mem_filter.mp hz).2
    have hxa_ne : x ≠ a := fun h => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxa).1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    have hzb_ne : z ≠ b := fun h => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzb).1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    have hab_ne : a ≠ b := fun h => by
      have := (Finset.mem_filter.mp (hC.1 c hab)).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    have hxb_ne : x ≠ b := fun h =>
      (Finset.mem_sdiff.mp hx_fr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨{a, b}, hab, by simp [h]⟩⟩)
    have hza_ne : z ≠ a := fun h =>
      (Finset.mem_sdiff.mp hz_fr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨{a, b}, hab, by simp [h]⟩⟩)
    have hxa_ne_zb : ({x, a} : Finset (Fin 13)) ≠ {z, b} := fun h => by
      have hm : x ∈ ({z, b} : Finset (Fin 13)) := h ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hxz hxb_ne
    let Nc' : Finset (Finset (Fin 13)) := insert {x, a} (insert {z, b} ((N c).erase {a, b}))
    let N' : Fin 6 → Finset (Finset (Fin 13)) := fun k => if k = c then Nc' else N k
    have hxa_not_bi : ({x, a} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp hxa).2
    have hzb_not_bi : ({z, b} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp hzb).2
    have hxa_not_er : ({x, a} : Finset (Fin 13)) ∉ (N c).erase {a, b} := fun h =>
      hxa_not_bi (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_of_mem_erase h⟩)
    have hzb_not_er : ({z, b} : Finset (Fin 13)) ∉ (N c).erase {a, b} := fun h =>
      hzb_not_bi (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_of_mem_erase h⟩)
    have hdj_xazb : Disjoint ({x, a} : Finset (Fin 13)) {z, b} := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        first | exact hxz h | exact hxb_ne h | exact hza_ne h.symm | exact hab_ne h
    have hC' : Compat L c3 N' := by
      refine ⟨fun k => ?_, fun k e₁ h1 e₂ h2 hne => ?_, fun k e he => ?_, fun k₁ k₂ hne => ?_⟩
      · dsimp only [N']; split_ifs
        · exact Finset.insert_subset (Finset.mem_sdiff.mp hxa).1
            (Finset.insert_subset (Finset.mem_sdiff.mp hzb).1 ((Finset.erase_subset _ _).trans (hC.1 c)))
        · exact hC.1 k
      · dsimp only [N'] at h1 h2; split_ifs at h1 h2
        · have hdj_er : ∀ e ∈ (N c).erase {a, b}, Disjoint ({x, a} : Finset (Fin 13)) e ∧ Disjoint ({z, b} : Finset (Fin 13)) e := fun e he => by
            obtain ⟨hene, heNc⟩ := Finset.mem_erase.mp he
            have hdj_ab := hC.2.1 c {a, b} hab e heNc hene.symm
            refine ⟨Finset.disjoint_left.mpr fun v hv1 hv2 => ?_, Finset.disjoint_left.mpr fun v hv1 hv2 => ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
              rcases hv1 with rfl | rfl
              · exact (Finset.mem_sdiff.mp hx_fr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e, heNc, hv2⟩⟩)
              · exact Finset.disjoint_left.mp hdj_ab (Finset.mem_insert_self _ _) hv2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
              rcases hv1 with rfl | rfl
              · exact (Finset.mem_sdiff.mp hz_fr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e, heNc, hv2⟩⟩)
              · exact Finset.disjoint_left.mp hdj_ab (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hv2
          dsimp only [Nc'] at h1 h2
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp h2' with rfl | h2''; exact hdj_xazb; exact (hdj_er e₂ h2'').1
          · rcases Finset.mem_insert.mp h1' with rfl | h1''; exact hdj_xazb.symm; exact (hdj_er e₁ h1'').1.symm
          · rcases Finset.mem_insert.mp h1' with rfl | h1'' <;> rcases Finset.mem_insert.mp h2' with rfl | h2''
            · exact (hne rfl).elim
            · exact (hdj_er e₂ h2'').2
            · exact (hdj_er e₁ h1'').2.symm
            · exact hC.2.1 c e₁ (Finset.mem_of_mem_erase h1'') e₂ (Finset.mem_of_mem_erase h2'') hne
        · exact hC.2.1 k e₁ h1 e₂ h2 hne
      · dsimp only [N'] at he; split_ifs at he with hk
        · subst k; dsimp only [Nc'] at he
          rcases Finset.mem_insert.mp he with rfl | he'
          · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with hv1 | hv1 <;> rw [hv1] at hv2
            · exact (Finset.mem_sdiff.mp hx_fr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv2⟩)
            · exact Finset.disjoint_left.mp (hC.2.2.1 c {a, b} hab) (Finset.mem_insert_self _ _) hv2
          · rcases Finset.mem_insert.mp he' with rfl | he''
            · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
              rcases hv1 with hv1 | hv1 <;> rw [hv1] at hv2
              · exact (Finset.mem_sdiff.mp hz_fr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv2⟩)
              · exact Finset.disjoint_left.mp (hC.2.2.1 c {a, b} hab) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hv2
            · exact hC.2.2.1 c e (Finset.mem_of_mem_erase he'')
        · exact hC.2.2.1 k e he
      · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hk1 hk2
        · exact hne (hk1.trans hk2.symm)
        · subst k₁; dsimp only [Nc'] at h1
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hxa_not_bi (Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_univ _, h2⟩)
          · rcases Finset.mem_insert.mp h1' with rfl | h1''
            · exact hzb_not_bi (Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_univ _, h2⟩)
            · exact Finset.disjoint_left.mp (hC.2.2.2 c k₂ hne) (Finset.mem_of_mem_erase h1'') h2
        · subst k₂; dsimp only [Nc'] at h2
          rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact hxa_not_bi (Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ _, h1⟩)
          · rcases Finset.mem_insert.mp h2' with rfl | h2''
            · exact hzb_not_bi (Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ _, h1⟩)
            · exact Finset.disjoint_left.mp (hC.2.2.2 k₁ c hne) h1 (Finset.mem_of_mem_erase h2'')
        · exact Finset.disjoint_left.mp (hC.2.2.2 k₁ k₂ hne) h1 h2
    have hhits_ge : ∀ v, hitsN N v ≤ hitsN N' v := fun v =>
      Finset.card_le_card fun k hk => by
        obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hkc : k = c
        · subst hkc; dsimp only [N']; rw [if_pos rfl]
          by_cases heab : e = {a, b}
          · subst heab; simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hva | hvb
            · rw [hva]; exact ⟨{x, a}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · rw [hvb]; exact ⟨{z, b}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heab, he⟩)), hve⟩
        · exact ⟨e, by dsimp only [N']; rw [if_neg hkc]; exact he, hve⟩
    have hT7_eq : ∀ v, degR L N' v = 7 → degR L N v = 7 ∧ (freeCols L c3 N' v).card = (freeCols L c3 N v).card := fun v hv7 => by
      have h1 := degR_add_hits L c3 N hC v; have h2 := degR_add_hits L c3 N' hC' v
      have h3 := hhits_ge v; have h4 := hD7 v
      have h5 := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
      have h6 := degR_exact_identity L hsize hlin hcov c3 hc3 N' hC' v
      exact ⟨by omega, by omega⟩
    have hsum_le := hno_inc N' hC' hhits_ge hT7_eq
    have hsum_gt : ∑ k : Fin 6, (N' k).card = (∑ k : Fin 6, (N k).card) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hrest : ∑ k ∈ Finset.univ.erase c, (N' k).card = ∑ k ∈ Finset.univ.erase c, (N k).card :=
        Finset.sum_congr rfl fun k hk => by dsimp only [N']; rw [if_neg (Finset.mem_erase.mp hk).1]
      rw [hrest]; dsimp only [N']; rw [if_pos rfl]
      dsimp only [Nc']
      rw [Finset.card_insert_of_notMem (by simp [hxa_ne_zb, hxa_not_er]),
        Finset.card_insert_of_notMem hzb_not_er, Finset.card_erase_of_mem hab]
      have := Finset.card_pos.mpr ⟨{a, b}, hab⟩; omega
    omega
  -- Step 2: If remEdges L N is 7-edge-colorable, done! Otherwise take a minimal non-7-colorable H ⊆ remEdges L N.
  by_cases h7col : ∃ col7 : Fin 13 → Fin 13 → Option (Fin 7), IsPropCol7 (remEdges L N) col7
  · obtain ⟨col7, hp7⟩ := h7col; exact color_of_IsPropCol7 L hsize c3 hc3 N hC col7 hp7
  · exfalso
    let BadH := (remEdges L N).powerset.filter fun H => ¬ ∃ col7, IsPropCol7 H col7
    have hBad_ne : BadH.Nonempty := ⟨remEdges L N, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, h7col⟩⟩
    obtain ⟨H, hHm, hHmin⟩ := Finset.exists_min_image BadH Finset.card hBad_ne
    have hHsub : H ⊆ remEdges L N := Finset.mem_powerset.mp (Finset.mem_filter.mp hHm).1
    have hHno7 : ¬ ∃ col7, IsPropCol7 H col7 := (Finset.mem_filter.mp hHm).2
    have hH2 : ∀ e ∈ H, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hHsub he)).1).2
    have hHdeg_le : ∀ v : Fin 13, (H.filter fun e => v ∈ e).card ≤ degR L N v := fun v =>
      Finset.card_le_card (Finset.filter_subset_filter _ hHsub)
    have hHdeg7 : ∀ v : Fin 13, (H.filter fun e => v ∈ e).card ≤ 7 := fun v => (hHdeg_le v).trans (hD7 v)
    have hHne : H.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
      exact hHno7 ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    have hHval : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) ∈ H →
        8 - (H.filter fun e => y ∈ e).card ≤
          (Finset.univ.filter fun z : Fin 13 => z ≠ y ∧ ({x, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7).card := by
      intro x y hxyH
      have hxy : x ≠ y := fun h => by
        have := hH2 _ hxyH; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      have hcol_er : ∃ col7, IsPropCol7 (H.erase {x, y}) col7 := by
        by_contra hno
        have hmem : H.erase {x, y} ∈ BadH := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hHsub), hno⟩
        have hle := hHmin _ hmem
        rw [Finset.card_erase_of_mem hxyH] at hle
        have := Finset.card_pos.mpr ⟨{x, y}, hxyH⟩; omega
      obtain ⟨col7, hp7⟩ := hcol_er
      exact vizing_adjacency_lemma hH2 hHdeg7 hHno7 hxy hxyH hp7
    set T7H : Finset (Fin 13) := Finset.univ.filter fun v => (H.filter fun e => v ∈ e).card = 7
    have hT7H_sub : T7H ⊆ T7 L N := fun v hv => by
      have h1 := (Finset.mem_filter.mp hv).2; have h2 := hHdeg_le v; have h3 := hD7 v
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hT7H_deg2 : ∀ v ∈ T7H, 2 ≤ (T7H.filter fun z => ({v, z} : Finset (Fin 13)) ∈ H).card := fun v hv => by
      have hv7 : (H.filter fun e => v ∈ e).card = 7 := (Finset.mem_filter.mp hv).2
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter fun e => v ∈ e).card)
      obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hH2 e heH)
      obtain ⟨y, hvy⟩ : ∃ y, ({v, y} : Finset (Fin 13)) ∈ H := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with hva | hvb
        · rw [hva]; exact ⟨b, heH⟩
        · rw [hvb]; exact ⟨a, Finset.pair_comm a b ▸ heH⟩
      have h1 := hHval v y hvy
      have hy7 := hHdeg7 y
      obtain ⟨z₁, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun z : Fin 13 => z ≠ y ∧ ({v, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7).card)
      obtain ⟨_, _, hvz1, hz1_7⟩ := Finset.mem_filter.mp hz1
      have h2 := hHval v z₁ hvz1
      rw [hz1_7] at h2
      obtain ⟨z₂, hz2⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun z : Fin 13 => z ≠ z₁ ∧ ({v, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7).card)
      obtain ⟨_, hz21, hvz2, hz2_7⟩ := Finset.mem_filter.mp hz2
      have hsub : ({z₁, z₂} : Finset (Fin 13)) ⊆ T7H.filter fun z => ({v, z} : Finset (Fin 13)) ∈ H := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_7⟩, hvz1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_7⟩, hvz2⟩
      exact (by rw [Finset.card_pair (Ne.symm hz21)] : 2 = ({z₁, z₂} : Finset (Fin 13)).card) ▸ Finset.card_le_card hsub
    -- Every v ∈ T7H has 1 ≤ |freeCols v| ≤ 3, and every v ∈ T7H \ Hset has |freeCols v| = 3!
    have hT7H_fpos : ∀ v ∈ T7H, 1 ≤ (freeCols L c3 N v).card := fun v hv => by
      have h1 := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
      have h7 : degR L N v = 7 := (Finset.mem_filter.mp (hT7H_sub hv)).2; omega
    have hT7H_fle3 : ∀ v ∈ T7H, (freeCols L c3 N v).card ≤ 3 := fun v hv => by
      by_contra hgt; push Not at hgt
      have hsub : (T7H.filter fun z => ({v, z} : Finset (Fin 13)) ∈ H) ⊆ Hset L c3 N := fun z hz => by
        obtain ⟨hzT, hvzH⟩ := Finset.mem_filter.mp hz
        have hdj := hno1 v z (hHsub hvzH)
        have hle : (freeCols L c3 N z).card ≤ 6 - (freeCols L c3 N v).card := by
          calc (freeCols L c3 N z).card
              ≤ (Finset.univ \ freeCols L c3 N v).card := Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdj.symm⟩)
            _ = 6 - (freeCols L c3 N v).card := by
                rw [card_sdiff_sub (Finset.subset_univ (freeCols L c3 N v)), Finset.card_univ, Fintype.card_fin]
        exact Finset.mem_filter.mpr ⟨hT7H_sub hzT, by omega⟩
      have := hT7H_deg2 v hv; have := Finset.card_le_card hsub; omega
    have hT7H_ne : T7H.Nonempty := by
      obtain ⟨e, heH⟩ := hHne; obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp (hH2 e heH)
      have h1 := hHval x y heH; have := hHdeg7 y
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun z : Fin 13 => z ≠ y ∧ ({x, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7).card)
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩⟩
    -- Pick m₁ ∈ T7H \ Hset (exists since |T7H| >= 3 and |Hset| <= 1!) and m₂ ∈ T7H \ Hset adjacent to m₁!
    have hex_edge : ∃ m₁ m₂ : Fin 13, m₁ ∈ T7H \ Hset L c3 N ∧ m₂ ∈ T7H \ Hset L c3 N ∧ ({m₁, m₂} : Finset (Fin 13)) ∈ H := by
      obtain ⟨v₀, hv0⟩ := hT7H_ne
      have hv0_d := hT7H_deg2 v₀ hv0
      have hnot_sub : ¬ (T7H.filter fun z => ({v₀, z} : Finset (Fin 13)) ∈ H) ⊆ Hset L c3 N := fun hs => by
        have := Finset.card_le_card hs; omega
      obtain ⟨m₁, hm1_f, hm1_nh⟩ := Finset.not_subset.mp hnot_sub
      have hm1 : m₁ ∈ T7H \ Hset L c3 N := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hm1_f).1, hm1_nh⟩
      have hm1_d := hT7H_deg2 m₁ (Finset.mem_sdiff.mp hm1).1
      have hnot_sub2 : ¬ (T7H.filter fun z => ({m₁, z} : Finset (Fin 13)) ∈ H) ⊆ Hset L c3 N := fun hs => by
        have := Finset.card_le_card hs; omega
      obtain ⟨m₂, hm2_f, hm2_nh⟩ := Finset.not_subset.mp hnot_sub2
      exact ⟨m₁, m₂, hm1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hm2_f).1, hm2_nh⟩, (Finset.mem_filter.mp hm2_f).2⟩
    obtain ⟨m₁, m₂, hm1, hm2, hm12H⟩ := hex_edge
    have hfree3 : ∀ v ∈ T7H \ Hset L c3 N, (freeCols L c3 N v).card = 3 := fun v hv => by
      obtain ⟨hvT, hvnh⟩ := Finset.mem_sdiff.mp hv
      have hle := hT7H_fle3 v hvT
      have hgt : ¬ (freeCols L c3 N v).card ≤ 2 := fun h => hvnh (Finset.mem_filter.mpr ⟨hT7H_sub hvT, h⟩)
      omega
    -- Connected component K₀ of m₁ in H[T7H \ Hset]
    let Adj0 (x y : Fin 13) : Prop := x ∈ T7H \ Hset L c3 N ∧ y ∈ T7H \ Hset L c3 N ∧ ({x, y} : Finset (Fin 13)) ∈ H
    let Reach0 := Relation.ReflTransGen Adj0
    set K₀ : Finset (Fin 13) := Finset.univ.filter fun v => Reach0 m₁ v
    have hm1K0 : m₁ ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hm2K0 : m₂ ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single ⟨hm1, hm2, hm12H⟩⟩
    have hK0_sub : K₀ ⊆ T7H \ Hset L c3 N := fun v hv => by
      have hr : Reach0 m₁ v := (Finset.mem_filter.mp hv).2
      induction hr with
      | refl => exact hm1
      | tail _ hstep _ => exact hstep.2.1
    set S0 : Finset (Fin 6) := freeCols L c3 N m₁
    have hS0_3 : S0.card = 3 := hfree3 m₁ hm1
    have hK0_bip : ∀ v ∈ K₀, freeCols L c3 N v = S0 ∨ freeCols L c3 N v = Finset.univ \ S0 := fun v hv => by
      have hr : Reach0 m₁ v := (Finset.mem_filter.mp hv).2
      clear hv
      induction hr with
      | refl => exact Or.inl rfl
      | @tail a b _ hstep ih =>
          have hdj := hno1 a b (hHsub hstep.2.2)
          have hb3 := hfree3 b hstep.2.1
          rcases ih with hS | hSc
          · right; rw [hS] at hdj
            exact Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdj.symm⟩)
              (by rw [card_sdiff_sub (Finset.subset_univ S0), Finset.card_univ, Fintype.card_fin, hS0_3, hb3])
          · left; rw [hSc] at hdj
            have hsub : freeCols L c3 N b ⊆ S0 := fun c hc => by
              by_contra hnot; exact Finset.disjoint_left.mp hdj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hc
            exact Finset.eq_of_subset_of_card_le hsub (by rw [hS0_3, hb3])
    -- Check if any h* ∈ T7H ∩ Hset has a neighbor in K₀!
    have hex_bip : ∃ (S : Finset (Fin 6)) (A B : Finset (Fin 13)),
        S.card = 3 ∧ Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
        A ⊆ T7H \ Hset L c3 N ∧ (B \ Hset L c3 N).Nonempty ∧ B ⊆ T7H ∧
        (∀ v ∈ A, freeCols L c3 N v = S) ∧
        (∀ v ∈ B \ Hset L c3 N, freeCols L c3 N v = Finset.univ \ S) ∧
        (∀ v ∈ B, (freeCols L c3 N v).Nonempty ∧ freeCols L c3 N v ⊆ Finset.univ \ S) ∧
        (∀ x ∈ A, ∀ y ∈ A, ({x, y} : Finset (Fin 13)) ∉ H) ∧
        (∀ x ∈ B, ∀ y ∈ B, ({x, y} : Finset (Fin 13)) ∉ H) ∧
        (∀ x ∈ A, ∀ z ∈ T7H, ({x, z} : Finset (Fin 13)) ∈ H → z ∈ B) ∧
        (∀ y ∈ B \ Hset L c3 N, ∀ z ∈ T7H, ({y, z} : Finset (Fin 13)) ∈ H → z ∈ A) := by
      set A0 := K₀.filter fun v => freeCols L c3 N v = S0
      set B0 := K₀.filter fun v => freeCols L c3 N v = Finset.univ \ S0
      have hAB0_dj : Disjoint A0 B0 := Finset.disjoint_left.mpr fun v h1 h2 => by
        have hA := (Finset.mem_filter.mp h1).2; have hB := (Finset.mem_filter.mp h2).2
        have hm := hA.symm.trans hB
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
        exact (Finset.mem_sdiff.mp (hm ▸ hc)).2 hc
      have hK0_eq : K₀ = A0 ∪ B0 := by
        ext v; simp only [A0, B0, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hv => (hK0_bip v hv).elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩),
          fun h => h.elim And.left And.left⟩
      have hm1A0 : m₁ ∈ A0 := Finset.mem_filter.mpr ⟨hm1K0, rfl⟩
      have hm2B0 : m₂ ∈ B0 := Finset.mem_filter.mpr ⟨hm2K0, by
        have hdj := hno1 m₁ m₂ (hHsub hm12H)
        exact Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdj.symm⟩)
          (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3, hfree3 m₂ hm2])⟩
      -- Helper: for any v ∈ A0 (resp B0) and neighbor z ∈ T7H \ Hset, z ∈ B0 (resp A0)!
      have hnbr_A0 : ∀ v ∈ A0, ∀ z ∈ T7H \ Hset L c3 N, ({v, z} : Finset (Fin 13)) ∈ H → z ∈ B0 := fun v hv z hz hvzH => by
        have hvK := (Finset.mem_filter.mp hv).1
        have hzK : z ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hvK).2 ⟨hK0_sub hvK, hz, hvzH⟩⟩
        have hdj := hno1 v z (hHsub hvzH)
        rw [(Finset.mem_filter.mp hv).2] at hdj
        exact Finset.mem_filter.mpr ⟨hzK, Finset.eq_of_subset_of_card_le
          (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdj.symm⟩)
          (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3, hfree3 z hz])⟩
      have hnbr_B0 : ∀ v ∈ B0, ∀ z ∈ T7H \ Hset L c3 N, ({v, z} : Finset (Fin 13)) ∈ H → z ∈ A0 := fun v hv z hz hvzH => by
        have hvK := (Finset.mem_filter.mp hv).1
        have hzK : z ∈ K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hvK).2 ⟨hK0_sub hvK, hz, hvzH⟩⟩
        have hdj := hno1 v z (hHsub hvzH)
        rw [(Finset.mem_filter.mp hv).2] at hdj
        have hsub : freeCols L c3 N z ⊆ S0 := fun c hc => by
          by_contra hnot; exact Finset.disjoint_left.mp hdj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hc
        exact Finset.mem_filter.mpr ⟨hzK, Finset.eq_of_subset_of_card_le hsub (by rw [hS0_3, hfree3 z hz])⟩
      by_cases hexH : ∃ h ∈ T7H ∩ Hset L c3 N, ∃ v ∈ K₀, ({h, v} : Finset (Fin 13)) ∈ H
      · obtain ⟨h, hhTH, v_h, hvK, hhvH⟩ := hexH
        obtain ⟨hhT, hhH⟩ := Finset.mem_inter.mp hhTH
        have hH_uniq : ∀ z ∈ T7H, z ∈ Hset L c3 N → z = h := fun z _ hzH =>
          Finset.card_le_one.mp hH1 z hzH h hhH
        have hfree_h_ne : (freeCols L c3 N h).Nonempty := Finset.card_pos.mp (hT7H_fpos h hhT)
        rw [hK0_eq] at hvK
        rcases Finset.mem_union.mp hvK with hvA0 | hvB0
        · -- h has neighbor in A0 => freeCols h ⊆ univ \ S0 => h has NO neighbor in B0!
          have hfh_sub : freeCols L c3 N h ⊆ Finset.univ \ S0 := by
            have hdj := hno1 h v_h (hHsub hhvH); rw [(Finset.mem_filter.mp hvA0).2] at hdj
            exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdj⟩
          have hnot_B0 : ∀ y ∈ B0, ({h, y} : Finset (Fin 13)) ∉ H := fun y hy hhyH => by
            have hdj := hno1 h y (hHsub hhyH); rw [(Finset.mem_filter.mp hy).2] at hdj
            obtain ⟨c, hc⟩ := hfree_h_ne; exact Finset.disjoint_left.mp hdj hc (hfh_sub hc)
          have hh_notA0 : h ∉ A0 := fun hm => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hm).1)).2 hhH
          have hh_notB0 : h ∉ B0 := fun hm => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hm).1)).2 hhH
          have hA_nbr_B : ∀ x ∈ A0, ∀ z ∈ T7H, ({x, z} : Finset (Fin 13)) ∈ H → z ∈ insert h B0 := fun x hx z hz hxzH => by
            by_cases hzH : z ∈ Hset L c3 N
            · rw [hH_uniq z hz hzH]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hnbr_A0 x hx z (Finset.mem_sdiff.mpr ⟨hz, hzH⟩) hxzH)
          have hB_nbr_A : ∀ y ∈ B0, ∀ z ∈ T7H, ({y, z} : Finset (Fin 13)) ∈ H → z ∈ A0 := fun y hy z hz hyzH => by
            by_cases hzH : z ∈ Hset L c3 N
            · rw [hH_uniq z hz hzH] at hyzH; exact (hnot_B0 y hy (Finset.pair_comm y h ▸ hyzH)).elim
            · exact hnbr_B0 y hy z (Finset.mem_sdiff.mpr ⟨hz, hzH⟩) hyzH
          have hA_ge2 : 2 ≤ A0.card := by
            have h1 := hT7H_deg2 m₂ (Finset.mem_sdiff.mp hm2).1
            exact h1.trans (Finset.card_le_card fun z hz => hB_nbr_A m₂ hm2B0 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
          have hB_ge2 : 2 ≤ (insert h B0).card := by
            have h1 := hT7H_deg2 m₁ (Finset.mem_sdiff.mp hm1).1
            exact h1.trans (Finset.card_le_card fun z hz => hA_nbr_B m₁ hm1A0 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
          have hBsH : insert h B0 \ Hset L c3 N = B0 := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzB, hznh⟩; exact (hznh hhH).elim; exact hzB
            · intro hzB; exact ⟨Or.inr hzB, (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hzB).1)).2⟩
          refine ⟨S0, A0, insert h B0, hS0_3, Finset.disjoint_insert_right.mpr ⟨hh_notA0, hAB0_dj⟩, hA_ge2, hB_ge2,
            fun v hv => hK0_sub (Finset.mem_filter.mp hv).1, hBsH.symm ▸ ⟨m₂, hm2B0⟩,
            Finset.insert_subset hhT (fun v hv => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hv).1)).1),
            fun v hv => (Finset.mem_filter.mp hv).2,
            fun v hv => by rw [hBsH] at hv; exact (Finset.mem_filter.mp hv).2,
            fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact ⟨hfree_h_ne, hfh_sub⟩
              · rw [(Finset.mem_filter.mp hvB).2]
                exact ⟨Finset.card_pos.mp (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3]; omega), Finset.Subset.rfl⟩,
            fun x hx y hy hxyH => by
              have hdj := hno1 x y (hHsub hxyH); rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdj
              obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S0.card); exact Finset.disjoint_left.mp hdj hc hc,
            fun x hx y hy hxyH => by
              have hdj := hno1 x y (hHsub hxyH)
              rcases Finset.mem_insert.mp hx with hxh | hxB <;> rcases Finset.mem_insert.mp hy with hyh | hyB
              · rw [hxh, hyh] at hxyH; have := hH2 _ hxyH; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
              · rw [hxh] at hxyH; exact hnot_B0 y hyB hxyH
              · rw [hyh] at hxyH; exact hnot_B0 x hxB (Finset.pair_comm x h ▸ hxyH)
              · rw [(Finset.mem_filter.mp hxB).2, (Finset.mem_filter.mp hyB).2] at hdj
                obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3]; omega : 0 < (Finset.univ \ S0).card)
                exact Finset.disjoint_left.mp hdj hc hc,
            hA_nbr_B, fun y hy => by rw [hBsH] at hy; exact hB_nbr_A y hy⟩
        · -- Symmetric: h has neighbor in B0 => swap S := univ \ S0, A := B0, B := insert h A0!
          set S1 := Finset.univ \ S0
          have hS1_3 : S1.card = 3 := by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3]
          have hS1c : Finset.univ \ S1 = S0 := by ext c; simp [S1]
          have hfh_sub : freeCols L c3 N h ⊆ S0 := fun c hc => by
            have hdj := hno1 h v_h (hHsub hhvH); rw [(Finset.mem_filter.mp hvB0).2] at hdj
            by_contra hnot; exact Finset.disjoint_left.mp hdj hc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
          have hnot_A0 : ∀ x ∈ A0, ({h, x} : Finset (Fin 13)) ∉ H := fun x hx hhxH => by
            have hdj := hno1 h x (hHsub hhxH); rw [(Finset.mem_filter.mp hx).2] at hdj
            obtain ⟨c, hc⟩ := hfree_h_ne; exact Finset.disjoint_left.mp hdj hc (hfh_sub hc)
          have hh_notA0 : h ∉ A0 := fun hm => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hm).1)).2 hhH
          have hh_notB0 : h ∉ B0 := fun hm => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hm).1)).2 hhH
          have hB0_nbr : ∀ x ∈ B0, ∀ z ∈ T7H, ({x, z} : Finset (Fin 13)) ∈ H → z ∈ insert h A0 := fun x hx z hz hxzH => by
            by_cases hzH : z ∈ Hset L c3 N
            · rw [hH_uniq z hz hzH]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hnbr_B0 x hx z (Finset.mem_sdiff.mpr ⟨hz, hzH⟩) hxzH)
          have hA0_nbr : ∀ y ∈ A0, ∀ z ∈ T7H, ({y, z} : Finset (Fin 13)) ∈ H → z ∈ B0 := fun y hy z hz hyzH => by
            by_cases hzH : z ∈ Hset L c3 N
            · rw [hH_uniq z hz hzH] at hyzH; exact (hnot_A0 y hy (Finset.pair_comm y h ▸ hyzH)).elim
            · exact hnbr_A0 y hy z (Finset.mem_sdiff.mpr ⟨hz, hzH⟩) hyzH
          have hB0_ge2 : 2 ≤ B0.card := by
            have h1 := hT7H_deg2 m₁ (Finset.mem_sdiff.mp hm1).1
            exact h1.trans (Finset.card_le_card fun z hz => hA0_nbr m₁ hm1A0 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
          have hA0i_ge2 : 2 ≤ (insert h A0).card := by
            have h1 := hT7H_deg2 m₂ (Finset.mem_sdiff.mp hm2).1
            exact h1.trans (Finset.card_le_card fun z hz => hB0_nbr m₂ hm2B0 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
          have hAsH : insert h A0 \ Hset L c3 N = A0 := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzA, hznh⟩; exact (hznh hhH).elim; exact hzA
            · intro hzA; exact ⟨Or.inr hzA, (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hzA).1)).2⟩
          refine ⟨S1, B0, insert h A0, hS1_3, Finset.disjoint_insert_right.mpr ⟨hh_notB0, hAB0_dj.symm⟩, hB0_ge2, hA0i_ge2,
            fun v hv => hK0_sub (Finset.mem_filter.mp hv).1, hAsH.symm ▸ ⟨m₁, hm1A0⟩,
            Finset.insert_subset hhT (fun v hv => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hv).1)).1),
            fun v hv => (Finset.mem_filter.mp hv).2,
            fun v hv => by rw [hAsH] at hv; rw [hS1c]; exact (Finset.mem_filter.mp hv).2,
            fun v hv => by
              rw [hS1c]; rcases Finset.mem_insert.mp hv with rfl | hvA
              · exact ⟨hfree_h_ne, hfh_sub⟩
              · rw [(Finset.mem_filter.mp hvA).2]; exact ⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl⟩,
            fun x hx y hy hxyH => by
              have hdj := hno1 x y (hHsub hxyH); rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdj
              obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S1.card); exact Finset.disjoint_left.mp hdj hc hc,
            fun x hx y hy hxyH => by
              have hdj := hno1 x y (hHsub hxyH)
              rcases Finset.mem_insert.mp hx with hxh | hxA <;> rcases Finset.mem_insert.mp hy with hyh | hyA
              · rw [hxh, hyh] at hxyH; have := hH2 _ hxyH; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
              · rw [hxh] at hxyH; exact hnot_A0 y hyA hxyH
              · rw [hyh] at hxyH; exact hnot_A0 x hxA (Finset.pair_comm x h ▸ hxyH)
              · rw [(Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hyA).2] at hdj
                obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S0.card); exact Finset.disjoint_left.mp hdj hc hc,
            hB0_nbr, fun y hy => by rw [hAsH] at hy; exact hA0_nbr y hy⟩
      · -- No vertex of T7H ∩ Hset touches K₀!
        push Not at hexH
        have hA_nbr : ∀ x ∈ A0, ∀ z ∈ T7H, ({x, z} : Finset (Fin 13)) ∈ H → z ∈ B0 := fun x hx z hz hxzH => by
          have hznh : z ∉ Hset L c3 N := fun hzH =>
            hexH z (Finset.mem_inter.mpr ⟨hz, hzH⟩) x (Finset.mem_filter.mp hx).1 (Finset.pair_comm x z ▸ hxzH)
          exact hnbr_A0 x hx z (Finset.mem_sdiff.mpr ⟨hz, hznh⟩) hxzH
        have hB_nbr : ∀ y ∈ B0, ∀ z ∈ T7H, ({y, z} : Finset (Fin 13)) ∈ H → z ∈ A0 := fun y hy z hz hyzH => by
          have hznh : z ∉ Hset L c3 N := fun hzH =>
            hexH z (Finset.mem_inter.mpr ⟨hz, hzH⟩) y (Finset.mem_filter.mp hy).1 (Finset.pair_comm y z ▸ hyzH)
          exact hnbr_B0 y hy z (Finset.mem_sdiff.mpr ⟨hz, hznh⟩) hyzH
        have hA_ge2 : 2 ≤ A0.card := (hT7H_deg2 m₂ (Finset.mem_sdiff.mp hm2).1).trans
          (Finset.card_le_card fun z hz => hB_nbr m₂ hm2B0 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
        have hB_ge2 : 2 ≤ B0.card := (hT7H_deg2 m₁ (Finset.mem_sdiff.mp hm1).1).trans
          (Finset.card_le_card fun z hz => hA_nbr m₁ hm1A0 z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
        have hBsH : B0 \ Hset L c3 N = B0 := Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hv).1)).2)
        refine ⟨S0, A0, B0, hS0_3, hAB0_dj, hA_ge2, hB_ge2,
          fun v hv => hK0_sub (Finset.mem_filter.mp hv).1, hBsH.symm ▸ ⟨m₂, hm2B0⟩,
          fun v hv => (Finset.mem_sdiff.mp (hK0_sub (Finset.mem_filter.mp hv).1)).1,
          fun v hv => (Finset.mem_filter.mp hv).2,
          fun v hv => by rw [hBsH] at hv; exact (Finset.mem_filter.mp hv).2,
          fun v hv => by rw [(Finset.mem_filter.mp hv).2]; exact ⟨Finset.card_pos.mp (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3]; omega), Finset.Subset.rfl⟩,
          fun x hx y hy hxyH => by
            have hdj := hno1 x y (hHsub hxyH); rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdj
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S0.card); exact Finset.disjoint_left.mp hdj hc hc,
          fun x hx y hy hxyH => by
            have hdj := hno1 x y (hHsub hxyH); rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdj
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS0_3]; omega : 0 < (Finset.univ \ S0).card)
            exact Finset.disjoint_left.mp hdj hc hc,
          hA_nbr, fun y hy => by rw [hBsH] at hy; exact hB_nbr y hy⟩
    obtain ⟨S, A, B, hS3, hAB_dj, hA_ge2, hB_ge2, hA_sub, hBmH_ne, hB_sub, hA_free, hBmH_free, hB_free,
      hA_ind, hB_ind, hA_nbr_B, hB_nbr_A⟩ := hex_bip
    -- Helper: if 2 ≤ |U_c ∩ T7| then |U_c| + 1 ≤ s_c!
    have hunm_le_sub1 : ∀ c : Fin 6, 2 ≤ (unmC L c3 N c ∩ T7 L N).card → (unmC L c3 N c).card + 1 ≤ (supp L c3 c).card := fun c h2 => by
      obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp (by omega : 1 < (unmC L c3 N c ∩ T7 L N).card)
      obtain ⟨hxU, hx7⟩ := Finset.mem_inter.mp hx; obtain ⟨hzU, hz7⟩ := Finset.mem_inter.mp hz
      have hdeg := degR_sum_pair_le_of_no_aug3 L c3 N hC c hno1 (hno3 c) hxz hxU hzU
      rw [(Finset.mem_filter.mp hx7).2, (Finset.mem_filter.mp hz7).2] at hdeg; omega
    -- Every c ∈ S has A ⊆ unmC c ∩ T7, so |U_c| + 1 ≤ s_c and |A| + 1 ≤ s_c!
    have hA_in_U : ∀ c ∈ S, A ⊆ unmC L c3 N c ∩ T7 L N := fun c hc v hv =>
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA_free v hv).symm ▸ hc⟩,
        hT7H_sub (Finset.mem_sdiff.mp (hA_sub hv)).1⟩
    have hBmH_in_U : ∀ c ∈ Finset.univ \ S, B \ Hset L c3 N ⊆ unmC L c3 N c ∩ T7 L N := fun c hc v hv =>
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBmH_free v hv).symm ▸ hc⟩,
        hT7H_sub (hB_sub (Finset.mem_sdiff.mp hv).1)⟩
    have hS_le : ∀ c ∈ S, (unmC L c3 N c).card + 1 ≤ (supp L c3 c).card := fun c hc =>
      hunm_le_sub1 c (hA_ge2.trans (Finset.card_le_card (hA_in_U c hc)))
    -- Case split: Case 1 (A.card = 2 ∨ B.card = 2) vs Case 0/2 (3 ≤ A.card ∧ 3 ≤ B.card)!
    by_cases hmin2 : A.card = 2 ∨ B.card = 2
    · -- CASE 1: min(a, b) = 2!
      obtain ⟨xA, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨xB, hxB⟩ := hBmH_ne
      set K := A ∪ B
      have hK_card : K.card = A.card + B.card := Finset.card_union_of_disjoint hAB_dj
      set YA := (Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) \ (K ∪ {u})
      set YB := (Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) \ (K ∪ {u})
      -- By VAL: every y ∈ YA has deg_H y ≥ 8 - B.card, and every y ∈ YB has deg_H y ≥ 8 - A.card!
      have hYA_deg : ∀ y ∈ YA, 8 - B.card ≤ (H.filter fun e => y ∈ e).card := fun y hy => by
        have hxyH : ({xA, y} : Finset (Fin 13)) ∈ H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have hval := hHval xA y hxyH
        have hsub : (Finset.univ.filter fun z : Fin 13 => z ≠ y ∧ ({xA, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7) ⊆ B :=
          fun z hz => hA_nbr_B xA hxA z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩) (Finset.mem_filter.mp hz).2.2.1
        have := Finset.card_le_card hsub; omega
      have hYB_deg : ∀ y ∈ YB, 8 - A.card ≤ (H.filter fun e => y ∈ e).card := fun y hy => by
        have hxyH : ({xB, y} : Finset (Fin 13)) ∈ H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have hval := hHval xB y hxyH
        have hsub : (Finset.univ.filter fun z : Fin 13 => z ≠ y ∧ ({xB, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7) ⊆ A :=
          fun z hz => hB_nbr_A xB hxB z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩) (Finset.mem_filter.mp hz).2.2.1
        have := Finset.card_le_card hsub; omega
      -- YA and YB are DISJOINT (since on the size-2 side, deg_R ≥ 6 => freeCols nonempty, opposite of S / S^c)!
      have hY_dj : Disjoint YA YB := Finset.disjoint_left.mpr fun y hyA hyB => by
        have h1 := hno1 xA y (hHsub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyA).1).2)
        have h2 := hno1 xB y (hHsub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyB).1).2)
        rw [hA_free xA hxA] at h1; rw [hBmH_free xB hxB] at h2
        have hfr0 : freeCols L c3 N y = ∅ := by
          ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
          by_cases hcS : c ∈ S
          · exact Finset.disjoint_left.mp h1 hcS hc
          · exact Finset.disjoint_left.mp h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcS⟩) hc
        have hy_neu : y ≠ u := fun h => (Finset.mem_sdiff.mp hyA).2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
        have hyW : y ∈ Wset L := by
          obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
          have hu'eq : u' = u := by
            by_contra hne; have : u ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩
            rw [hu's, Finset.mem_singleton] at this; exact hne this.symm
          by_contra hnot; have : y ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hu's, hu'eq, Finset.mem_singleton] at this; exact hy_neu this
        have hid := degR_exact_identity L hsize hlin hcov c3 hc3 N hC y
        rw [hfr0, Finset.card_empty] at hid
        have hw1 : 1 ≤ wVert L y := (tVert_pos_of_mem_W L hyW).trans (tVert_le_wVert L y)
        have hd5 : degR L N y ≤ 5 := by omega
        have hdA := (hYA_deg y hyA).trans (hHdeg_le y)
        have hdB := (hYB_deg y hyB).trans (hHdeg_le y)
        rcases hmin2 with hA2 | hB2 <;> omega
      -- Helper: N_H(xA) has card 7, and N_H(xA) ∩ K ⊆ B!
      have hNx_card : ∀ v ∈ T7H, (Finset.univ.filter fun y : Fin 13 => ({v, y} : Finset (Fin 13)) ∈ H).card = 7 := fun v hv => by
        rw [← (Finset.mem_filter.mp hv).2]
        refine Finset.card_bij (fun y _ => {v, y})
          (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, Finset.mem_insert_self _ _⟩)
          (fun y₁ h1 y₂ h2 heq => by
            have hne1 : y₁ ≠ v := fun h => by
              have := hH2 _ (Finset.mem_filter.mp h1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
            have hm : y₁ ∈ ({v, y₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_left hne1)
          (fun e he => by
            obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
            obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hH2 e heH)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hva | hvb
            · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva ▸ heH⟩, by rw [hva]⟩
            · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb ▸ (Finset.pair_comm a b ▸ heH)⟩, by rw [hvb, Finset.pair_comm]⟩)
      have hNA_int : ((Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) ∩ K).card ≤ B.card :=
        Finset.card_le_card fun y hy => by
          obtain ⟨hxyH, hyK⟩ := Finset.mem_inter.mp hy
          rcases Finset.mem_union.mp hyK with hyA | hyB
          · exact (hA_ind xA hxA y hyA (Finset.mem_filter.mp hxyH).2).elim
          · exact hyB
      have hNB_int : ((Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) ∩ K).card ≤ A.card :=
        Finset.card_le_card fun y hy => by
          obtain ⟨hxyH, hyK⟩ := Finset.mem_inter.mp hy
          rcases Finset.mem_union.mp hyK with hyA | hyB
          · exact hyA
          · exact (hB_ind xB (Finset.mem_sdiff.mp hxB).1 y hyB (Finset.mem_filter.mp hxyH).2).elim
      have hYA_ge : 7 - B.card - (if ({xA, u} : Finset (Fin 13)) ∈ H ∧ u ∉ K then 1 else 0) ≤ YA.card := by
        have h7 := hNx_card xA (Finset.mem_sdiff.mp (hA_sub hxA)).1
        have hsp := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) (K ∪ {u})
        have hiu : ((Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) ∩ (K ∪ {u})).card ≤
            B.card + (if ({xA, u} : Finset (Fin 13)) ∈ H ∧ u ∉ K then 1 else 0) := by
          by_cases hu_hit : ({xA, u} : Finset (Fin 13)) ∈ H ∧ u ∉ K
          · rw [if_pos hu_hit]
            have hsub : (Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) ∩ (K ∪ {u}) ⊆
                insert u ((Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) ∩ K) := fun y hy => by
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
              rcases Finset.mem_union.mp h2 with hK | hu'
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨h1, hK⟩)
              · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_insert_self _ _
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
          · rw [if_neg hu_hit, Nat.add_zero]
            have hsub : (Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) ∩ (K ∪ {u}) ⊆
                (Finset.univ.filter fun y : Fin 13 => ({xA, y} : Finset (Fin 13)) ∈ H) ∩ K := fun y hy => by
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
              rcases Finset.mem_union.mp h2 with hK | hu'
              · exact Finset.mem_inter.mpr ⟨h1, hK⟩
              · rw [Finset.mem_singleton.mp hu'] at h1 ⊢
                by_contra hnot; exact hu_hit ⟨(Finset.mem_filter.mp h1).2, fun hK => hnot (Finset.mem_inter.mpr ⟨h1, hK⟩)⟩
            exact (Finset.card_le_card hsub).trans hNA_int
        change YA.card + _ = _ at hsp; omega
      have hYB_ge : 7 - A.card - (if ({xB, u} : Finset (Fin 13)) ∈ H ∧ u ∉ K then 1 else 0) ≤ YB.card := by
        have h7 := hNx_card xB (hB_sub (Finset.mem_sdiff.mp hxB).1)
        have hsp := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) (K ∪ {u})
        have hiu : ((Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) ∩ (K ∪ {u})).card ≤
            A.card + (if ({xB, u} : Finset (Fin 13)) ∈ H ∧ u ∉ K then 1 else 0) := by
          by_cases hu_hit : ({xB, u} : Finset (Fin 13)) ∈ H ∧ u ∉ K
          · rw [if_pos hu_hit]
            have hsub : (Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) ∩ (K ∪ {u}) ⊆
                insert u ((Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) ∩ K) := fun y hy => by
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
              rcases Finset.mem_union.mp h2 with hK | hu'
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨h1, hK⟩)
              · rw [Finset.mem_singleton.mp hu']; exact Finset.mem_insert_self _ _
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
          · rw [if_neg hu_hit, Nat.add_zero]
            have hsub : (Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) ∩ (K ∪ {u}) ⊆
                (Finset.univ.filter fun y : Fin 13 => ({xB, y} : Finset (Fin 13)) ∈ H) ∩ K := fun y hy => by
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
              rcases Finset.mem_union.mp h2 with hK | hu'
              · exact Finset.mem_inter.mpr ⟨h1, hK⟩
              · rw [Finset.mem_singleton.mp hu'] at h1 ⊢
                by_contra hnot; exact hu_hit ⟨(Finset.mem_filter.mp h1).2, fun hK => hnot (Finset.mem_inter.mpr ⟨h1, hK⟩)⟩
            exact (Finset.card_le_card hsub).trans hNB_int
        change YB.card + _ = _ at hsp; omega
      -- Disjoint sets: K ∪ {u}, YA, YB inside Finset.univ (card 13)!
      have htot_le13 : (K ∪ {u}).card + YA.card + YB.card ≤ 13 := by
        have hdj1 : Disjoint (K ∪ {u}) (YA ∪ YB) := Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
        have h1 : ((K ∪ {u}) ∪ (YA ∪ YB)).card ≤ 13 := by have := Finset.card_le_univ ((K ∪ {u}) ∪ (YA ∪ YB)); simpa using this
        rw [Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hY_dj] at h1; omega
      have hKu_card : (K ∪ {u}).card = A.card + B.card + (if u ∉ K then 1 else 0) := by
        by_cases huK : u ∈ K
        · rw [if_neg (not_not.mpr huK), Nat.add_zero, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr huK), hK_card]
        · rw [if_pos huK, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr huK), Finset.card_singleton, hK_card]
      -- This forces u ∉ K, {xA, u} ∈ H, {xB, u} ∈ H, and EXACT partition of Fin 13!
      have hu_notK : u ∉ K := by by_contra huK; rw [if_neg (not_not.mpr huK)] at hKu_card; simp [huK] at hYA_ge hYB_ge; omega
      have hAuH : ({xA, u} : Finset (Fin 13)) ∈ H := by
        by_contra hno; rw [if_pos hu_notK] at hKu_card; rw [if_neg (fun h => hno h.1)] at hYA_ge
        split_ifs at hYB_ge <;> omega
      have hBuH : ({xB, u} : Finset (Fin 13)) ∈ H := by
        by_contra hno; rw [if_pos hu_notK] at hKu_card; rw [if_neg (fun h => hno h.1)] at hYB_ge
        split_ifs at hYA_ge <;> omega
      rw [if_pos hu_notK] at hKu_card; rw [if_pos ⟨hAuH, hu_notK⟩] at hYA_ge; rw [if_pos ⟨hBuH, hu_notK⟩] at hYB_ge
      have hA_le6 : A.card ≤ 6 := by omega
      have hB_le6 : B.card ≤ 6 := by omega
      have hYA_eq : YA.card = 6 - B.card := by omega
      have hYB_eq : YB.card = 6 - A.card := by omega
      have hpart13 : Finset.univ = (K ∪ {u}) ∪ (YA ∪ YB) := by
        have hdj1 : Disjoint (K ∪ {u}) (YA ∪ YB) := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
        refine (Finset.eq_univ_of_card _ ?_).symm
        rw [Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hY_dj, Fintype.card_fin]; omega
      -- Free cols of u = ∅!
      have hfu0 : freeCols L c3 N u = ∅ := by
        ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
        have h1 := hno1 xA u (hHsub hAuH); have h2 := hno1 xB u (hHsub hBuH)
        rw [hA_free xA hxA] at h1; rw [hBmH_free xB hxB] at h2
        by_cases hcS : c ∈ S
        · exact Finset.disjoint_left.mp h1 hcS hc
        · exact Finset.disjoint_left.mp h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcS⟩) hc
      have hdu6 : degR L N u = 6 := by
        have := degR_exact_identity L hsize hlin hcov c3 hc3 N hC u
        rw [wVert_not_mem_W L hu_notW, hfu0, Finset.card_empty] at this; omega
      -- Lower bound on ∑ v, degR L N v:
      have hlb : 7 * (A.card + B.card) + 6 + (6 - B.card) * (8 - B.card) + (6 - A.card) * (8 - A.card) ≤ ∑ v : Fin 13, degR L N v := by
        have hdj1 : Disjoint (K ∪ {u}) (YA ∪ YB) := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
        have hdjKu : Disjoint K {u} := Finset.disjoint_singleton_right.mpr hu_notK
        conv_rhs => rw [hpart13]
        rw [Finset.sum_union hdj1, Finset.sum_union hdjKu, Finset.sum_singleton, Finset.sum_union hY_dj, hdu6]
        have hK7 : ∑ v ∈ K, degR L N v = 7 * (A.card + B.card) := by
          rw [Finset.sum_congr rfl fun v hv => by
            have hvT : v ∈ T7 L N := by
              rcases Finset.mem_union.mp hv with hvA | hvB
              · exact hT7H_sub (Finset.mem_sdiff.mp (hA_sub hvA)).1
              · exact hT7H_sub (hB_sub hvB)
            exact (Finset.mem_filter.mp hvT).2, Finset.sum_const, hK_card, smul_eq_mul, mul_comm]
        have hYA_sum : (6 - B.card) * (8 - B.card) ≤ ∑ v ∈ YA, degR L N v := by
          calc (6 - B.card) * (8 - B.card) = ∑ _v ∈ YA, (8 - B.card) := by rw [Finset.sum_const, hYA_eq, smul_eq_mul]
            _ ≤ ∑ v ∈ YA, degR L N v := Finset.sum_le_sum fun v hv => (hYA_deg v hv).trans (hHdeg_le v)
        have hYB_sum : (6 - A.card) * (8 - A.card) ≤ ∑ v ∈ YB, degR L N v := by
          calc (6 - A.card) * (8 - A.card) = ∑ _v ∈ YB, (8 - A.card) := by rw [Finset.sum_const, hYB_eq, smul_eq_mul]
            _ ≤ ∑ v ∈ YB, degR L N v := Finset.sum_le_sum fun v hv => (hYB_deg v hv).trans (hHdeg_le v)
        omega
      -- Upper bound on ∑ v, degR L N v via ∑ |unmC c| ≤ ∑ s_c - n2!
      have hub : ∑ v : Fin 13, degR L N v ≤ 78 - (if B.card = 2 ∧ (B ∩ Hset L c3 N).Nonempty then 4 else 6) := by
        have hsum_eq := sum_degR_exact L hsize hlin hcov c3 hc3 N hC
        have hw_ge := sum_wVert_ge_sum_supp L c3 hc3
        -- For every c ∈ S: |unmC c| + 1 ≤ s_c (3 colors).
        -- For c ∈ univ \ S:
        --   If ¬(B.card = 2 ∧ (B ∩ Hset).Nonempty): |B \ Hset| ≥ 2, so ALL 3 colors in univ \ S have |unmC c| + 1 ≤ s_c!
        --   If B.card = 2 ∧ (B ∩ Hset).Nonempty: |B \ Hset| = 1, h* ∈ B ∩ Hset has ≥ 1 color c0 ∈ freeCols h* ⊆ univ \ S
        --     (so c0 has ≥ 2 vertices in unmC c0 ∩ T7 => |unmC c0| + 1 ≤ s_{c0}), AND for the other 2 colors c ∈ univ \ S,
        --     EVERY vertex in unmC c \ {xB} lies in YA (so has degR ≥ 6!), hence |unmC c| ≤ s_c!
        have hSc_bound : ∑ c ∈ Finset.univ \ S, (unmC L c3 N c).card +
            (if B.card = 2 ∧ (B ∩ Hset L c3 N).Nonempty then 1 else 3) ≤ ∑ c ∈ Finset.univ \ S, (supp L c3 c).card := by
          split_ifs with hsp
          · obtain ⟨hB2, ⟨h, hhBH⟩⟩ := hsp
            obtain ⟨hhB, hhH⟩ := Finset.mem_inter.mp hhBH
            obtain ⟨c0, hc0_fh⟩ := (hB_free h hhB).1
            have hc0_Sc : c0 ∈ Finset.univ \ S := (hB_free h hhB).2 hc0_fh
            have hne_hxB : h ≠ xB := fun he => (Finset.mem_sdiff.mp hxB).2 (he ▸ hhH)
            have hc0_2 : 2 ≤ (unmC L c3 N c0 ∩ T7 L N).card := by
              have hsub : ({h, xB} : Finset (Fin 13)) ⊆ unmC L c3 N c0 ∩ T7 L N := fun v hv => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_fh⟩, hT7H_sub (hB_sub hhB)⟩
                · exact hBmH_in_U c0 hc0_Sc hxB
              exact (by rw [Finset.card_pair hne_hxB] : 2 = ({h, xB} : Finset (Fin 13)).card) ▸ Finset.card_le_card hsub
            have hc0_le := hunm_le_sub1 c0 hc0_2
            have hoth_le : ∀ c ∈ (Finset.univ \ S).erase c0, (unmC L c3 N c).card ≤ (supp L c3 c).card := fun c hc => by
              have hcSc := Finset.mem_of_mem_erase hc
              have hxB_U : xB ∈ unmC L c3 N c := (Finset.mem_inter.mp (hBmH_in_U c hcSc hxB)).1
              by_cases h1 : (unmC L c3 N c).card ≤ 1
              · have := (supp_card_bounds L hW12 hno5 c3 hc3 c).1; omega
              · obtain ⟨y₁, hy1, y₂, hy2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (unmC L c3 N c).card)
                obtain ⟨y, hyU, hyne⟩ : ∃ y ∈ unmC L c3 N c, y ≠ xB := by
                  by_cases h1 : y₁ = xB; exact ⟨y₂, hy2, h1 ▸ h12.symm⟩; exact ⟨y₁, hy1, h1⟩
                -- y must lie in YA (or B), so degR y ≥ 6!
                have hdy6 : 6 ≤ degR L N y := by
                  have hy_all : y ∈ (K ∪ {u}) ∪ (YA ∪ YB) := hpart13 ▸ Finset.mem_univ y
                  rcases Finset.mem_union.mp hy_all with hKu | hY
                  · rcases Finset.mem_union.mp hKu with hK | hu'
                    · rcases Finset.mem_union.mp hK with hA' | hB'
                      · exfalso; have hcS : c ∈ S := (hA_free y hA') ▸ (Finset.mem_filter.mp hyU).2
                        exact (Finset.mem_sdiff.mp hcSc).2 hcS
                      · have h7 : degR L N y = 7 := (Finset.mem_filter.mp (hT7H_sub (hB_sub hB'))).2; omega
                    · rw [Finset.mem_singleton.mp hu'] at hyU
                      have := (Finset.mem_filter.mp hyU).2; rw [hfu0] at this; exact (Finset.notMem_empty _ this).elim
                  · rcases Finset.mem_union.mp hY with hyA | hyB
                    · have := (hYA_deg y hyA).trans (hHdeg_le y); omega
                    · exfalso; have hdj := hno1 xB y (hHsub (Finset.mem_filter.mp (Finset.mem_sdiff.mp hyB).1).2)
                      rw [hBmH_free xB hxB] at hdj
                      exact Finset.disjoint_left.mp hdj hcSc (Finset.mem_filter.mp hyU).2
                have hdeg := degR_sum_pair_le_of_no_aug3 L c3 N hC c hno1 (hno3 c) hyne.symm hxB_U hyU
                have hxB7 : degR L N xB = 7 := (Finset.mem_filter.mp (hT7H_sub (hB_sub (Finset.mem_sdiff.mp hxB).1))).2
                omega
            rw [← Finset.add_sum_erase _ _ hc0_Sc, ← Finset.add_sum_erase _ _ hc0_Sc]
            have hsum_oth := Finset.sum_le_sum hoth_le; omega
          · have hBmH_ge2 : 2 ≤ (B \ Hset L c3 N).card := by
              have hspB := Finset.card_sdiff_add_card_inter B (Hset L c3 N)
              have hi1 : (B ∩ Hset L c3 N).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans hH1
              by_cases hB2 : B.card = 2
              · have hi0 : (B ∩ Hset L c3 N).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun hne => hsp ⟨hB2, hne⟩)
                omega
              · omega
            have hper : ∀ c ∈ Finset.univ \ S, (unmC L c3 N c).card + 1 ≤ (supp L c3 c).card := fun c hc =>
              hunm_le_sub1 c (hBmH_ge2.trans (Finset.card_le_card (hBmH_in_U c hc)))
            have hs := Finset.sum_le_sum hper
            rw [Finset.sum_add_distrib, Finset.sum_const, card_sdiff_sub (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, hS3] at hs; simp at hs; omega
        have hS_sum : ∑ c ∈ S, (unmC L c3 N c).card + 3 ≤ ∑ c ∈ S, (supp L c3 c).card := by
          have hs := Finset.sum_le_sum hS_le
          rw [Finset.sum_add_distrib, Finset.sum_const, hS3] at hs; simp at hs; omega
        have htot_u := Finset.sum_sdiff (Finset.subset_univ S) (f := fun c => (unmC L c3 N c).card)
        have htot_s := Finset.sum_sdiff (Finset.subset_univ S) (f := fun c => (supp L c3 c).card)
        split_ifs at hSc_bound ⊢ <;> omega
      -- Arithmetic contradiction across all (A.card, B.card) with A.card = 2 ∨ B.card = 2!
      split_ifs at hub with hsp
      · rcases hsp with ⟨hB2, _⟩; rw [hB2] at hlb
        interval_cases hAc : A.card <;> omega
      · rcases hmin2 with hA2 | hB2
        · rw [hA2] at hlb; interval_cases hBc : B.card <;> omega
        · rw [hB2] at hlb; interval_cases hAc : A.card <;> omega
    · -- CASE 0 & CASE 2: 3 ≤ A.card ∧ 3 ≤ B.card!
      push Not at hmin2
      have hA3 : 3 ≤ A.card := by omega
      have hB3 : 3 ≤ B.card := by omega
      have hBmH_ge2 : 2 ≤ (B \ Hset L c3 N).card := by
        have hsp := Finset.card_sdiff_add_card_inter B (Hset L c3 N)
        have hi1 : (B ∩ Hset L c3 N).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans hH1
        omega
      -- Every color c ∈ Fin 6 has ≥ 2 vertices in unmC c ∩ T7, so |unmC c| + 1 ≤ s_c for ALL 6 colors!
      have hall_unm : ∀ c : Fin 6, (unmC L c3 N c).card + 1 ≤ (supp L c3 c).card := fun c => by
        by_cases hcS : c ∈ S
        · exact hS_le c hcS
        · exact hunm_le_sub1 c (hBmH_ge2.trans (Finset.card_le_card (hBmH_in_U c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcS⟩))))
      -- If |B \ Hset| ≥ 3, then ALL 6 colors have s_c ≥ 4, contradicting exists_s_eq_3!
      have hBmH_le2 : (B \ Hset L c3 N).card ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨c3s, hc3s⟩ := exists_s_eq_3 L hsize hlin hcov h55 hle5 hW12 hno5 c3 hc3
        by_cases hcS : c3s ∈ S
        · have hle := Finset.card_le_card (hA_in_U c3s hcS)
          have h1 := hall_unm c3s
          have h2 : (unmC L c3 N c3s ∩ T7 L N).card ≤ (unmC L c3 N c3s).card := Finset.card_le_card Finset.inter_subset_left
          omega
        · have hle := Finset.card_le_card (hBmH_in_U c3s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcS⟩))
          have h1 := hall_unm c3s
          have h2 : (unmC L c3 N c3s ∩ T7 L N).card ≤ (unmC L c3 N c3s).card := Finset.card_le_card Finset.inter_subset_left
          omega
      have hB_eq3 : B.card = 3 := by
        have hsp := Finset.card_sdiff_add_card_inter B (Hset L c3 N)
        have hi1 : (B ∩ Hset L c3 N).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans hH1
        omega
      have hBH_eq1 : (B ∩ Hset L c3 N).card = 1 := by
        have hsp := Finset.card_sdiff_add_card_inter B (Hset L c3 N); omega
      obtain ⟨hstar, hh_eq⟩ := Finset.card_eq_one.mp hBH_eq1
      have hhB : hstar ∈ B := (Finset.mem_inter.mp (hh_eq ▸ Finset.mem_singleton_self hstar)).1
      have hhH : hstar ∈ Hset L c3 N := (Finset.mem_inter.mp (hh_eq ▸ Finset.mem_singleton_self hstar)).2
      -- Global degree sum bound: ∑ v, degR L N v + (∑ wVert - ∑ supp) ≤ 72!
      have hsum_72 : ∑ v : Fin 13, degR L N v + (∑ v : Fin 13, wVert L v - ∑ c : Fin 6, (supp L c3 c).card) ≤ 72 := by
        have h1 := sum_degR_exact L hsize hlin hcov c3 hc3 N hC
        have h2 := sum_wVert_ge_sum_supp L c3 hc3
        have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun c _ => hall_unm c
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h3; simp at h3; omega
      -- Count edges leaving K = A ∪ B!
      set K := A ∪ B
      have hK_card : K.card = A.card + 3 := by rw [Finset.card_union_of_disjoint hAB_dj, hB_eq3]
      let dK (y : Fin 13) : ℕ := (K.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card
      -- Every edge of H inside K goes between A and B, so #edges inside K ≤ 3 * A.card!
      -- Therefore ∑_{y ∈ univ \ K} dK y ≥ 7 * (A.card + 3) - 2 * (3 * A.card) = A.card + 21!
      have hsum_dK : A.card + 21 ≤ ∑ y ∈ Finset.univ \ K, dK y := by
        have htot_inc : ∑ v ∈ K, (Finset.univ.filter fun y : Fin 13 => ({v, y} : Finset (Fin 13)) ∈ H).card = 7 * K.card := by
          calc ∑ v ∈ K, (Finset.univ.filter fun y : Fin 13 => ({v, y} : Finset (Fin 13)) ∈ H).card
              = ∑ v ∈ K, (H.filter fun e => v ∈ e).card := Finset.sum_congr rfl fun v _ => by
                  refine Finset.card_bij (fun y _ => {v, y})
                    (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, Finset.mem_insert_self _ _⟩)
                    (fun y₁ h1 y₂ h2 heq => by
                      have hne1 : y₁ ≠ v := fun h => by
                        have := hH2 _ (Finset.mem_filter.mp h1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
                      have hm : y₁ ∈ ({v, y₂} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_left hne1)
                    (fun e he => by
                      obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
                      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hH2 e heH)
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                      rcases hve with hva | hvb
                      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva ▸ heH⟩, by rw [hva]⟩
                      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb ▸ (Finset.pair_comm a b ▸ heH)⟩, by rw [hvb, Finset.pair_comm]⟩)
            _ = ∑ _v ∈ K, 7 := Finset.sum_congr rfl fun v hv => by
                  rcases Finset.mem_union.mp hv with hvA | hvB
                  · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hA_sub hvA)).1).2
                  · exact (Finset.mem_filter.mp (hB_sub hvB)).2
            _ = 7 * K.card := by simp [mul_comm]
        have hsplit : ∑ v ∈ K, (Finset.univ.filter fun y : Fin 13 => ({v, y} : Finset (Fin 13)) ∈ H).card =
            ∑ v ∈ K, (K.filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card +
            ∑ v ∈ K, ((Finset.univ \ K).filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
          congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases h : y ∈ K <;> tauto
        have hin_le : ∑ v ∈ K, (K.filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 6 * A.card := by
          rw [Finset.sum_union hAB_dj]
          have hA_in : ∑ v ∈ A, (K.filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 3 * A.card := by
            calc ∑ v ∈ A, (K.filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card
                ≤ ∑ _v ∈ A, 3 := Finset.sum_le_sum fun v hv => by
                    have hsub : K.filter (fun y => ({v, y} : Finset (Fin 13)) ∈ H) ⊆ B := fun y hy => by
                      obtain ⟨hyK, hvy⟩ := Finset.mem_filter.mp hy
                      rcases Finset.mem_union.mp hyK with hyA | hyB
                      · exact (hA_ind v hv y hyA hvy).elim
                      · exact hyB
                    exact (Finset.card_le_card hsub).trans (by omega)
              _ = 3 * A.card := by simp [mul_comm]
          have hB_in : ∑ v ∈ B, (K.filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 3 * A.card := by
            calc ∑ v ∈ B, (K.filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card
                ≤ ∑ _v ∈ B, A.card := Finset.sum_le_sum fun v hv => by
                    have hsub : K.filter (fun y => ({v, y} : Finset (Fin 13)) ∈ H) ⊆ A := fun y hy => by
                      obtain ⟨hyK, hvy⟩ := Finset.mem_filter.mp hy
                      rcases Finset.mem_union.mp hyK with hyA | hyB
                      · exact hyA
                      · exact (hB_ind v hv y hyB hvy).elim
                    exact Finset.card_le_card hsub
              _ = 3 * A.card := by simp [hB_eq3]
          omega
        have hout_eq : ∑ v ∈ K, ((Finset.univ \ K).filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card =
            ∑ y ∈ Finset.univ \ K, dK y := by
          calc ∑ v ∈ K, ((Finset.univ \ K).filter fun y => ({v, y} : Finset (Fin 13)) ∈ H).card
              = ∑ v ∈ K, ∑ y ∈ Finset.univ \ K, (if ({v, y} : Finset (Fin 13)) ∈ H then 1 else 0) :=
                  Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ = ∑ y ∈ Finset.univ \ K, ∑ v ∈ K, (if ({v, y} : Finset (Fin 13)) ∈ H then 1 else 0) := Finset.sum_comm
            _ = ∑ y ∈ Finset.univ \ K, dK y := Finset.sum_congr rfl fun y _ => by rw [← Finset.card_filter]
        omega
      -- For every y ∈ univ \ K, dK y ≤ degR L N y!
      have hdK_le_degR : ∀ y ∈ Finset.univ \ K, dK y ≤ degR L N y := fun y _ => by
        refine le_trans ?_ (hHdeg_le y)
        refine Finset.card_le_card_of_injOn (fun v => {v, y})
          (fun v hv => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
          (fun v₁ h1 v₂ h2 heq => by
            have hne1 : v₁ ≠ y := fun h => by
              have := hH2 _ (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
            dsimp only at heq
            have hm : v₁ ∈ ({v₂, y} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_right hne1)
      -- If A.card ≥ 4: ∑ v ∈ K, degR v + ∑ y ∈ univ \ K, degR y ≥ 7*(A.card + 3) + (A.card + 21) = 8*A.card + 42 ≥ 74 > 72!
      have hK_deg_sum : ∑ v ∈ K, degR L N v = 7 * (A.card + 3) := by
        rw [Finset.sum_congr rfl fun v hv => by
          rcases Finset.mem_union.mp hv with hvA | hvB
          · exact (Finset.mem_filter.mp (hT7H_sub (Finset.mem_sdiff.mp (hA_sub hvA)).1)).2
          · exact (Finset.mem_filter.mp (hT7H_sub (hB_sub hvB))).2, Finset.sum_const, hK_card, smul_eq_mul, mul_comm]
      have hA_eq3 : A.card = 3 := by
        by_contra hne
        have hA4 : 4 ≤ A.card := by omega
        have hsp := Finset.sum_sdiff (Finset.subset_univ K) (f := degR L N)
        have hrest := Finset.sum_le_sum hdK_le_degR
        omega
      -- Now A.card = 3, B.card = 3, hstar ∈ B ∩ Hset!
      -- At least 4 colors have s_c ≥ 4 (3 in S + c0 ∈ freeCols hstar)!
      obtain ⟨c0, hc0_fh⟩ := (hB_free hstar hhB).1
      have hc0_Sc : c0 ∈ Finset.univ \ S := (hB_free hstar hhB).2 hc0_fh
      have h4_ge4 : 4 ≤ (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card := by
        have hsub : insert c0 S ⊆ Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card := fun c hc => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hc with hcc0 | hcS
          · rw [hcc0]
            have hsubB : B ⊆ unmC L c3 N c0 ∩ T7 L N := fun v hv => by
              refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hT7H_sub (hB_sub hv)⟩
              by_cases hvh : v = hstar
              · exact hvh ▸ hc0_fh
              · have hvnh : v ∉ Hset L c3 N := fun hvH => hvh (Finset.mem_singleton.mp (hh_eq ▸ Finset.mem_inter.mpr ⟨hv, hvH⟩))
                exact (hBmH_free v (Finset.mem_sdiff.mpr ⟨hv, hvnh⟩)).symm ▸ hc0_Sc
            have h1 := hall_unm c0
            have h2 := (Finset.card_le_card hsubB).trans (Finset.card_le_card Finset.inter_subset_left)
            omega
          · have h1 := hall_unm c
            have h2 := (Finset.card_le_card (hA_in_U c hcS)).trans (Finset.card_le_card Finset.inter_subset_left)
            omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hc0_Sc).2, hS3] at hcard; exact hcard
      -- By condition (3) (`hu_cond`), u ∉ T7 L N, hence u ∉ K and degR L N u ≥ 6!
      have hu_notT7 : u ∉ T7 L N := fun hu7 => by have := hu_cond hu7; omega
      have hu_notK : u ∉ K := fun huK => hu_notT7 (by
        rcases Finset.mem_union.mp huK with h1 | h2
        · exact hT7H_sub (Finset.mem_sdiff.mp (hA_sub h1)).1
        · exact hT7H_sub (hB_sub h2))
      have hdu_ge6 : 6 ≤ degR L N u := by
        have := degR_exact_identity L hsize hlin hcov c3 hc3 N hC u
        rw [wVert_not_mem_W L hu_notW] at this; omega
      have hWK_eq : Wset L \ K = (Finset.univ \ K).erase u := by
        obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
        have hu'eq : u' = u := by
          by_contra hne; have : u ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩
          rw [hu's, Finset.mem_singleton] at this; exact hne this.symm
        ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hvW, hvK⟩; exact ⟨fun h => hu_notW (h ▸ hvW), hvK⟩
        · rintro ⟨hvu, hvK⟩
          refine ⟨?_, hvK⟩; by_contra hnotW
          have : v ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
          rw [hu's, hu'eq, Finset.mem_singleton] at this; exact hvu this
      have hK_sub_W : K ⊆ Wset L := fun v hv => by
        by_contra hnotW
        obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12
        have hu'eq : u' = u := by
          by_contra hne; have : u ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notW⟩
          rw [hu's, Finset.mem_singleton] at this; exact hne this.symm
        have : v ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
        rw [hu's, hu'eq, Finset.mem_singleton] at this; exact hu_notK (this ▸ hv)
      have hWK_card : (Wset L \ K).card = 6 := by rw [card_sdiff_sub hK_sub_W, hW12, hK_card, hA_eq3]
      have hsum_dK_WK : 18 ≤ ∑ y ∈ Wset L \ K, dK y := by
        rw [hWK_eq]
        have hu_mem : u ∈ Finset.univ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notK⟩
        have hsp := Finset.add_sum_erase (Finset.univ \ K) dK hu_mem
        have hdu_K : dK u ≤ 6 := (Finset.card_le_card (Finset.filter_subset _ K)).trans (by omega)
        omega
      have hsum_wK : ∑ v ∈ K, wVert L v ≤ 11 := by
        have hsp := Finset.add_sum_erase K (wVert L) (Finset.mem_union_right _ hhB)
        have hwh : wVert L hstar ≤ 1 := by
          have h1 := degR_exact_identity L hsize hlin hcov c3 hc3 N hC hstar
          have h2 : degR L N hstar = 7 := (Finset.mem_filter.mp (hT7H_sub (hB_sub hhB))).2
          have h3 : (freeCols L c3 N hstar).card ≤ 2 := (Finset.mem_filter.mp hhH).2; omega
        have hoth : ∑ v ∈ K.erase hstar, wVert L v ≤ 10 := by
          calc ∑ v ∈ K.erase hstar, wVert L v ≤ ∑ _v ∈ K.erase hstar, 2 := Finset.sum_le_sum fun v hv => by
                obtain ⟨hvh, hvK⟩ := Finset.mem_erase.mp hv
                have h1 := degR_exact_identity L hsize hlin hcov c3 hc3 N hC v
                have h2 : degR L N v = 7 := by
                  rcases Finset.mem_union.mp hvK with hvA | hvB
                  · exact (Finset.mem_filter.mp (hT7H_sub (Finset.mem_sdiff.mp (hA_sub hvA)).1)).2
                  · exact (Finset.mem_filter.mp (hT7H_sub (hB_sub hvB))).2
                have h3 : (freeCols L c3 N v).card ≤ 3 := by
                  rcases Finset.mem_union.mp hvK with hvA | hvB
                  · rw [hA_free v hvA, hS3]
                  · exact hT7H_fle3 v (hB_sub hvB)
                omega
            _ = 10 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_union_right _ hhB), hK_card, hA_eq3]; rfl
        omega
      have hHset_eq : ∀ w ∈ Hset L c3 N, w = hstar := fun w hw => by
        by_contra hne
        have hsub : ({w, hstar} : Finset (Fin 13)) ⊆ Hset L c3 N := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hw; exact hhH
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
      have hstar_nbr_A : ∀ z ∈ T7H, ({hstar, z} : Finset (Fin 13)) ∈ H → z ∈ A := fun z hzT7H hhz => by
        by_contra hzA
        have hzB : z ∉ B := fun h => hB_ind hstar hhB z h hhz
        have hzK : z ∉ K := fun h => (Finset.mem_union.mp h).elim hzA hzB
        have hz_ne_h : z ≠ hstar := fun h => hzB (h ▸ hhB)
        have hz_nH : z ∉ Hset L c3 N := fun h => hz_ne_h (hHset_eq z h)
        have hdeg_h : (H.filter fun e => hstar ∈ e).card = 7 := (Finset.mem_filter.mp (hB_sub hhB)).2
        have hdeg_z : (H.filter fun e => z ∈ e).card = 7 := (Finset.mem_filter.mp hzT7H).2
        have hval1 := hHval z hstar (Finset.pair_comm hstar z ▸ hhz)
        obtain ⟨z₁, hz1f⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun w : Fin 13 => w ≠ hstar ∧ ({z, w} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => w ∈ e).card = 7).card)
        obtain ⟨_, hz1_neh, hzz1, hz1_d7⟩ := Finset.mem_filter.mp hz1f
        have hz1T7H : z₁ ∈ T7H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1_d7⟩
        have hz1K : z₁ ∉ K := fun h => by
          rcases Finset.mem_union.mp h with hz1A | hz1B
          · exact hzB (hA_nbr_B z₁ hz1A z hzT7H (Finset.pair_comm z z₁ ▸ hzz1))
          · have hz1nH : z₁ ∉ Hset L c3 N := fun hH => hz1_neh (hHset_eq z₁ hH)
            exact hzA (hB_nbr_A z₁ (Finset.mem_sdiff.mpr ⟨hz1B, hz1nH⟩) z hzT7H (Finset.pair_comm z z₁ ▸ hzz1))
        have hz1_nez : z₁ ≠ z := fun h => by
          have := hH2 _ hzz1; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        have hz1_nH : z₁ ∉ Hset L c3 N := fun h => hz1_neh (hHset_eq z₁ h)
        have hhz1_not : ({hstar, z₁} : Finset (Fin 13)) ∉ H := fun hmem => by
          have hfz3 : (freeCols L c3 N z).card = 3 := by
            have h1 := hT7H_fle3 z hzT7H
            have h2 : ¬ (freeCols L c3 N z).card ≤ 2 := fun h => hz_nH (Finset.mem_filter.mpr ⟨hT7H_sub hzT7H, h⟩)
            omega
          have hfz13 : (freeCols L c3 N z₁).card = 3 := by
            have h1 := hT7H_fle3 z₁ hz1T7H
            have h2 : ¬ (freeCols L c3 N z₁).card ≤ 2 := fun h => hz1_nH (Finset.mem_filter.mpr ⟨hT7H_sub hz1T7H, h⟩)
            omega
          have hdj_zz1 := hno1 z z₁ (hHsub hzz1)
          have hu_eq : freeCols L c3 N z ∪ freeCols L c3 N z₁ = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [Finset.card_union_of_disjoint hdj_zz1, hfz3, hfz13, Fintype.card_fin])
          have hc0_in : c0 ∈ freeCols L c3 N z ∪ freeCols L c3 N z₁ := hu_eq.symm ▸ Finset.mem_univ c0
          rcases Finset.mem_union.mp hc0_in with hc0z | hc0z1
          · exact Finset.disjoint_left.mp (hno1 hstar z (hHsub hhz)) hc0_fh hc0z
          · exact Finset.disjoint_left.mp (hno1 hstar z₁ (hHsub hmem)) hc0_fh hc0z1
        have hval2 := hHval z₁ z (Finset.pair_comm z z₁ ▸ hzz1)
        obtain ⟨z₂, hz2f⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun w : Fin 13 => w ≠ z ∧ ({z₁, w} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => w ∈ e).card = 7).card)
        obtain ⟨_, hz2_nez, hz1z2, hz2_d7⟩ := Finset.mem_filter.mp hz2f
        have hz2T7H : z₂ ∈ T7H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2_d7⟩
        have hz2_neh : z₂ ≠ hstar := fun h => hhz1_not (Finset.pair_comm z₁ hstar ▸ (h ▸ hz1z2))
        have hz2_nez1 : z₂ ≠ z₁ := fun h => by
          have := hH2 _ hz1z2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        have hz2K : z₂ ∉ K := fun h => by
          rcases Finset.mem_union.mp h with hz2A | hz2B
          · exact hz1K (Finset.mem_union_right _ (hA_nbr_B z₂ hz2A z₁ hz1T7H (Finset.pair_comm z₁ z₂ ▸ hz1z2)))
          · have hz2nH : z₂ ∉ Hset L c3 N := fun hH => hz2_neh (hHset_eq z₂ hH)
            exact hz1K (Finset.mem_union_left _ (hB_nbr_A z₂ (Finset.mem_sdiff.mpr ⟨hz2B, hz2nH⟩) z₁ hz1T7H (Finset.pair_comm z₁ z₂ ▸ hz1z2)))
        have hdK_le1 : ∀ w ∈ T7H, w ∉ K → dK w ≤ 1 := fun w hwT hwK => by
          have hsub : K.filter (fun v => ({v, w} : Finset (Fin 13)) ∈ H) ⊆ {hstar} := fun v hv => by
            obtain ⟨hvK, hvw⟩ := Finset.mem_filter.mp hv
            by_contra hvh
            rcases Finset.mem_union.mp hvK with hvA | hvB
            · exact hwK (Finset.mem_union_right _ (hA_nbr_B v hvA w hwT hvw))
            · have hvnH : v ∉ Hset L c3 N := fun hH => hvh (Finset.mem_singleton.mpr (hHset_eq v hH))
              exact hwK (Finset.mem_union_left _ (hB_nbr_A v (Finset.mem_sdiff.mpr ⟨hvB, hvnH⟩) w hwT hvw))
          exact (Finset.card_le_card hsub).trans (by simp)
        set S4 : Finset (Fin 13) := {u, z, z₁, z₂}
        have hS4_sub : S4 ⊆ Finset.univ \ K := fun x hx => by
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hu_nez : u ≠ z := fun h => hu_notT7 (h ▸ hT7H_sub hzT7H)
        have hu_nez1 : u ≠ z₁ := fun h => hu_notT7 (h ▸ hT7H_sub hz1T7H)
        have hu_nez2 : u ≠ z₂ := fun h => hu_notT7 (h ▸ hT7H_sub hz2T7H)
        have hS4_deg : 27 ≤ ∑ v ∈ S4, degR L N v := by
          dsimp only [S4]
          rw [Finset.sum_insert (by simp [hu_nez, hu_nez1, hu_nez2]),
            Finset.sum_insert (by simp [hz1_nez.symm, hz2_nez.symm]),
            Finset.sum_insert (by simp [hz2_nez1.symm]), Finset.sum_singleton]
          have hd1 := (Finset.mem_filter.mp (hT7H_sub hzT7H)).2
          have hd2 := (Finset.mem_filter.mp (hT7H_sub hz1T7H)).2
          have hd3 := (Finset.mem_filter.mp (hT7H_sub hz2T7H)).2
          omega
        have hS4_dK : ∑ v ∈ S4, dK v ≤ 9 := by
          dsimp only [S4]
          rw [Finset.sum_insert (by simp [hu_nez, hu_nez1, hu_nez2]),
            Finset.sum_insert (by simp [hz1_nez.symm, hz2_nez.symm]),
            Finset.sum_insert (by simp [hz2_nez1.symm]), Finset.sum_singleton]
          have hdu_K : dK u ≤ 6 := (Finset.card_le_card (Finset.filter_subset _ K)).trans (by omega)
          have h1 := hdK_le1 z hzT7H hzK
          have h2 := hdK_le1 z₁ hz1T7H hz1K
          have h3 := hdK_le1 z₂ hz2T7H hz2K
          omega
        have hsp_deg1 := Finset.sum_sdiff (Finset.subset_univ K) (f := degR L N)
        have hsp_deg2 := Finset.sum_sdiff hS4_sub (f := degR L N)
        have hsp_dK := Finset.sum_sdiff hS4_sub (f := dK)
        have hrest_le : ∑ y ∈ (Finset.univ \ K) \ S4, dK y ≤ ∑ y ∈ (Finset.univ \ K) \ S4, degR L N y :=
          Finset.sum_le_sum fun y hy => hdK_le_degR y (Finset.mem_sdiff.mp hy).1
        omega
      -- Every y ∈ W \ K with dK y ≥ 1 has degR L N y ≥ 5 (by VAL!) and 2 * dK y + wVert L y ≤ 11!
      have hy_pos_props : ∀ y ∈ Wset L \ K, 1 ≤ dK y → 5 ≤ degR L N y ∧ 2 * dK y + wVert L y ≤ 11 := fun y hy hdK1 => by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hdK1
        obtain ⟨hvK, hvyH⟩ := Finset.mem_filter.mp hv
        have hy_deg5 : 5 ≤ degR L N y := by
          have hval := hHval v y hvyH
          have hsub3 : (Finset.univ.filter fun z : Fin 13 => z ≠ y ∧ ({v, z} : Finset (Fin 13)) ∈ H ∧ (H.filter fun e => z ∈ e).card = 7).card ≤ 3 := by
            rcases Finset.mem_union.mp hvK with hvA | hvB
            · exact (Finset.card_le_card fun z hz => hA_nbr_B v hvA z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩) (Finset.mem_filter.mp hz).2.2.1).trans (by omega)
            · by_cases hvh : v = hstar
              · subst hvh
                exact (Finset.card_le_card fun z hz => hstar_nbr_A z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩) (Finset.mem_filter.mp hz).2.2.1).trans (by omega)
              · have hvnh : v ∉ Hset L c3 N := fun hvH => hvh (Finset.mem_singleton.mp (hh_eq ▸ Finset.mem_inter.mpr ⟨hvB, hvH⟩))
                exact (Finset.card_le_card fun z hz => hB_nbr_A v (Finset.mem_sdiff.mpr ⟨hvB, hvnh⟩) z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2.2⟩) (Finset.mem_filter.mp hz).2.2.1).trans (by omega)
          have := hHdeg_le y; omega
        refine ⟨hy_deg5, ?_⟩
        have hid := degR_exact_identity L hsize hlin hcov c3 hc3 N hC y
        have hdKA_le3 : (A.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 3 :=
          (Finset.card_le_card (Finset.filter_subset _ A)).trans (by omega)
        have hdKB_le3 : (B.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 3 :=
          (Finset.card_le_card (Finset.filter_subset _ B)).trans (by omega)
        have hdK_sp : dK y = (A.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card +
            (B.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card := by
          dsimp only [dK, K]; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_dj)]
        by_cases hA_hit : (A.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).Nonempty
        · obtain ⟨va, hva⟩ := hA_hit; obtain ⟨hvaA, hvay⟩ := Finset.mem_filter.mp hva
          have hdjA := hno1 va y (hHsub hvay); rw [hA_free va hvaA] at hdjA
          by_cases hBm_hit : ((B \ Hset L c3 N).filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).Nonempty
          · obtain ⟨vb, hvb⟩ := hBm_hit; obtain ⟨hvbB, hvby⟩ := Finset.mem_filter.mp hvb
            have hdjB := hno1 vb y (hHsub hvby); rw [hBmH_free vb hvbB] at hdjB
            have hfr0 : freeCols L c3 N y = ∅ := by
              ext c; simp only [Finset.notMem_empty, iff_false]; intro hc
              by_cases hcS : c ∈ S; exact Finset.disjoint_left.mp hdjA hcS hc
              exact Finset.disjoint_left.mp hdjB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcS⟩) hc
            rw [hfr0, Finset.card_empty] at hid
            have hdK_le := hdK_le_degR y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩)
            have hw1 : 1 ≤ wVert L y := (tVert_pos_of_mem_W L (Finset.mem_sdiff.mp hy).1).trans (tVert_le_wVert L y)
            omega
          · have hBm_no : ∀ v ∈ B \ Hset L c3 N, ({v, y} : Finset (Fin 13)) ∉ H :=
              fun v hv hvy => hBm_hit ⟨v, Finset.mem_filter.mpr ⟨hv, hvy⟩⟩
            by_cases hh_hit : ({hstar, y} : Finset (Fin 13)) ∈ H
            · have hdjH := hno1 hstar y (hHsub hh_hit)
              have hfr_sub : freeCols L c3 N y ⊆ (Finset.univ \ S).erase c0 := fun c hc =>
                Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdjH (h ▸ hc0_fh) hc,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcS => Finset.disjoint_left.mp hdjA hcS hc⟩⟩
              have hfr2 : (freeCols L c3 N y).card ≤ 2 := (Finset.card_le_card hfr_sub).trans
                (by rw [Finset.card_erase_of_mem hc0_Sc, card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS3])
              have hB_le1 : (B.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 1 := by
                have hsub : B.filter (fun v => ({v, y} : Finset (Fin 13)) ∈ H) ⊆ {hstar} := fun v hv => by
                  obtain ⟨hvB, hvy⟩ := Finset.mem_filter.mp hv
                  by_contra hne; have hvnh : v ∉ Hset L c3 N := fun hvH => hne (Finset.mem_singleton.mpr (Finset.mem_singleton.mp (hh_eq ▸ Finset.mem_inter.mpr ⟨hvB, hvH⟩)))
                  exact hBm_no v (Finset.mem_sdiff.mpr ⟨hvB, hvnh⟩) hvy
                exact (Finset.card_le_card hsub).trans (by simp)
              omega
            · have hB_0 : (B.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card = 0 := by
                refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hvB hvy => ?_)
                by_cases hvh : v = hstar
                · exact hh_hit (hvh ▸ hvy)
                · have hvnh : v ∉ Hset L c3 N := fun hvH => hvh (Finset.mem_singleton.mp (hh_eq ▸ Finset.mem_inter.mpr ⟨hvB, hvH⟩))
                  exact hBm_no v (Finset.mem_sdiff.mpr ⟨hvB, hvnh⟩) hvy
              have hfr3 : (freeCols L c3 N y).card ≤ 3 :=
                (Finset.card_le_card (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdjA.symm⟩)).trans
                  (by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS3])
              omega
        · have hA_0 : (A.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA_hit)
          by_cases hBm_hit : ((B \ Hset L c3 N).filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).Nonempty
          · obtain ⟨vb, hvb⟩ := hBm_hit; obtain ⟨hvbB, hvby⟩ := Finset.mem_filter.mp hvb
            have hdjB := hno1 vb y (hHsub hvby); rw [hBmH_free vb hvbB] at hdjB
            have hfr3 : (freeCols L c3 N y).card ≤ 3 :=
              (Finset.card_le_card fun c hc => by by_contra hcS; exact Finset.disjoint_left.mp hdjB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcS⟩) hc).trans (by omega)
            omega
          · have hBm_no : ∀ v ∈ B \ Hset L c3 N, ({v, y} : Finset (Fin 13)) ∉ H :=
              fun v hv hvy => hBm_hit ⟨v, Finset.mem_filter.mpr ⟨hv, hvy⟩⟩
            have hB_le1 : (B.filter fun v => ({v, y} : Finset (Fin 13)) ∈ H).card ≤ 1 := by
              have hsub : B.filter (fun v => ({v, y} : Finset (Fin 13)) ∈ H) ⊆ {hstar} := fun v hv => by
                obtain ⟨hvB, hvy⟩ := Finset.mem_filter.mp hv
                by_contra hne; have hvnh : v ∉ Hset L c3 N := fun hvH => hne (Finset.mem_singleton.mpr (Finset.mem_singleton.mp (hh_eq ▸ Finset.mem_inter.mpr ⟨hvB, hvH⟩)))
                exact hBm_no v (Finset.mem_sdiff.mpr ⟨hvB, hvnh⟩) hvy
              exact (Finset.card_le_card hsub).trans (by simp)
            have hfr6 : (freeCols L c3 N y).card ≤ 6 := by have := Finset.card_le_univ (freeCols L c3 N y); simpa using this
            omega
      -- Subcase 2a (W - S = 0) vs Subcase 2b (W - S ≥ 4)!
      set WminusS := ∑ v : Fin 13, wVert L v - ∑ c : Fin 6, (supp L c3 c).card
      have hW_split : ∑ v : Fin 13, wVert L v = ∑ v ∈ K, wVert L v + ∑ y ∈ Wset L \ K, wVert L y := by
        have hsumW : ∑ v : Fin 13, wVert L v = ∑ v ∈ Wset L, wVert L v := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => wVert_not_mem_W L hv
        rw [hsumW, ← Finset.sum_sdiff hK_sub_W, add_comm]
      have hdegR_WK : ∑ y ∈ Wset L \ K, degR L N y + WminusS ≤ 24 := by
        have hsp := Finset.sum_sdiff (Finset.subset_univ K) (f := degR L N)
        have hu_mem : u ∈ Finset.univ \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notK⟩
        have hsp2 := Finset.add_sum_erase (Finset.univ \ K) (degR L N) hu_mem
        rw [← hWK_eq] at hsp2; omega
      have hWminusS_eq : WminusS = ∑ b ∈ L3 L, b.card * (b.card - 3) := by
        have h1 := sum_wVert_eq L
        have h2 : ∑ c : Fin 6, (supp L c3 c).card = ∑ b ∈ L3 L, b.card := by
          rw [← sum_tVert_eq_sum_supp L c3 hc3]
          calc ∑ v : Fin 13, tVert L v
              = ∑ v : Fin 13, ∑ b ∈ L3 L, (if v ∈ b then 1 else 0) :=
                  Finset.sum_congr rfl fun v _ => by dsimp only [tVert]; rw [Finset.card_filter]
            _ = ∑ b ∈ L3 L, ∑ v : Fin 13, (if v ∈ b then 1 else 0) := Finset.sum_comm
            _ = ∑ b ∈ L3 L, b.card := Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
        have h3 : ∑ b ∈ L3 L, b.card * (b.card - 2) = ∑ b ∈ L3 L, b.card + ∑ b ∈ L3 L, b.card * (b.card - 3) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          have h3b : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
          have : b.card - 2 = 1 + (b.card - 3) := by omega
          rw [this, mul_add, mul_one]
        dsimp only [WminusS]; omega
      by_cases hWS0 : WminusS = 0
      · -- Subcase 2a: All blocks in L3 are 3-blocks!
        have hall3 : ∀ b ∈ L3 L, b.card = 3 := fun b hb => by
          have h3b : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
          have hle0 : b.card * (b.card - 3) ≤ 0 := by
            rw [← hWS0, hWminusS_eq]; exact Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card * (x.card - 3)) (fun _ _ => Nat.zero_le _) hb
          by_contra hne; have h4 : 4 ≤ b.card := by omega
          have : 4 ≤ b.card * (b.card - 3) := le_trans (by decide : 4 ≤ 4 * 1) (Nat.mul_le_mul h4 (by omega)); omega
        -- Every color with s_c ≥ 4 has s_c ≥ 6, so ∑ s_c ≥ 4*6 + 2*3 = 30!
        have hsum_w30 : 30 ≤ ∑ v : Fin 13, wVert L v := by
          have hS_ge30 : 30 ≤ ∑ c : Fin 6, (supp L c3 c).card := by
            have hper : ∀ c : Fin 6, (if 4 ≤ (supp L c3 c).card then 6 else 3) ≤ (supp L c3 c).card := fun c => by
              have hsc : (supp L c3 c).card = (colorClass L c3 c).card * 3 := by
                rw [card_supp_eq_sum L c3 hc3 c,
                  Finset.sum_congr rfl fun b hb => hall3 b (Finset.mem_filter.mp hb).1, Finset.sum_const, smul_eq_mul]
              have hne := Finset.card_pos.mpr (colorClass_nonempty L hno5 c3 hc3 c)
              rw [hsc]; split_ifs <;> omega
            have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun c _ => hper c
            have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 6))
              (fun c : Fin 6 => 4 ≤ (supp L c3 c).card) (fun c => if 4 ≤ (supp L c3 c).card then 6 else 3)
            rw [Finset.sum_congr rfl fun c hc => if_pos (Finset.mem_filter.mp hc).2,
              Finset.sum_congr rfl fun c hc => if_neg (Finset.mem_filter.mp hc).2,
              Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsp
            have hfc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun c : Fin 6 => 4 ≤ (supp L c3 c).card)
            rw [Finset.card_univ, Fintype.card_fin] at hfc; omega
          have := sum_wVert_ge_sum_supp L c3 hc3; omega
        have hwy5 : ∀ y ∈ Wset L \ K, wVert L y ≤ 5 := fun y _ => by
          have hwt : wVert L y = tVert L y := by
            dsimp only [wVert, tVert]
            rw [Finset.sum_congr rfl fun b hb => show b.card - 2 = 1 by rw [hall3 b (Finset.mem_filter.mp hb).1], Finset.sum_const, smul_eq_mul, mul_one]
          rw [hwt]; exact tVert_le_5 L hsize hlin hcov hu_notW y
        set Kpos := (Wset L \ K).filter fun y => 1 ≤ dK y
        have hKpos_le4 : Kpos.card ≤ 4 := by
          have h5 : 5 * Kpos.card ≤ ∑ y ∈ Wset L \ K, degR L N y := by
            calc 5 * Kpos.card = ∑ _y ∈ Kpos, 5 := by simp [mul_comm]
              _ ≤ ∑ y ∈ Kpos, degR L N y := Finset.sum_le_sum fun y hy =>
                    (hy_pos_props y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).1
              _ ≤ ∑ y ∈ Wset L \ K, degR L N y := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        have hsum_2d_w : ∑ y ∈ Wset L \ K, (2 * dK y + wVert L y) ≤ 30 + 6 * Kpos.card := by
          have hKsub : Kpos ⊆ Wset L \ K := Finset.filter_subset _ _
          rw [← Finset.sum_sdiff hKsub]
          have h1 : ∑ y ∈ Kpos, (2 * dK y + wVert L y) ≤ 11 * Kpos.card := by
            calc ∑ y ∈ Kpos, (2 * dK y + wVert L y) ≤ ∑ _y ∈ Kpos, 11 :=
                  Finset.sum_le_sum fun y hy => (hy_pos_props y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).2
              _ = 11 * Kpos.card := by simp [mul_comm]
          have h2 : ∑ y ∈ (Wset L \ K) \ Kpos, (2 * dK y + wVert L y) ≤ 5 * (6 - Kpos.card) := by
            calc ∑ y ∈ (Wset L \ K) \ Kpos, (2 * dK y + wVert L y)
                ≤ ∑ _y ∈ (Wset L \ K) \ Kpos, 5 := Finset.sum_le_sum fun y hy => by
                    have hyW := (Finset.mem_sdiff.mp hy).1
                    have hd0 : dK y = 0 := by
                      by_contra hne; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyW, by omega⟩)
                    have := hwy5 y hyW; omega
              _ = 5 * (6 - Kpos.card) := by
                    rw [Finset.sum_const, card_sdiff_sub (Finset.filter_subset _ _), hWK_card, smul_eq_mul, mul_comm]
          have hKle6 : Kpos.card ≤ 6 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
          omega
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_2d_w
        omega
      · -- Subcase 2b: At least one block of size ≥ 4 exists, so WminusS ≥ 4!
        have hex4 : ∃ b ∈ L3 L, 4 ≤ b.card := by
          by_contra hno; push Not at hno
          apply hWS0; rw [hWminusS_eq]
          exact Finset.sum_eq_zero fun b hb => by
            have := hno b hb
            have := (Finset.mem_filter.mp hb).2
            have h3 : b.card = 3 := by omega
            simp [h3]
        obtain ⟨b4, hb4L, hb4_ge4⟩ := hex4
        have hWS_ge4 : 4 ≤ WminusS := by
          rw [hWminusS_eq]
          have h1 : 4 ≤ b4.card * (b4.card - 3) := le_trans (by decide : 4 ≤ 4 * 1) (Nat.mul_le_mul hb4_ge4 (by omega))
          exact h1.trans (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card * (x.card - 3)) (fun _ _ => Nat.zero_le _) hb4L)
        by_cases hWS10 : 10 ≤ WminusS
        · set Kpos := (Wset L \ K).filter fun y => 1 ≤ dK y
          have hKpos_le2 : Kpos.card ≤ 2 := by
            have h5 : 5 * Kpos.card ≤ ∑ y ∈ Wset L \ K, degR L N y := by
              calc 5 * Kpos.card = ∑ _y ∈ Kpos, 5 := by simp [mul_comm]
                _ ≤ ∑ y ∈ Kpos, degR L N y := Finset.sum_le_sum fun y hy =>
                      (hy_pos_props y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).1
                _ ≤ ∑ y ∈ Wset L \ K, degR L N y := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            omega
          have hsum_le12 : ∑ y ∈ Wset L \ K, dK y ≤ 6 * Kpos.card := by
            have hKsub : Kpos ⊆ Wset L \ K := Finset.filter_subset _ _
            rw [← Finset.sum_sdiff hKsub]
            have h1 : ∑ y ∈ Kpos, dK y ≤ 6 * Kpos.card := by
              calc ∑ y ∈ Kpos, dK y ≤ ∑ _y ∈ Kpos, 6 := Finset.sum_le_sum fun y _ =>
                    (Finset.card_le_card (Finset.filter_subset _ K)).trans (by omega)
                _ = 6 * Kpos.card := by simp [mul_comm]
            have h2 : ∑ y ∈ (Wset L \ K) \ Kpos, dK y = 0 := Finset.sum_eq_zero fun y hy => by
              by_contra hne; exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, by omega⟩)
            omega
          omega
        · -- WminusS < 10 => ZERO 5-blocks and AT MOST TWO 4-blocks => wVert L y ≤ 6 for every y ∈ W!
          have hno5b : ∀ b ∈ L3 L, b.card ≤ 4 := fun b hb => by
            have h5 := hle5 b (Finset.mem_filter.mp hb).1; by_contra hgt
            have h5e : b.card = 5 := by omega
            have : 10 ≤ WminusS := by rw [hWminusS_eq]; exact le_trans (by rw [h5e]) (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card * (x.card - 3)) (fun _ _ => Nat.zero_le _) hb)
            omega
          have hn4_le2 : ((L3 L).filter fun b => b.card = 4).card ≤ 2 := by
            have h4s : 4 * ((L3 L).filter fun b => b.card = 4).card ≤ WminusS := by
              rw [hWminusS_eq]
              calc 4 * ((L3 L).filter fun b => b.card = 4).card
                  = ∑ b ∈ (L3 L).filter (fun b => b.card = 4), b.card * (b.card - 3) := by
                      rw [Finset.sum_congr rfl fun b hb => show b.card * (b.card - 3) = 4 by rw [(Finset.mem_filter.mp hb).2]]; simp [mul_comm]
                _ ≤ ∑ b ∈ L3 L, b.card * (b.card - 3) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            omega
          have hwy6 : ∀ y ∈ Wset L \ K, wVert L y ≤ 6 := fun y hy => by
            set Fy := (L3 L).filter fun b => y ∈ b
            set n4y := (Fy.filter fun b => b.card = 4).card
            set n3y := (Fy.filter fun b => b.card = 3).card
            have hn4y : n4y ≤ 2 := (Finset.card_le_card fun b hb => by
              obtain ⟨hby, h4⟩ := Finset.mem_filter.mp hb
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hby).1, h4⟩).trans hn4_le2
            have hpart : Fy = (Fy.filter fun b => b.card = 3) ∪ (Fy.filter fun b => b.card = 4) := by
              ext b; simp only [Finset.mem_union, Finset.mem_filter]
              exact ⟨fun hb => by
                have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
                have h4 := hno5b b (Finset.mem_filter.mp hb).1
                have : b.card = 3 ∨ b.card = 4 := by omega
                exact this.elim (fun h => Or.inl ⟨hb, h⟩) (fun h => Or.inr ⟨hb, h⟩),
                fun h => h.elim And.left And.left⟩
            have hdj : Disjoint (Fy.filter fun b => b.card = 3) (Fy.filter fun b => b.card = 4) :=
              Finset.disjoint_left.mpr fun b h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
            have hw_eq : wVert L y = n3y + 2 * n4y := by
              have hs3 : ∑ b ∈ Fy.filter (fun b => b.card = 3), (b.card - 2) = n3y := by
                rw [Finset.sum_congr rfl fun b hb => show b.card - 2 = 1 by rw [(Finset.mem_filter.mp hb).2]]
                simp [n3y]
              have hs4 : ∑ b ∈ Fy.filter (fun b => b.card = 4), (b.card - 2) = 2 * n4y := by
                rw [Finset.sum_congr rfl fun b hb => show b.card - 2 = 2 by rw [(Finset.mem_filter.mp hb).2]]
                simp [n4y, mul_comm]
              change ∑ b ∈ Fy, (b.card - 2) = n3y + 2 * n4y
              rw [hpart, Finset.sum_union hdj, hs3, hs4]
            have hsum_deg := deg2_add_sum_L3 L hsize hlin hcov y
            have hd1 : 1 ≤ deg2 L y := Finset.card_pos.mpr ⟨{u, y},
              Finset.mem_filter.mpr ⟨edge_of_not_mem_W L hsize hcov hu_notW (fun h => hu_notW (h ▸ (Finset.mem_sdiff.mp hy).1)),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
            have hdeg_eq : ∑ b ∈ Fy, (b.card - 1) = 2 * n3y + 3 * n4y := by
              have hs3 : ∑ b ∈ Fy.filter (fun b => b.card = 3), (b.card - 1) = 2 * n3y := by
                rw [Finset.sum_congr rfl fun b hb => show b.card - 1 = 2 by rw [(Finset.mem_filter.mp hb).2]]
                simp [n3y, mul_comm]
              have hs4 : ∑ b ∈ Fy.filter (fun b => b.card = 4), (b.card - 1) = 3 * n4y := by
                rw [Finset.sum_congr rfl fun b hb => show b.card - 1 = 3 by rw [(Finset.mem_filter.mp hb).2]]
                simp [n4y, mul_comm]
              conv_lhs => rw [hpart]
              rw [Finset.sum_union hdj, hs3, hs4]
            change deg2 L y + ∑ b ∈ Fy, (b.card - 1) = 12 at hsum_deg
            omega
          -- Also ∑ v, wVert L v ≥ 32 (4 colors with s_c ≥ 4 give ≥ 6 each, and c4 containing b4 gives ≥ 8)!
          have hsum_w32 : 32 ≤ ∑ v : Fin 13, wVert L v := by
            have hdisj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (colorClass L c3) :=
              fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun b h1 h2 => by
                obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1; obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
                exact hne (hc1.symm.trans hc2)
            have hu_bi : (Finset.univ : Finset (Fin 6)).biUnion (colorClass L c3) = L3 L := by
              ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colorClass]
              exact ⟨fun ⟨_, hb⟩ => (Finset.mem_filter.mp hb).1,
                fun hb => ⟨c3 ⟨b, hb⟩, Finset.mem_filter.mpr ⟨hb, hb, rfl⟩⟩⟩
            rw [sum_wVert_eq L, ← hu_bi, Finset.sum_biUnion hdisj]
            set c4 := c3 ⟨b4, hb4L⟩
            have hb4_in : b4 ∈ colorClass L c3 c4 := Finset.mem_filter.mpr ⟨hb4L, hb4L, rfl⟩
            have hc4_ge8 : 8 ≤ ∑ b ∈ colorClass L c3 c4, b.card * (b.card - 2) :=
              le_trans (le_trans (by decide : 8 ≤ 4 * 2) (Nat.mul_le_mul hb4_ge4 (by omega)))
                (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card * (x.card - 2)) (fun _ _ => Nat.zero_le _) hb4_in)
            have hc4_s4 : 4 ≤ (supp L c3 c4).card :=
              hb4_ge4.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr ⟨b4, hb4_in, hv⟩)
            have hper : ∀ c : Fin 6, (if c = c4 then 8 else if 4 ≤ (supp L c3 c).card then 6 else 3) ≤
                ∑ b ∈ colorClass L c3 c, b.card * (b.card - 2) := fun c => by
              split_ifs with h1 h2
              · subst h1; exact hc4_ge8
              · by_cases hhas4 : ∃ b ∈ colorClass L c3 c, 4 ≤ b.card
                · obtain ⟨b, hbc, hb4⟩ := hhas4
                  exact le_trans (le_trans (by decide : 6 ≤ 4 * 2) (Nat.mul_le_mul hb4 (by omega)))
                    (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card * (x.card - 2)) (fun _ _ => Nat.zero_le _) hbc)
                · push Not at hhas4
                  have h3c : ∀ b ∈ colorClass L c3 c, b.card = 3 := fun b hb => by
                    have := hhas4 b hb; have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
                  have hs := card_supp_eq_sum L c3 hc3 c
                  rw [Finset.sum_congr rfl fun b hb => h3c b hb, Finset.sum_const, smul_eq_mul] at hs
                  rw [Finset.sum_congr rfl fun b hb => by rw [h3c b hb], Finset.sum_const, smul_eq_mul]; omega
              · obtain ⟨b, hbc⟩ := colorClass_nonempty L hno5 c3 hc3 c
                have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hbc).1).2
                exact le_trans (le_trans (by decide : 3 ≤ 3 * 1) (Nat.mul_le_mul h3 (by omega)))
                  (Finset.single_le_sum (f := fun x : Finset (Fin 13) => x.card * (x.card - 2)) (fun _ _ => Nat.zero_le _) hbc)
            have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) fun c _ => hper c
            set G4 := Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card
            have hc4_G4 : c4 ∈ G4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc4_s4⟩
            have hlhs : ∑ c : Fin 6, (if c = c4 then 8 else if 4 ≤ (supp L c3 c).card then 6 else 3) =
                2 + 3 * G4.card + 18 := by
              rw [← Finset.sum_sdiff (Finset.subset_univ G4), ← Finset.add_sum_erase G4 _ hc4_G4, if_pos rfl]
              have h1 : ∑ c ∈ G4.erase c4, (if c = c4 then 8 else if 4 ≤ (supp L c3 c).card then 6 else 3) = (G4.card - 1) * 6 := by
                rw [Finset.sum_congr rfl fun c hc => by rw [if_neg (Finset.mem_erase.mp hc).1, if_pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2],
                  Finset.sum_const, Finset.card_erase_of_mem hc4_G4, smul_eq_mul]
              have h2 : ∑ c ∈ Finset.univ \ G4, (if c = c4 then 8 else if 4 ≤ (supp L c3 c).card then 6 else 3) = (6 - G4.card) * 3 := by
                calc ∑ c ∈ Finset.univ \ G4, (if c = c4 then 8 else if 4 ≤ (supp L c3 c).card then 6 else 3)
                    = ∑ _c ∈ Finset.univ \ G4, 3 := Finset.sum_congr rfl fun c hc => by
                        have hnot : ¬ 4 ≤ (supp L c3 c).card := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                        rw [if_neg (fun h => by rw [h] at hnot; exact hnot hc4_s4), if_neg hnot]
                  _ = (6 - G4.card) * 3 := by
                        rw [Finset.sum_const, card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              rw [h1, h2]
              have hG4_le6 : G4.card ≤ 6 := by have := Finset.card_le_univ G4; simpa using this
              omega
            omega
          -- Linear certificate: for EVERY y ∈ W \ K, 2 * dK y + wVert L y ≤ 6 + degR L N y!
          have hper_y : ∀ y ∈ Wset L \ K, 2 * dK y + wVert L y ≤ 6 + degR L N y := fun y hy => by
            by_cases hd0 : dK y = 0
            · have := hwy6 y hy; omega
            · have hp := hy_pos_props y hy (by omega); omega
          have hsum_cert := Finset.sum_le_sum hper_y
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hWK_card, smul_eq_mul] at hsum_cert
          omega

/- ============================================================================
   SECTION 5: MATCHING-MATROID LEX-MAXIMIZER, `K_{4,6}`, `s = 6` & `c0` BOUNDS
   ============================================================================ -/

private abbrev IsMatchOn (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13))
    (M : Finset (Finset (Fin 13))) : Prop :=
  M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)

private abbrev mVerts (M : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  M.biUnion id

private abbrev gDeg (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  (V.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card

private lemma mVerts_subset {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hM : IsMatchOn E V M) : mVerts M ⊆ V := fun v hv => by
  obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hv
  exact hM.2.1 e heM hve

private lemma card_mVerts {E : Finset (Finset (Fin 13))} (hE2 : ∀ e ∈ E, e.card = 2)
    {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M) :
    (mVerts M).card = 2 * M.card := by
  have hpd : (M : Set (Finset (Fin 13))).PairwiseDisjoint id :=
    fun e₁ h1 e₂ h2 hne => hM.2.2 e₁ h1 e₂ h2 hne
  dsimp only [mVerts]
  rw [Finset.card_biUnion hpd,
    Finset.sum_congr rfl fun e he => show (id e).card = 2 from hE2 e (hM.1 he), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_unique_partner {E : Finset (Finset (Fin 13))} (hE2 : ∀ e ∈ E, e.card = 2)
    {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    {v : Fin 13} (hv : v ∈ mVerts M) :
    ∃ w ∈ mVerts M, w ≠ v ∧ ({v, w} : Finset (Fin 13)) ∈ M ∧
      ∀ w', ({v, w'} : Finset (Fin 13)) ∈ M → w' = w := by
  obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hv
  dsimp only [id] at hve
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e (hM.1 heM))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hve
  have huniq : ∀ w w', w ≠ v → ({v, w} : Finset (Fin 13)) ∈ M → ({v, w'} : Finset (Fin 13)) ∈ M → w' = w := by
    intro w w' hne h1 h2
    have heq : ({v, w'} : Finset (Fin 13)) = {v, w} := by
      by_contra hne_e
      exact Finset.disjoint_left.mp (hM.2.2 _ h2 _ h1 hne_e) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hne' : w' ≠ v := fun h => by
      have := hE2 _ (hM.1 h2); rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    have hm : w' ∈ ({v, w} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_left hne'
  rcases hve with hva | hvb
  · subst hva
    exact ⟨b, Finset.mem_biUnion.mpr ⟨{v, b}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
      hab.symm, heM, fun w' hw' => huniq b w' hab.symm heM hw'⟩
  · subst hvb
    have heM' : ({v, a} : Finset (Fin 13)) ∈ M := Finset.pair_comm a v ▸ heM
    exact ⟨a, Finset.mem_biUnion.mpr ⟨{a, v}, heM, Finset.mem_insert_self _ _⟩,
      hab, heM', fun w' hw' => huniq a w' hab heM' hw'⟩

private abbrev lexScore {k : ℕ} (Ps : Fin k → Finset (Fin 13)) (M : Finset (Finset (Fin 13))) : ℕ :=
  M.card * 14 ^ k + ∑ i : Fin k, (mVerts M ∩ Ps i).card * 14 ^ (k - 1 - i.1)

private lemma sum_pow14_lt (k : ℕ) (f : Fin k → ℕ) (hf : ∀ i, f i ≤ 13) :
    ∑ i : Fin k, f i * 14 ^ (k - 1 - i.1) < 14 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      have h0 : f 0 * 14 ^ (m + 1 - 1 - (0 : Fin (m + 1)).1) ≤ 13 * 14 ^ m := by
        simpa using Nat.mul_le_mul_right (14 ^ m) (hf 0)
      have hrest : ∑ i : Fin m, f i.succ * 14 ^ (m + 1 - 1 - i.succ.1) < 14 ^ m := by
        have h1 : ∑ i : Fin m, f i.succ * 14 ^ (m + 1 - 1 - i.succ.1) =
            ∑ i : Fin m, f i.succ * 14 ^ (m - 1 - i.1) :=
          Finset.sum_congr rfl fun i _ => by congr 2; simp only [Fin.val_succ]; omega
        rw [h1]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
      have hpow : 14 ^ (m + 1) = 14 * 14 ^ m := by rw [pow_succ, mul_comm]
      omega

private lemma lexScore_lt_of_prefix {k : ℕ} {Ps : Fin k → Finset (Fin 13)}
    {M₁ M₂ : Finset (Finset (Fin 13))} (hcard : M₁.card = M₂.card)
    {j : Fin k} (hprev : ∀ i : Fin k, i.1 < j.1 → (mVerts M₁ ∩ Ps i).card ≤ (mVerts M₂ ∩ Ps i).card)
    (hstrict : (mVerts M₁ ∩ Ps j).card < (mVerts M₂ ∩ Ps j).card) :
    lexScore Ps M₁ < lexScore Ps M₂ := by
  -- Compare at the smallest index j0 ≤ j where M₂ strictly beats M₁!
  let S := Finset.univ.filter fun i : Fin k => (mVerts M₁ ∩ Ps i).card < (mVerts M₂ ∩ Ps i).card
  have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict⟩⟩
  set j0 := S.min' hSne
  have hj0_mem : j0 ∈ S := Finset.min'_mem S hSne
  have hj0_lt : (mVerts M₁ ∩ Ps j0).card < (mVerts M₂ ∩ Ps j0).card := (Finset.mem_filter.mp hj0_mem).2
  have hj0_le : j0 ≤ j := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrict⟩)
  have hlt_eq : ∀ i : Fin k, i.1 < j0.1 → (mVerts M₁ ∩ Ps i).card = (mVerts M₂ ∩ Ps i).card := fun i hi => by
    have hle := hprev i (lt_of_lt_of_le hi hj0_le)
    have hnot : ¬ (mVerts M₁ ∩ Ps i).card < (mVerts M₂ ∩ Ps i).card := fun h => by
      have := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact absurd (Fin.lt_def.mpr hi) (not_lt.mpr this)
    omega
  dsimp only [lexScore]; rw [hcard]
  -- Split ∑ over i < j0, i = j0, and i > j0!
  let L := Finset.univ.filter fun i : Fin k => i.1 < j0.1
  let R := Finset.univ.filter fun i : Fin k => j0.1 < i.1
  have hpart : ∀ g : Fin k → ℕ, ∑ i : Fin k, g i = ∑ i ∈ L, g i + g j0 + ∑ i ∈ R, g i := fun g => by
    have h1 : Finset.univ = insert j0 (L ∪ R) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, L, R, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i.1 j0.1 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    have hnot : j0 ∉ L ∪ R := by simp [L, R]
    have hdj : Disjoint L R := Finset.disjoint_left.mpr fun i h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [h1, Finset.sum_insert hnot, Finset.sum_union hdj]
    omega
  rw [hpart, hpart]
  have hLeq : ∑ i ∈ L, (mVerts M₁ ∩ Ps i).card * 14 ^ (k - 1 - i.1) =
      ∑ i ∈ L, (mVerts M₂ ∩ Ps i).card * 14 ^ (k - 1 - i.1) :=
    Finset.sum_congr rfl fun i hi => by rw [hlt_eq i (Finset.mem_filter.mp hi).2]
  have hRlt : ∑ i ∈ R, (mVerts M₁ ∩ Ps i).card * 14 ^ (k - 1 - i.1) < 14 ^ (k - 1 - j0.1) := by
    let r := k - 1 - j0.1
    have hj0k : j0.1 < k := j0.2
    have hsum_eq : ∑ i ∈ R, (mVerts M₁ ∩ Ps i).card * 14 ^ (k - 1 - i.1) =
        ∑ t : Fin r, (mVerts M₁ ∩ Ps ⟨j0.1 + 1 + t.1, by have := t.2; dsimp [r] at this; omega⟩).card * 14 ^ (r - 1 - t.1) := by
      refine Finset.sum_bij (fun i hi => ⟨i.1 - j0.1 - 1, by have := (Finset.mem_filter.mp hi).2; have := i.2; dsimp [r]; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h1 i₂ h2 heq => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega))
        (fun t _ => ⟨⟨j0.1 + 1 + t.1, by have := t.2; dsimp [r] at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          have h1 : (⟨j0.1 + 1 + (i.1 - j0.1 - 1), by have := i.2; omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
          have h2 : k - 1 - i.1 = r - 1 - (i.1 - j0.1 - 1) := by dsimp [r]; omega
          rw [h1, h2])
    rw [hsum_eq]
    exact sum_pow14_lt r _ fun t => by
      have := Finset.card_le_univ (mVerts M₁ ∩ Ps ⟨j0.1 + 1 + t.1, by have := t.2; dsimp [r] at this; omega⟩); simpa using this
  have hge1 : ((mVerts M₁ ∩ Ps j0).card + 1) * 14 ^ (k - 1 - j0.1) ≤ (mVerts M₂ ∩ Ps j0).card * 14 ^ (k - 1 - j0.1) :=
    Nat.mul_le_mul_right _ hj0_lt
  rw [add_mul, one_mul] at hge1
  omega

private lemma exists_lex_max_matching {k : ℕ} (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13))
    (Ps : Fin k → Finset (Fin 13)) :
    ∃ M : Finset (Finset (Fin 13)), IsMatchOn E V M ∧
      ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M := by
  let Ms := E.powerset.filter (IsMatchOn E V)
  have hne : Ms.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E,
    Finset.empty_subset E, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image Ms (lexScore Ps) hne
  exact ⟨M, (Finset.mem_filter.mp hM).2, fun M' hM' =>
    hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.1, hM'⟩)⟩

private lemma lex_max_card {k : ℕ} {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)}
    {Ps : Fin k → Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {M' : Finset (Finset (Fin 13))} (hM' : IsMatchOn E V M') : M'.card ≤ M.card := by
  have hle := hmax M' hM'
  dsimp only [lexScore] at hle
  have hlt := sum_pow14_lt k (fun i => (mVerts M ∩ Ps i).card) fun i => by
    have := Finset.card_le_univ (mVerts M ∩ Ps i); simpa using this
  by_contra hgt; push Not at hgt
  have h1 : (M.card + 1) * 14 ^ k ≤ M'.card * 14 ^ k := Nat.mul_le_mul_right _ hgt
  rw [add_mul, one_mul] at h1; omega

private lemma lex_no_unmatched_edge {k : ℕ} {E : Finset (Finset (Fin 13))}
    (_hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {x y : Fin 13} (hx : x ∈ V \ mVerts M) (hy : y ∈ V \ mVerts M) :
    ({x, y} : Finset (Fin 13)) ∉ E := by
  intro hxyE
  have hnotM : ({x, y} : Finset (Fin 13)) ∉ M := fun h =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨{x, y}, h, Finset.mem_insert_self _ _⟩)
  have hM' : IsMatchOn E V (insert {x, y} M) := by
    refine ⟨Finset.insert_subset hxyE hM.1, fun e he => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | heM
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact (Finset.mem_sdiff.mp hx).1; exact (Finset.mem_sdiff.mp hy).1
      · exact hM.2.1 e heM
    · rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨e₂, h2M, hz2⟩)
          · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨e₂, h2M, hz2⟩)
      · exact Finset.disjoint_right.mpr fun z hz2 hz1 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨e₁, h1M, hz1⟩)
          · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨e₁, h1M, hz1⟩)
      · exact hM.2.2 e₁ h1M e₂ h2M hne
  have := lex_max_card hmax hM'
  rw [Finset.card_insert_of_notMem hnotM] at this; omega

private lemma mVerts_swap_edge {E : Finset (Finset (Fin 13))} (hE2 : ∀ e ∈ E, e.card = 2)
    {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    {x a b : Fin 13} (hx : x ∈ V \ mVerts M) (hab : ({a, b} : Finset (Fin 13)) ∈ M)
    (hxa : ({x, a} : Finset (Fin 13)) ∈ E) :
    IsMatchOn E V (insert {x, a} (M.erase {a, b})) ∧
    (insert {x, a} (M.erase {a, b})).card = M.card ∧
    mVerts (insert {x, a} (M.erase {a, b})) = insert x ((mVerts M).erase b) := by
  have hab_ne : a ≠ b := fun h => by
    have := hE2 _ (hM.1 hab); rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
  have hxa_not : ({x, a} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨{x, a}, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
  have hxa_sub : ({x, a} : Finset (Fin 13)) ⊆ V := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact (Finset.mem_sdiff.mp hx).1
    exact hM.2.1 _ hab (Finset.mem_insert_self _ _)
  have hM' : IsMatchOn E V (insert {x, a} (M.erase {a, b})) := by
    refine ⟨Finset.insert_subset hxa ((Finset.erase_subset _ _).trans hM.1), fun e he => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | heM
      · exact hxa_sub
      · exact hM.2.1 e (Finset.mem_of_mem_erase heM)
    · rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨e₂, Finset.mem_of_mem_erase h2M, hz2⟩)
          · exact Finset.disjoint_left.mp (hM.2.2 _ hab e₂ (Finset.mem_of_mem_erase h2M) (Ne.symm (Finset.mem_erase.mp h2M).1))
              (Finset.mem_insert_self _ _) hz2
      · exact Finset.disjoint_right.mpr fun z hz2 hz1 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨e₁, Finset.mem_of_mem_erase h1M, hz1⟩)
          · exact Finset.disjoint_left.mp (hM.2.2 _ hab e₁ (Finset.mem_of_mem_erase h1M) (Ne.symm (Finset.mem_erase.mp h1M).1))
              (Finset.mem_insert_self _ _) hz1
      · exact hM.2.2 e₁ (Finset.mem_of_mem_erase h1M) e₂ (Finset.mem_of_mem_erase h2M) hne
  have hcard : (insert {x, a} (M.erase {a, b})).card = M.card := by
    rw [Finset.card_insert_of_notMem hxa_not, Finset.card_erase_of_mem hab]
    have := Finset.card_pos.mpr ⟨{a, b}, hab⟩; omega
  have hmv : mVerts (insert {x, a} (M.erase {a, b})) = insert x ((mVerts M).erase b) := by
    ext z; simp only [mVerts, Finset.mem_biUnion, id, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨e, rfl | ⟨hne, heM⟩, hze⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with hzx | hza
        · exact Or.inl hzx
        · rw [hza]; exact Or.inr ⟨hab_ne, {a, b}, hab, Finset.mem_insert_self _ _⟩
      · right; refine ⟨fun hzb => ?_, e, heM, hze⟩
        exact Finset.disjoint_left.mp (hM.2.2 e heM _ hab hne) hze (hzb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rintro (hzx | ⟨hzb, e, heM, hze⟩)
      · rw [hzx]; exact ⟨{x, a}, Or.inl rfl, Finset.mem_insert_self _ _⟩
      · by_cases heq : e = {a, b}
        · subst heq; simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with hza | hzb'
          · rw [hza]; exact ⟨{x, a}, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact (hzb hzb').elim
        · exact ⟨e, Or.inr ⟨heq, heM⟩, hze⟩
  exact ⟨hM', hcard, hmv⟩

private lemma lex_no_swap_outside {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x : Fin 13} (hx : x ∈ Ps j \ mVerts M)
    {a b : Fin 13} (hab : ({a, b} : Finset (Fin 13)) ∈ M) (hxa : ({x, a} : Finset (Fin 13)) ∈ E) :
    b ∈ Ps j := by
  by_contra hbnot
  have hxV : x ∈ V \ mVerts M := Finset.mem_sdiff.mpr ⟨hPsub j (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  obtain ⟨hM', hcard, hmv⟩ := mVerts_swap_edge hE2 hM hxV hab hxa
  have hprev : ∀ i : Fin k, i.1 < j.1 → (mVerts M ∩ Ps i).card ≤ (mVerts (insert {x, a} (M.erase {a, b})) ∩ Ps i).card := fun i hi => by
    rw [hmv]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨hzM, hzP⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hbnot (hMono i j (le_of_lt hi) (h ▸ hzP)), hzM⟩), hzP⟩
  have hstrict : (mVerts M ∩ Ps j).card < (mVerts (insert {x, a} (M.erase {a, b})) ∩ Ps j).card := by
    rw [hmv]
    have heq : insert x ((mVerts M).erase b) ∩ Ps j = insert x (mVerts M ∩ Ps j) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hzM⟩, hzP⟩; exact Or.inl rfl; exact Or.inr ⟨hzM, hzP⟩
      · rintro (rfl | ⟨hzM, hzP⟩)
        · exact ⟨Or.inl rfl, (Finset.mem_sdiff.mp hx).1⟩
        · exact ⟨Or.inr ⟨fun h => hbnot (h ▸ hzP), hzM⟩, hzP⟩
    rw [heq, Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).1)]; omega
  have hlt := lexScore_lt_of_prefix hcard.symm hprev hstrict
  have := hmax _ hM'; omega

private lemma lex_prefix_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x : Fin 13} (hx : x ∈ Ps j \ mVerts M) :
    gDeg E V x + (Ps j \ mVerts M).card ≤ (Ps j).card := by
  have hxV : x ∈ V \ mVerts M := Finset.mem_sdiff.mpr ⟨hPsub j (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hdeg_le : gDeg E V x ≤ (mVerts M ∩ Ps j).card := by
    let nbrs := V.filter fun a => ({x, a} : Finset (Fin 13)) ∈ E
    have hnbr_in : ∀ a ∈ nbrs, a ∈ mVerts M := fun a ha => by
      obtain ⟨haV, hxa⟩ := Finset.mem_filter.mp ha
      by_contra hnot; exact lex_no_unmatched_edge hE2 hM hmax hxV (Finset.mem_sdiff.mpr ⟨haV, hnot⟩) hxa
    let partnerOf (a : Fin 13) : Fin 13 :=
      if h : a ∈ mVerts M then Classical.choose (exists_unique_partner hE2 hM h) else a
    refine Finset.card_le_card_of_injOn partnerOf (fun a ha => ?_) (fun a₁ h1 a₂ h2 heq => ?_)
    · have ha' := Finset.mem_coe.mp ha
      have haM := hnbr_in a ha'
      have hspec := Classical.choose_spec (exists_unique_partner hE2 hM haM)
      dsimp only [partnerOf]; rw [dif_pos haM]
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hspec.1,
        lex_no_swap_outside hE2 hMono hPsub hM hmax j hx hspec.2.2.1 (Finset.mem_filter.mp ha').2⟩)
    · have h1M := hnbr_in a₁ (Finset.mem_coe.mp h1)
      have h2M := hnbr_in a₂ (Finset.mem_coe.mp h2)
      have hs1 := Classical.choose_spec (exists_unique_partner hE2 hM h1M)
      have hs2 := Classical.choose_spec (exists_unique_partner hE2 hM h2M)
      dsimp only [partnerOf] at heq; rw [dif_pos h1M, dif_pos h2M] at heq
      set b := Classical.choose (exists_unique_partner hE2 hM h1M)
      have h1e : ({b, a₁} : Finset (Fin 13)) ∈ M := Finset.pair_comm a₁ b ▸ hs1.2.2.1
      have h2e : ({b, a₂} : Finset (Fin 13)) ∈ M := Finset.pair_comm a₂ b ▸ (heq ▸ hs2.2.2.1)
      obtain ⟨w, _, _, _, huniq⟩ := exists_unique_partner hE2 hM hs1.1
      exact (huniq a₁ h1e).trans (huniq a₂ h2e).symm
  have hsp := Finset.card_sdiff_add_card_inter (Ps j) (mVerts M)
  rw [Finset.inter_comm] at hsp; omega

private lemma lex_prefix_all_matched {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin (k + 1) → Finset (Fin 13)}
    (hMono : ∀ i j : Fin (k + 1), i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin (k + 1), Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (hdeg : ∀ x ∈ Ps 0, (Ps 0).card ≤ gDeg E V x) :
    Ps 0 ⊆ mVerts M := fun x hx => by
  by_contra hnot
  have h1 := lex_prefix_deg_le hE2 hMono hPsub hM hmax 0 (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
  have h2 := hdeg x hx
  have h3 : 1 ≤ (Ps 0 \ mVerts M).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hnot⟩⟩
  omega

private lemma lex_pair_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    {x y : Fin 13} (hx : x ∈ V \ mVerts M) (hy : y ∈ V \ mVerts M) (hxy : x ≠ y) :
    gDeg E V x + gDeg E V y + (V \ mVerts M).card ≤ V.card := by
  have hsub_mv : ∀ z ∈ V \ mVerts M,
      V.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ E) =
      (mVerts M).filter (fun w => ({z, w} : Finset (Fin 13)) ∈ E) := fun z hz => by
    ext w; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hwV, hzw⟩ => ⟨by by_contra hnot; exact lex_no_unmatched_edge hE2 hM hmax hz (Finset.mem_sdiff.mpr ⟨hwV, hnot⟩) hzw, hzw⟩,
      fun ⟨hwM, hzw⟩ => ⟨mVerts_subset hM hwM, hzw⟩⟩
  have hper : ∀ e ∈ M,
      (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
      (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card ≤ 2 := fun e heM => by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e (hM.1 heM))
    have hno_cross : ∀ p q, ({p, q} : Finset (Fin 13)) = {a, b} → p ≠ q →
        ¬ (({x, p} : Finset (Fin 13)) ∈ E ∧ ({y, q} : Finset (Fin 13)) ∈ E) := fun p q heq hpq ⟨hxp, hyq⟩ => by
      let M' := insert {x, p} (insert {y, q} (M.erase {a, b}))
      have hp_notx : p ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, heq ▸ h ▸ Finset.mem_insert_self _ _⟩)
      have hq_noty : q ≠ y := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, heq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      have hp_noty : p ≠ y := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, heq ▸ h ▸ Finset.mem_insert_self _ _⟩)
      have hq_notx : q ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, heq ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      have hdj_xy : Disjoint ({x, p} : Finset (Fin 13)) {y, q} := Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first | exact hxy h | exact hq_notx h.symm | exact hp_noty h | exact hpq h
      have hM' : IsMatchOn E V M' := by
        refine ⟨Finset.insert_subset hxp (Finset.insert_subset hyq ((Finset.erase_subset _ _).trans hM.1)), fun e' he' => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact (Finset.mem_sdiff.mp hx).1; exact hM.2.1 _ heM (heq ▸ Finset.mem_insert_self _ _)
          · rcases Finset.mem_insert.mp he' with rfl | he'
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact (Finset.mem_sdiff.mp hy).1; exact hM.2.1 _ heM (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            · exact hM.2.1 e' (Finset.mem_of_mem_erase he')
        · have hdisj_er : ∀ (u w : Fin 13) (_hu : u ∈ V \ mVerts M) (_hw : w ∈ ({a, b} : Finset (Fin 13))) (e' : Finset (Fin 13)), e' ∈ M.erase {a, b} →
              Disjoint ({u, w} : Finset (Fin 13)) e' := fun u w hu hw e' he' =>
            Finset.disjoint_left.mpr fun z hz1 hz2 => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
              rcases hz1 with rfl | rfl
              · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨e', Finset.mem_of_mem_erase he', hz2⟩)
              · exact Finset.disjoint_left.mp (hM.2.2 _ heM e' (Finset.mem_of_mem_erase he') (Ne.symm (Finset.mem_erase.mp he').1)) hw hz2
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp h2' with rfl | h2''
            · exact hdj_xy
            · exact hdisj_er x p hx (heq ▸ Finset.mem_insert_self _ _) e₂ h2''
          · rcases Finset.mem_insert.mp h1' with rfl | h1''
            · exact hdj_xy.symm
            · exact (hdisj_er x p hx (heq ▸ Finset.mem_insert_self _ _) e₁ h1'').symm
          · rcases Finset.mem_insert.mp h1' with rfl | h1'' <;> rcases Finset.mem_insert.mp h2' with rfl | h2''
            · exact (hne rfl).elim
            · exact hdisj_er y q hy (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e₂ h2''
            · exact (hdisj_er y q hy (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e₁ h1'').symm
            · exact hM.2.2 e₁ (Finset.mem_of_mem_erase h1'') e₂ (Finset.mem_of_mem_erase h2'') hne
      have hne_xy : ({x, p} : Finset (Fin 13)) ≠ {y, q} := fun h =>
        Finset.disjoint_left.mp hdj_xy (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      have hnot1 : ({y, q} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
      have hnot2 : ({x, p} : Finset (Fin 13)) ∉ insert {y, q} (M.erase {a, b}) := fun h => by
        rcases Finset.mem_insert.mp h with h | h
        · exact hne_xy h
        · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
      have hc := lex_max_card hmax hM'
      dsimp only [M'] at hc
      rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem heM] at hc
      have := Finset.card_pos.mpr ⟨{a, b}, heM⟩; omega
    have h1 := hno_cross a b rfl hab
    have h2 := hno_cross b a (Finset.pair_comm b a) hab.symm
    have hcf : ∀ z, (({a, b} : Finset (Fin 13)).filter fun w => ({z, w} : Finset (Fin 13)) ∈ E).card =
        (if ({z, a} : Finset (Fin 13)) ∈ E then 1 else 0) + (if ({z, b} : Finset (Fin 13)) ∈ E then 1 else 0) := fun z => by
      rw [Finset.card_filter, Finset.sum_pair hab]
    rw [hcf x, hcf y]
    by_cases hxa : ({x, a} : Finset (Fin 13)) ∈ E <;> by_cases hxb : ({x, b} : Finset (Fin 13)) ∈ E <;>
      by_cases hya : ({y, a} : Finset (Fin 13)) ∈ E <;> by_cases hyb : ({y, b} : Finset (Fin 13)) ∈ E <;>
      simp [hxa, hxb, hya, hyb] at h1 h2 ⊢
  have hsum_deg : ∀ z ∈ V \ mVerts M, gDeg E V z = ∑ e ∈ M, (e.filter fun w => ({z, w} : Finset (Fin 13)) ∈ E).card := fun z hz => by
    dsimp only [gDeg]; rw [hsub_mv z hz, mVerts, Finset.filter_biUnion]
    exact Finset.card_biUnion fun e₁ h1 e₂ h2 hne =>
      Finset.disjoint_filter_filter (hM.2.2 e₁ h1 e₂ h2 hne)
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← hsum_deg x hx, ← hsum_deg y hy, ← card_mVerts hE2 hM] at hsum
  have hsp := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM)
  omega

private lemma lex_k46_low_deg {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} (hV10 : V.card = 10)
    {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {x y : Fin 13} (hx : x ∈ Ps j \ mVerts M) (hy : y ∈ Ps j \ mVerts M) (hxy : x ≠ y)
    (hdx : 4 ≤ gDeg E V x) (hdy : 4 ≤ gDeg E V y) :
    (∃ I : Finset (Fin 13), I ⊆ Ps j ∧ I.card = 6 ∧
      (∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ E) ∧
      (∀ v ∈ I, gDeg E V v ≤ 4)) ∨
    (∃ S : Finset (Fin 13), S ⊆ Ps j ∧ 8 ≤ S.card ∧
      (∀ v ∈ S, gDeg E V v ≤ 4)) := by
  have hxV : x ∈ V \ mVerts M := Finset.mem_sdiff.mpr ⟨hPsub j (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  have hyV : y ∈ V \ mVerts M := Finset.mem_sdiff.mpr ⟨hPsub j (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
  have hpair := lex_pair_deg_le hE2 hM hmax hxV hyV hxy
  have h2unm : 2 ≤ (V \ mVerts M).card := by
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ V \ mVerts M := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hxV; exact hyV
    exact (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
  have hunm2 : (V \ mVerts M).card = 2 := by omega
  have hV_unm_eq : V \ mVerts M = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hxV; exact hyV)
      (by rw [hunm2, Finset.card_pair hxy])).symm
  have hdx4 : gDeg E V x = 4 := by omega
  have hdy4 : gDeg E V y = 4 := by omega
  have hM4 : M.card = 4 := by
    have h1 := card_mVerts hE2 hM; have h2 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM); omega
  -- Helper: no length-5 augmenting path `x - p1 - q1 - p2 - q2 - y` across two distinct edges `e1, e2 ∈ M`!
  have hno_aug5 : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ p₁ q₁ p₂ q₂,
      e₁ = {p₁, q₁} → p₁ ≠ q₁ → e₂ = {p₂, q₂} → p₂ ≠ q₂ →
      ({x, p₁} : Finset (Fin 13)) ∈ E → ({q₁, p₂} : Finset (Fin 13)) ∈ E → ({q₂, y} : Finset (Fin 13)) ∈ E → False := by
    intro e₁ he1 e₂ he2 he12 p₁ q₁ p₂ q₂ h1eq hpq1 h2eq hpq2 hxp1 hq1p2 hq2y
    have hdj12 : Disjoint e₁ e₂ := hM.2.2 e₁ he1 e₂ he2 he12
    have hnotM_xy : ∀ v ∈ e₁ ∪ e₂, v ≠ x ∧ v ≠ y := fun v hv => by
      have hvM : v ∈ mVerts M := by
        rcases Finset.mem_union.mp hv with h | h
        · exact Finset.mem_biUnion.mpr ⟨e₁, he1, h⟩
        · exact Finset.mem_biUnion.mpr ⟨e₂, he2, h⟩
      exact ⟨fun h => (Finset.mem_sdiff.mp hxV).2 (h ▸ hvM), fun h => (Finset.mem_sdiff.mp hyV).2 (h ▸ hvM)⟩
    have hp1_1 : p₁ ∈ e₁ := h1eq ▸ Finset.mem_insert_self _ _
    have hq1_1 : q₁ ∈ e₁ := h1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hp2_2 : p₂ ∈ e₂ := h2eq ▸ Finset.mem_insert_self _ _
    have hq2_2 : q₂ ∈ e₂ := h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hnot12 : ∀ a ∈ e₁, ∀ b ∈ e₂, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdj12 ha (h ▸ hb)
    let Mrem := (M.erase e₁).erase e₂
    let f1 : Finset (Fin 13) := {x, p₁}
    let f2 : Finset (Fin 13) := {q₁, p₂}
    let f3 : Finset (Fin 13) := {q₂, y}
    have hdj_f12 : Disjoint f1 f2 := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [f1, f2, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h := h1.symm.trans h2
      · exact (hnotM_xy q₁ (Finset.mem_union_left _ hq1_1)).1 h.symm
      · exact (hnotM_xy p₂ (Finset.mem_union_right _ hp2_2)).1 h.symm
      · exact hpq1 h
      · exact hnot12 p₁ hp1_1 p₂ hp2_2 h
    have hdj_f13 : Disjoint f1 f3 := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [f1, f3, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h := h1.symm.trans h2
      · exact (hnotM_xy q₂ (Finset.mem_union_right _ hq2_2)).1 h.symm
      · exact hxy h
      · exact hnot12 p₁ hp1_1 q₂ hq2_2 h
      · exact (hnotM_xy p₁ (Finset.mem_union_left _ hp1_1)).2 h
    have hdj_f23 : Disjoint f2 f3 := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [f2, f3, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h := h1.symm.trans h2
      · exact hnot12 q₁ hq1_1 q₂ hq2_2 h
      · exact (hnotM_xy q₁ (Finset.mem_union_left _ hq1_1)).2 h
      · exact hpq2 h
      · exact (hnotM_xy p₂ (Finset.mem_union_right _ hp2_2)).2 h
    have hdj_rem : ∀ f, f ⊆ insert x (insert y (e₁ ∪ e₂)) → ∀ e' ∈ Mrem, Disjoint f e' := fun f hf e' he' => by
      have he'M : e' ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he')
      have hne2 : e' ≠ e₂ := (Finset.mem_erase.mp he').1
      have hne1 : e' ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he')).1
      refine Finset.disjoint_left.mpr fun z hzf hze' => ?_
      have hz := hf hzf; simp only [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | rfl | hz1 | hz2
      · exact (Finset.mem_sdiff.mp hxV).2 (Finset.mem_biUnion.mpr ⟨e', he'M, hze'⟩)
      · exact (Finset.mem_sdiff.mp hyV).2 (Finset.mem_biUnion.mpr ⟨e', he'M, hze'⟩)
      · exact Finset.disjoint_left.mp (hM.2.2 e₁ he1 e' he'M hne1.symm) hz1 hze'
      · exact Finset.disjoint_left.mp (hM.2.2 e₂ he2 e' he'M hne2.symm) hz2 hze'
    have hf1_sub : f1 ⊆ insert x (insert y (e₁ ∪ e₂)) := fun z hz => by
      simp only [f1, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp1_1))
    have hf2_sub : f2 ⊆ insert x (insert y (e₁ ∪ e₂)) := fun z hz => by
      simp only [f2, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hq1_1))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp2_2))
    have hf3_sub : f3 ⊆ insert x (insert y (e₁ ∪ e₂)) := fun z hz => by
      simp only [f3, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq2_2))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hU_sub_V : insert x (insert y (e₁ ∪ e₂)) ⊆ V := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | rfl | h | h
      · exact (Finset.mem_sdiff.mp hxV).1
      · exact (Finset.mem_sdiff.mp hyV).1
      · exact hM.2.1 e₁ he1 h
      · exact hM.2.1 e₂ he2 h
    let M' := insert f1 (insert f2 (insert f3 Mrem))
    have hM' : IsMatchOn E V M' := by
      refine ⟨Finset.insert_subset hxp1 (Finset.insert_subset hq1p2 (Finset.insert_subset hq2y
        ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hM.1)))),
        fun e' he' => ?_, fun a ha b hb hab => ?_⟩
      · rcases Finset.mem_insert.mp he' with rfl | he'
        · exact hf1_sub.trans hU_sub_V
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · exact hf2_sub.trans hU_sub_V
          · rcases Finset.mem_insert.mp he' with rfl | he'
            · exact hf3_sub.trans hU_sub_V
            · exact hM.2.1 e' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'))
      · rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · rcases Finset.mem_insert.mp hb with rfl | hb; exact hdj_f12
          rcases Finset.mem_insert.mp hb with rfl | hb; exact hdj_f13; exact hdj_rem f1 hf1_sub b hb
        · rcases Finset.mem_insert.mp ha with rfl | ha; exact hdj_f12.symm
          rcases Finset.mem_insert.mp ha with rfl | ha; exact hdj_f13.symm; exact (hdj_rem f1 hf1_sub a ha).symm
        · rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · rcases Finset.mem_insert.mp hb with rfl | hb; exact hdj_f23; exact hdj_rem f2 hf2_sub b hb
          · rcases Finset.mem_insert.mp ha with rfl | ha; exact hdj_f23.symm; exact (hdj_rem f2 hf2_sub a ha).symm
          · rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
            · exact (hab rfl).elim
            · exact hdj_rem f3 hf3_sub b hb
            · exact (hdj_rem f3 hf3_sub a ha).symm
            · exact hM.2.2 a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
                b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)) hab
    have hnot_rem : ∀ f, f ⊆ insert x (insert y (e₁ ∪ e₂)) → f.Nonempty → f ∉ Mrem := fun f hf hne hmem => by
      obtain ⟨z, hzf⟩ := hne; exact Finset.disjoint_left.mp (hdj_rem f hf f hmem) hzf hzf
    have hf3_not : f3 ∉ Mrem := hnot_rem f3 hf3_sub ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hf2_not : f2 ∉ insert f3 Mrem := fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.disjoint_left.mp hdj_f23 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      · exact hnot_rem f2 hf2_sub ⟨q₁, Finset.mem_insert_self _ _⟩ h
    have hf1_not : f1 ∉ insert f2 (insert f3 Mrem) := fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.disjoint_left.mp hdj_f12 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp h with h | h
        · exact Finset.disjoint_left.mp hdj_f13 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
        · exact hnot_rem f1 hf1_sub ⟨x, Finset.mem_insert_self _ _⟩ h
    have hc := lex_max_card hmax hM'
    dsimp only [M', Mrem] at hc
    rw [Finset.card_insert_of_notMem hf1_not, Finset.card_insert_of_notMem hf2_not,
      Finset.card_insert_of_notMem hf3_not,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he12.symm, he2⟩),
      Finset.card_erase_of_mem he1] at hc; omega
  -- Helper: deg_e(x) + deg_e(y) = 2 for every e ∈ M, and no cross-edge!
  have hsub_mv : ∀ z ∈ V \ mVerts M,
      gDeg E V z = ∑ e ∈ M, (e.filter fun w => ({z, w} : Finset (Fin 13)) ∈ E).card := fun z hz => by
    dsimp only [gDeg]
    have heq : V.filter (fun w => ({z, w} : Finset (Fin 13)) ∈ E) = (mVerts M).filter (fun w => ({z, w} : Finset (Fin 13)) ∈ E) := by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hwV, hzw⟩ => ⟨by by_contra hnot; exact lex_no_unmatched_edge hE2 hM hmax hz (Finset.mem_sdiff.mpr ⟨hwV, hnot⟩) hzw, hzw⟩,
        fun ⟨hwM, hzw⟩ => ⟨mVerts_subset hM hwM, hzw⟩⟩
    rw [heq, mVerts, Finset.filter_biUnion]
    exact Finset.card_biUnion fun e₁ h1 e₂ h2 hne => Finset.disjoint_filter_filter (hM.2.2 e₁ h1 e₂ h2 hne)
  have hno_cross : ∀ e ∈ M, ∀ a b, e = {a, b} → a ≠ b →
      ¬ (({x, a} : Finset (Fin 13)) ∈ E ∧ ({y, b} : Finset (Fin 13)) ∈ E) := fun e heM a b heq hab ⟨hxa, hyb⟩ => by
    subst heq
    have ha_nx : a ≠ x := fun h => (Finset.mem_sdiff.mp hxV).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, h ▸ Finset.mem_insert_self _ _⟩)
    have hb_ny : b ≠ y := fun h => (Finset.mem_sdiff.mp hyV).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    have ha_ny : a ≠ y := fun h => (Finset.mem_sdiff.mp hyV).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, h ▸ Finset.mem_insert_self _ _⟩)
    have hb_nx : b ≠ x := fun h => (Finset.mem_sdiff.mp hxV).2 (Finset.mem_biUnion.mpr ⟨{a, b}, heM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    have hdj : Disjoint ({x, a} : Finset (Fin 13)) {y, b} := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first | exact hxy h | exact hb_nx h.symm | exact ha_ny h | exact hab h
    let M' := insert {x, a} (insert {y, b} (M.erase {a, b}))
    have hM' : IsMatchOn E V M' := by
      refine ⟨Finset.insert_subset hxa (Finset.insert_subset hyb ((Finset.erase_subset _ _).trans hM.1)), fun e' he' => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩
      · rcases Finset.mem_insert.mp he' with rfl | he'
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact (Finset.mem_sdiff.mp hxV).1; exact hM.2.1 _ heM (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact (Finset.mem_sdiff.mp hyV).1; exact hM.2.1 _ heM (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact hM.2.1 e' (Finset.mem_of_mem_erase he')
      · have hd_er : ∀ (u w : Fin 13) (_hu : u ∈ V \ mVerts M) (_hw : w ∈ ({a, b} : Finset (Fin 13))) (e' : Finset (Fin 13)), e' ∈ M.erase {a, b} →
            Disjoint ({u, w} : Finset (Fin 13)) e' := fun u w hu hw e' he' =>
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨e', Finset.mem_of_mem_erase he', hz2⟩)
            · exact Finset.disjoint_left.mp (hM.2.2 _ heM e' (Finset.mem_of_mem_erase he') (Ne.symm (Finset.mem_erase.mp he').1)) hw hz2
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · rcases Finset.mem_insert.mp h2' with rfl | h2''; exact hdj; exact hd_er x a hxV (Finset.mem_insert_self _ _) e₂ h2''
        · rcases Finset.mem_insert.mp h1' with rfl | h1''; exact hdj.symm; exact (hd_er x a hxV (Finset.mem_insert_self _ _) e₁ h1'').symm
        · rcases Finset.mem_insert.mp h1' with rfl | h1'' <;> rcases Finset.mem_insert.mp h2' with rfl | h2''
          · exact (hne rfl).elim
          · exact hd_er y b hyV (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e₂ h2''
          · exact (hd_er y b hyV (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e₁ h1'').symm
          · exact hM.2.2 e₁ (Finset.mem_of_mem_erase h1'') e₂ (Finset.mem_of_mem_erase h2'') hne
    have hnot1 : ({y, b} : Finset (Fin 13)) ∉ M.erase {a, b} := fun h =>
      (Finset.mem_sdiff.mp hyV).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
    have hnot2 : ({x, a} : Finset (Fin 13)) ∉ insert {y, b} (M.erase {a, b}) := fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.disjoint_left.mp hdj (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp hxV).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
    have hc := lex_max_card hmax hM'
    dsimp only [M'] at hc
    rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem heM] at hc; omega
  have hper_le2 : ∀ e ∈ M, (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
      (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card ≤ 2 := fun e heM => by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e (hM.1 heM))
    have h1 := hno_cross _ heM a b rfl hab
    have h2 := hno_cross _ heM b a (Finset.pair_comm a b) hab.symm
    have hcf : ∀ z, (({a, b} : Finset (Fin 13)).filter fun w => ({z, w} : Finset (Fin 13)) ∈ E).card =
        (if ({z, a} : Finset (Fin 13)) ∈ E then 1 else 0) + (if ({z, b} : Finset (Fin 13)) ∈ E then 1 else 0) := fun z => by
      rw [Finset.card_filter, Finset.sum_pair hab]
    rw [hcf x, hcf y]
    by_cases hxa : ({x, a} : Finset (Fin 13)) ∈ E <;> by_cases hxb : ({x, b} : Finset (Fin 13)) ∈ E <;>
      by_cases hya : ({y, a} : Finset (Fin 13)) ∈ E <;> by_cases hyb : ({y, b} : Finset (Fin 13)) ∈ E <;>
      simp [hxa, hxb, hya, hyb] at h1 h2 ⊢
  have hper_eq2 : ∀ e ∈ M, (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
      (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card = 2 := fun e heM => by
    by_contra hne
    have hlt : (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
        (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card ≤ 1 := by have := hper_le2 e heM; omega
    have hsum := Finset.add_sum_erase M (fun e' => (e'.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
      (e'.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card) heM
    have hrest : ∑ e' ∈ M.erase e, ((e'.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
        (e'.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card) ≤ 2 * (M.erase e).card := by
      calc _ ≤ ∑ _e' ∈ M.erase e, 2 := Finset.sum_le_sum fun e' he' => hper_le2 e' (Finset.mem_of_mem_erase he')
        _ = 2 * (M.erase e).card := by simp [mul_comm]
    rw [Finset.card_erase_of_mem heM] at hrest
    have htot : ∑ e' ∈ M, ((e'.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
        (e'.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card) = gDeg E V x + gDeg E V y := by
      rw [Finset.sum_add_distrib, ← hsub_mv x hxV, ← hsub_mv y hyV]
    omega
  -- Partition M into Mx (deg_x = 2), My (deg_x = 0, deg_y = 2), M1 (deg_x = 1, deg_y = 1)!
  set Mx := M.filter fun e => (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card = 2
  set My := M.filter fun e => (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card = 0
  set M1 := M.filter fun e => (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card = 1
  have hM_part : ∀ e ∈ M, e ∈ Mx ∨ e ∈ My ∨ e ∈ M1 := fun e he => by
    have h1 := hper_eq2 e he
    have h2 : (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hE2 e (hM.1 he)])
    simp only [Mx, My, M1, Finset.mem_filter]
    have : (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card = 2 ∨
        (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card = 0 ∨
        (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card = 1 := by omega
    rcases this with h | h | h; exact Or.inl ⟨he, h⟩; exact Or.inr (Or.inl ⟨he, h⟩); exact Or.inr (Or.inr ⟨he, h⟩)
  have hMx_My_dj : Disjoint Mx My := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hMx_M1_dj : Disjoint Mx M1 := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hMy_M1_dj : Disjoint My M1 := Finset.disjoint_left.mpr fun e h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hM_union : M = Mx ∪ (My ∪ M1) := by
    ext e; simp only [Finset.mem_union]
    exact ⟨fun he => by rcases hM_part e he with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
      fun h => by rcases h with h | h | h <;> exact (Finset.mem_filter.mp h).1⟩
  have hM_cards : Mx.card + My.card + M1.card = 4 := by
    have := congrArg Finset.card hM_union
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hMx_My_dj, hMx_M1_dj⟩),
      Finset.card_union_of_disjoint hMy_M1_dj, hM4] at this; omega
  have hMx_eq_My : Mx.card = My.card := by
    have hsum := hsub_mv x hxV
    rw [hdx4, hM_union, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hMx_My_dj, hMx_M1_dj⟩),
      Finset.sum_union hMy_M1_dj,
      Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2,
      Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2,
      Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2] at hsum
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    change 4 = Mx.card * 2 + (My.card * 0 + M1.card * 1) at hsum
    omega
  -- Characterize endpoints of Mx, My, M1:
  have hMx_spec : ∀ e ∈ Mx, ∀ v ∈ e, ({x, v} : Finset (Fin 13)) ∈ E ∧ ({y, v} : Finset (Fin 13)) ∉ E ∧ v ∈ Ps j := fun e he v hv => by
    obtain ⟨heM, hcx⟩ := Finset.mem_filter.mp he
    have heq_f : e.filter (fun w => ({x, w} : Finset (Fin 13)) ∈ E) = e :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcx, hE2 e (hM.1 heM)])
    have hv' : v ∈ e.filter (fun w => ({x, w} : Finset (Fin 13)) ∈ E) := by rwa [heq_f]
    have hxv : ({x, v} : Finset (Fin 13)) ∈ E := (Finset.mem_filter.mp hv').2
    have hcy : (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card = 0 := by have := hper_eq2 e heM; omega
    have hyv : ({y, v} : Finset (Fin 13)) ∉ E := fun h => by
      have : 0 < (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
      omega
    obtain ⟨w, _, hne, hew, _⟩ := exists_unique_partner hE2 hM (Finset.mem_biUnion.mpr ⟨e, heM, hv⟩)
    have he_eq : e = {w, v} := by
      by_contra hne_e
      exact Finset.disjoint_left.mp (hM.2.2 e heM _ hew (by rwa [Finset.pair_comm])) hv (Finset.mem_insert_self _ _)
    have hw' : w ∈ e.filter (fun u => ({x, u} : Finset (Fin 13)) ∈ E) := by
      rw [heq_f, he_eq]; exact Finset.mem_insert_self _ _
    have hxw : ({x, w} : Finset (Fin 13)) ∈ E := (Finset.mem_filter.mp hw').2
    exact ⟨hxv, hyv, lex_no_swap_outside hE2 hMono hPsub hM hmax j hx (Finset.pair_comm v w ▸ hew) hxw⟩
  have hMy_spec : ∀ e ∈ My, ∀ v ∈ e, ({y, v} : Finset (Fin 13)) ∈ E ∧ ({x, v} : Finset (Fin 13)) ∉ E ∧ v ∈ Ps j := fun e he v hv => by
    obtain ⟨heM, hcx⟩ := Finset.mem_filter.mp he
    have hcy : (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card = 2 := by have := hper_eq2 e heM; omega
    have heq_f : e.filter (fun w => ({y, w} : Finset (Fin 13)) ∈ E) = e :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcy, hE2 e (hM.1 heM)])
    have hv' : v ∈ e.filter (fun w => ({y, w} : Finset (Fin 13)) ∈ E) := by rwa [heq_f]
    have hyv : ({y, v} : Finset (Fin 13)) ∈ E := (Finset.mem_filter.mp hv').2
    have hxv : ({x, v} : Finset (Fin 13)) ∉ E := fun h => by
      have : 0 < (e.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
      omega
    obtain ⟨w, _, hne, hew, _⟩ := exists_unique_partner hE2 hM (Finset.mem_biUnion.mpr ⟨e, heM, hv⟩)
    have he_eq : e = {w, v} := by
      by_contra hne_e
      exact Finset.disjoint_left.mp (hM.2.2 e heM _ hew (by rwa [Finset.pair_comm])) hv (Finset.mem_insert_self _ _)
    have hw' : w ∈ e.filter (fun u => ({y, u} : Finset (Fin 13)) ∈ E) := by
      rw [heq_f, he_eq]; exact Finset.mem_insert_self _ _
    have hyw : ({y, w} : Finset (Fin 13)) ∈ E := (Finset.mem_filter.mp hw').2
    exact ⟨hyv, hxv, lex_no_swap_outside hE2 hMono hPsub hM hmax j hy (Finset.pair_comm v w ▸ hew) hyw⟩
  have hM1_spec : ∀ e ∈ M1, ∃ a b, e = {a, b} ∧ a ≠ b ∧
      ({x, a} : Finset (Fin 13)) ∈ E ∧ ({y, a} : Finset (Fin 13)) ∈ E ∧
      ({x, b} : Finset (Fin 13)) ∉ E ∧ ({y, b} : Finset (Fin 13)) ∉ E ∧ b ∈ Ps j := fun e he => by
    obtain ⟨heM, hcx⟩ := Finset.mem_filter.mp he
    have hcy : (e.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card = 1 := by have := hper_eq2 e heM; omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e (hM.1 heM))
    have h1 := hno_cross _ heM a b rfl hab
    have h2 := hno_cross _ heM b a (Finset.pair_comm a b) hab.symm
    have hcf : ∀ z, (({a, b} : Finset (Fin 13)).filter fun w => ({z, w} : Finset (Fin 13)) ∈ E).card =
        (if ({z, a} : Finset (Fin 13)) ∈ E then 1 else 0) + (if ({z, b} : Finset (Fin 13)) ∈ E then 1 else 0) := fun z => by
      rw [Finset.card_filter, Finset.sum_pair hab]
    rw [hcf x] at hcx; rw [hcf y] at hcy
    by_cases hxa : ({x, a} : Finset (Fin 13)) ∈ E
    · have hxb : ({x, b} : Finset (Fin 13)) ∉ E := by intro h; simp [hxa, h] at hcx
      have hyb : ({y, b} : Finset (Fin 13)) ∉ E := fun h => h1 ⟨hxa, h⟩
      have hya : ({y, a} : Finset (Fin 13)) ∈ E := by by_contra h; simp [h, hyb] at hcy
      exact ⟨a, b, rfl, hab, hxa, hya, hxb, hyb, lex_no_swap_outside hE2 hMono hPsub hM hmax j hx heM hxa⟩
    · have hxb : ({x, b} : Finset (Fin 13)) ∈ E := by by_contra h; simp [hxa, h] at hcx
      have hya : ({y, a} : Finset (Fin 13)) ∉ E := fun h => h2 ⟨hxb, h⟩
      have hyb : ({y, b} : Finset (Fin 13)) ∈ E := by by_contra h; simp [hya, h] at hcy
      exact ⟨b, a, Finset.pair_comm a b, hab.symm, hxb, hyb, hxa, hya,
        lex_no_swap_outside hE2 hMono hPsub hM hmax j hx (Finset.pair_comm a b ▸ heM) hxb⟩
  -- Define Apart (the a_e endpoints of M1) and Bpart (the b_e endpoints of M1)!
  set Apart := (M1.biUnion id).filter fun v => ({x, v} : Finset (Fin 13)) ∈ E
  set Bpart := (M1.biUnion id).filter fun v => ({x, v} : Finset (Fin 13)) ∉ E
  set Xpart := insert x (Mx.biUnion id)
  set Ypart := insert y (My.biUnion id)
  have hApart_card : Apart.card = M1.card := by
    dsimp only [Apart]
    rw [Finset.filter_biUnion]
    have hpd : (M1 : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => (id a).filter fun v => ({x, v} : Finset (Fin 13)) ∈ E) :=
      fun e₁ h1 e₂ h2 hne => Finset.disjoint_left.mpr fun v h1v h2v =>
        Finset.disjoint_left.mp (hM.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne)
          (Finset.mem_filter.mp h1v).1 (Finset.mem_filter.mp h2v).1
    rw [Finset.card_biUnion hpd,
      Finset.sum_congr rfl fun e he => show ((id e).filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card = 1 from (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hBpart_card : Bpart.card = M1.card := by
    have hpd : (M1 : Set (Finset (Fin 13))).PairwiseDisjoint id :=
      fun e₁ h1 e₂ h2 hne => hM.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne
    have htot : (M1.biUnion id).card = 2 * M1.card := by
      rw [Finset.card_biUnion hpd, Finset.sum_congr rfl fun e he => show (id e).card = 2 from hE2 e (hM.1 (Finset.mem_filter.mp he).1),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hsp := Finset.card_filter_add_card_filter_not (s := M1.biUnion id) (p := fun v => ({x, v} : Finset (Fin 13)) ∈ E)
    change Apart.card + Bpart.card = (M1.biUnion id).card at hsp
    omega
  have hXpart_card : Xpart.card = 1 + 2 * Mx.card := by
    have hpd : (Mx : Set (Finset (Fin 13))).PairwiseDisjoint id :=
      fun e₁ h1 e₂ h2 hne => hM.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne
    have hnot : x ∉ Mx.biUnion id := fun h =>
      (Finset.mem_sdiff.mp hxV).2 (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _) h)
    dsimp only [Xpart]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion hpd,
      Finset.sum_congr rfl fun e he => show (id e).card = 2 from hE2 e (hM.1 (Finset.mem_filter.mp he).1),
      Finset.sum_const, smul_eq_mul, mul_comm, add_comm]
  have hYpart_card : Ypart.card = 1 + 2 * My.card := by
    have hpd : (My : Set (Finset (Fin 13))).PairwiseDisjoint id :=
      fun e₁ h1 e₂ h2 hne => hM.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne
    have hnot : y ∉ My.biUnion id := fun h =>
      (Finset.mem_sdiff.mp hyV).2 (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _) h)
    dsimp only [Ypart]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion hpd,
      Finset.sum_congr rfl fun e he => show (id e).card = 2 from hE2 e (hM.1 (Finset.mem_filter.mp he).1),
      Finset.sum_const, smul_eq_mul, mul_comm, add_comm]
  -- Pairwise disjointness of Xpart, Ypart, Bpart, Apart and their union = V!
  have hV_eq_4 : V = Xpart ∪ Ypart ∪ Bpart ∪ Apart := by
    ext v; simp only [Finset.mem_union, Xpart, Ypart, Bpart, Apart, Finset.mem_insert, Finset.mem_filter, Finset.mem_biUnion, id]
    constructor
    · intro hv
      by_cases hvM : v ∈ mVerts M
      · obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hvM
        rcases hM_part e heM with h1 | h2 | h3
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, h1, hve⟩)))
        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨e, h2, hve⟩)))
        · by_cases hxv : ({x, v} : Finset (Fin 13)) ∈ E
          · exact Or.inr ⟨⟨e, h3, hve⟩, hxv⟩
          · exact Or.inl (Or.inr ⟨⟨e, h3, hve⟩, hxv⟩)
      · have hvu : v ∈ ({x, y} : Finset (Fin 13)) := hV_unm_eq ▸ Finset.mem_sdiff.mpr ⟨hv, hvM⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvu
        rcases hvu with rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · intro h
      rcases h with (((rfl | ⟨e, he, hve⟩) | (rfl | ⟨e, he, hve⟩)) | ⟨⟨e, he, hve⟩, _⟩) | ⟨⟨e, he, hve⟩, _⟩
      · exact (Finset.mem_sdiff.mp hxV).1
      · exact hM.2.1 e (Finset.mem_filter.mp he).1 hve
      · exact (Finset.mem_sdiff.mp hyV).1
      · exact hM.2.1 e (Finset.mem_filter.mp he).1 hve
      · exact hM.2.1 e (Finset.mem_filter.mp he).1 hve
      · exact hM.2.1 e (Finset.mem_filter.mp he).1 hve
  -- Non-edges between Xpart, Ypart, Bpart (and inside Bpart)!
  have hB_props : ∀ v ∈ Bpart, ∃ e ∈ M1, ∃ a, e = {a, v} ∧ a ≠ v ∧
      ({x, a} : Finset (Fin 13)) ∈ E ∧ ({y, a} : Finset (Fin 13)) ∈ E ∧
      ({x, v} : Finset (Fin 13)) ∉ E ∧ ({y, v} : Finset (Fin 13)) ∉ E ∧ v ∈ Ps j := fun v hv => by
    obtain ⟨hvM1, hxv⟩ := Finset.mem_filter.mp hv
    obtain ⟨e, he1, hve⟩ := Finset.mem_biUnion.mp hvM1
    obtain ⟨a, b, heq, hab, hxa, hya, hxb, hyb, hbP⟩ := hM1_spec e he1
    have hve' : v ∈ ({a, b} : Finset (Fin 13)) := heq ▸ hve
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
    rcases hve' with rfl | rfl
    · exact (hxv hxa).elim
    · exact ⟨e, he1, a, heq, hab, hxa, hya, hxb, hyb, hbP⟩
  have hno_XY : ∀ p ∈ Xpart, ∀ q ∈ Ypart, ({p, q} : Finset (Fin 13)) ∉ E := fun p hp q hq hpq => by
    rcases Finset.mem_insert.mp hp with hp' | hpMx <;> rcases Finset.mem_insert.mp hq with hq' | hqMy
    · rw [hp', hq'] at hpq; exact lex_no_unmatched_edge hE2 hM hmax hxV hyV hpq
    · rw [hp'] at hpq; obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.mp hqMy; exact (hMy_spec e he q hqe).2.1 hpq
    · rw [hq'] at hpq; obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hpMx; exact (hMx_spec e he p hpe).2.1 (Finset.pair_comm p y ▸ hpq)
    · obtain ⟨e₁, he1, hp1⟩ := Finset.mem_biUnion.mp hpMx
      obtain ⟨e₂, he2, hq2⟩ := Finset.mem_biUnion.mp hqMy
      have he12 : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hMx_My_dj he1 (h ▸ he2)
      obtain ⟨p', _, hpp', he1p', _⟩ := exists_unique_partner hE2 hM (Finset.mem_biUnion.mpr ⟨e₁, (Finset.mem_filter.mp he1).1, hp1⟩)
      obtain ⟨q', _, hqq', he2q', _⟩ := exists_unique_partner hE2 hM (Finset.mem_biUnion.mpr ⟨e₂, (Finset.mem_filter.mp he2).1, hq2⟩)
      have he1_eq : e₁ = {p', p} := by
        by_contra hne; exact Finset.disjoint_left.mp (hM.2.2 e₁ (Finset.mem_filter.mp he1).1 _ he1p' (by rwa [Finset.pair_comm])) hp1 (Finset.mem_insert_self _ _)
      have he2_eq : e₂ = {q, q'} := by
        by_contra hne; exact Finset.disjoint_left.mp (hM.2.2 e₂ (Finset.mem_filter.mp he2).1 _ he2q' hne) hq2 (Finset.mem_insert_self _ _)
      exact hno_aug5 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 he12 p' p q q'
        he1_eq hpp' he2_eq hqq'.symm (hMx_spec e₁ he1 p' (he1_eq ▸ Finset.mem_insert_self _ _)).1 hpq
        (Finset.pair_comm y q' ▸ (hMy_spec e₂ he2 q' (he2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1)
  have hno_XB : ∀ p ∈ Xpart, ∀ b ∈ Bpart, ({p, b} : Finset (Fin 13)) ∉ E := fun p hp b hb hpb => by
    obtain ⟨e₂, he2, a₂, he2eq, ha2b, _, hya2, hxb, _, _⟩ := hB_props b hb
    rcases Finset.mem_insert.mp hp with rfl | hpMx
    · exact hxb hpb
    · obtain ⟨e₁, he1, hp1⟩ := Finset.mem_biUnion.mp hpMx
      have he12 : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hMx_M1_dj he1 (h ▸ he2)
      obtain ⟨p', _, hpp', he1p', _⟩ := exists_unique_partner hE2 hM (Finset.mem_biUnion.mpr ⟨e₁, (Finset.mem_filter.mp he1).1, hp1⟩)
      have he1_eq : e₁ = {p', p} := by
        by_contra hne; exact Finset.disjoint_left.mp (hM.2.2 e₁ (Finset.mem_filter.mp he1).1 _ he1p' (by rwa [Finset.pair_comm])) hp1 (Finset.mem_insert_self _ _)
      exact hno_aug5 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 he12 p' p b a₂
        he1_eq hpp' (Finset.pair_comm a₂ b ▸ he2eq) ha2b.symm
        (hMx_spec e₁ he1 p' (he1_eq ▸ Finset.mem_insert_self _ _)).1 hpb (Finset.pair_comm y a₂ ▸ hya2)
  have hno_YB : ∀ q ∈ Ypart, ∀ b ∈ Bpart, ({q, b} : Finset (Fin 13)) ∉ E := fun q hq b hb hqb => by
    obtain ⟨e₁, he1, a₁, he1eq, ha1b, hxa1, _, _, hyb, _⟩ := hB_props b hb
    rcases Finset.mem_insert.mp hq with rfl | hqMy
    · exact hyb hqb
    · obtain ⟨e₂, he2, hq2⟩ := Finset.mem_biUnion.mp hqMy
      have he12 : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hMy_M1_dj he2 (h ▸ he1)
      obtain ⟨q', _, hqq', he2q', _⟩ := exists_unique_partner hE2 hM (Finset.mem_biUnion.mpr ⟨e₂, (Finset.mem_filter.mp he2).1, hq2⟩)
      have he2_eq : e₂ = {q, q'} := by
        by_contra hne; exact Finset.disjoint_left.mp (hM.2.2 e₂ (Finset.mem_filter.mp he2).1 _ he2q' hne) hq2 (Finset.mem_insert_self _ _)
      exact hno_aug5 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 he12 a₁ b q q'
        he1eq ha1b he2_eq hqq'.symm hxa1 (Finset.pair_comm q b ▸ hqb)
        (Finset.pair_comm y q' ▸ (hMy_spec e₂ he2 q' (he2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1)
  have hno_BB : ∀ b₁ ∈ Bpart, ∀ b₂ ∈ Bpart, ({b₁, b₂} : Finset (Fin 13)) ∉ E := fun b₁ hb1 b₂ hb2 h12 => by
    obtain ⟨e₁, he1, a₁, he1eq, ha1b, hxa1, _, _, _, _⟩ := hB_props b₁ hb1
    obtain ⟨e₂, he2, a₂, he2eq, ha2b, _, hya2, _, _, _⟩ := hB_props b₂ hb2
    have hne_b : b₁ ≠ b₂ := fun h => by
      have := hE2 _ h12; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    have he12 : e₁ ≠ e₂ := fun h => by
      have hm : b₂ ∈ ({a₁, b₁} : Finset (Fin 13)) := he1eq ▸ h ▸ (he2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | hEq
      · exact (Finset.mem_filter.mp hb2).2 hxa1
      · exact hne_b hEq.symm
    exact hno_aug5 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 he12 a₁ b₁ b₂ a₂
      he1eq ha1b (Finset.pair_comm a₂ b₂ ▸ he2eq) ha2b.symm hxa1 h12 (Finset.pair_comm y a₂ ▸ hya2)
  set S := Xpart ∪ Ypart ∪ Bpart
  have hS_sub : S ⊆ Ps j := fun v hv => by
    rcases Finset.mem_union.mp hv with h1 | hB
    · rcases Finset.mem_union.mp h1 with hX | hY
      · rcases Finset.mem_insert.mp hX with rfl | hMx
        · exact (Finset.mem_sdiff.mp hx).1
        · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hMx; exact (hMx_spec e he v hve).2.2
      · rcases Finset.mem_insert.mp hY with rfl | hMy
        · exact (Finset.mem_sdiff.mp hy).1
        · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hMy; exact (hMy_spec e he v hve).2.2
    · obtain ⟨_, _, _, _, _, _, _, _, _, hvP⟩ := hB_props v hB; exact hvP
  have hXY_dj : Disjoint Xpart Ypart := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases Finset.mem_insert.mp h1 with rfl | h1 <;> rcases Finset.mem_insert.mp h2 with h | h2
    · exact hxy h
    · exact (Finset.mem_sdiff.mp hxV).2 (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _) h2)
    · exact (Finset.mem_sdiff.mp hyV).2 (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _) (h ▸ h1))
    · obtain ⟨e₁, he1, h1v⟩ := Finset.mem_biUnion.mp h1; obtain ⟨e₂, he2, h2v⟩ := Finset.mem_biUnion.mp h2
      have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hMx_My_dj he1 (h ▸ he2)
      exact Finset.disjoint_left.mp (hM.2.2 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 hne) h1v h2v
  have hXB_dj : Disjoint Xpart Bpart := Finset.disjoint_left.mpr fun v h1 h2 => by
    have hvM1 := (Finset.mem_filter.mp h2).1
    rcases Finset.mem_insert.mp h1 with rfl | h1
    · exact (Finset.mem_sdiff.mp hxV).2 (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _) hvM1)
    · obtain ⟨e₁, he1, h1v⟩ := Finset.mem_biUnion.mp h1; obtain ⟨e₂, he2, h2v⟩ := Finset.mem_biUnion.mp hvM1
      have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hMx_M1_dj he1 (h ▸ he2)
      exact Finset.disjoint_left.mp (hM.2.2 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 hne) h1v h2v
  have hYB_dj : Disjoint Ypart Bpart := Finset.disjoint_left.mpr fun v h1 h2 => by
    have hvM1 := (Finset.mem_filter.mp h2).1
    rcases Finset.mem_insert.mp h1 with rfl | h1
    · exact (Finset.mem_sdiff.mp hyV).2 (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.filter_subset _ _) hvM1)
    · obtain ⟨e₁, he1, h1v⟩ := Finset.mem_biUnion.mp h1; obtain ⟨e₂, he2, h2v⟩ := Finset.mem_biUnion.mp hvM1
      have hne : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hMy_M1_dj he1 (h ▸ he2)
      exact Finset.disjoint_left.mp (hM.2.2 e₁ (Finset.mem_filter.mp he1).1 e₂ (Finset.mem_filter.mp he2).1 hne) h1v h2v
  have hS_card : S.card = 6 + 2 * Mx.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXB_dj, hYB_dj⟩),
      Finset.card_union_of_disjoint hXY_dj, hXpart_card, hYpart_card, hBpart_card]; omega
  have hS_deg4 : ∀ v ∈ S, gDeg E V v ≤ 4 := fun v hv => by
    have hno_self : ∀ w, ({w, w} : Finset (Fin 13)) ∉ E := fun w hw => by
      have := hE2 _ hw; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    rcases Finset.mem_union.mp hv with hXY | hB
    · rcases Finset.mem_union.mp hXY with hX | hY
      · have hsub : V.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ E) ⊆ Xpart.erase v ∪ Apart := fun w hw => by
          obtain ⟨hwV, hvw⟩ := Finset.mem_filter.mp hw
          rw [hV_eq_4] at hwV; simp only [S, Finset.mem_union] at hwV
          rcases hwV with ((hwX | hwY) | hwB) | hwA
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hno_self v (h ▸ hvw), hwX⟩)
          · exact (hno_XY v hX w hwY hvw).elim
          · exact (hno_XB v hX w hwB hvw).elim
          · exact Finset.mem_union_right _ hwA
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
          rw [Finset.card_erase_of_mem hX, hXpart_card, hApart_card]; omega))
      · have hsub : V.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ E) ⊆ Ypart.erase v ∪ Apart := fun w hw => by
          obtain ⟨hwV, hvw⟩ := Finset.mem_filter.mp hw
          rw [hV_eq_4] at hwV; simp only [S, Finset.mem_union] at hwV
          rcases hwV with ((hwX | hwY) | hwB) | hwA
          · exact (hno_XY w hwX v hY (Finset.pair_comm v w ▸ hvw)).elim
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hno_self v (h ▸ hvw), hwY⟩)
          · exact (hno_YB v hY w hwB hvw).elim
          · exact Finset.mem_union_right _ hwA
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
          rw [Finset.card_erase_of_mem hY, hYpart_card, hApart_card]; omega))
    · have hsub : V.filter (fun w => ({v, w} : Finset (Fin 13)) ∈ E) ⊆ Apart := fun w hw => by
        obtain ⟨hwV, hvw⟩ := Finset.mem_filter.mp hw
        rw [hV_eq_4] at hwV; simp only [S, Finset.mem_union] at hwV
        rcases hwV with ((hwX | hwY) | hwB) | hwA
        · exact (hno_XB w hwX v hB (Finset.pair_comm v w ▸ hvw)).elim
        · exact (hno_YB w hwY v hB (Finset.pair_comm v w ▸ hvw)).elim
        · exact (hno_BB v hB w hwB hvw).elim
        · exact hwA
      exact (Finset.card_le_card hsub).trans (by omega)
  by_cases hMx0 : Mx.card = 0
  · left
    have hMx_e : Mx = ∅ := Finset.card_eq_zero.mp hMx0
    have hMy_e : My = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨S, hS_sub, by omega, fun a ha b hb => ?_, hS_deg4⟩
    have hX_s : Xpart = {x} := by simp [Xpart, hMx_e]
    have hY_s : Ypart = {y} := by simp [Ypart, hMy_e]
    rcases Finset.mem_union.mp ha with h1a | hBa <;> rcases Finset.mem_union.mp hb with h1b | hBb
    · rcases Finset.mem_union.mp h1a with hXa | hYa <;> rcases Finset.mem_union.mp h1b with hXb | hYb
      · rw [hX_s, Finset.mem_singleton] at hXa hXb; subst hXa; subst hXb
        intro h; have := hE2 _ h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      · exact hno_XY a hXa b hYb
      · exact fun h => hno_XY b hXb a hYa (Finset.pair_comm a b ▸ h)
      · rw [hY_s, Finset.mem_singleton] at hYa hYb; subst hYa; subst hYb
        intro h; have := hE2 _ h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
    · rcases Finset.mem_union.mp h1a with hXa | hYa
      · exact hno_XB a hXa b hBb
      · exact hno_YB a hYa b hBb
    · rcases Finset.mem_union.mp h1b with hXb | hYb
      · exact fun h => hno_XB b hXb a hBa (Finset.pair_comm a b ▸ h)
      · exact fun h => hno_YB b hYb a hBa (Finset.pair_comm a b ▸ h)
    · exact hno_BB a hBa b hBb
  · right; exact ⟨S, hS_sub, by omega, hS_deg4⟩

set_option maxHeartbeats 1500000 in
/-- **Matching Matroid Theorem** on a nested priority chain: a `lexScore`-maximal matching
simultaneously maximizes `|mVerts M ∩ Ps j|` at every priority level `j`. -/
private lemma lex_matroid_max {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn E V M)
    (hmax : ∀ M', IsMatchOn E V M' → lexScore Ps M' ≤ lexScore Ps M)
    (j : Fin k) {M' : Finset (Finset (Fin 13))} (hM' : IsMatchOn E V M') :
    (mVerts M' ∩ Ps j).card ≤ (mVerts M ∩ Ps j).card := by
  -- For any v0 ∈ (mVerts M' \ mVerts M) ∩ Ps j, trace the alternating walk M', M, M', ...!
  let nextIn (N : Finset (Finset (Fin 13))) (v : Fin 13) : Option (Fin 13) :=
    if h : ∃ w, w ≠ v ∧ ({v, w} : Finset (Fin 13)) ∈ N then some (Classical.choose h) else none
  have hnext_spec : ∀ {N : Finset (Finset (Fin 13))}, IsMatchOn E V N → ∀ v w,
      nextIn N v = some w ↔ w ≠ v ∧ ({v, w} : Finset (Fin 13)) ∈ N := fun {N} hN v w => by
    dsimp only [nextIn]; split_ifs with h
    · constructor
      · intro heq; cases heq; exact Classical.choose_spec h
      · intro ⟨hne, he⟩; congr 1
        obtain ⟨u, _, _, _, huniq⟩ := exists_unique_partner hE2 hN (Finset.mem_biUnion.mpr ⟨{v, w}, he, Finset.mem_insert_self _ _⟩)
        exact (huniq _ (Classical.choose_spec h).2).trans (huniq w he).symm
    · constructor
      · intro heq; cases heq
      · intro hw; exact (h ⟨w, hw⟩).elim
  have hnext_none : ∀ {N : Finset (Finset (Fin 13))}, IsMatchOn E V N → ∀ v,
      nextIn N v = none ↔ v ∉ mVerts N := fun {N} hN v => by
    dsimp only [nextIn]; split_ifs with h
    · simp only [false_iff, not_not]
      obtain ⟨w, _, hw⟩ := h; exact Finset.mem_biUnion.mpr ⟨{v, w}, hw, Finset.mem_insert_self _ _⟩
    · simp only [true_iff]; intro hv
      obtain ⟨w, _, hne, hw, _⟩ := exists_unique_partner hE2 hN hv
      exact h ⟨w, hne, hw⟩
  -- For any starting vertex v0 ∈ mVerts M' \ mVerts M, build the maximal alternating walk!
  let altWalk (v₀ : Fin 13) : ℕ → Fin 13 :=
    Nat.rec v₀ fun t cur =>
      match if t % 2 = 0 then nextIn M' cur else nextIn M cur with
      | some nxt => nxt
      | none => cur
  let stepN (t : ℕ) : Finset (Finset (Fin 13)) := if t % 2 = 0 then M' else M
  have hstepN_ok : ∀ t, IsMatchOn E V (stepN t) := fun t => by dsimp only [stepN]; split_ifs; exact hM'; exact hM
  -- Show that for every v0 ∈ mVerts M' \ mVerts M, the walk stops at some EVEN m ≤ 13 with altWalk v0 m ∈ (mVerts M \ mVerts M') ∩ Ps j!
  have hwalk_end : ∀ v₀ ∈ (mVerts M' \ mVerts M) ∩ Ps j,
      ∃ m ≤ 13, m % 2 = 0 ∧ 0 < m ∧
        altWalk v₀ m ∈ (mVerts M \ mVerts M') ∩ Ps j ∧
        (∀ t < m, altWalk v₀ (t + 1) ≠ altWalk v₀ t ∧ ({altWalk v₀ t, altWalk v₀ (t + 1)} : Finset (Fin 13)) ∈ stepN t) := by
    intro v₀ hv0
    have hv0_M' : v₀ ∈ mVerts M' := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv0).1).1
    have hv0_nM : v₀ ∉ mVerts M := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv0).1).2
    have hv0_P : v₀ ∈ Ps j := (Finset.mem_inter.mp hv0).2
    have hstep_of_some : ∀ t w, nextIn (stepN t) (altWalk v₀ t) = some w →
        altWalk v₀ (t + 1) = w ∧ w ≠ altWalk v₀ t ∧ ({altWalk v₀ t, w} : Finset (Fin 13)) ∈ stepN t := fun t w hw => by
      have hspec := (hnext_spec (hstepN_ok t) (altWalk v₀ t) w).mp hw
      have hnxt : altWalk v₀ (t + 1) = w := by
        change (match if t % 2 = 0 then nextIn M' (altWalk v₀ t) else nextIn M (altWalk v₀ t) with | some nxt => nxt | none => altWalk v₀ t) = w
        have hcond : (if t % 2 = 0 then nextIn M' (altWalk v₀ t) else nextIn M (altWalk v₀ t)) = some w := by
          dsimp only [stepN] at hw; split_ifs at hw ⊢ <;> exact hw
        rw [hcond]
      exact ⟨hnxt, hspec.1, hspec.2⟩
    -- Injectivity up to any stopping time L:
    have hwalk_inj : ∀ L, (∀ t < L, (nextIn (stepN t) (altWalk v₀ t)).isSome) →
        ∀ b ≤ L, ∀ a < b, altWalk v₀ a ≠ altWalk v₀ b := by
      intro L hgo b
      induction b with
      | zero => intro _ a ha; omega
      | succ c ih =>
          intro hcL a ha heq
          have hgo_c := hgo c (by omega)
          obtain ⟨wc, hwc⟩ := Option.isSome_iff_exists.mp hgo_c
          obtain ⟨hwc_eq, hwc_ne, hwc_e⟩ := hstep_of_some c wc hwc
          rw [← hwc_eq] at hwc_ne hwc_e
          by_cases ha0 : a = 0
          · subst ha0
            have hc_even : c % 2 = 0 := by
              by_contra hodd
              have : stepN c = M := by dsimp only [stepN]; rw [if_neg hodd]
              rw [this] at hwc_e
              exact hv0_nM (Finset.mem_biUnion.mpr ⟨_, hwc_e, heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
            have h0go := hgo 0 (by omega)
            obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.mp h0go
            obtain ⟨hw0_eq, _, hw0_e⟩ := hstep_of_some 0 w0 hw0
            rw [← hw0_eq] at hw0_e
            have hM'0 : ({v₀, altWalk v₀ 1} : Finset (Fin 13)) ∈ M' := by simpa [stepN, altWalk] using hw0_e
            have hM'c : ({v₀, altWalk v₀ c} : Finset (Fin 13)) ∈ M' := by
              have : stepN c = M' := by dsimp only [stepN]; rw [if_pos hc_even]
              rw [this, Finset.pair_comm, ← heq] at hwc_e; exact hwc_e
            obtain ⟨u, _, _, _, huniq⟩ := exists_unique_partner hE2 hM' hv0_M'
            have h1c : altWalk v₀ 1 = altWalk v₀ c := (huniq _ hM'0).trans (huniq _ hM'c).symm
            by_cases hc0 : c = 0
            · subst hc0; exact hwc_ne heq.symm
            · by_cases hc1 : c = 1
              · subst hc1; omega
              · exact ih (by omega) 1 (by omega) h1c
          · by_cases hpar : (a - 1) % 2 = c % 2
            · obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp (hgo (a - 1) (by omega))
              obtain ⟨hwa_eq, _, hwa_e⟩ := hstep_of_some (a - 1) wa hwa
              rw [← hwa_eq, show a - 1 + 1 = a by omega] at hwa_e
              have hsameN : stepN (a - 1) = stepN c := by dsimp only [stepN]; rw [hpar]
              rw [hsameN] at hwa_e
              have h1e : ({altWalk v₀ a, altWalk v₀ (a - 1)} : Finset (Fin 13)) ∈ stepN c := by
                rw [Finset.pair_comm]; exact hwa_e
              have h2e : ({altWalk v₀ a, altWalk v₀ c} : Finset (Fin 13)) ∈ stepN c := by
                rw [heq, Finset.pair_comm]; exact hwc_e
              obtain ⟨u, _, _, _, huniq⟩ := exists_unique_partner hE2 (hstepN_ok c)
                (Finset.mem_biUnion.mpr ⟨_, h1e, Finset.mem_insert_self _ _⟩)
              exact ih (by omega) (a - 1) (by omega) ((huniq _ h1e).trans (huniq _ h2e).symm)
            · obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp (hgo a (by omega))
              obtain ⟨hwa_eq, _, hwa_e⟩ := hstep_of_some a wa hwa
              rw [← hwa_eq] at hwa_e
              have hsameN : stepN a = stepN c := by dsimp only [stepN]; split_ifs <;> first | rfl | omega
              rw [hsameN] at hwa_e
              have h2e : ({altWalk v₀ a, altWalk v₀ c} : Finset (Fin 13)) ∈ stepN c := by
                rw [heq, Finset.pair_comm]; exact hwc_e
              obtain ⟨u, _, _, _, huniq⟩ := exists_unique_partner hE2 (hstepN_ok c)
                (Finset.mem_biUnion.mpr ⟨_, hwa_e, Finset.mem_insert_self _ _⟩)
              have hEq := (huniq _ hwa_e).trans (huniq _ h2e).symm
              by_cases hlt : a + 1 < c
              · exact ih (by omega) (a + 1) hlt hEq
              · by_cases hca : c = a
                · rw [hca] at hwc_ne heq; exact hwc_ne heq.symm
                · have hceq : c = a + 1 := by omega
                  rw [hceq] at hpar; omega
    -- Walk must stop at some m ≤ 13 (pigeonhole on Fin 13)!
    have hex_stop : ∃ m ≤ 13, nextIn (stepN m) (altWalk v₀ m) = none := by
      by_contra hno; push Not at hno
      have hgo13 : ∀ t < 13, (nextIn (stepN t) (altWalk v₀ t)).isSome := fun t ht =>
        Option.isSome_iff_ne_none.mpr (hno t (by omega))
      have hinj := hwalk_inj 13 hgo13
      have hcard : ((Finset.range 14).image (altWalk v₀)).card = 14 := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h => by
          have ha' : a ≤ 13 := by have := Finset.mem_range.mp ha; omega
          have hb' : b ≤ 13 := by have := Finset.mem_range.mp hb; omega
          by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          exact hinj b hb' a hlt h; exact hinj a ha' b hlt h.symm), Finset.card_range]
      have hle13 : ((Finset.range 14).image (altWalk v₀)).card ≤ 13 := by
        have := Finset.card_le_univ ((Finset.range 14).image (altWalk v₀)); simpa using this
      omega
    let stopSet := (Finset.range 14).filter fun m => nextIn (stepN m) (altWalk v₀ m) = none
    have hSne : stopSet.Nonempty := by
      obtain ⟨m, hm13, hm⟩ := hex_stop; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩⟩
    set m := stopSet.min' hSne
    have hm_mem : m ∈ stopSet := Finset.min'_mem stopSet hSne
    have hm13 : m ≤ 13 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
    have hm_none : nextIn (stepN m) (altWalk v₀ m) = none := (Finset.mem_filter.mp hm_mem).2
    have hgo_m : ∀ t < m, (nextIn (stepN t) (altWalk v₀ t)).isSome := fun t ht => by
      have hnot : t ∉ stopSet := fun h => by have := Finset.min'_le stopSet t h; omega
      refine Option.isSome_iff_ne_none.mpr fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_none
      exact ((hnext_none hM' v₀).mp (by simpa [stepN, altWalk] using hm_none)) hv0_M'
    have hsteps : ∀ t < m, altWalk v₀ (t + 1) ≠ altWalk v₀ t ∧
        ({altWalk v₀ t, altWalk v₀ (t + 1)} : Finset (Fin 13)) ∈ stepN t := fun t ht => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hgo_m t ht)
      obtain ⟨heq, h1, h2⟩ := hstep_of_some t w hw; rw [← heq] at h1 h2; exact ⟨h1, h2⟩
    have hinj := hwalk_inj m hgo_m
    -- Build swapped matching Mswap = (M \ Medges) ∪ M'edges along the walk!
    let Medges := ((Finset.range m).filter fun t => t % 2 = 1).image fun t => ({altWalk v₀ t, altWalk v₀ (t + 1)} : Finset (Fin 13))
    let M'edges := ((Finset.range m).filter fun t => t % 2 = 0).image fun t => ({altWalk v₀ t, altWalk v₀ (t + 1)} : Finset (Fin 13))
    let Mswap := (M \ Medges) ∪ M'edges
    have hMed_sub : Medges ⊆ M := fun e he => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨htm, hodd⟩ := Finset.mem_filter.mp ht
      have := (hsteps t (Finset.mem_range.mp htm)).2
      simpa [stepN, show t % 2 ≠ 0 by omega] using this
    have hM'ed_sub : M'edges ⊆ M' := fun e he => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨htm, hev⟩ := Finset.mem_filter.mp ht
      have := (hsteps t (Finset.mem_range.mp htm)).2
      simpa [stepN, hev] using this
    have hdisj_walk : ∀ t₁ < m, ∀ t₂ < m, t₁ ≠ t₂ → t₁ % 2 = t₂ % 2 →
        Disjoint ({altWalk v₀ t₁, altWalk v₀ (t₁ + 1)} : Finset (Fin 13)) {altWalk v₀ t₂, altWalk v₀ (t₂ + 1)} := fun t₁ h1 t₂ h2 hne hpar => by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      have hneq_v : ∀ a ≤ m, ∀ b ≤ m, a ≠ b → altWalk v₀ a ≠ altWalk v₀ b := fun a ha b hb hab => by
        rcases Nat.lt_or_gt_of_ne hab with hlt | hlt; exact hinj b hb a hlt; exact (hinj a ha b hlt).symm
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact hneq_v t₁ (by omega) t₂ (by omega) hne h
      · exact hneq_v t₁ (by omega) (t₂ + 1) (by omega) (by omega) h
      · exact hneq_v (t₁ + 1) (by omega) t₂ (by omega) (by omega) h
      · exact hneq_v (t₁ + 1) (by omega) (t₂ + 1) (by omega) (by omega) h
    have hdisj_MM' : ∀ e₁ ∈ M \ Medges, ∀ e₂ ∈ M'edges, Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 => by
      obtain ⟨h1M, h1not⟩ := Finset.mem_sdiff.mp h1
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨htm, hev⟩ := Finset.mem_filter.mp ht
      have htm' := Finset.mem_range.mp htm
      refine Finset.disjoint_right.mpr fun z hz2 hz1 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · by_cases ht0 : t = 0
        · subst ht0; exact hv0_nM (Finset.mem_biUnion.mpr ⟨e₁, h1M, hz1⟩)
        · have hprev := (hsteps (t - 1) (by omega)).2
          have hprevM : ({altWalk v₀ (t - 1), altWalk v₀ t} : Finset (Fin 13)) ∈ M := by
            rw [show t - 1 + 1 = t by omega] at hprev; simpa [stepN, show (t - 1) % 2 ≠ 0 by omega] using hprev
          have heq : e₁ = {altWalk v₀ (t - 1), altWalk v₀ t} := by
            by_contra hne
            exact Finset.disjoint_left.mp (hM.2.2 e₁ h1M _ hprevM hne) hz1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact h1not (heq ▸ Finset.mem_image.mpr ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by rw [show t - 1 + 1 = t by omega]⟩)
      · by_cases htlast : t + 1 = m
        · have hodd_m : m % 2 = 1 := by omega
          have hm_nM : altWalk v₀ m ∉ mVerts M := (hnext_none hM _).mp (by simpa [stepN, show m % 2 ≠ 0 by omega] using hm_none)
          exact hm_nM (Finset.mem_biUnion.mpr ⟨e₁, h1M, htlast ▸ hz1⟩)
        · have hnxt := (hsteps (t + 1) (by omega)).2
          have hnxtM : ({altWalk v₀ (t + 1), altWalk v₀ (t + 2)} : Finset (Fin 13)) ∈ M := by
            simpa [stepN, show (t + 1) % 2 ≠ 0 by omega] using hnxt
          have heq : e₁ = {altWalk v₀ (t + 1), altWalk v₀ (t + 2)} := by
            by_contra hne
            exact Finset.disjoint_left.mp (hM.2.2 e₁ h1M _ hnxtM hne) hz1 (Finset.mem_insert_self _ _)
          exact h1not (heq ▸ Finset.mem_image.mpr ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩)
    have hMswap : IsMatchOn E V Mswap := by
      refine ⟨Finset.union_subset ((Finset.sdiff_subset).trans hM.1) (hM'ed_sub.trans hM'.1), fun e he => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩
      · rcases Finset.mem_union.mp he with h | h
        · exact hM.2.1 e (Finset.mem_sdiff.mp h).1
        · exact hM'.2.1 e (hM'ed_sub h)
      · rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
        · exact hM.2.2 e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1 hne
        · exact hdisj_MM' e₁ h1 e₂ h2
        · exact (hdisj_MM' e₂ h2 e₁ h1).symm
        · exact hM'.2.2 e₁ (hM'ed_sub h1) e₂ (hM'ed_sub h2) hne
    have hdisj_swap : Disjoint (M \ Medges) M'edges := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hE2 e (hM.1 (Finset.mem_sdiff.mp h1).1)]; omega)
      exact Finset.disjoint_left.mp (hdisj_MM' e h1 e h2) hz hz
    have hcard_Med : Medges.card = ((Finset.range m).filter fun t => t % 2 = 1).card := by
      refine Finset.card_image_of_injOn fun t₁ h1 t₂ h2 heq => ?_
      by_contra hne
      obtain ⟨hm1, hp1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      obtain ⟨hm2, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      exact Finset.disjoint_left.mp (hdisj_walk t₁ (Finset.mem_range.mp hm1) t₂ (Finset.mem_range.mp hm2) hne (by omega))
        (Finset.mem_insert_self _ _) (heq ▸ Finset.mem_insert_self _ _)
    have hcard_M'ed : M'edges.card = ((Finset.range m).filter fun t => t % 2 = 0).card := by
      refine Finset.card_image_of_injOn fun t₁ h1 t₂ h2 heq => ?_
      by_contra hne
      obtain ⟨hm1, hp1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      obtain ⟨hm2, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      exact Finset.disjoint_left.mp (hdisj_walk t₁ (Finset.mem_range.mp hm1) t₂ (Finset.mem_range.mp hm2) hne (by omega))
        (Finset.mem_insert_self _ _) (heq ▸ Finset.mem_insert_self _ _)
    have hcnt_par : ∀ n, ((Finset.range n).filter fun t => t % 2 = 0).card = (n + 1) / 2 ∧
        ((Finset.range n).filter fun t => t % 2 = 1).card = n / 2 := fun n => by
      induction n with
      | zero => simp
      | succ r ih =>
          rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
          by_cases hr : r % 2 = 0
          · rw [if_pos hr, if_neg (by omega), Finset.card_insert_of_notMem (by simp)]; omega
          · rw [if_neg hr, if_pos (by omega), Finset.card_insert_of_notMem (by simp)]; omega
    have hswap_card : Mswap.card = M.card - m / 2 + (m + 1) / 2 := by
      dsimp only [Mswap]; rw [Finset.card_union_of_disjoint hdisj_swap, card_sdiff_sub hMed_sub,
        hcard_Med, hcard_M'ed, (hcnt_par m).1, (hcnt_par m).2]
    have hMed_le_M : m / 2 ≤ M.card := by
      have := Finset.card_le_card hMed_sub; rw [hcard_Med, (hcnt_par m).2] at this; exact this
    -- m CANNOT be odd (else Mswap.card = M.card + 1, contradicting lex_max_card)!
    have hm_even : m % 2 = 0 := by
      by_contra hodd
      have := lex_max_card hmax hMswap; omega
    -- Now m is even, m ≥ 2, Mswap.card = M.card, altWalk v0 m ∈ mVerts M \ mVerts M'!
    have hm_card_eq : Mswap.card = M.card := by omega
    have hwm_nM' : altWalk v₀ m ∉ mVerts M' := (hnext_none hM' _).mp (by simpa [stepN, hm_even] using hm_none)
    have hwm_inM : altWalk v₀ m ∈ mVerts M := by
      have hlast := (hsteps (m - 1) (by omega)).2
      have hlastM : ({altWalk v₀ (m - 1), altWalk v₀ m} : Finset (Fin 13)) ∈ M := by
        rw [show m - 1 + 1 = m by omega] at hlast; simpa [stepN, show (m - 1) % 2 ≠ 0 by omega] using hlast
      exact Finset.mem_biUnion.mpr ⟨_, hlastM, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    -- Exact mVerts Mswap = insert v0 ((mVerts M).erase (altWalk v0 m))!
    have hmv_swap : mVerts Mswap = insert v₀ ((mVerts M).erase (altWalk v₀ m)) := by
      ext z; simp only [mVerts, Mswap, Finset.mem_biUnion, id, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨e, ⟨heM, henot⟩ | heM', hze⟩
        · right; refine ⟨fun hzm => ?_, e, heM, hze⟩
          have hlast := (hsteps (m - 1) (by omega)).2
          have hlastM : ({altWalk v₀ (m - 1), altWalk v₀ m} : Finset (Fin 13)) ∈ M := by
            rw [show m - 1 + 1 = m by omega] at hlast; simpa [stepN, show (m - 1) % 2 ≠ 0 by omega] using hlast
          have heq : e = {altWalk v₀ (m - 1), altWalk v₀ m} := by
            by_contra hne
            exact Finset.disjoint_left.mp (hM.2.2 e heM _ hlastM hne) hze (hzm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact henot (heq ▸ Finset.mem_image.mpr ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by rw [show m - 1 + 1 = m by omega]⟩)
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp heM'
          obtain ⟨htm, hev⟩ := Finset.mem_filter.mp ht
          have htm' := Finset.mem_range.mp htm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with rfl | rfl
          · by_cases ht0 : t = 0
            · subst ht0; exact Or.inl rfl
            · right; refine ⟨hinj m le_rfl t htm', {altWalk v₀ (t - 1), altWalk v₀ t}, ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              have h1 := (hsteps (t - 1) (by omega)).2
              rw [show t - 1 + 1 = t by omega] at h1; simpa [stepN, show (t - 1) % 2 ≠ 0 by omega] using h1
          · right; refine ⟨hinj m le_rfl (t + 1) (by omega), {altWalk v₀ (t + 1), altWalk v₀ (t + 2)}, ?_, Finset.mem_insert_self _ _⟩
            have h1 := (hsteps (t + 1) (by omega)).2; simpa [stepN, show (t + 1) % 2 ≠ 0 by omega] using h1
      · rintro (hzv | ⟨hzm, e, heM, hze⟩)
        · rw [hzv]; exact ⟨{v₀, altWalk v₀ 1}, Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, rfl⟩, rfl⟩), Finset.mem_insert_self _ _⟩
        · by_cases heMed : e ∈ Medges
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp heMed
            obtain ⟨htm, hodd⟩ := Finset.mem_filter.mp ht
            have htm' := Finset.mem_range.mp htm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hze
            rcases hze with rfl | rfl
            · exact ⟨{altWalk v₀ (t - 1), altWalk v₀ t},
                Or.inr (Finset.mem_image.mpr ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by rw [show t - 1 + 1 = t by omega]⟩),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            · have hltm : t + 1 < m := by
                by_contra hge
                have heq' : t + 1 = m := by omega
                exact hzm (by rw [heq'])
              exact ⟨{altWalk v₀ (t + 1), altWalk v₀ (t + 2)},
                Or.inr (Finset.mem_image.mpr ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltm, by omega⟩, rfl⟩),
                Finset.mem_insert_self _ _⟩
          · exact ⟨e, Or.inl ⟨heM, heMed⟩, hze⟩
    -- Prove altWalk v0 m ∈ Ps j (else lexScore Mswap > lexScore M)!
    have hwm_P : altWalk v₀ m ∈ Ps j := by
      refine Classical.byContradiction fun hnotP => ?_
      have hprev : ∀ i : Fin k, i.1 < j.1 → (mVerts M ∩ Ps i).card ≤ (mVerts Mswap ∩ Ps i).card := fun i hi => by
        rw [hmv_swap]; refine Finset.card_le_card fun z hz => ?_
        obtain ⟨hzM, hzP⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hnotP (hMono i j (le_of_lt hi) (h ▸ hzP)), hzM⟩), hzP⟩
      have hstrict : (mVerts M ∩ Ps j).card < (mVerts Mswap ∩ Ps j).card := by
        rw [hmv_swap]
        have heq : insert v₀ ((mVerts M).erase (altWalk v₀ m)) ∩ Ps j = insert v₀ (mVerts M ∩ Ps j) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨h1, hzP⟩ => h1.elim Or.inl (fun ⟨_, hzM⟩ => Or.inr ⟨hzM, hzP⟩),
            fun h => h.elim (fun hzv => ⟨Or.inl hzv, hzv ▸ hv0_P⟩) (fun ⟨hzM, hzP⟩ => ⟨Or.inr ⟨fun h => hnotP (h ▸ hzP), hzM⟩, hzP⟩)⟩
        rw [heq, Finset.card_insert_of_notMem (fun h => hv0_nM (Finset.mem_inter.mp h).1)]; omega
      have hlt := lexScore_lt_of_prefix hm_card_eq.symm hprev hstrict
      have := hmax Mswap hMswap; omega
    exact ⟨m, hm13, hm_even, hm_pos, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwm_inM, hwm_nM'⟩, hwm_P⟩, hsteps⟩
  -- Define endpoint map f : (mVerts M' \ mVerts M) ∩ Ps j → (mVerts M \ mVerts M') ∩ Ps j and prove injectivity!
  let endOf (v₀ : Fin 13) : Fin 13 :=
    if h : v₀ ∈ (mVerts M' \ mVerts M) ∩ Ps j then altWalk v₀ (Classical.choose (hwalk_end v₀ h)) else v₀
  have hcard_diff : ((mVerts M' \ mVerts M) ∩ Ps j).card ≤ ((mVerts M \ mVerts M') ∩ Ps j).card := by
    refine Finset.card_le_card_of_injOn endOf (fun v₀ hv0 => by
      have hv0' := Finset.mem_coe.mp hv0; dsimp only [endOf]; rw [dif_pos hv0']
      exact Finset.mem_coe.mpr (Classical.choose_spec (hwalk_end v₀ hv0')).2.2.2.1)
      (fun v₁ hv1 v₂ hv2 heq => by
        have hv1' := Finset.mem_coe.mp hv1; have hv2' := Finset.mem_coe.mp hv2
        dsimp only [endOf] at heq; rw [dif_pos hv1', dif_pos hv2'] at heq
        set m₁ := Classical.choose (hwalk_end v₁ hv1')
        set m₂ := Classical.choose (hwalk_end v₂ hv2')
        have hs1 := Classical.choose_spec (hwalk_end v₁ hv1')
        have hs2 := Classical.choose_spec (hwalk_end v₂ hv2')
        -- Reverse induction from the shared endpoint altWalk v1 m1 = altWalk v2 m2!
        have hback : ∀ d, d ≤ m₁ → d ≤ m₂ → altWalk v₁ (m₁ - d) = altWalk v₂ (m₂ - d) := fun d => by
          induction d with
          | zero => intro _ _; simpa using heq
          | succ r ih =>
              intro h1 h2
              have hcur := ih (by omega) (by omega)
              have hs1r := (hs1.2.2.2.2 (m₁ - (r + 1)) (by omega)).2
              have hs2r := (hs2.2.2.2.2 (m₂ - (r + 1)) (by omega)).2
              rw [show m₁ - (r + 1) + 1 = m₁ - r by omega] at hs1r
              rw [show m₂ - (r + 1) + 1 = m₂ - r by omega] at hs2r
              have hpar : (m₁ - (r + 1)) % 2 = (m₂ - (r + 1)) % 2 := by omega
              have hsameN : stepN (m₁ - (r + 1)) = stepN (m₂ - (r + 1)) := by dsimp only [stepN]; rw [hpar]
              rw [hsameN] at hs1r
              have h1e : ({altWalk v₂ (m₂ - r), altWalk v₁ (m₁ - (r + 1))} : Finset (Fin 13)) ∈ stepN (m₂ - (r + 1)) := by
                rw [← hcur, Finset.pair_comm]; exact hs1r
              have h2e : ({altWalk v₂ (m₂ - r), altWalk v₂ (m₂ - (r + 1))} : Finset (Fin 13)) ∈ stepN (m₂ - (r + 1)) := by
                rw [Finset.pair_comm]; exact hs2r
              obtain ⟨u, _, _, _, huniq⟩ := exists_unique_partner hE2 (hstepN_ok (m₂ - (r + 1)))
                (Finset.mem_biUnion.mpr ⟨_, h1e, Finset.mem_insert_self _ _⟩)
              exact (huniq _ h1e).trans (huniq _ h2e).symm
        by_cases hle : m₁ ≤ m₂
        · have hv1_eq := hback m₁ le_rfl hle
          rw [Nat.sub_self] at hv1_eq
          by_cases heqm : m₁ = m₂
          · rw [heqm, Nat.sub_self] at hv1_eq; exact hv1_eq
          · exfalso
            have hv1_nM : v₁ ∉ mVerts M := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv1').1).2
            have hstep := (hs2.2.2.2.2 (m₂ - m₁ - 1) (by omega)).2
            rw [show m₂ - m₁ - 1 + 1 = m₂ - m₁ by omega] at hstep
            have hstepM : ({altWalk v₂ (m₂ - m₁ - 1), altWalk v₂ (m₂ - m₁)} : Finset (Fin 13)) ∈ M := by
              simpa [stepN, show (m₂ - m₁ - 1) % 2 ≠ 0 by omega] using hstep
            exact hv1_nM (Finset.mem_biUnion.mpr ⟨_, hstepM, hv1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        · have hv2_eq := hback m₂ (by omega) le_rfl
          rw [Nat.sub_self] at hv2_eq
          exfalso
          have hv2_nM : v₂ ∉ mVerts M := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2').1).2
          have hstep := (hs1.2.2.2.2 (m₁ - m₂ - 1) (by omega)).2
          rw [show m₁ - m₂ - 1 + 1 = m₁ - m₂ by omega] at hstep
          have hstepM : ({altWalk v₁ (m₁ - m₂ - 1), altWalk v₁ (m₁ - m₂)} : Finset (Fin 13)) ∈ M := by
            simpa [stepN, show (m₁ - m₂ - 1) % 2 ≠ 0 by omega] using hstep
          exact hv2_nM (Finset.mem_biUnion.mpr ⟨_, hstepM, hv2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  have h1 : mVerts M' ∩ Ps j = ((mVerts M' \ mVerts M) ∩ Ps j) ∪ (mVerts M' ∩ mVerts M ∩ Ps j) := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; by_cases h : z ∈ mVerts M <;> tauto
  have h2 : mVerts M ∩ Ps j = ((mVerts M \ mVerts M') ∩ Ps j) ∪ (mVerts M' ∩ mVerts M ∩ Ps j) := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; by_cases h : z ∈ mVerts M' <;> tauto
  have hdj1 : Disjoint ((mVerts M' \ mVerts M) ∩ Ps j) (mVerts M' ∩ mVerts M ∩ Ps j) :=
    Finset.disjoint_left.mpr fun z ha hb => (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).2
  have hdj2 : Disjoint ((mVerts M \ mVerts M') ∩ Ps j) (mVerts M' ∩ mVerts M ∩ Ps j) :=
    Finset.disjoint_left.mpr fun z ha hb => (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
  rw [h1, h2, Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hdj2]; omega

/-- For any `sum s_c^2`-maximal 6-coloring and any color `c` with `s_c = 6` or `s_c = 7`,
no 5-block of `L3 L` is contained in `Finset.univ \ supp L c3 c`. -/
private lemma no5_in_Vc_of_s67 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hle5 : ∀ a ∈ L, a.card ≤ 5) (hW12 : (Wset L).card = 12)
    (hno5 : ¬ ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hmax : ∀ c3' : ↑(L3 L) → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (supp L c3' c).card ^ 2 ≤ ∑ c : Fin 6, (supp L c3 c).card ^ 2)
    (c : Fin 6) (hs67 : (supp L c3 c).card = 6 ∨ (supp L c3 c).card = 7) :
    ∀ b ∈ L3 L, b ⊆ Finset.univ \ supp L c3 c → b.card ≤ 4 := by
  intro b hbL hbsub
  have hb5 := hle5 b (Finset.mem_filter.mp hbL).1
  by_contra hgt; have hbeq5 : b.card = 5 := by omega
  set c1 := c3 ⟨b, hbL⟩
  have hdj : Disjoint b (supp L c3 c) := Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hbsub hv)).2
  have hc1_ne : c1 ≠ c := fun h => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < b.card)
    exact Finset.disjoint_left.mp hdj hv ((mem_supp_iff L c3 c v).mpr ⟨⟨b, hbL⟩, hv, h⟩)
  -- Show (supp L c3 c1).card ≤ 10 (else colorCost c1 ≥ 14, giving total cost ≥ 14 + 4 + 8 = 26 > 23)!
  have hs1_le10 : (supp L c3 c1).card ≤ 10 := by
    by_contra hgt10; push Not at hgt10
    have hcost_tot := sum_colorCost_le_23 L hsize hlin hcov h55 c3
    have hb_in : b ∈ colorClass L c3 c1 := Finset.mem_filter.mpr ⟨hbL, hbL, rfl⟩
    have hcost_c1 : 13 ≤ colorCost L c3 c1 := by
      dsimp only [colorCost]
      have hsp := Finset.add_sum_erase (colorClass L c3 c1) blockCost hb_in
      have hbc5 : blockCost b = 9 := by dsimp only [blockCost]; rw [hbeq5]
      have hrem_v : 6 ≤ ∑ b' ∈ (colorClass L c3 c1).erase b, b'.card := by
        have hcs := card_supp_eq_sum L c3 hc3 c1
        rw [← Finset.add_sum_erase _ Finset.card hb_in, hbeq5] at hcs; omega
      have hrem_cost : 4 ≤ ∑ b' ∈ (colorClass L c3 c1).erase b, blockCost b' := by
        have hper : ∀ b' ∈ (colorClass L c3 c1).erase b, 2 * b'.card ≤ 3 * blockCost b' := fun b' hb' => by
          have h3 : 3 ≤ b'.card := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb')).1).2
          have h5' := hle5 b' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb')).1).1
          dsimp only [blockCost]; interval_cases b'.card <;> decide
        have hs := Finset.sum_le_sum hper
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hs; omega
      omega
    have hcost_c : 4 ≤ colorCost L c3 c := by
      have htbl := (color_table_bounds L hle5 hW12 hno5 c3 hc3 c).1
      rcases hs67 with h6 | h7
      · rw [h6] at htbl; simp [minCost6] at htbl; exact htbl
      · rw [h7] at htbl; simp [minCost6] at htbl; omega
    have hcost_oth : 8 ≤ ∑ c' ∈ (Finset.univ.erase c1).erase c, colorCost L c3 c' := by
      calc 8 = ∑ _c' ∈ (Finset.univ.erase c1).erase c, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc1_ne.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
        _ ≤ ∑ c' ∈ (Finset.univ.erase c1).erase c, colorCost L c3 c' := Finset.sum_le_sum fun c' _ => by
            obtain ⟨b', hb'⟩ := colorClass_nonempty L hno5 c3 hc3 c'
            have h3 : 3 ≤ b'.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
            have h5' := hle5 b' (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).1
            have h2 : 2 ≤ blockCost b' := by dsimp only [blockCost]; interval_cases b'.card <;> decide
            exact h2.trans (Finset.single_le_sum (f := fun x : Finset (Fin 13) => blockCost x) (fun _ _ => Nat.zero_le _) hb')
    have hsp1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) (colorCost L c3) (Finset.mem_univ c1)
    have hsp2 := Finset.add_sum_erase (Finset.univ.erase c1) (colorCost L c3) (Finset.mem_erase.mpr ⟨hc1_ne.symm, Finset.mem_univ c⟩)
    omega
  -- Moving 5-block b from c1 (s1 ≤ 10) to c (s ∈ {6, 7}) strictly increases ∑ s^2!
  have hmove := max_sq_move_block L c3 hc3 hmax ⟨b, hbL⟩ c hc1_ne.symm hdj
  change (supp L c3 c).card + b.card ≤ (supp L c3 c1).card at hmove
  rw [hbeq5] at hmove
  rcases hs67 with h6 | h7 <;> omega

/-- Elementary 5-independent-set killer in `R_1 = L2 L \ N_prev` (where `N_prev` is a matching in `L2 L`). -/
private lemma no_indep5_in_R1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {N_prev : Finset (Finset (Fin 13))} (hNsub : N_prev ⊆ L2 L)
    (hNmatch : ∀ e₁ ∈ N_prev, ∀ e₂ ∈ N_prev, e₁ ≠ e₂ → Disjoint e₁ e₂)
    {I T : Finset (Fin 13)} (hI5 : I.card = 5) (hIT4 : 4 ≤ (I ∩ T).card)
    (hTdeg : ∀ v ∈ T, 8 ≤ ((L2 L \ N_prev).filter fun e => v ∈ e).card)
    (hno5I : ∀ b ∈ L3 L, b ⊆ I → b.card ≤ 4)
    (hind : ∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ L2 L \ N_prev) : False := by
  have hdeg2_ge : ∀ v ∈ T, deg2 L v ≥ 8 + if ∃ e ∈ N_prev, v ∈ e then 1 else 0 := fun v hv => by
    have h1 := hTdeg v hv
    have hpart : (L2 L).filter (fun e => v ∈ e) = ((L2 L \ N_prev).filter fun e => v ∈ e) ∪ (N_prev.filter fun e => v ∈ e) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨he, hve⟩ => by by_cases h : e ∈ N_prev; exact Or.inr ⟨h, hve⟩; exact Or.inl ⟨⟨he, h⟩, hve⟩,
        fun h => h.elim (fun ⟨⟨he, _⟩, hve⟩ => ⟨he, hve⟩) (fun ⟨he, hve⟩ => ⟨Finset.mem_filter.mp (hNsub he), hve⟩)⟩
    have hdj : Disjoint ((L2 L \ N_prev).filter fun e => v ∈ e) (N_prev.filter fun e => v ∈ e) :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    dsimp only [deg2]; rw [hpart, Finset.card_union_of_disjoint hdj]
    split_ifs with hex
    · obtain ⟨e, heN, hve⟩ := hex
      have hpos : 1 ≤ (N_prev.filter fun e => v ∈ e).card := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heN, hve⟩⟩
      omega
    · omega
  have hpair_cov : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ({a, b} : Finset (Fin 13)) ∈ N_prev ∨ ∃ blk ∈ L3 L, a ∈ blk ∧ b ∈ blk := fun a ha b hb hab => by
    obtain ⟨e, heL, hae, hbe⟩ := hcov a b hab
    have hge := hsize e heL
    by_cases h2 : e.card = 2
    · have heq : e = {a, b} := (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hae; exact hbe)
        (by rw [h2, Finset.card_pair hab])).symm
      left; by_contra hnot
      exact hind a ha b hb (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heq ▸ heL, by rw [Finset.card_pair hab]⟩, hnot⟩)
    · right; exact ⟨e, Finset.mem_filter.mpr ⟨heL, by omega⟩, hae, hbe⟩
  have hno_b4 : ∀ b ∈ L3 L, (b ∩ I).card = 4 → ∀ w ∈ I \ b,
      (∀ v ∈ (b ∩ I) ∩ T, ({w, v} : Finset (Fin 13)) ∈ N_prev) := fun b hbL hb4 w hw v hv => by
    obtain ⟨hv_bI, hvT⟩ := Finset.mem_inter.mp hv
    obtain ⟨hvb, hvI⟩ := Finset.mem_inter.mp hv_bI
    obtain ⟨hwI, hwb⟩ := Finset.mem_sdiff.mp hw
    have hvw : w ≠ v := fun h => hwb (h ▸ hvb)
    rcases hpair_cov w hwI v hvI hvw with hN | ⟨b', hb'L, hwb', hvb'⟩
    · exact hN
    · exfalso
      have hne_b : b' ≠ b := fun h => hwb (h ▸ hwb')
      have hb_ge4 : 4 ≤ b.card := hb4 ▸ Finset.card_le_card Finset.inter_subset_left
      have hb'_ge3 : 3 ≤ b'.card := (Finset.mem_filter.mp hb'L).2
      have hsum := deg2_add_sum_L3 L hsize hlin hcov v
      have hsub2 : ({b, b'} : Finset (Finset (Fin 13))) ⊆ (L3 L).filter fun x => v ∈ x := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact Finset.mem_filter.mpr ⟨hbL, hvb⟩; exact Finset.mem_filter.mpr ⟨hb'L, hvb'⟩
      have hge5 : 5 ≤ ∑ x ∈ (L3 L).filter (fun x => v ∈ x), (x.card - 1) := by
        have h1 := Finset.sum_le_sum_of_subset (f := fun x : Finset (Fin 13) => x.card - 1) hsub2
        rw [Finset.sum_pair hne_b.symm] at h1; omega
      have hd8 := hdeg2_ge v hvT; omega
  have hle4_all : ∀ b ∈ L3 L, (b ∩ I).card ≤ 4 := fun b hbL => by
    have hle5' : (b ∩ I).card ≤ 5 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    by_contra hgt; have heq5 : (b ∩ I).card = 5 := by omega
    have hIsub : I ⊆ b := by
      have : b ∩ I = I := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact this ▸ Finset.inter_subset_left
    have hb_eq : b = I := (Finset.eq_of_subset_of_card_le hIsub (by have := hle5 b (Finset.mem_filter.mp hbL).1; omega)).symm
    have hb5' : b.card = 5 := by rw [hb_eq, hI5]
    have := hno5I b hbL (hb_eq ▸ Finset.Subset.refl I); omega
  -- Case 1: Some edge e ∈ N_prev lies inside I!
  by_cases hexN : ∃ e ∈ N_prev, e ⊆ I
  · obtain ⟨e, heN, heI⟩ := hexN
    have he2 : e.card = 2 := (Finset.mem_filter.mp (hNsub heN)).2
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he2
    have hpI : p ∈ I := heI (Finset.mem_insert_self _ _)
    have hqI : q ∈ I := heI (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    -- At least one of p, q is in T (since |I ∩ T| ≥ 4 and |I| = 5)!
    have hpqT : p ∈ T ∨ q ∈ T := by
      by_contra hno; push Not at hno
      have hsub : I ∩ T ⊆ I \ {p, q} := fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl; exact hno.1 (Finset.mem_inter.mp hz).2; exact hno.2 (Finset.mem_inter.mp hz).2⟩
      have := Finset.card_le_card hsub; rw [card_sdiff_sub heI, Finset.card_pair hpq, hI5] at this; omega
    -- WLOG p0 ∈ T, q0 is its partner in e ∈ N_prev!
    have hkill : ∀ p0 q0, p0 ≠ q0 → ({p0, q0} : Finset (Fin 13)) ∈ N_prev → p0 ∈ I → q0 ∈ I → p0 ∈ T → False := fun p0 q0 hne hN0 hp0I hq0I hp0T => by
      have hd9 : 9 ≤ deg2 L p0 := by
        have := hdeg2_ge p0 hp0T
        rw [if_pos ⟨{p0, q0}, hN0, Finset.mem_insert_self _ _⟩] at this; exact this
      -- Every v ∈ I \ {p0, q0} (3 vertices!) cannot be in N_prev with p0 (matching!), so lies in a block with p0!
      have hI_rem : (I \ {p0, q0}).card = 3 := by
        rw [card_sdiff_sub (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hp0I; exact hq0I),
          Finset.card_pair hne, hI5]
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (I \ {p0, q0}).card)
      have hv1I : v1 ∈ I := (Finset.mem_sdiff.mp hv1).1
      have hv1_nep : v1 ≠ p0 := fun h => (Finset.mem_sdiff.mp hv1).2 (h ▸ Finset.mem_insert_self _ _)
      have hv1_neq : v1 ≠ q0 := fun h => (Finset.mem_sdiff.mp hv1).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hnotN : ∀ v ∈ I \ {p0, q0}, ({p0, v} : Finset (Fin 13)) ∉ N_prev := fun v hv hMem => by
        have hv_neq : v ≠ q0 := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hne_e : ({p0, v} : Finset (Fin 13)) ≠ {p0, q0} := fun h => by
          have hm : v ∈ ({p0, q0} : Finset (Fin 13)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.elim (fun h' => (Finset.mem_sdiff.mp hv).2 (h' ▸ Finset.mem_insert_self _ _)) hv_neq
        exact Finset.disjoint_left.mp (hNmatch _ hMem _ hN0 hne_e) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      obtain ⟨b, hbL, hp0b, _⟩ := (hpair_cov p0 hp0I v1 hv1I hv1_nep.symm).resolve_left (hnotN v1 hv1)
      have hp0W : p0 ∈ Wset L := Finset.mem_biUnion.mpr ⟨b, hbL, hp0b⟩
      obtain ⟨b0, hb0L, hp0b0, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov hp0W hd9
      -- All 3 vertices of I \ {p0, q0} must lie in b0!
      have hsub_b0 : insert p0 (I \ {p0, q0}) ⊆ b0 ∩ I := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_inter.mpr ⟨hp0b0, hp0I⟩
        · have hzI := (Finset.mem_sdiff.mp hz).1
          have hz_nep : z ≠ p0 := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _)
          obtain ⟨b', hb'L, hp0b', hzb'⟩ := (hpair_cov p0 hp0I z hzI hz_nep.symm).resolve_left (hnotN z hz)
          exact Finset.mem_inter.mpr ⟨huniq b' hb'L hp0b' ▸ hzb', hzI⟩
      have hb0_ge4 : 4 ≤ (b0 ∩ I).card := by
        have := Finset.card_le_card hsub_b0
        rw [Finset.card_insert_of_notMem (by simp), hI_rem] at this; exact this
      have hb0_eq4 : (b0 ∩ I).card = 4 := le_antisymm (hle4_all b0 hb0L) hb0_ge4
      have hq0_notb0 : q0 ∉ b0 := fun hq0b0 => by
        have hsub : ({p0, q0} : Finset (Fin 13)) ⊆ b0 ∩ {p0, q0} := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hp0b0, Finset.mem_insert_self _ _⟩
          exact Finset.mem_inter.mpr ⟨hq0b0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hne_b : b0 ≠ {p0, q0} := fun h => by
          have := (Finset.mem_filter.mp hb0L).2; rw [h, Finset.card_pair hne] at this; omega
        have h1 := hlin b0 (Finset.mem_filter.mp hb0L).1 {p0, q0} (Finset.mem_filter.mp (hNsub hN0)).1 hne_b
        have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at h2; omega
      -- Now (b0 ∩ I) ∩ T has card ≥ 3, so pick v ∈ ((b0 ∩ I) ∩ T).erase p0!
      have hcard3 : 3 ≤ ((b0 ∩ I) ∩ T).card := by
        have hsp := Finset.card_sdiff_add_card_inter (I ∩ T) (b0 ∩ I)
        have hsle1 : ((I ∩ T) \ (b0 ∩ I)).card ≤ 1 := by
          have hsub : (I ∩ T) \ (b0 ∩ I) ⊆ I \ (b0 ∩ I) := fun z hz =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1, (Finset.mem_sdiff.mp hz).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [card_sdiff_sub Finset.inter_subset_right, hI5, hb0_eq4])
        have heq : (I ∩ T) ∩ (b0 ∩ I) = (b0 ∩ I) ∩ T := by ext z; simp only [Finset.mem_inter]; tauto
        rw [heq] at hsp; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hp0b0, hp0I⟩, hp0T⟩)]; omega :
        0 < (((b0 ∩ I) ∩ T).erase p0).card)
      obtain ⟨hv_nep, hv_mem⟩ := Finset.mem_erase.mp hv
      have hv_N := hno_b4 b0 hb0L hb0_eq4 q0 (Finset.mem_sdiff.mpr ⟨hq0I, hq0_notb0⟩) v hv_mem
      have hne_e : ({q0, v} : Finset (Fin 13)) ≠ {p0, q0} := fun h => by
        have hm : v ∈ ({p0, q0} : Finset (Fin 13)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hv_nep (fun hvq => hq0_notb0 (hvq ▸ (Finset.mem_inter.mp (Finset.mem_inter.mp hv_mem).1).1))
      exact Finset.disjoint_left.mp (hNmatch _ hv_N _ hN0 hne_e) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases hpqT with hpT | hqT
    · exact hkill p q hpq heN hpI hqI hpT
    · exact hkill q p hpq.symm (Finset.pair_comm p q ▸ heN) hqI hpI hqT
  · -- Case 2: ZERO edges of N_prev lie inside I!
    push Not at hexN
    have hnoN_I : ∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ N_prev := fun a ha b hb hN =>
      hexN {a, b} hN fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact ha; exact hb
    -- No block has |b ∩ I| = 4!
    have hle3 : ∀ b ∈ L3 L, (b ∩ I).card ≤ 3 := fun b hbL => by
      have h4 := hle4_all b hbL; by_contra hgt; have heq4 : (b ∩ I).card = 4 := by omega
      have hIw : (I \ b).card = 1 := by
        rw [show I \ b = I \ (b ∩ I) by ext z; simp, card_sdiff_sub Finset.inter_subset_right, hI5, heq4]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (I \ b).card)
      have hcard3 : 3 ≤ ((b ∩ I) ∩ T).card := by
        have hsp := Finset.card_sdiff_add_card_inter (I ∩ T) (b ∩ I)
        have hsle1 : ((I ∩ T) \ (b ∩ I)).card ≤ 1 := by
          have hsub : (I ∩ T) \ (b ∩ I) ⊆ I \ (b ∩ I) := fun z hz =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1, (Finset.mem_sdiff.mp hz).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [card_sdiff_sub Finset.inter_subset_right, hI5, heq4])
        have heq : (I ∩ T) ∩ (b ∩ I) = (b ∩ I) ∩ T := by ext z; simp only [Finset.mem_inter]; tauto
        rw [heq] at hsp; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < ((b ∩ I) ∩ T).card)
      exact hnoN_I w (Finset.mem_sdiff.mp hw).1 v (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2
        (hno_b4 b hbL heq4 w hw v hv)
    -- Every v ∈ I ∩ T must lie in ≥ 2 blocks of B3 := {b ∈ L3 L : |b ∩ I| = 3}!
    set B3 := (L3 L).filter fun b => (b ∩ I).card = 3
    have hv_ge2 : ∀ v ∈ I ∩ T, 2 ≤ (B3.filter fun b => v ∈ b).card := fun v hv => by
      obtain ⟨hvI, hvT⟩ := Finset.mem_inter.mp hv
      have hsum_deg := deg2_add_sum_L3 L hsize hlin hcov v
      have hd8 : 8 ≤ deg2 L v := by have := hdeg2_ge v hvT; split_ifs at this <;> omega
      set Fv := (L3 L).filter fun b => v ∈ b
      have hFv_le2 : Fv.card ≤ 2 := by
        have h2 : 2 * Fv.card ≤ ∑ b ∈ Fv, (b.card - 1) := by
          calc 2 * Fv.card = ∑ _b ∈ Fv, 2 := by simp [mul_comm]
            _ ≤ ∑ b ∈ Fv, (b.card - 1) := Finset.sum_le_sum fun b hb => by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
        omega
      -- Every w ∈ I.erase v (4 vertices) lies in some b ∈ Fv, and each b ∈ Fv covers (b ∩ I).card - 1 ≤ 2 vertices!
      have hcov_I : 4 ≤ ∑ b ∈ Fv, ((b ∩ I).card - 1) := by
        have hsub : I.erase v ⊆ Fv.biUnion (fun b => (b ∩ I).erase v) := fun w hw => by
          obtain ⟨hwv, hwI⟩ := Finset.mem_erase.mp hw
          obtain ⟨b, hbL, hvb, hwb⟩ := (hpair_cov v hvI w hwI hwv.symm).resolve_left (hnoN_I v hvI w hwI)
          exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, hvb⟩, Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨hwb, hwI⟩⟩⟩
        have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        rw [Finset.card_erase_of_mem hvI, hI5] at h1
        exact h1.trans (Finset.sum_le_sum fun b hb => by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, hvI⟩)])
      have hB3_eq : Fv ⊆ B3 := fun b hb => by
        obtain ⟨hbL, hvb⟩ := Finset.mem_filter.mp hb
        refine Finset.mem_filter.mpr ⟨hbL, ?_⟩
        have hle := hle3 b hbL
        by_contra hne
        have hlt : (b ∩ I).card - 1 ≤ 1 := by omega
        have hsp := Finset.add_sum_erase Fv (fun x => (x ∩ I).card - 1) hb
        have hrest : ∑ x ∈ Fv.erase b, ((x ∩ I).card - 1) ≤ 2 * (Fv.erase b).card := by
          calc _ ≤ ∑ _x ∈ Fv.erase b, 2 := Finset.sum_le_sum fun x hx => by
                have := hle3 x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1; omega
            _ = 2 * (Fv.erase b).card := by simp [mul_comm]
        rw [Finset.card_erase_of_mem hb] at hrest; omega
      have hFv_eq2 : Fv.card = 2 := by
        have hle : ∑ b ∈ Fv, ((b ∩ I).card - 1) ≤ 2 * Fv.card := by
          calc _ ≤ ∑ _b ∈ Fv, 2 := Finset.sum_le_sum fun b hb => by have := hle3 b (Finset.mem_filter.mp hb).1; omega
            _ = 2 * Fv.card := by simp [mul_comm]
        omega
      have hsub_f : Fv ⊆ B3.filter fun b => v ∈ b := fun b hb => Finset.mem_filter.mpr ⟨hB3_eq hb, (Finset.mem_filter.mp hb).2⟩
      exact hFv_eq2 ▸ Finset.card_le_card hsub_f
    -- Double count (v, b) with v ∈ I ∩ T, b ∈ B3, v ∈ b: 8 ≤ ∑_{b ∈ B3} |b ∩ I| = 3 * B3.card ⇒ B3.card ≥ 3!
    have hB3_ge3 : 3 ≤ B3.card := by
      have hdc : ∑ v ∈ I ∩ T, (B3.filter fun b => v ∈ b).card ≤ ∑ b ∈ B3, (b ∩ I).card := by
        calc ∑ v ∈ I ∩ T, (B3.filter fun b => v ∈ b).card
            = ∑ v ∈ I ∩ T, ∑ b ∈ B3, (if v ∈ b then 1 else 0) := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
          _ = ∑ b ∈ B3, ∑ v ∈ I ∩ T, (if v ∈ b then 1 else 0) := Finset.sum_comm
          _ ≤ ∑ b ∈ B3, ∑ v ∈ I, (if v ∈ b then 1 else 0) := Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum_of_subset Finset.inter_subset_left
          _ = ∑ b ∈ B3, (b ∩ I).card := Finset.sum_congr rfl fun b _ => by
              rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
      have h1 : 2 * (I ∩ T).card ≤ ∑ v ∈ I ∩ T, (B3.filter fun b => v ∈ b).card := by
        calc 2 * (I ∩ T).card = ∑ _v ∈ I ∩ T, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum hv_ge2
      have h2 : ∑ b ∈ B3, (b ∩ I).card = 3 * B3.card := by
        rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    -- 3 distinct blocks in B3 have 3-element intersections with I (|I| = 5) and pairwise intersection ≤ 1: impossible!
    obtain ⟨b₁, hb1, b₂, hb2, b₃, hb3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < B3.card)
    have hc1 : (b₁ ∩ I).card = 3 := (Finset.mem_filter.mp hb1).2
    have hc2 : (b₂ ∩ I).card = 3 := (Finset.mem_filter.mp hb2).2
    have hc3 : (b₃ ∩ I).card = 3 := (Finset.mem_filter.mp hb3).2
    have hi12 : ((b₁ ∩ I) ∩ (b₂ ∩ I)).card ≤ 1 :=
      (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans
        (hlin b₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1 b₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1 h12)
    have hi13 : ((b₃ ∩ I) ∩ (b₁ ∩ I)).card ≤ 1 :=
      (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans
        (hlin b₃ (Finset.mem_filter.mp (Finset.mem_filter.mp hb3).1).1 b₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1 h13.symm)
    have hi23 : ((b₃ ∩ I) ∩ (b₂ ∩ I)).card ≤ 1 :=
      (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans
        (hlin b₃ (Finset.mem_filter.mp (Finset.mem_filter.mp hb3).1).1 b₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1 h23.symm)
    have hu12 : (b₁ ∩ I) ∪ (b₂ ∩ I) = I := Finset.eq_of_subset_of_card_le
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      (by have := Finset.card_union_add_card_inter (b₁ ∩ I) (b₂ ∩ I); omega)
    have hcov3 : b₃ ∩ I ⊆ ((b₃ ∩ I) ∩ (b₁ ∩ I)) ∪ ((b₃ ∩ I) ∩ (b₂ ∩ I)) := fun z hz => by
      have hzI : z ∈ (b₁ ∩ I) ∪ (b₂ ∩ I) := hu12.symm ▸ (Finset.mem_inter.mp hz).2
      rcases Finset.mem_union.mp hzI with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h2⟩)
    have := (Finset.card_le_card hcov3).trans (Finset.card_union_le _ _); omega

/-- **Direct `s = 6` Matching Bound (NO Tutte needed!)**: On `V = univ \ supp c` (`|V| = 7`)
with `E = L2 L \ N_prev` (`N_prev` a matching in `L2 L`), if no 5-block lies in `V`, then there
exists a matching `M'` on `(E, V)` missing at most `1` vertex of `T = {v ∈ V : deg_E(v) ≥ 8}`. -/
private lemma s6_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ Wset L)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ Wset L) (hS6 : S.card = 6)
    {N_prev : Finset (Finset (Fin 13))} (hNsub : N_prev ⊆ L2 L)
    (hNmatch : ∀ e₁ ∈ N_prev, ∀ e₂ ∈ N_prev, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hno5V : ∀ b ∈ L3 L, b ⊆ Finset.univ \ S → b.card ≤ 4) :
    let V := Finset.univ \ S
    let E := L2 L \ N_prev
    let T := V.filter fun v => 8 ≤ (E.filter fun e => v ∈ e).card
    ∃ M' : Finset (Finset (Fin 13)), IsMatchOn E V M' ∧ (T \ mVerts M').card ≤ 1 := by
  intro V E T
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hV7 : V.card = 7 := by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS6]
  have huV : u ∈ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hu_notW (hS_subW h)⟩
  -- gDeg E V u ≥ 5 and ∀ v ∈ T, gDeg E V v ≥ 2!
  have hdu5 : 5 ≤ gDeg E V u := by
    have hL2u : ∀ w ∈ V.erase u, ({u, w} : Finset (Fin 13)) ∈ L2 L := fun w hw =>
      edge_of_not_mem_W L hsize hcov hu_notW (Finset.mem_erase.mp hw).1.symm
    have hN_le1 : ((V.erase u).filter fun w => ({u, w} : Finset (Fin 13)) ∈ N_prev).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨w₁, h1, w₂, h2, h12⟩ := Finset.one_lt_card.mp hgt
      have hne_e : ({u, w₁} : Finset (Fin 13)) ≠ {u, w₂} := fun h => by
        have hm : w₁ ∈ ({u, w₂} : Finset (Fin 13)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1 h12
      exact Finset.disjoint_left.mp (hNmatch _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2 hne_e)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    have hsub : (V.erase u).filter (fun w => ({u, w} : Finset (Fin 13)) ∉ N_prev) ⊆
        V.filter fun w => ({u, w} : Finset (Fin 13)) ∈ E := fun w hw => by
      obtain ⟨hwu, hnotN⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwu, Finset.mem_sdiff.mpr ⟨hL2u w hwu, hnotN⟩⟩
    have hsp := Finset.card_filter_add_card_filter_not (s := V.erase u) (p := fun w => ({u, w} : Finset (Fin 13)) ∈ N_prev)
    rw [Finset.card_erase_of_mem huV, hV7] at hsp
    have := Finset.card_le_card hsub; dsimp only [gDeg]; omega
  have hdv2 : ∀ v ∈ T, 2 ≤ gDeg E V v := fun v hv => by
    have h8 : 8 ≤ (E.filter fun e => v ∈ e).card := (Finset.mem_filter.mp hv).2
    have hbij : (E.filter fun e => v ∈ e).card = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ E).card := by
      refine Finset.card_bij (fun e he =>
        let h2 := hE2 e (Finset.mem_filter.mp he).1
        Classical.choose (Finset.card_eq_two.mp h2) |> fun a =>
          if a = v then Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h2)) else a)
        (fun e he => ?_) (fun e₁ h1 e₂ h2 heq => ?_) (fun w hw => ?_)
      · obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he
        set a := Classical.choose (Finset.card_eq_two.mp (hE2 e heE))
        set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2 e heE)))
        obtain ⟨hab, heq⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (hE2 e heE)))
        have hve' : v ∈ ({a, b} : Finset (Fin 13)) := heq ▸ hve
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; split_ifs with hav
        · have heq' : e = {v, b} := heq.trans (congrArg (fun x => ({x, b} : Finset (Fin 13))) hav)
          exact heq' ▸ heE
        · rcases hve' with hva | hvb
          · exact (hav hva.symm).elim
          · have heq' : e = {v, a} := (heq.trans (congrArg (fun x => ({a, x} : Finset (Fin 13))) hvb.symm)).trans (Finset.pair_comm a v)
            exact heq' ▸ heE
      · obtain ⟨he1, hv1⟩ := Finset.mem_filter.mp h1; obtain ⟨he2, hv2⟩ := Finset.mem_filter.mp h2
        have hrec : ∀ e (heE : e ∈ E) (hve : v ∈ e),
            e = {v, if Classical.choose (Finset.card_eq_two.mp (hE2 e heE)) = v
              then Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2 e heE)))
              else Classical.choose (Finset.card_eq_two.mp (hE2 e heE))} := fun e heE hve => by
          set a := Classical.choose (Finset.card_eq_two.mp (hE2 e heE))
          set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2 e heE)))
          obtain ⟨_, heq⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (hE2 e heE)))
          have hve' : v ∈ ({a, b} : Finset (Fin 13)) := heq ▸ hve
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
          split_ifs with hav
          · exact heq.trans (congrArg (fun x => ({x, b} : Finset (Fin 13))) hav)
          · rcases hve' with hva | hvb
            · exact (hav hva.symm).elim
            · exact (heq.trans (congrArg (fun x => ({a, x} : Finset (Fin 13))) hvb.symm)).trans (Finset.pair_comm a v)
        dsimp only at heq; rw [hrec e₁ he1 hv1, hrec e₂ he2 hv2, heq]
      · obtain ⟨_, hvw⟩ := Finset.mem_filter.mp hw
        refine ⟨{v, w}, Finset.mem_filter.mpr ⟨hvw, Finset.mem_insert_self _ _⟩, ?_⟩
        set a := Classical.choose (Finset.card_eq_two.mp (hE2 {v, w} hvw))
        set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (hE2 {v, w} hvw)))
        obtain ⟨hab, heq⟩ := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (hE2 {v, w} hvw)))
        have hvw_ne : v ≠ w := fun h => by have := hE2 _ hvw; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        have ham : a ∈ ({v, w} : Finset (Fin 13)) := heq.symm ▸ Finset.mem_insert_self _ _
        have hbm : b ∈ ({v, w} : Finset (Fin 13)) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ham hbm
        dsimp only; split_ifs with hav
        · rcases hbm with hbv | hbw
          · exact (hab (hav.trans hbv.symm)).elim
          · exact hbw
        · exact ham.resolve_left hav
    have hsplit : (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ E).card =
        gDeg E V v + (S.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card := by
      dsimp only [gDeg]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases h : w ∈ S <;> tauto
    have hSle6 : (S.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card ≤ 6 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
    omega
  -- Pick lex-max matching M on (E, V) with 1 priority level Ps 0 = T!
  let Ps : Fin 1 → Finset (Fin 13) := fun _ => T
  obtain ⟨M, hM, hmax⟩ := exists_lex_max_matching E V Ps
  refine ⟨M, hM, ?_⟩
  by_contra hgt; push Not at hgt
  have hMono : ∀ i j : Fin 1, i.1 ≤ j.1 → Ps i ⊆ Ps j := fun _ _ _ => Finset.Subset.refl _
  have hPsub : ∀ i : Fin 1, Ps i ⊆ V := fun _ => Finset.filter_subset _ _
  obtain ⟨x, hxT, y, hyT, hxy⟩ := Finset.one_lt_card.mp hgt
  have hxV : x ∈ V \ mVerts M := Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ (Finset.mem_sdiff.mp hxT).1, (Finset.mem_sdiff.mp hxT).2⟩
  have hyV : y ∈ V \ mVerts M := Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ (Finset.mem_sdiff.mp hyT).1, (Finset.mem_sdiff.mp hyT).2⟩
  have hpair := lex_pair_deg_le hE2 hM hmax hxV hyV hxy
  have hdx2 : 2 ≤ gDeg E V x := hdv2 x (Finset.mem_sdiff.mp hxT).1
  have hdy2 : 2 ≤ gDeg E V y := hdv2 y (Finset.mem_sdiff.mp hyT).1
  have hmv_card := card_mVerts hE2 hM
  have hVsp := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM)
  have hM2 : M.card = 2 := by
    have hle : (V \ mVerts M).card ≤ 3 := by omega
    have hge : 2 ≤ (V \ mVerts M).card := (by omega : 2 ≤ (T \ mVerts M).card).trans
      (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl _)))
    omega
  have hunm3 : (V \ mVerts M).card = 3 := by omega
  have hdx_eq2 : gDeg E V x = 2 := by omega
  have hdy_eq2 : gDeg E V y = 2 := by omega
  -- Extract M = {e1, e2} and V \ mVerts M = {x, y, z}!
  obtain ⟨e₁, e₂, he12, hMeq⟩ := Finset.card_eq_two.mp hM2
  have he1M : e₁ ∈ M := hMeq ▸ Finset.mem_insert_self _ _
  have he2M : e₂ ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨a₁, b₁, hab1, he1_eq⟩ := Finset.card_eq_two.mp (hE2 e₁ (hM.1 he1M))
  obtain ⟨a₂, b₂, hab2, he2_eq⟩ := Finset.card_eq_two.mp (hE2 e₂ (hM.1 he2M))
  have hz_card : ((V \ mVerts M) \ {x, y}).card = 1 := by
    rw [card_sdiff_sub (fun w hw => by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl; exact hxV; exact hyV),
      Finset.card_pair hxy, hunm3]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hz_card
  have hzV : z ∈ V \ mVerts M := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
  have hzx : z ≠ x := fun h => (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2 (h ▸ Finset.mem_insert_self _ _)
  have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- u must be in mVerts M (else deg(x) + deg(u) ≥ 7 > 4)!
  have huM : u ∈ mVerts M := by
    by_contra hnot
    have hu_nx : u ≠ x := fun h => by rw [h] at hdu5; omega
    have := lex_pair_deg_le hE2 hM hmax hxV (Finset.mem_sdiff.mpr ⟨huV, hnot⟩) hu_nx.symm; omega
  -- Helper: no 3-matching from swapping e1/e2 with unmatched vertices!
  have hno_cross : ∀ e ∈ M, ∀ p q, e = {p, q} → p ≠ q → ∀ u₁ u₂, u₁ ∈ V \ mVerts M → u₂ ∈ V \ mVerts M → u₁ ≠ u₂ →
      ¬ (({u₁, p} : Finset (Fin 13)) ∈ E ∧ ({u₂, q} : Finset (Fin 13)) ∈ E) := fun e heM p q heq hpq u₁ u₂ hu1 hu2 hu12 ⟨h1, h2⟩ => by
    subst heq
    have hdj : Disjoint ({u₁, p} : Finset (Fin 13)) {u₂, q} := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with hw1 | hw1 <;> rcases hw2 with hw2 | hw2 <;> have h := hw1.symm.trans hw2
      · exact hu12 h
      · exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_biUnion.mpr ⟨{p, q}, heM, h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_biUnion.mpr ⟨{p, q}, heM, h ▸ Finset.mem_insert_self _ _⟩)
      · exact hpq h
    let M' := insert {u₁, p} (insert {u₂, q} (M.erase {p, q}))
    have hM' : IsMatchOn E V M' := by
      refine ⟨Finset.insert_subset h1 (Finset.insert_subset h2 ((Finset.erase_subset _ _).trans hM.1)), fun e' he' => ?_, fun c₁ hc1 c₂ hc2 hc12 => ?_⟩
      · rcases Finset.mem_insert.mp he' with rfl | he'
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact (Finset.mem_sdiff.mp hu1).1; exact hM.2.1 _ heM (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact (Finset.mem_sdiff.mp hu2).1; exact hM.2.1 _ heM (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact hM.2.1 e' (Finset.mem_of_mem_erase he')
      · have hd_er : ∀ (v₀ w₀ : Fin 13) (_hv₀ : v₀ ∈ V \ mVerts M) (_hw₀ : w₀ ∈ ({p, q} : Finset (Fin 13))) (e' : Finset (Fin 13)), e' ∈ M.erase {p, q} →
            Disjoint ({v₀, w₀} : Finset (Fin 13)) e' := fun v₀ w₀ hv₀ hw₀ e' he' =>
          Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
            rcases hw1 with rfl | rfl
            · exact (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_biUnion.mpr ⟨e', Finset.mem_of_mem_erase he', hw2⟩)
            · exact Finset.disjoint_left.mp (hM.2.2 _ heM e' (Finset.mem_of_mem_erase he') (Ne.symm (Finset.mem_erase.mp he').1)) hw₀ hw2
        rcases Finset.mem_insert.mp hc1 with rfl | hc1 <;> rcases Finset.mem_insert.mp hc2 with rfl | hc2
        · exact (hc12 rfl).elim
        · rcases Finset.mem_insert.mp hc2 with rfl | hc2; exact hdj; exact hd_er u₁ p hu1 (Finset.mem_insert_self _ _) c₂ hc2
        · rcases Finset.mem_insert.mp hc1 with rfl | hc1; exact hdj.symm; exact (hd_er u₁ p hu1 (Finset.mem_insert_self _ _) c₁ hc1).symm
        · rcases Finset.mem_insert.mp hc1 with rfl | hc1 <;> rcases Finset.mem_insert.mp hc2 with rfl | hc2
          · exact (hc12 rfl).elim
          · exact hd_er u₂ q hu2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) c₂ hc2
          · exact (hd_er u₂ q hu2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) c₁ hc1).symm
          · exact hM.2.2 c₁ (Finset.mem_of_mem_erase hc1) c₂ (Finset.mem_of_mem_erase hc2) hc12
    have hnot1 : ({u₂, q} : Finset (Fin 13)) ∉ M.erase {p, q} := fun h =>
      (Finset.mem_sdiff.mp hu2).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
    have hnot2 : ({u₁, p} : Finset (Fin 13)) ∉ insert {u₂, q} (M.erase {p, q}) := fun h => by
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.disjoint_left.mp hdj (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_of_mem_erase h, Finset.mem_insert_self _ _⟩)
    have hc := lex_max_card hmax hM'
    dsimp only [M'] at hc
    rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem heM] at hc; omega
  -- Helper: deg_{e1}(x) + deg_{e2}(x) = 2 and deg_{e1}(y) + deg_{e2}(y) = 2!
  have hdeg_split : ∀ w ∈ V \ mVerts M, gDeg E V w =
      (e₁.filter fun v => ({w, v} : Finset (Fin 13)) ∈ E).card +
      (e₂.filter fun v => ({w, v} : Finset (Fin 13)) ∈ E).card := fun w hw => by
    dsimp only [gDeg]
    have heq : V.filter (fun v => ({w, v} : Finset (Fin 13)) ∈ E) = (mVerts M).filter (fun v => ({w, v} : Finset (Fin 13)) ∈ E) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hvV, hwv⟩ => ⟨by by_contra hnot; exact lex_no_unmatched_edge hE2 hM hmax hw (Finset.mem_sdiff.mpr ⟨hvV, hnot⟩) hwv, hwv⟩,
        fun ⟨hvM, hwv⟩ => ⟨mVerts_subset hM hvM, hwv⟩⟩
    rw [heq, mVerts, hMeq, Finset.biUnion_insert, Finset.singleton_biUnion]
    dsimp only [id]
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hM.2.2 e₁ he1M e₂ he2M he12))]
  have hcf_e : ∀ (e : Finset (Fin 13)) (p q : Fin 13), e = {p, q} → p ≠ q → ∀ w,
      (e.filter fun v => ({w, v} : Finset (Fin 13)) ∈ E).card =
      (if ({w, p} : Finset (Fin 13)) ∈ E then 1 else 0) + (if ({w, q} : Finset (Fin 13)) ∈ E then 1 else 0) := fun e p q heq hpq w => by
    subst heq; rw [Finset.card_filter, Finset.sum_pair hpq]
  -- Subcase A: deg_{e1}(x) = 2 or deg_{e2}(x) = 2 -> u matches z giving a 3-matching!
  have hsubA : ∀ (f₁ f₂ : Finset (Fin 13)) (hf1M : f₁ ∈ M) (hf2M : f₂ ∈ M) (hf12 : f₁ ≠ f₂)
      (p₁ q₁ : Fin 13) (hf1eq : f₁ = {p₁, q₁}) (hpq1 : p₁ ≠ q₁)
      (p₂ q₂ : Fin 13) (hf2eq : f₂ = {p₂, q₂}) (hpq2 : p₂ ≠ q₂),
      ({x, p₁} : Finset (Fin 13)) ∈ E → ({x, q₁} : Finset (Fin 13)) ∈ E →
      ({y, p₂} : Finset (Fin 13)) ∈ E → ({y, q₂} : Finset (Fin 13)) ∈ E → False := by
    intro f₁ f₂ hf1M hf2M hf12 p₁ q₁ hf1eq hpq1 p₂ q₂ hf2eq hpq2 hxp1 hxq1 hyp2 hyq2
    have hMeq' : M = {f₁, f₂} := (Finset.eq_of_subset_of_card_le (fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl; exact hf1M; exact hf2M)
      (by rw [hM2, Finset.card_pair hf12])).symm
    have hu_in_f : u ∈ f₁ ∨ u ∈ f₂ := by
      have : u ∈ mVerts M := huM; rw [mVerts, hMeq', Finset.biUnion_insert, Finset.singleton_biUnion] at this
      dsimp only [id] at this; exact Finset.mem_union.mp this
    have hu_adj_z : ∀ w₂ ∈ ({x, y} : Finset (Fin 13)), ({w₂, u} : Finset (Fin 13)) ∉ E → ({z, u} : Finset (Fin 13)) ∈ E := fun w₂ hw2 hnotw2 => by
      by_contra hnotz
      have hw2V : w₂ ∈ V \ mVerts M := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw2; rcases hw2 with rfl | rfl; exact hxV; exact hyV
      have hzw2 : z ≠ w₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw2; rcases hw2 with rfl | rfl; exact hzx; exact hzy
      have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hzV).2 (h ▸ huM)
      have hw2u : w₂ ≠ u := fun h => (Finset.mem_sdiff.mp hw2V).2 (h ▸ huM)
      have hsub : V.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ E) ⊆ ((V.erase u).erase w₂).erase z := fun w hw => by
        obtain ⟨hwV, huw⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_erase.mpr ⟨fun h => hnotz (Finset.pair_comm u z ▸ (h ▸ huw)),
          Finset.mem_erase.mpr ⟨fun h => hnotw2 (Finset.pair_comm u w₂ ▸ (h ▸ huw)),
            Finset.mem_erase.mpr ⟨fun h => by have := hE2 _ huw; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega, hwV⟩⟩⟩
      have hle4 : (((V.erase u).erase w₂).erase z).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzw2, Finset.mem_erase.mpr ⟨hzu, (Finset.mem_sdiff.mp hzV).1⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw2u, (Finset.mem_sdiff.mp hw2V).1⟩),
          Finset.card_erase_of_mem huV, hV7]
      have := Finset.card_le_card hsub; dsimp only [gDeg] at hdu5; omega
    rcases hu_in_f with huf1 | huf2
    · rw [hf1eq] at huf1; simp only [Finset.mem_insert, Finset.mem_singleton] at huf1
      rcases huf1 with hup | huq
      · rw [← hup] at hf1eq hpq1 hxp1
        have hyp1 : ({y, u} : Finset (Fin 13)) ∉ E := fun h =>
          hno_cross f₁ hf1M q₁ u (hf1eq.trans (Finset.pair_comm u q₁)) hpq1.symm x y hxV hyV hxy ⟨hxq1, h⟩
        exact hno_cross f₁ hf1M u q₁ hf1eq hpq1 z x hzV hxV hzx ⟨hu_adj_z y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hyp1, hxq1⟩
      · rw [← huq] at hf1eq hpq1 hxq1
        have hyq1 : ({y, u} : Finset (Fin 13)) ∉ E := fun h =>
          hno_cross f₁ hf1M p₁ u hf1eq hpq1 x y hxV hyV hxy ⟨hxp1, h⟩
        exact hno_cross f₁ hf1M u p₁ (hf1eq.trans (Finset.pair_comm p₁ u)) hpq1.symm z x hzV hxV hzx ⟨hu_adj_z y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hyq1, hxp1⟩
    · rw [hf2eq] at huf2; simp only [Finset.mem_insert, Finset.mem_singleton] at huf2
      rcases huf2 with hup | huq
      · rw [← hup] at hf2eq hpq2 hyp2
        have hxp2 : ({x, u} : Finset (Fin 13)) ∉ E := fun h =>
          hno_cross f₂ hf2M u q₂ hf2eq hpq2 x y hxV hyV hxy ⟨h, hyq2⟩
        exact hno_cross f₂ hf2M u q₂ hf2eq hpq2 z y hzV hyV hzy ⟨hu_adj_z x (Finset.mem_insert_self _ _) hxp2, hyq2⟩
      · rw [← huq] at hf2eq hpq2 hyq2
        have hxq2 : ({x, u} : Finset (Fin 13)) ∉ E := fun h =>
          hno_cross f₂ hf2M u p₂ (hf2eq.trans (Finset.pair_comm p₂ u)) hpq2.symm x y hxV hyV hxy ⟨h, hyp2⟩
        exact hno_cross f₂ hf2M u p₂ (hf2eq.trans (Finset.pair_comm p₂ u)) hpq2.symm z y hzV hyV hzy ⟨hu_adj_z x (Finset.mem_insert_self _ _) hxq2, hyp2⟩
  -- Check deg_{e1}(x) ∈ {0, 1, 2}: 0 and 2 hit hsubA; 1 forces same-endpoint on both e1 and e2 -> 5-indep set I!
  have h1x_le2 : (e₁.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hE2 e₁ (hM.1 he1M)])
  have h2x_le2 : (e₂.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hE2 e₂ (hM.1 he2M)])
  have h1y_le2 : (e₁.filter fun v => ({y, v} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hE2 e₁ (hM.1 he1M)])
  have h2y_le2 : (e₂.filter fun v => ({y, v} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [hE2 e₂ (hM.1 he2M)])
  have hper_le2 : ∀ e ∈ M, (e.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card +
      (e.filter fun v => ({y, v} : Finset (Fin 13)) ∈ E).card ≤ 2 := fun e heM => by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (hE2 e (hM.1 heM))
    have h1 := hno_cross _ heM p q rfl hpq x y hxV hyV hxy
    have h2 := hno_cross _ heM q p (Finset.pair_comm p q) hpq.symm x y hxV hyV hxy
    rw [hcf_e _ p q rfl hpq x, hcf_e _ p q rfl hpq y]
    by_cases hxp : ({x, p} : Finset (Fin 13)) ∈ E <;> by_cases hxq : ({x, q} : Finset (Fin 13)) ∈ E <;>
      by_cases hyp : ({y, p} : Finset (Fin 13)) ∈ E <;> by_cases hyq : ({y, q} : Finset (Fin 13)) ∈ E <;>
      simp [hxp, hxq, hyp, hyq] at h1 h2 ⊢
  have hxs := hdeg_split x hxV; rw [hdx_eq2] at hxs
  have hys := hdeg_split y hyV; rw [hdy_eq2] at hys
  have hp1 := hper_le2 e₁ he1M; have hp2 := hper_le2 e₂ he2M
  by_cases h1x2 : (e₁.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card = 2
  · have h2y2 : (e₂.filter fun v => ({y, v} : Finset (Fin 13)) ∈ E).card = 2 := by omega
    rw [hcf_e e₁ a₁ b₁ he1_eq hab1 x] at h1x2; rw [hcf_e e₂ a₂ b₂ he2_eq hab2 y] at h2y2
    exact hsubA e₁ e₂ he1M he2M he12 a₁ b₁ he1_eq hab1 a₂ b₂ he2_eq hab2
      (by by_contra h; simp [h] at h1x2; split_ifs at h1x2 <;> omega) (by by_contra h; simp [h] at h1x2; split_ifs at h1x2 <;> omega)
      (by by_contra h; simp [h] at h2y2; split_ifs at h2y2 <;> omega) (by by_contra h; simp [h] at h2y2; split_ifs at h2y2 <;> omega)
  · by_cases h1x0 : (e₁.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card = 0
    · have h2x2 : (e₂.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card = 2 := by omega
      have h1y2 : (e₁.filter fun v => ({y, v} : Finset (Fin 13)) ∈ E).card = 2 := by omega
      rw [hcf_e e₂ a₂ b₂ he2_eq hab2 x] at h2x2; rw [hcf_e e₁ a₁ b₁ he1_eq hab1 y] at h1y2
      exact hsubA e₂ e₁ he2M he1M he12.symm a₂ b₂ he2_eq hab2 a₁ b₁ he1_eq hab1
        (by by_contra h; simp [h] at h2x2; split_ifs at h2x2 <;> omega) (by by_contra h; simp [h] at h2x2; split_ifs at h2x2 <;> omega)
        (by by_contra h; simp [h] at h1y2; split_ifs at h1y2 <;> omega) (by by_contra h; simp [h] at h1y2; split_ifs at h1y2 <;> omega)
    · -- Subcase B: deg_{e1}(x) = deg_{e1}(y) = deg_{e2}(x) = deg_{e2}(y) = 1!
      have hsame : ∀ e ∈ M, (e.filter fun v => ({x, v} : Finset (Fin 13)) ∈ E).card = 1 →
          (e.filter fun v => ({y, v} : Finset (Fin 13)) ∈ E).card = 1 →
          ∃ p q, e = {p, q} ∧ p ≠ q ∧ ({x, p} : Finset (Fin 13)) ∈ E ∧ ({y, p} : Finset (Fin 13)) ∈ E ∧
            ({x, q} : Finset (Fin 13)) ∉ E ∧ ({y, q} : Finset (Fin 13)) ∉ E ∧ q ∈ T := fun e heM hcx hcy => by
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (hE2 e (hM.1 heM))
        have h1 := hno_cross _ heM p q rfl hpq x y hxV hyV hxy
        have h2 := hno_cross _ heM q p (Finset.pair_comm p q) hpq.symm x y hxV hyV hxy
        rw [hcf_e _ p q rfl hpq x] at hcx; rw [hcf_e _ p q rfl hpq y] at hcy
        by_cases hxp : ({x, p} : Finset (Fin 13)) ∈ E
        · have hxq : ({x, q} : Finset (Fin 13)) ∉ E := by intro h; simp [hxp, h] at hcx
          have hyq : ({y, q} : Finset (Fin 13)) ∉ E := fun h => h1 ⟨hxp, h⟩
          have hyp : ({y, p} : Finset (Fin 13)) ∈ E := by by_contra h; simp [h, hyq] at hcy
          exact ⟨p, q, rfl, hpq, hxp, hyp, hxq, hyq, lex_no_swap_outside hE2 hMono hPsub hM hmax 0 hxT heM hxp⟩
        · have hxq : ({x, q} : Finset (Fin 13)) ∈ E := by by_contra h; simp [hxp, h] at hcx
          have hyp : ({y, p} : Finset (Fin 13)) ∉ E := fun h => h2 ⟨hxq, h⟩
          have hyq : ({y, q} : Finset (Fin 13)) ∈ E := by by_contra h; simp [hyp, h] at hcy
          exact ⟨q, p, Finset.pair_comm p q, hpq.symm, hxq, hyq, hxp, hyp,
            lex_no_swap_outside hE2 hMono hPsub hM hmax 0 hxT (Finset.pair_comm p q ▸ heM) hxq⟩
      obtain ⟨p₁, q₁, h1eq, hpq1, hxp1, hyp1, hxq1, hyq1, hq1T⟩ := hsame e₁ he1M (by omega) (by omega)
      obtain ⟨p₂, q₂, h2eq, hpq2, hxp2, hyp2, hxq2, hyq2, hq2T⟩ := hsame e₂ he2M (by omega) (by omega)
      -- I = {x, y, z, q1, q2} is a 5-element independent set in E with |I ∩ T| ≥ 4!
      have hdj12 := hM.2.2 e₁ he1M e₂ he2M he12
      have hq1_inM : q₁ ∈ mVerts M := Finset.mem_biUnion.mpr ⟨e₁, he1M, h1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hq2_inM : q₂ ∈ mVerts M := Finset.mem_biUnion.mpr ⟨e₂, he2M, h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hq12 : q₁ ≠ q₂ := fun h => Finset.disjoint_left.mp hdj12 (h1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hnot_unm : ∀ w ∈ ({x, y, z} : Finset (Fin 13)), w ≠ q₁ ∧ w ≠ q₂ := fun w hw => by
        have hwV : w ∈ V \ mVerts M := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exact hxV; exact hyV; exact hzV
        exact ⟨fun h => (Finset.mem_sdiff.mp hwV).2 (h ▸ hq1_inM), fun h => (Finset.mem_sdiff.mp hwV).2 (h ▸ hq2_inM)⟩
      set I : Finset (Fin 13) := {x, y, z, q₁, q₂}
      have hI5 : I.card = 5 := by
        dsimp only [I]
        rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm, (hnot_unm x (by simp)).1, (hnot_unm x (by simp)).2]),
          Finset.card_insert_of_notMem (by simp [hzy.symm, (hnot_unm y (by simp)).1, (hnot_unm y (by simp)).2]),
          Finset.card_insert_of_notMem (by simp [(hnot_unm z (by simp)).1, (hnot_unm z (by simp)).2]),
          Finset.card_pair hq12]
      have hIT4 : 4 ≤ (I ∩ T).card := by
        have hsub : ({x, y, q₁, q₂} : Finset (Fin 13)) ⊆ I ∩ T := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by simp [I], (Finset.mem_sdiff.mp hxT).1⟩
          · exact Finset.mem_inter.mpr ⟨by simp [I], (Finset.mem_sdiff.mp hyT).1⟩
          · exact Finset.mem_inter.mpr ⟨by simp [I], hq1T⟩
          · exact Finset.mem_inter.mpr ⟨by simp [I], hq2T⟩
        have hc4 : ({x, y, q₁, q₂} : Finset (Fin 13)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, (hnot_unm x (by simp)).1, (hnot_unm x (by simp)).2]),
            Finset.card_insert_of_notMem (by simp [(hnot_unm y (by simp)).1, (hnot_unm y (by simp)).2]),
            Finset.card_pair hq12]
        exact hc4 ▸ Finset.card_le_card hsub
      have hI_sub_V : I ⊆ V := fun w hw => by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hxV).1
        · exact (Finset.mem_sdiff.mp hyV).1
        · exact (Finset.mem_sdiff.mp hzV).1
        · exact mVerts_subset hM hq1_inM
        · exact mVerts_subset hM hq2_inM
      have hno_q12 : ({q₁, q₂} : Finset (Fin 13)) ∉ E := fun hq12E => by
        -- 3-matching {{x, p1}, {q1, q2}, {p2, y}}!
        have hp1_1 : p₁ ∈ e₁ := h1eq ▸ Finset.mem_insert_self _ _
        have hq1_1 : q₁ ∈ e₁ := h1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hp2_2 : p₂ ∈ e₂ := h2eq ▸ Finset.mem_insert_self _ _
        have hq2_2 : q₂ ∈ e₂ := h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hnot12 : ∀ a ∈ e₁, ∀ b ∈ e₂, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdj12 ha (h ▸ hb)
        have hnot_xy : ∀ v ∈ e₁ ∪ e₂, v ≠ x ∧ v ≠ y := fun v hv => by
          have hvM : v ∈ mVerts M := (Finset.mem_union.mp hv).elim (fun h => Finset.mem_biUnion.mpr ⟨e₁, he1M, h⟩)
            (fun h => Finset.mem_biUnion.mpr ⟨e₂, he2M, h⟩)
          exact ⟨fun h => (Finset.mem_sdiff.mp hxV).2 (h ▸ hvM), fun h => (Finset.mem_sdiff.mp hyV).2 (h ▸ hvM)⟩
        let M3 : Finset (Finset (Fin 13)) := {{x, p₁}, {q₁, q₂}, {p₂, y}}
        have hd1 : Disjoint ({x, p₁} : Finset (Fin 13)) {q₁, q₂} := Finset.disjoint_left.mpr fun w h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h := h1.symm.trans h2
          · exact (hnot_xy q₁ (Finset.mem_union_left _ hq1_1)).1 h.symm
          · exact (hnot_xy q₂ (Finset.mem_union_right _ hq2_2)).1 h.symm
          · exact hpq1 h
          · exact hnot12 p₁ hp1_1 q₂ hq2_2 h
        have hd2 : Disjoint ({x, p₁} : Finset (Fin 13)) {p₂, y} := Finset.disjoint_left.mpr fun w h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h := h1.symm.trans h2
          · exact (hnot_xy p₂ (Finset.mem_union_right _ hp2_2)).1 h.symm
          · exact hxy h
          · exact hnot12 p₁ hp1_1 p₂ hp2_2 h
          · exact (hnot_xy p₁ (Finset.mem_union_left _ hp1_1)).2 h
        have hd3 : Disjoint ({q₁, q₂} : Finset (Fin 13)) {p₂, y} := Finset.disjoint_left.mpr fun w h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> have h := h1.symm.trans h2
          · exact hnot12 q₁ hq1_1 p₂ hp2_2 h
          · exact (hnot_xy q₁ (Finset.mem_union_left _ hq1_1)).2 h
          · exact hpq2.symm h
          · exact (hnot_xy q₂ (Finset.mem_union_right _ hq2_2)).2 h
        have hM3 : IsMatchOn E V M3 := by
          refine ⟨fun e he => by
            simp only [M3, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl; exact hxp1; exact hq12E; exact Finset.pair_comm y p₂ ▸ hyp2,
            fun e he w hw => by
              simp only [M3, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl)
              · exact (Finset.mem_sdiff.mp hxV).1
              · exact hM.2.1 e₁ he1M hp1_1
              · exact hM.2.1 e₁ he1M hq1_1
              · exact hM.2.1 e₂ he2M hq2_2
              · exact hM.2.1 e₂ he2M hp2_2
              · exact (Finset.mem_sdiff.mp hyV).1,
            fun a ha b hb hab => by
              simp only [M3, Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact (hab rfl).elim
              · exact hd1
              · exact hd2
              · exact hd1.symm
              · exact (hab rfl).elim
              · exact hd3
              · exact hd2.symm
              · exact hd3.symm
              · exact (hab rfl).elim⟩
        have hc3 : M3.card = 3 := by
          dsimp only [M3]
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
            · exact Finset.disjoint_left.mp hd1 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
            · exact Finset.disjoint_left.mp hd2 (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)),
            Finset.card_pair (fun (h : ({q₁, q₂} : Finset (Fin 13)) = {p₂, y}) => Finset.disjoint_left.mp hd3 (Finset.mem_insert_self q₁ _) (h ▸ Finset.mem_insert_self q₁ _))]
        have := lex_max_card hmax hM3; omega
      have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ E := fun a ha b hb => by
        have hself : ∀ w, ({w, w} : Finset (Fin 13)) ∉ E := fun w hw => by
          have := hE2 _ hw; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;> rw [ha, hb]
        · exact hself x
        · exact lex_no_unmatched_edge hE2 hM hmax hxV hyV
        · exact lex_no_unmatched_edge hE2 hM hmax hxV hzV
        · exact hxq1
        · exact hxq2
        · exact lex_no_unmatched_edge hE2 hM hmax hyV hxV
        · exact hself y
        · exact lex_no_unmatched_edge hE2 hM hmax hyV hzV
        · exact hyq1
        · exact hyq2
        · exact lex_no_unmatched_edge hE2 hM hmax hzV hxV
        · exact lex_no_unmatched_edge hE2 hM hmax hzV hyV
        · exact hself z
        · exact fun h => hno_cross e₁ he1M p₁ q₁ h1eq hpq1 x z hxV hzV hzx.symm ⟨hxp1, h⟩
        · exact fun h => hno_cross e₂ he2M p₂ q₂ h2eq hpq2 x z hxV hzV hzx.symm ⟨hxp2, h⟩
        · exact fun h => hxq1 (Finset.pair_comm q₁ x ▸ h)
        · exact fun h => hyq1 (Finset.pair_comm q₁ y ▸ h)
        · exact fun h => hno_cross e₁ he1M p₁ q₁ h1eq hpq1 x z hxV hzV hzx.symm ⟨hxp1, Finset.pair_comm q₁ z ▸ h⟩
        · exact hself q₁
        · exact hno_q12
        · exact fun h => hxq2 (Finset.pair_comm q₂ x ▸ h)
        · exact fun h => hyq2 (Finset.pair_comm q₂ y ▸ h)
        · exact fun h => hno_cross e₂ he2M p₂ q₂ h2eq hpq2 x z hxV hzV hzx.symm ⟨hxp2, Finset.pair_comm q₂ z ▸ h⟩
        · exact fun h => hno_q12 (Finset.pair_comm q₂ q₁ ▸ h)
        · exact hself q₂
      exact no_indep5_in_R1 L hsize hlin hcov hle5 hNsub hNmatch hI5 hIT4
        (fun v hv => (Finset.mem_filter.mp hv).2) (fun b hbL hbI => hno5V b hbL (hbI.trans hI_sub_V)) hI_ind

/-- **`s = 7, nb = 0` Matching Bound**: On `V = univ \ supp c` (`|V| = 6`) with `E = L2 L`,
if no 5-block lies in `V`, then any max-cardinality matching `M` misses at most `2` vertices
of `T = {v ∈ V : 8 ≤ deg2 L v}`! -/
private lemma s7_c0_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ Wset L)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ Wset L) (hS7 : S.card = 7)
    (hno5V : ∀ b ∈ L3 L, b ⊆ Finset.univ \ S → b.card ≤ 4)
    {k : ℕ} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))} (hM : IsMatchOn (L2 L) (Finset.univ \ S) M)
    (hmax : ∀ M', IsMatchOn (L2 L) (Finset.univ \ S) M' → lexScore Ps M' ≤ lexScore Ps M) :
    ((Finset.univ \ S |>.filter fun v => 8 ≤ deg2 L v) \ mVerts M).card ≤ 2 := by
  set V := Finset.univ \ S
  set T := V.filter fun v => 8 ≤ deg2 L v
  have hE2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hV6 : V.card = 6 := by rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS7]
  have huV : u ∈ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hu_notW (hS_subW h)⟩
  have hM_ge1 : 1 ≤ M.card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huV, hV6]; omega : 0 < (V.erase u).card)
    have huw : ({u, w} : Finset (Fin 13)) ∈ L2 L := edge_of_not_mem_W L hsize hcov hu_notW (Finset.mem_erase.mp hw).1.symm
    have hM1 : IsMatchOn (L2 L) V {{u, w}} := ⟨Finset.singleton_subset_iff.mpr huw,
      fun e he z hz => by
        rw [Finset.mem_singleton.mp he] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact huV; exact Finset.mem_of_mem_erase hw,
      fun e₁ h1 e₂ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim⟩
    have := lex_max_card hmax hM1; simpa using this
  by_cases hM2 : 2 ≤ M.card
  · have h1 := card_mVerts hE2 hM; have h2 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM)
    have h3 : (T \ mVerts M).card ≤ (V \ mVerts M).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl _))
    omega
  · -- M.card = 1! Then I = V.erase u (5 vertices!) must be independent in L2 L, so |I ∩ T| ≤ 3 -> wait, |I ∩ T| ≤ 1 ≤ 2!
    have hM1 : M.card = 1 := by omega
    set I := V.erase u
    have hI5 : I.card = 5 := by rw [Finset.card_erase_of_mem huV, hV6]
    have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ L2 L := fun a ha b hb hab => by
      have hab_ne : a ≠ b := fun h => by have := hE2 _ hab; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        rw [card_sdiff_sub (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact ha; exact hb),
          Finset.card_pair hab_ne, hI5]; omega : 0 < (I \ {a, b}).card)
      have hwI := (Finset.mem_sdiff.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp hwI).1
      have hwa : w ≠ a := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
      have hwb : w ≠ b := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hau : a ≠ u := (Finset.mem_erase.mp ha).1
      have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
      have huw : ({u, w} : Finset (Fin 13)) ∈ L2 L := edge_of_not_mem_W L hsize hcov hu_notW hwu.symm
      have hdj : Disjoint ({a, b} : Finset (Fin 13)) {u, w} := Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first | exact hau h | exact hwa h.symm | exact hbu h | exact hwb h.symm
      have hM2' : IsMatchOn (L2 L) V {{a, b}, {u, w}} := ⟨fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl; exact hab; exact huw,
        fun e he z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl)
          · exact Finset.mem_of_mem_erase ha
          · exact Finset.mem_of_mem_erase hb
          · exact huV
          · exact Finset.mem_of_mem_erase hwI,
        fun e₁ h1 e₂ h2 hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact (hne rfl).elim
          · exact hdj
          · exact hdj.symm
          · exact (hne rfl).elim⟩
      have hne_e : ({a, b} : Finset (Fin 13)) ≠ {u, w} := fun h =>
        Finset.disjoint_left.mp hdj (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      have := lex_max_card hmax hM2'; rw [Finset.card_pair hne_e] at this; omega
    -- If (T \ mVerts M).card ≥ 3, then since u ∈ mVerts M (else adding {u, w} gives M.card ≥ 2!), |I ∩ T| ≥ 3 -> actually if |I ∩ T| ≥ 4, no_indep5_in_R1 kills it!
    -- Even better: show |I ∩ T| ≤ 2 directly (in fact ≤ 1)!
    have hu_inM : u ∈ mVerts M := by
      by_contra hnot
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        have h1 := card_mVerts hE2 hM; have h2 := Finset.card_sdiff_add_card_eq_card (mVerts_subset hM)
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨huV, hnot⟩)]; omega : 0 < ((V \ mVerts M).erase u).card)
      exact lex_no_unmatched_edge hE2 hM hmax (Finset.mem_sdiff.mpr ⟨huV, hnot⟩) (Finset.mem_of_mem_erase hw)
        (edge_of_not_mem_W L hsize hcov hu_notW (Finset.mem_erase.mp hw).1.symm)
    -- Show |I ∩ T| ≤ 2 (in fact ≤ 1):
    have hIT_le2 : (I ∩ T).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hpair_L3 : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∃ blk ∈ L3 L, a ∈ blk ∧ b ∈ blk := fun a ha b hb hab => by
        obtain ⟨e, heL, hae, hbe⟩ := hcov a b hab
        have hge := hsize e heL
        by_cases h2 : e.card = 2
        · have heq : e = {a, b} := (Finset.eq_of_subset_of_card_le (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hae; exact hbe)
            (by rw [h2, Finset.card_pair hab])).symm
          exact (hI_ind a ha b hb (Finset.mem_filter.mpr ⟨heq ▸ heL, by rw [Finset.card_pair hab]⟩)).elim
        · exact ⟨e, Finset.mem_filter.mpr ⟨heL, by omega⟩, hae, hbe⟩
      have hle4 : ∀ b ∈ L3 L, (b ∩ I).card ≤ 4 := fun b hbL => by
        by_contra hgt4
        have h5 : (b ∩ I).card = 5 := le_antisymm ((Finset.card_le_card Finset.inter_subset_right).trans (by omega)) (by omega)
        have hbi_eq : b ∩ I = I := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hIsub : I ⊆ b := hbi_eq ▸ Finset.inter_subset_left
        have hbeq : b = I := (Finset.eq_of_subset_of_card_le hIsub (by have := hle5 b (Finset.mem_filter.mp hbL).1; omega)).symm
        have hb5' : b.card = 5 := by rw [hbeq, hI5]
        have := hno5V b hbL (hbeq ▸ Finset.erase_subset _ _); omega
      -- If some block has |b ∩ I| = 4, then EVERY v ∈ b ∩ I has deg2 ≤ 7 (so v ∉ T!), giving |I ∩ T| ≤ 1!
      by_cases hex4 : ∃ b ∈ L3 L, (b ∩ I).card = 4
      · obtain ⟨b, hbL, hb4⟩ := hex4
        have hIw : (I \ b).card = 1 := by
          rw [show I \ b = I \ (b ∩ I) by ext z; simp, card_sdiff_sub Finset.inter_subset_right, hI5, hb4]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (I \ b).card)
        have hsub_w : I ∩ T ⊆ {w} := fun v hv => by
          obtain ⟨hvI, hvT⟩ := Finset.mem_inter.mp hv
          by_contra hvw; rw [Finset.mem_singleton] at hvw
          have hvb : v ∈ b := by
            by_contra hnb
            have hm1 : v ∈ I \ b := Finset.mem_sdiff.mpr ⟨hvI, hnb⟩
            have heq1 : I \ b = {w} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw) (by rw [Finset.card_singleton]; omega)).symm
            exact hvw (Finset.mem_singleton.mp (heq1 ▸ hm1))
          obtain ⟨b', hb'L, hwb', hvb'⟩ := hpair_L3 w (Finset.mem_sdiff.mp hw).1 v hvI (Ne.symm hvw)
          have hne_b : b' ≠ b := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hwb')
          have hb_ge4 : 4 ≤ b.card := hb4 ▸ Finset.card_le_card Finset.inter_subset_left
          have hb'_ge3 : 3 ≤ b'.card := (Finset.mem_filter.mp hb'L).2
          have hsum := deg2_add_sum_L3 L hsize hlin hcov v
          have hsub2 : ({b, b'} : Finset (Finset (Fin 13))) ⊆ (L3 L).filter fun x => v ∈ x := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact Finset.mem_filter.mpr ⟨hbL, hvb⟩; exact Finset.mem_filter.mpr ⟨hb'L, hvb'⟩
          have h1 := Finset.sum_le_sum_of_subset (f := fun x : Finset (Fin 13) => x.card - 1) hsub2
          rw [Finset.sum_pair hne_b.symm] at h1
          have hd8 := (Finset.mem_filter.mp hvT).2; omega
        have := Finset.card_le_card hsub_w; rw [Finset.card_singleton] at this; omega
      · push Not at hex4
        have hle3 : ∀ b ∈ L3 L, (b ∩ I).card ≤ 3 := fun b hbL => by have := hle4 b hbL; have := hex4 b hbL; omega
        set B3 := (L3 L).filter fun b => (b ∩ I).card = 3
        -- Every v ∈ I ∩ T lies in ≥ 2 blocks of B3!
        have hv_ge2 : ∀ v ∈ I ∩ T, 2 ≤ (B3.filter fun b => v ∈ b).card := fun v hv => by
          obtain ⟨hvI, hvT⟩ := Finset.mem_inter.mp hv
          have hsum_deg := deg2_add_sum_L3 L hsize hlin hcov v
          have hd8 := (Finset.mem_filter.mp hvT).2
          set Fv := (L3 L).filter fun b => v ∈ b
          have hFv_le2 : Fv.card ≤ 2 := by
            have h2 : 2 * Fv.card ≤ ∑ b ∈ Fv, (b.card - 1) := by
              calc 2 * Fv.card = ∑ _b ∈ Fv, 2 := by simp [mul_comm]
                _ ≤ ∑ b ∈ Fv, (b.card - 1) := Finset.sum_le_sum fun b hb => by
                    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
            omega
          have hcov_I : 4 ≤ ∑ b ∈ Fv, ((b ∩ I).card - 1) := by
            have hsub : I.erase v ⊆ Fv.biUnion (fun b => (b ∩ I).erase v) := fun w hw => by
              obtain ⟨hwv, hwI⟩ := Finset.mem_erase.mp hw
              obtain ⟨b, hbL, hvb, hwb⟩ := hpair_L3 v hvI w hwI hwv.symm
              exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, hvb⟩, Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨hwb, hwI⟩⟩⟩
            have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            rw [Finset.card_erase_of_mem hvI, hI5] at h1
            exact h1.trans (Finset.sum_le_sum fun b hb => by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, hvI⟩)])
          have hB3_eq : Fv ⊆ B3 := fun b hb => by
            obtain ⟨hbL, hvb⟩ := Finset.mem_filter.mp hb
            refine Finset.mem_filter.mpr ⟨hbL, ?_⟩
            have hle := hle3 b hbL; by_contra hne
            have hsp := Finset.add_sum_erase Fv (fun x => (x ∩ I).card - 1) hb
            have hrest : ∑ x ∈ Fv.erase b, ((x ∩ I).card - 1) ≤ 2 * (Fv.erase b).card := by
              calc _ ≤ ∑ _x ∈ Fv.erase b, 2 := Finset.sum_le_sum fun x hx => by
                    have := hle3 x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1; omega
                _ = 2 * (Fv.erase b).card := by simp [mul_comm]
            rw [Finset.card_erase_of_mem hb] at hrest; omega
          have hFv_eq2 : Fv.card = 2 := by
            have hle : ∑ b ∈ Fv, ((b ∩ I).card - 1) ≤ 2 * Fv.card := by
              calc _ ≤ ∑ _b ∈ Fv, 2 := Finset.sum_le_sum fun b hb => by have := hle3 b (Finset.mem_filter.mp hb).1; omega
                _ = 2 * Fv.card := by simp [mul_comm]
            omega
          exact hFv_eq2 ▸ Finset.card_le_card fun b hb => Finset.mem_filter.mpr ⟨hB3_eq hb, (Finset.mem_filter.mp hb).2⟩
        -- Since |I ∩ T| ≥ 3, pick two distinct v1, v2 ∈ I ∩ T; each lies in ≥ 2 blocks of B3, and two distinct blocks intersect in ≤ 1 vertex -> B3.card ≥ 3!
        have hB3_ge3 : 3 ≤ B3.card := by
          obtain ⟨v₁, hv1, v₂, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (I ∩ T).card)
          obtain ⟨b₁, hb1, b₂, hb2, hb12⟩ := Finset.one_lt_card.mp (by have := hv_ge2 v₁ hv1; omega : 1 < (B3.filter fun b => v₁ ∈ b).card)
          obtain ⟨c₁, hc1, c₂, hc2, hc12⟩ := Finset.one_lt_card.mp (by have := hv_ge2 v₂ hv2; omega : 1 < (B3.filter fun b => v₂ ∈ b).card)
          have hnot_both : ¬ ({c₁, c₂} : Finset (Finset (Fin 13))) ⊆ {b₁, b₂} := fun hsub => by
            have hc1_in := hsub (Finset.mem_insert_self _ _)
            have hc2_in := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have heq_set : ({c₁, c₂} : Finset (Finset (Fin 13))) = {b₁, b₂} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hc12, Finset.card_pair hb12])
            have hb1_v2 : v₂ ∈ b₁ := by
              have hm : b₁ ∈ ({c₁, c₂} : Finset (Finset (Fin 13))) := heq_set ▸ Finset.mem_insert_self _ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact (Finset.mem_filter.mp hc1).2; exact (Finset.mem_filter.mp hc2).2
            have hb2_v2 : v₂ ∈ b₂ := by
              have hm : b₂ ∈ ({c₁, c₂} : Finset (Finset (Fin 13))) := heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl; exact (Finset.mem_filter.mp hc1).2; exact (Finset.mem_filter.mp hc2).2
            have h12_ge2 : 2 ≤ (b₁ ∩ b₂).card := by
              have hsubv : ({v₁, v₂} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2⟩
                · exact Finset.mem_inter.mpr ⟨hb1_v2, hb2_v2⟩
              exact (Finset.card_pair hv12).symm ▸ Finset.card_le_card hsubv
            have hlin12 := hlin b₁ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1).1
              b₂ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1).1 hb12
            omega
          by_contra hlt3
          have hB3_eq2 : B3 = {b₁, b₂} := (Finset.eq_of_subset_of_card_le (fun b hb => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl
            · exact (Finset.mem_filter.mp hb1).1
            · exact (Finset.mem_filter.mp hb2).1) (by rw [Finset.card_pair hb12]; omega)).symm
          exact hnot_both (fun b hb => hB3_eq2 ▸ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl
            · exact (Finset.mem_filter.mp hc1).1
            · exact (Finset.mem_filter.mp hc2).1)
        obtain ⟨b₁, hb1, b₂, hb2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < B3.card)
        obtain ⟨b₃, hb3er⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb2⟩), Finset.card_erase_of_mem hb1]; omega :
          0 < ((B3.erase b₁).erase b₂).card)
        have h23 : b₂ ≠ b₃ := (Finset.mem_erase.mp hb3er).1.symm
        have h13 : b₁ ≠ b₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1.symm
        have hb3 : b₃ ∈ B3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
        have hc1 : (b₁ ∩ I).card = 3 := (Finset.mem_filter.mp hb1).2
        have hc2 : (b₂ ∩ I).card = 3 := (Finset.mem_filter.mp hb2).2
        have hc3 : (b₃ ∩ I).card = 3 := (Finset.mem_filter.mp hb3).2
        have hi12 : ((b₁ ∩ I) ∩ (b₂ ∩ I)).card ≤ 1 :=
          (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans
            (hlin b₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1 b₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1 h12)
        have hi13 : ((b₃ ∩ I) ∩ (b₁ ∩ I)).card ≤ 1 :=
          (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans
            (hlin b₃ (Finset.mem_filter.mp (Finset.mem_filter.mp hb3).1).1 b₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1).1 h13.symm)
        have hi23 : ((b₃ ∩ I) ∩ (b₂ ∩ I)).card ≤ 1 :=
          (Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩).trans
            (hlin b₃ (Finset.mem_filter.mp (Finset.mem_filter.mp hb3).1).1 b₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1).1 h23.symm)
        have hu12 : (b₁ ∩ I) ∪ (b₂ ∩ I) = I := Finset.eq_of_subset_of_card_le
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          (by have := Finset.card_union_add_card_inter (b₁ ∩ I) (b₂ ∩ I); omega)
        have hcov3 : b₃ ∩ I ⊆ ((b₃ ∩ I) ∩ (b₁ ∩ I)) ∪ ((b₃ ∩ I) ∩ (b₂ ∩ I)) := fun z hz => by
          have hzI : z ∈ (b₁ ∩ I) ∪ (b₂ ∩ I) := hu12.symm ▸ (Finset.mem_inter.mp hz).2
          rcases Finset.mem_union.mp hzI with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h2⟩)
        have := (Finset.card_le_card hcov3).trans (Finset.card_union_le _ _); omega
    have hsub : T \ mVerts M ⊆ I ∩ T := fun v hv => by
      obtain ⟨hvT, hvnM⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvnM (h ▸ hu_inM), (Finset.mem_filter.mp hvT).1⟩, hvT⟩
    exact (Finset.card_le_card hsub).trans hIT_le2

end


end E19N13H3H1Priv

namespace E19N13H3H1Shared

open Finset
open scoped Classical

noncomputable section

lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (v : Fin 13) :
    ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card +
      ∑ b ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (b.card - 1) = 12 :=
  E19N13H3H1Priv.deg2_add_sum_L3 L hsize hlin hcov v

lemma exists_unique_not_mem_W (L : Finset (Finset (Fin 13)))
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∃ u : Fin 13, u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id ∧
      Finset.univ \ (L.filter fun b => 3 ≤ b.card).biUnion id = {u} :=
  E19N13H3H1Priv.exists_unique_not_mem_W L hW12

lemma edge_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (hu : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id) (huv : u ≠ v) :
    ({u, v} : Finset (Fin 13)) ∈ L.filter fun e => e.card = 2 :=
  E19N13H3H1Priv.edge_of_not_mem_W L hsize hcov hu huv

lemma deg2_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u : Fin 13} (hu : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    ((L.filter fun e => e.card = 2).filter fun e => u ∈ e).card = 12 :=
  E19N13H3H1Priv.deg2_not_mem_W L hsize hlin hcov hu

lemma tVert_pos_of_mem_W (L : Finset (Finset (Fin 13))) {v : Fin 13}
    (hv : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id) :
    1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
  E19N13H3H1Priv.tVert_pos_of_mem_W L hv

lemma tVert_le_wVert (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤
      ∑ b ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (b.card - 2) :=
  E19N13H3H1Priv.tVert_le_wVert L v

lemma mem_supp_iff (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀ (c3 : ↑(L3) → Fin 6)
    (c : Fin 6) (v : Fin 13) ,
    v ∈ ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id ↔
      ∃ A : ↑(L3), v ∈ A.1 ∧ c3 A = c :=
  E19N13H3H1Priv.mem_supp_iff L
lemma supp_subset_W (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀ (c3 : ↑(L3) → Fin 6) (c : Fin 6) ,
    ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id ⊆
      (L3).biUnion id :=
  E19N13H3H1Priv.supp_subset_W L
lemma card_supp_eq_sum (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (c3 : ↑(L3) → Fin 6)
    (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) ,
    (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card =
      ∑ b ∈ (L3).filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c), b.card :=
  E19N13H3H1Priv.card_supp_eq_sum L
lemma degR_add_hits (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀ (c3 : ↑(L3) → Fin 6)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (_hC : (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N c, Disjoint e (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))) (v : Fin 13) ,
    (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e).card +
      (Finset.univ.filter fun c : Fin 6 => ∃ e ∈ N c, v ∈ e).card =
      ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card :=
  E19N13H3H1Priv.degR_add_hits L
lemma degR_exact_identity (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (_hC : (∀ c, N c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N c, Disjoint e (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))) (v : Fin 13) ,
    (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e).card +
      ∑ b ∈ (L3).filter (fun b => v ∈ b), (b.card - 2) =
      6 + (Finset.univ \ (Finset.univ.filter fun c =>
        v ∈ ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id ∨
        ∃ e ∈ N c, v ∈ e)).card :=
  E19N13H3H1Priv.degR_exact_identity L
lemma supp_card_bounds (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hW12 : ((L3).biUnion id).card = 12)
    (_hno5 : ¬ ∃ c3 : ↑(L3) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) ,
    3 ≤ (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ∧
    (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ≤ 12 :=
  E19N13H3H1Priv.supp_card_bounds L
lemma color_table_bounds (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hle5 : ∀ b ∈ L, b.card ≤ 5) (_hW12 : ((L3).biUnion id).card = 12)
    (_hno5 : ¬ ∃ c3 : ↑(L3) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) ,
    (match (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card with
      | 3 => 2 | 4 => 5 | 5 => 9 | 6 => 4 | 7 => 7 | 8 => 10 | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 8 | _ => 99) ≤
      ∑ b ∈ (L3).filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c), (b.card * (b.card - 1) / 2 - 1) ∧
    (match (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card with
      | 3 => 2 | 4 => 6 | 5 => 10 | 6 => 4 | 7 => 8 | 8 => 12 | 9 => 6 | 10 => 10 | 11 => 14 | 12 => 8 | _ => 99) ≤
      ∑ b ∈ (L3).filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c), (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) ∧
    (match (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card with
      | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 6 | 7 => 9 | 8 => 12 | 9 => 9 | 10 => 12 | 11 => 15 | 12 => 12 | _ => 99) ≤
      ∑ b ∈ (L3).filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c), (b.card * (b.card - 1) / 2) ∧
    (3 * (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).filter fun b => b.card = 3).card ≤
      if (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card = 3 then 3
      else match (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card with
        | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 6 | 7 => 3 | 8 => 3 | 9 => 9 | 10 => 6 | 11 => 6 | 12 => 12 | _ => 0) :=
  E19N13H3H1Priv.color_table_bounds L
lemma sum_colorCost_le_23 (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_h55 : 55 ≤ L.card) (c3 : ↑(L3) → Fin 6) ,
    ∑ c : Fin 6, ∑ b ∈ (L3).filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c),
      (b.card * (b.card - 1) / 2 - 1) ≤ 23 :=
  E19N13H3H1Priv.sum_colorCost_le_23 L
lemma unique_block_of_deg2_ge_9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hd9 : 9 ≤ ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card) :
    ∃ B ∈ L.filter fun b => 3 ≤ b.card, v ∈ B ∧
      (∀ B' ∈ L.filter fun b => 3 ≤ b.card, v ∈ B' → B' = B) ∧
      (((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10 → B.card = 3) ∧
      (((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 9 → B.card = 4) :=
  E19N13H3H1Priv.unique_block_of_deg2_ge_9 L hsize hlin hcov hvW hd9

lemma V10_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10) ⊆
      (L.filter fun b => 3 ≤ b.card).biUnion id :=
  E19N13H3H1Priv.V10_subset_W L hsize hlin hcov

lemma Mset_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ((Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 9) ∪
      (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 8)) ⊆
      (L.filter fun b => 3 ≤ b.card).biUnion id :=
  E19N13H3H1Priv.Mset_subset_W L hsize hlin hcov

lemma max_vc_bound (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hle5 : ∀ b ∈ L, b.card ≤ 5) (_hW12 : ((L3).biUnion id).card = 12)
    (_hno5 : ¬ ∃ c3 : ↑(L3) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 6) ,
    ((Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10) ∩
      ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ≤
      match (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card with
      | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 6 | 7 => 3 | 8 => 3 | 9 => 9 | 10 => 6 | 11 => 6 | 12 => 12 | _ => 0 :=
  E19N13H3H1Priv.max_vc_bound L
lemma sum_supp_V10_M_bound (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hW12 : ((L3).biUnion id).card = 12)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ,
    4 * (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card +
      3 * ((Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 9) ∪
        (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 8)).card +
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ≤ 60 :=
  E19N13H3H1Priv.sum_supp_V10_M_bound L
lemma sharp_and_hb_V10_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (if b.card = 3 then 2 else b.card * (b.card - 1) / 2)) ≤
      (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card +
      (12 - (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card) *
      (11 - (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card) / 2 ∧
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card * (b.card - 1) / 2)) ≤
      2 * (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card +
      (12 - (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card) *
      (11 - (Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10).card) / 2 :=
  E19N13H3H1Priv.sharp_and_hb_V10_bounds L hsize hlin hcov hW12

lemma max_sq_move_block (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (_hmax : ∀ c3' : ↑(L3) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).biUnion id).card ^ 2 ≤
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ^ 2)
    (A : ↑(L3)) (c : Fin 6) (_hc_ne : c ≠ c3 A)
    (hdj : Disjoint A.1 (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id)) ,
    (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card + A.1.card ≤
      (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c3 A).biUnion id).card :=
  E19N13H3H1Priv.max_sq_move_block L
lemma max_sq_bonus_v10 (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (_hmax : ∀ c3' : ↑(L3) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).biUnion id).card ^ 2 ≤
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ^ 2)
    {v : Fin 13} (_hv10 : v ∈ Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10)
    (B : ↑(L3)) (_hvB : v ∈ B.1)
    (c : Fin 6) (_hc_ne : c ≠ c3 B)
    (_hle : (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c3 B).biUnion id).card ≤
      (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card + 2) ,
    (B.1 ∩ ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).Nonempty :=
  E19N13H3H1Priv.max_sq_bonus_v10 L
lemma max_sq_s9_c0 (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hW12 : ((L3).biUnion id).card = 12) (u : Fin 13)
    (_hu_notW : u ∉ (L3).biUnion id)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (_hmax : ∀ c3' : ↑(L3) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).biUnion id).card ^ 2 ≤
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ^ 2)
    (c0 : Fin 6) (_hs9 : (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c0).biUnion id).card = 9)
    (_hs_max : ∀ k : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = k).biUnion id).card ≤ 9)
    {a : Fin 13} (_ha10 : a ∈ Finset.univ.filter fun v => ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card = 10)
    (_ha_notS : a ∉ ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c0).biUnion id) ,
    ∃ e₁ e₂ : Finset (Fin 13), e₁ ∈ L.filter (fun e => e.card = 2) ∧ e₂ ∈ L.filter (fun e => e.card = 2) ∧
      Disjoint e₁ e₂ ∧
      Disjoint e₁ (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c0).biUnion id) ∧
      Disjoint e₂ (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c0).biUnion id) :=
  E19N13H3H1Priv.max_sq_s9_c0 L
lemma mVerts_subset {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)) :
    M.biUnion id ⊆ V :=
  E19N13H3H1Priv.mVerts_subset hM

lemma card_mVerts {E : Finset (Finset (Fin 13))} (hE2 : ∀ e ∈ E, e.card = 2)
    {V : Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)) :
    (M.biUnion id).card = 2 * M.card :=
  E19N13H3H1Priv.card_mVerts hE2 hM

lemma exists_lex_max_matching {k : ℕ} (E : Finset (Finset (Fin 13))) (V : Finset (Fin 13))
    (Ps : Fin k → Finset (Fin 13)) :
    ∃ M : Finset (Finset (Fin 13)),
      (M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)) ∧
      ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
        M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
        M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) :=
  E19N13H3H1Priv.exists_lex_max_matching E V Ps

lemma lex_max_card {k : ℕ} {E : Finset (Finset (Fin 13))} {V : Finset (Fin 13)}
    {Ps : Fin k → Finset (Fin 13)} {M : Finset (Finset (Fin 13))}
    (hmax : ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
      M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1))
    {M' : Finset (Finset (Fin 13))}
    (hM' : M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) :
    M'.card ≤ M.card :=
  E19N13H3H1Priv.lex_max_card hmax hM'

lemma lex_prefix_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂))
    (hmax : ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
      M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1))
    (j : Fin k) {x : Fin 13} (hx : x ∈ Ps j \ M.biUnion id) :
    (V.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card + (Ps j \ M.biUnion id).card ≤ (Ps j).card :=
  E19N13H3H1Priv.lex_prefix_deg_le hE2 hMono hPsub hM hmax j hx

lemma lex_prefix_all_matched {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin (k + 1) → Finset (Fin 13)}
    (hMono : ∀ i j : Fin (k + 1), i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin (k + 1), Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂))
    (hmax : ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ (k + 1) + ∑ i : Fin (k + 1), (M'.biUnion id ∩ Ps i).card * 14 ^ ((k + 1) - 1 - i.1) ≤
      M.card * 14 ^ (k + 1) + ∑ i : Fin (k + 1), (M.biUnion id ∩ Ps i).card * 14 ^ ((k + 1) - 1 - i.1))
    (hdeg : ∀ x ∈ Ps 0, (Ps 0).card ≤ (V.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card) :
    Ps 0 ⊆ M.biUnion id :=
  E19N13H3H1Priv.lex_prefix_all_matched hE2 hMono hPsub hM hmax hdeg

lemma lex_pair_deg_le {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂))
    (hmax : ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
      M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1))
    {x y : Fin 13} (hx : x ∈ V \ M.biUnion id) (hy : y ∈ V \ M.biUnion id) (hxy : x ≠ y) :
    (V.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card +
      (V.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card + (V \ M.biUnion id).card ≤ V.card :=
  E19N13H3H1Priv.lex_pair_deg_le hE2 hM hmax hx hy hxy

lemma lex_k46_low_deg {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} (hV10 : V.card = 10)
    {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂))
    (hmax : ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
      M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1))
    (j : Fin k) {x y : Fin 13} (hx : x ∈ Ps j \ M.biUnion id) (hy : y ∈ Ps j \ M.biUnion id) (hxy : x ≠ y)
    (hdx : 4 ≤ (V.filter fun w => ({x, w} : Finset (Fin 13)) ∈ E).card)
    (hdy : 4 ≤ (V.filter fun w => ({y, w} : Finset (Fin 13)) ∈ E).card) :
    (∃ I : Finset (Fin 13), I ⊆ Ps j ∧ I.card = 6 ∧
      (∀ a ∈ I, ∀ b ∈ I, ({a, b} : Finset (Fin 13)) ∉ E) ∧
      (∀ v ∈ I, (V.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card ≤ 4)) ∨
    (∃ S : Finset (Fin 13), S ⊆ Ps j ∧ 8 ≤ S.card ∧
      (∀ v ∈ S, (V.filter fun w => ({v, w} : Finset (Fin 13)) ∈ E).card ≤ 4)) :=
  E19N13H3H1Priv.lex_k46_low_deg hE2 hV10 hMono hPsub hM hmax j hx hy hxy hdx hdy

lemma lex_matroid_max {k : ℕ} {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2) {V : Finset (Fin 13)} {Ps : Fin k → Finset (Fin 13)}
    (hMono : ∀ i j : Fin k, i.1 ≤ j.1 → Ps i ⊆ Ps j)
    (hPsub : ∀ i : Fin k, Ps i ⊆ V)
    {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ E ∧ (∀ e ∈ M, e ⊆ V) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂))
    (hmax : ∀ M', (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
      M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1))
    (j : Fin k) {M' : Finset (Finset (Fin 13))}
    (hM' : M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) :
    (M'.biUnion id ∩ Ps j).card ≤ (M.biUnion id ∩ Ps j).card :=
  E19N13H3H1Priv.lex_matroid_max hE2 hMono hPsub hM hmax j hM'

lemma no5_in_Vc_of_s67 (L : Finset (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ∀
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_h55 : 55 ≤ L.card) (_hle5 : ∀ a ∈ L, a.card ≤ 5) (_hW12 : ((L3).biUnion id).card = 12)
    (_hno5 : ¬ ∃ c3 : ↑(L3) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3) → Fin 6) (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (_hmax : ∀ c3' : ↑(L3) → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).biUnion id).card ^ 2 ≤
      ∑ c : Fin 6, (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card ^ 2)
    (c : Fin 6)
    (_hs67 : (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card = 6 ∨
      (((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id).card = 7) ,
    ∀ b ∈ L3,
      b ⊆ Finset.univ \ ((L3).filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id →
      b.card ≤ 4 :=
  E19N13H3H1Priv.no5_in_Vc_of_s67 L
lemma s6_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ (L.filter fun b => 3 ≤ b.card).biUnion id) (hS6 : S.card = 6)
    {N_prev : Finset (Finset (Fin 13))} (hNsub : N_prev ⊆ L.filter fun e => e.card = 2)
    (hNmatch : ∀ e₁ ∈ N_prev, ∀ e₂ ∈ N_prev, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hno5V : ∀ b ∈ L.filter fun b => 3 ≤ b.card, b ⊆ Finset.univ \ S → b.card ≤ 4) :
    let V := Finset.univ \ S
    let E := (L.filter fun e => e.card = 2) \ N_prev
    let T := V.filter fun v => 8 ≤ (E.filter fun e => v ∈ e).card
    ∃ M' : Finset (Finset (Fin 13)),
      (M' ⊆ E ∧ (∀ e ∈ M', e ⊆ V) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) ∧
      (T \ M'.biUnion id).card ≤ 1 :=
  E19N13H3H1Priv.s6_match_bound L hsize hlin hcov hle5 hu_notW hS_subW hS6 hNsub hNmatch hno5V

lemma s7_c0_match_bound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    {u : Fin 13} (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    {S : Finset (Fin 13)} (hS_subW : S ⊆ (L.filter fun b => 3 ≤ b.card).biUnion id) (hS7 : S.card = 7)
    (hno5V : ∀ b ∈ L.filter fun b => 3 ≤ b.card, b ⊆ Finset.univ \ S → b.card ≤ 4)
    {k : ℕ} {Ps : Fin k → Finset (Fin 13)}
    {M : Finset (Finset (Fin 13))}
    (hM : M ⊆ L.filter (fun e => e.card = 2) ∧ (∀ e ∈ M, e ⊆ Finset.univ \ S) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂))
    (hmax : ∀ M', (M' ⊆ L.filter (fun e => e.card = 2) ∧ (∀ e ∈ M', e ⊆ Finset.univ \ S) ∧ (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)) →
      M'.card * 14 ^ k + ∑ i : Fin k, (M'.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1) ≤
      M.card * 14 ^ k + ∑ i : Fin k, (M.biUnion id ∩ Ps i).card * 14 ^ (k - 1 - i.1)) :
    (((Finset.univ \ S).filter fun v => 8 ≤ ((L.filter fun e => e.card = 2).filter fun e => v ∈ e).card) \ M.biUnion id).card ≤ 2 :=
  E19N13H3H1Priv.s7_c0_match_bound L hsize hlin hcov hle5 hu_notW hS_subW hS7 hno5V hM hmax

end

end E19N13H3H1Shared

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1

open scoped Classical
open E19N13H3H1Priv

/-- H1: The 53 aggregate support-size profiles (not a permutation of any of the 5 hard profiles). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    let L3 := L.filter fun b => 3 ≤ b.card
    let L2 := L.filter fun e => e.card = 2
    let W := L3.biUnion id
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card → 6 ≤ L3.card → L3.card ≤ 11 → (∀ b ∈ L, b.card ≤ 5) → W.card = 12 →
    ∀ u : Fin 13, u ∉ W →
    (¬ ∃ c3 : ↑L3 → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∀ c3 : ↑L3 → Fin 6,
    let supp := fun c : Fin 6 => (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c3' : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, ((L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).biUnion id).card ^ 2 ≤
      ∑ c : Fin 6, (supp c).card ^ 2) →
    (¬ ∃ σ : Fin 6 ≃ Fin 6, List.ofFn (fun i : Fin 6 => (supp (σ i)).card) ∈
      [[6, 6, 6, 6, 3, 3], [7, 6, 6, 6, 3, 3], [9, 6, 6, 6, 3, 3], [6, 6, 6, 6, 4, 3], [6, 6, 6, 6, 6, 3]]) →
    ∃ N : Fin 6 → Finset (Finset (Fin 13)),
      let degR := fun v : Fin 13 => ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e).card
      ((∀ c, N c ⊆ L2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ c, ∀ e ∈ N c, Disjoint e (supp c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))) ∧
      (∀ v : Fin 13, degR v ≤ 7) ∧
      (((Finset.univ.filter fun v => degR v = 7).filter fun v =>
        (Finset.univ \ (Finset.univ.filter fun c => v ∈ supp c ∨ ∃ e ∈ N c, v ∈ e)).card ≤ 2).card ≤ 1) ∧
      (u ∈ Finset.univ.filter (fun v => degR v = 7) →
        (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp c).card).card ≤ 3)

/-- H2: The 5 hard support-size profiles. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    let L3 := L.filter fun b => 3 ≤ b.card
    let L2 := L.filter fun e => e.card = 2
    let W := L3.biUnion id
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card → 6 ≤ L3.card → L3.card ≤ 11 → (∀ b ∈ L, b.card ≤ 5) → W.card = 12 →
    ∀ u : Fin 13, u ∉ W →
    (¬ ∃ c3 : ↑L3 → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∀ c3 : ↑L3 → Fin 6,
    let supp := fun c : Fin 6 => (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c3' : ↑L3 → Fin 6, (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) →
      ∑ c : Fin 6, ((L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).biUnion id).card ^ 2 ≤
      ∑ c : Fin 6, (supp c).card ^ 2) →
    (∃ σ : Fin 6 ≃ Fin 6, List.ofFn (fun i : Fin 6 => (supp (σ i)).card) ∈
      [[6, 6, 6, 6, 3, 3], [7, 6, 6, 6, 3, 3], [9, 6, 6, 6, 3, 3], [6, 6, 6, 6, 4, 3], [6, 6, 6, 6, 6, 3]]) →
    ∃ N : Fin 6 → Finset (Finset (Fin 13)),
      let degR := fun v : Fin 13 => ((L2 \ Finset.univ.biUnion N).filter fun e => v ∈ e).card
      ((∀ c, N c ⊆ L2) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
       (∀ c, ∀ e ∈ N c, Disjoint e (supp c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))) ∧
      (∀ v : Fin 13, degR v ≤ 7) ∧
      (((Finset.univ.filter fun v => degR v = 7).filter fun v =>
        (Finset.univ \ (Finset.univ.filter fun c => v ∈ supp c ∨ ∃ e ∈ N c, v ∈ e)).card ≤ 2).card ≤ 1) ∧
      (u ∈ Finset.univ.filter (fun v => degR v = 7) →
        (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp c).card).card ≤ 3)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2.H1 := by
  intro h1 h2 L hsize hlin hcov h55 hL3_6 hL3_11 hle5 hW12 hno5 h6col
  obtain ⟨u, hu_notW, _⟩ := exists_unique_not_mem_W L hW12
  obtain ⟨c3, hc3, hmax⟩ := exists_max_sum_sq_c3 L h6col
  have hN : ∃ N : Fin 6 → Finset (Finset (Fin 13)),
      Compat L c3 N ∧ (∀ v : Fin 13, degR L N v ≤ 7) ∧ (Hset L c3 N).card ≤ 1 ∧
      (u ∈ T7 L N → (Finset.univ.filter fun c : Fin 6 => 4 ≤ (supp L c3 c).card).card ≤ 3) := by
    by_cases hhard : ∃ σ : Fin 6 ≃ Fin 6, List.ofFn (fun i : Fin 6 => (supp L c3 (σ i)).card) ∈ hardProfs5
    · exact h2 L hsize hlin hcov h55 hL3_6 hL3_11 hle5 hW12 u hu_notW hno5 c3 hc3 hmax hhard
    · exact h1 L hsize hlin hcov h55 hL3_6 hL3_11 hle5 hW12 u hu_notW hno5 c3 hc3 hmax hhard
  obtain ⟨N, hC, hD7, hH1, hu_cond⟩ := hN
  exact color_of_delta7_H_le_1 L hsize hlin hcov h55 hle5 hW12 u hu_notW hno5 c3 hc3 N hC hD7 hH1 hu_cond

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H1_R1
