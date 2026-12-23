import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1`

Greedy shortest-odd-cycle extraction for the purely algebraic tail (`11 <= n <= 499` odd),
splitting `OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2` by the number
`r_o in {0, 1, 2, 3}` of greedily extracted vertex-disjoint shortest odd cycles of length
`>= n + 2`:
* `H1` (`r_o = 0`): `G` is `C_{>= n}`-odd-free.
* `H2` (`r_o = 1`): 1 shortest odd cycle `O_1` (`L_1 >= n + 2`) and `C_{>= n}`-odd-free `S'`.
* `H3` (`r_o = 2`): 2 vertex-disjoint shortest odd cycles `O_1, O_2` (`n + 2 <= L_1 <= L_2`)
  and `C_{>= n}`-odd-free `S'`.
* `H4` (`r_o = 3`): 3 vertex-disjoint shortest odd cycles `O_1, O_2, O_3`
  (`n + 2 <= L_1 <= L_2 <= L_3`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

open SimpleGraph Finset

private lemma copy_mono_set {V : Type*} {G : SimpleGraph V} {A B : Set V} {L : ℕ}
    (hAB : A ⊆ B) (hc : cycleGraph L ⊑ G.induce A) :
    cycleGraph L ⊑ G.induce B := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨⟨fun x => ⟨(f x).val, hAB (f x).2⟩, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
  intro x y hxy
  change (⟨(f x).val, hAB (f x).2⟩ : ↑B) = ⟨(f y).val, hAB (f y).2⟩ at hxy
  exact f.injective (Subtype.ext (congrArg (Subtype.val : ↑B → V) hxy))

private lemma copy_induce_to_graph {V : Type*} {G : SimpleGraph V} {A : Set V} {L : ℕ}
    (hc : cycleGraph L ⊑ G.induce A) : cycleGraph L ⊑ G := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨⟨fun x => (f x).val, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
  intro x y hxy
  exact f.injective (Subtype.ext hxy)

private lemma copy_univ_iff {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ cycleGraph L ⊑ G := by
  constructor
  · exact copy_induce_to_graph
  · intro ⟨f⟩
    refine ⟨⟨⟨fun x => ⟨f x, Set.mem_univ _⟩, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
    intro x y hxy
    exact f.injective (congrArg Subtype.val hxy)

private lemma cycleGraph_adj_add_one {L : ℕ} [NeZero L] (hL : 3 ≤ L) (j : Fin L) :
    (cycleGraph L).Adj j (j + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : j + 1 - j = (1 : Fin L) := add_sub_cancel_left j 1
  rw [hsub]
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)]

private lemma unpack_cycle_in_set {V : Type*} {G : SimpleGraph V}
    {U : Set V} {L : ℕ} [NeZero L] (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G.induce U) :
    ∃ f : Fin L ↪ V,
      (∀ j : Fin L, f j ∈ U) ∧
      (∀ j : Fin L, G.Adj (f j) (f (j + 1))) := by
  obtain ⟨c⟩ := hc
  refine ⟨⟨fun j => (c j).val, fun a b h => c.injective (Subtype.ext h)⟩, ?_, ?_⟩
  · intro j; exact (c j).2
  · intro j; exact c.toHom.map_rel' (cycleGraph_adj_add_one hL j)

private lemma copy_of_cycle_emb {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U)
    (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) :
    cycleGraph L ⊑ G.induce U := by
  refine ⟨⟨⟨fun j => ⟨f j, hmem j⟩, ?_⟩, fun a b h => f.injective (congrArg Subtype.val h)⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → (G.induce U).Adj ⟨f x, hmem x⟩ ⟨f y, hmem y⟩ := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private lemma greedy_extract_one {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (_hn : 11 ≤ n) (hodd : Odd n) (hno : ¬ (cycleGraph n ⊑ G)) (U : Set V) :
    (∀ L : ℕ, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G.induce U)) ∨
    (∃ (L : ℕ) (_ : NeZero L) (f : Fin L ↪ V),
      n + 2 ≤ L ∧ Odd L ∧
      (∀ j : Fin L, f j ∈ U) ∧
      (∀ j : Fin L, G.Adj (f j) (f (j + 1))) ∧
      (∀ L' : ℕ, n ≤ L' → L' < L → Odd L' → ¬ (cycleGraph L' ⊑ G.induce U))) := by
  classical
  by_cases hex : ∃ L : ℕ, n ≤ L ∧ Odd L ∧ cycleGraph L ⊑ G.induce U
  · right
    let L := Nat.find hex
    have hspec : n ≤ L ∧ Odd L ∧ cycleGraph L ⊑ G.induce U := Nat.find_spec hex
    have hmin : ∀ L' : ℕ, n ≤ L' → L' < L → Odd L' → ¬ (cycleGraph L' ⊑ G.induce U) := by
      intro L' hL' hlt ho' hc'
      exact Nat.find_min hex hlt ⟨hL', ho', hc'⟩
    have hne : L ≠ n := by
      intro heq
      rw [heq] at hspec
      exact hno (copy_induce_to_graph hspec.2.2)
    have hL_ge : n + 2 ≤ L := by
      rcases hodd with ⟨k, rfl⟩
      rcases hspec.2.1 with ⟨j, hj⟩
      omega
    have hne0 : NeZero L := ⟨by omega⟩
    obtain ⟨f, hf_mem, hf_adj⟩ := @unpack_cycle_in_set V G U L hne0 (by omega : 3 ≤ L) hspec.2.2
    exact ⟨L, hne0, f, hL_ge, hspec.2.1, hf_mem, hf_adj, hmin⟩
  · left
    intro L hL ho hc
    exact hex ⟨L, hL, ho, hc⟩

/-- Case `r_o = 0` (`11 <= n <= 499` odd): `G` contains no odd cycle of length `>= n`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 499 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 1` (`11 <= n <= 499` odd): 1 shortest odd cycle `O_1` and `C_{>= n}`-odd-free `S'`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 499 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 2` (`11 <= n <= 499` odd): 2 disjoint shortest odd cycles `O_1, O_2` and `C_{>= n}`-odd-free `S'`. -/
def H3 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 499 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- Case `r_o = 3` (`11 <= n <= 499` odd): 3 disjoint shortest odd cycles `O_1, O_2, O_3`. -/
def H4 : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 499 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
      ¬ (cycleGraph n ⊑ G) →
      ∀ (L1 L2 L3 : ℕ) [NeZero L1] [NeZero L2] [NeZero L3]
        (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m) (f3 : Fin L3 ↪ Fin m),
        n + 2 ≤ L1 → L1 ≤ L2 → L2 ≤ L3 → Odd L1 → Odd L2 → Odd L3 →
        (∀ i j, f1 i ≠ f2 j) → (∀ i j, f1 i ≠ f3 j) → (∀ i j, f2 i ≠ f3 j) →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) → (∀ j, G.Adj (f3 j) (f3 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
        (∀ L', n ≤ L' → L' < L3 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2})) →
        6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro hR0 hR1 hR2 hR3 n m hn hn499 hodd hm_lo hm_hi G hdec hconn hnb hind hno
  -- Step 1: Extract O_1 from Set.univ
  rcases greedy_extract_one (by omega) hodd hno (Set.univ : Set (Fin m)) with
    h0 | ⟨L1, hne1, f1, hL1_ge, hL1_odd, _, hf1_adj, hmin1⟩
  · apply hR0 n m hn hn499 hodd hm_lo hm_hi G hconn hnb hind
    intro L hL ho hc
    exact h0 L hL ho (copy_univ_iff.mpr hc)
  have hmin1' : ∀ L' : ℕ, n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G) := by
    intro L' hL' hlt ho' hc'
    exact hmin1 L' hL' hlt ho' (copy_univ_iff.mpr hc')
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  -- Step 2: Extract O_2 from U1
  rcases greedy_extract_one (by omega) hodd hno U1 with
    h1 | ⟨L2, hne2, f2, hL2_ge, hL2_odd, hf2_mem, hf2_adj, hmin2⟩
  · exact @hR1 n m hn hn499 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1_adj hmin1' h1
  have hL12 : L1 ≤ L2 := by
    by_contra hlt
    have hc2 : cycleGraph L2 ⊑ G :=
      copy_induce_to_graph (@copy_of_cycle_emb _ G U1 L2 hne2 (by omega) f2 hf2_mem hf2_adj)
    exact hmin1' L2 (by omega) (by omega) hL2_odd hc2
  have hdisj12 : ∀ i j, f1 i ≠ f2 j := fun i j h => hf2_mem j ⟨i, h⟩
  let U2 : Set (Fin m) := {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2}
  -- Step 3: Extract O_3 from U2
  rcases greedy_extract_one (by omega) hodd hno U2 with
    h2 | ⟨L3, hne3, f3, hL3_ge, hL3_odd, hf3_mem, hf3_adj, hmin3⟩
  · exact @hR2 n m hn hn499 hodd hm_lo hm_hi G hdec hind hno L1 L2 hne1 hne2 f1 f2
      hL1_ge hL12 hL1_odd hL2_odd hdisj12 hf1_adj hf2_adj hmin1' hmin2 h2
  have hL23 : L2 ≤ L3 := by
    by_contra hlt
    have hsub : U2 ⊆ U1 := fun _ hx => hx.1
    have hc3 : cycleGraph L3 ⊑ G.induce U1 :=
      copy_mono_set hsub (@copy_of_cycle_emb _ G U2 L3 hne3 (by omega) f3 hf3_mem hf3_adj)
    exact hmin2 L3 (by omega) (by omega) hL3_odd hc3
  have hdisj13 : ∀ i j, f1 i ≠ f3 j := fun i j h => (hf3_mem j).1 ⟨i, h⟩
  have hdisj23 : ∀ i j, f2 i ≠ f3 j := fun i j h => (hf3_mem j).2 ⟨i, h⟩
  exact @hR3 n m hn hn499 hodd hm_lo hm_hi G hdec hind hno L1 L2 L3 hne1 hne2 hne3 f1 f2 f3
    hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hdisj12 hdisj13 hdisj23
    hf1_adj hf2_adj hf3_adj hmin1' hmin2 hmin3

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
