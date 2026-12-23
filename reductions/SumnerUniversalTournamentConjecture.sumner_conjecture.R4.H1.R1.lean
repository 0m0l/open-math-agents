import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

-- Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H1.R1 of step SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H1
-- Credit: @danwahl

/-!
# Reducible-Tournament and Star Elimination for Sumner's Conjecture `R4.H1`

Eliminates two classical families directly from `SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H1`:
1. **All reducible tournaments** (`reducible_tournament_embeds`): using the strong induction
   hypothesis `ih` supplied by `R4.H1`, any induced oriented forest `D[S]` of an oriented tree on
   `1 ≤ q < n` vertices embeds into any tournament on `max 1 (2q - 2)` vertices (`forest_embeds`,
   proved by strong induction on `q` via connected-component splitting). Given any nontrivial
   source-sink cut `(V₁, V₁ᶜ)` of `G` with `s₁ = |V₁|`, setting `q = (s₁ + 1) / 2` and splitting
   `D` along a topological ordering `W ≃ Fin n` into `W₁` (first `q` vertices) and `W₂ = W₁ᶜ`
   yields no backward arcs from `W₂` to `W₁`; embedding `D[W₁]` into `V₁` and `D[W₂]` into `V₁ᶜ`
   produces an embedding of `D` into `G`.
2. **All oriented stars** (`star_embeds`): by the tournament degree-sum identity, every tournament
   on `2n - 2` vertices has a vertex with at least `a` out-neighbors and `b` in-neighbors whenever
   `a + b = n - 1`, embedding every oriented star and forcing `4 ≤ n`.

Splits the remaining strongly connected tournaments and non-star oriented trees into:
- `H1`: small order `4 ≤ n ≤ 9` (where `R4.H1`'s `10 ≤ n` exclusion is vacuously satisfied);
- `H2`: large order `10 ≤ n` (retaining `R4.H1`'s remaining structural negation).
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H1_R1

open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture
open scoped Classical

private lemma tournament_twice_sum_outdeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) (S : Finset V) :
    2 * (∑ v ∈ S, (S.filter fun w => G.Adj v w).card) = S.card * (S.card - 1) := by
  have hsymm : ∑ v ∈ S, (S.filter fun w => G.Adj v w).card =
      ∑ v ∈ S, (S.filter fun w => G.Adj w v).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hpart : ∀ v ∈ S,
      (S.filter fun w => G.Adj v w).card + (S.filter fun w => G.Adj w v).card = S.card - 1 := by
    intro v hv
    have hdisj : Disjoint (S.filter fun w => G.Adj v w) (S.filter fun w => G.Adj w v) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hvw : G.Adj v w := (Finset.mem_filter.mp h1).2
      have hwv : G.Adj w v := (Finset.mem_filter.mp h2).2
      have hne : v ≠ w := fun h => hG.1 v (h ▸ hvw)
      exact (hG.2 v w hne).mp hvw hwv
    have hunion : (S.filter fun w => G.Adj v w) ∪ (S.filter fun w => G.Adj w v) = S.erase v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hwS, hvw⟩ | ⟨hwS, hwv⟩)
        · exact ⟨fun h => hG.1 v (h ▸ hvw), hwS⟩
        · exact ⟨fun h => hG.1 v (h ▸ hwv), hwS⟩
      · rintro ⟨hwv, hwS⟩
        by_cases h : G.Adj v w
        · exact Or.inl ⟨hwS, h⟩
        · exact Or.inr ⟨hwS, not_not.mp fun h' => h ((hG.2 v w hwv.symm).mpr h')⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]
  have hsum : (∑ v ∈ S, (S.filter fun w => G.Adj v w).card) +
      (∑ v ∈ S, (S.filter fun w => G.Adj w v).card) = S.card * (S.card - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpart]
    simp
  omega

private lemma star_embeds {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (c : W) (hstar : ∀ u v : W, D.Adj u v → u = c ∨ v = c)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) : Embeds D G := by
  rcases hD with ⟨T, hT, hOri⟩
  have hD_irrefl : ∀ u : W, ¬ D.Adj u u := fun u h => T.loopless.irrefl u ((hOri.1 u u h))
  have hD_asymm : ∀ u v : W, D.Adj u v → ¬ D.Adj v u := fun u v huv hvu =>
    (hOri.2 u v (hOri.1 u v huv)).mp huv hvu
  let Wout : Finset W := Finset.univ.filter fun u : W => D.Adj c u
  let Win : Finset W := Finset.univ.filter fun u : W => D.Adj u c
  have hW_disj : Disjoint Wout Win := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hD_asymm c u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hW_union : Wout ∪ Win = Finset.univ.erase c := by
    ext u
    simp only [Finset.mem_union, Wout, Win, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact fun heq => hD_irrefl c (heq ▸ h)
      · exact fun heq => hD_irrefl c (heq ▸ h)
    · intro hne
      have hreach : T.Reachable u c := hT.connected u c
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ w _ huw _ =>
        have hor : D.Adj u w ∨ D.Adj w u := by
          by_cases h : D.Adj u w
          · exact Or.inl h
          · exact Or.inr (not_not.mp fun h' => h ((hOri.2 u w huw).mpr h'))
        have hwc : w = c := by
          rcases hor with h | h
          · exact (hstar u w h).resolve_left hne
          · exact (hstar w u h).resolve_right hne
        subst hwc
        rcases hor with h | h
        · exact Or.inr h
        · exact Or.inl h
  let a : ℕ := Wout.card
  let b : ℕ := Win.card
  have hab : a + b = n - 1 := by
    dsimp only [a, b]
    rw [← Finset.card_union_of_disjoint hW_disj, hW_union, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, hW]
  let A : Finset V := Finset.univ.filter fun v : V => (Finset.univ.filter fun w : V => G.Adj v w).card < a
  let B : Finset V := Finset.univ.filter fun v : V => (Finset.univ.filter fun w : V => G.Adj w v).card < b
  have hA_bound : A.card ≤ if a = 0 then 0 else 2 * a - 1 := by
    by_cases ha0 : a = 0
    · rw [if_pos ha0]
      have : A = ∅ := by ext v; simp [A, ha0]
      rw [this]; simp
    · rw [if_neg ha0]
      have h1 := tournament_twice_sum_outdeg G hG A
      have h2 : ∑ v ∈ A, (A.filter fun w => G.Adj v w).card ≤ A.card * (a - 1) := by
        calc ∑ v ∈ A, (A.filter fun w => G.Adj v w).card
            ≤ ∑ _v ∈ A, (a - 1) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hlt : (Finset.univ.filter fun w : V => G.Adj v w).card < a := (Finset.mem_filter.mp hv).2
              have hsub : (A.filter fun w => G.Adj v w).card ≤ (Finset.univ.filter fun w : V => G.Adj v w).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
              omega
          _ = A.card * (a - 1) := by simp
      have h3 : A.card * (A.card - 1) ≤ A.card * (2 * (a - 1)) := by linarith
      by_cases hA0 : A.card = 0
      · omega
      · have := Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hA0)
        omega
  have hB_bound : B.card ≤ if b = 0 then 0 else 2 * b - 1 := by
    by_cases hb0 : b = 0
    · rw [if_pos hb0]
      have : B = ∅ := by ext v; simp [B, hb0]
      rw [this]; simp
    · rw [if_neg hb0]
      have h1 := tournament_twice_sum_outdeg G hG B
      have hsymm : ∑ v ∈ B, (B.filter fun w => G.Adj v w).card =
          ∑ v ∈ B, (B.filter fun w => G.Adj w v).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [hsymm] at h1
      have h2 : ∑ v ∈ B, (B.filter fun w => G.Adj w v).card ≤ B.card * (b - 1) := by
        calc ∑ v ∈ B, (B.filter fun w => G.Adj w v).card
            ≤ ∑ _v ∈ B, (b - 1) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hlt : (Finset.univ.filter fun w : V => G.Adj w v).card < b := (Finset.mem_filter.mp hv).2
              have hsub : (B.filter fun w => G.Adj w v).card ≤ (Finset.univ.filter fun w : V => G.Adj w v).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
              omega
          _ = B.card * (b - 1) := by simp
      have h3 : B.card * (B.card - 1) ≤ B.card * (2 * (b - 1)) := by linarith
      by_cases hB0 : B.card = 0
      · omega
      · have := Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero hB0)
        omega
  have hAB_lt : (A ∪ B).card < (Finset.univ : Finset V).card := by
    have hle : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    rw [Finset.card_univ, hV]
    split_ifs at hA_bound hB_bound <;> omega
  have hex_v0 : ∃ v₀ : V, v₀ ∉ A ∪ B := by
    by_contra h
    push Not at h
    have : A ∪ B = Finset.univ := by ext v; simp [h v]
    rw [this] at hAB_lt
    exact lt_irrefl _ hAB_lt
  obtain ⟨v₀, hv₀⟩ := hex_v0
  have hv₀A : v₀ ∉ A := fun h => hv₀ (Finset.mem_union_left B h)
  have hv₀B : v₀ ∉ B := fun h => hv₀ (Finset.mem_union_right A h)
  let Nout : Finset V := Finset.univ.filter fun w : V => G.Adj v₀ w
  let Nin : Finset V := Finset.univ.filter fun w : V => G.Adj w v₀
  have ha_le : Wout.card ≤ Nout.card := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv₀A
    exact hv₀A
  have hb_le : Win.card ≤ Nin.card := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv₀B
    exact hv₀B
  have hN_disj : Disjoint Nout Nin := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hvw : G.Adj v₀ w := (Finset.mem_filter.mp h1).2
    have hwv : G.Adj w v₀ := (Finset.mem_filter.mp h2).2
    exact (hG.2 v₀ w (fun h => hG.1 v₀ (h ▸ hvw))).mp hvw hwv
  let eWout : Wout ≃ Fin Wout.card := Wout.equivFin
  let eWin : Win ≃ Fin Win.card := Win.equivFin
  let eNout : Nout ≃ Fin Nout.card := Nout.equivFin
  let eNin : Nin ≃ Fin Nin.card := Nin.equivFin
  let f : W → V := fun u =>
    if hu : u ∈ Wout then (eNout.symm ⟨(eWout ⟨u, hu⟩).val, lt_of_lt_of_le (eWout ⟨u, hu⟩).isLt ha_le⟩).1
    else if hu' : u ∈ Win then (eNin.symm ⟨(eWin ⟨u, hu'⟩).val, lt_of_lt_of_le (eWin ⟨u, hu'⟩).isLt hb_le⟩).1
    else v₀
  have hf_c : f c = v₀ := by
    have hc1 : c ∉ Wout := fun h => hD_irrefl c (Finset.mem_filter.mp h).2
    have hc2 : c ∉ Win := fun h => hD_irrefl c (Finset.mem_filter.mp h).2
    simp [f, hc1, hc2]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro u w huw
    rcases hstar u w huw with rfl | rfl
    · have hw : w ∈ Wout := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
      rw [hf_c]
      simp only [f, hw, ↓reduceDIte]
      exact (Finset.mem_filter.mp (eNout.symm _).2).2
    · have hu : u ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
      have hu1 : u ∉ Wout := Finset.disjoint_right.mp hW_disj hu
      rw [hf_c]
      simp only [f, hu1, hu, ↓reduceDIte]
      exact (Finset.mem_filter.mp (eNin.symm _).2).2
  · intro u₁ u₂ heq
    by_cases h1 : u₁ ∈ Wout <;> by_cases h2 : u₂ ∈ Wout
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have hsub := Subtype.ext heq
      have hfin := eNout.symm.injective hsub
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      exact congrArg Subtype.val (eWout.injective (Fin.ext hval))
    · by_cases h2' : u₂ ∈ Win
      · simp only [f, h1, h2, h2', ↓reduceDIte] at heq
        have hmem1 : (eNout.symm ⟨(eWout ⟨u₁, h1⟩).val, lt_of_lt_of_le (eWout ⟨u₁, h1⟩).isLt ha_le⟩).1 ∈ Nout := (eNout.symm _).2
        have hmem2 : (eNin.symm ⟨(eWin ⟨u₂, h2'⟩).val, lt_of_lt_of_le (eWin ⟨u₂, h2'⟩).isLt hb_le⟩).1 ∈ Nin := (eNin.symm _).2
        rw [heq] at hmem1
        exact (Finset.disjoint_left.mp hN_disj hmem1 hmem2).elim
      · simp only [f, h1, h2, h2', ↓reduceDIte] at heq
        have hadj : G.Adj v₀ (eNout.symm ⟨(eWout ⟨u₁, h1⟩).val, lt_of_lt_of_le (eWout ⟨u₁, h1⟩).isLt ha_le⟩).1 :=
          (Finset.mem_filter.mp (eNout.symm _).2).2
        rw [heq] at hadj
        exact (hG.1 v₀ hadj).elim
    · by_cases h1' : u₁ ∈ Win
      · simp only [f, h1, h1', h2, ↓reduceDIte] at heq
        have hmem1 : (eNin.symm ⟨(eWin ⟨u₁, h1'⟩).val, lt_of_lt_of_le (eWin ⟨u₁, h1'⟩).isLt hb_le⟩).1 ∈ Nin := (eNin.symm _).2
        have hmem2 : (eNout.symm ⟨(eWout ⟨u₂, h2⟩).val, lt_of_lt_of_le (eWout ⟨u₂, h2⟩).isLt ha_le⟩).1 ∈ Nout := (eNout.symm _).2
        rw [heq] at hmem1
        exact (Finset.disjoint_left.mp hN_disj hmem2 hmem1).elim
      · simp only [f, h1, h1', h2, ↓reduceDIte] at heq
        have hadj : G.Adj v₀ (eNout.symm ⟨(eWout ⟨u₂, h2⟩).val, lt_of_lt_of_le (eWout ⟨u₂, h2⟩).isLt ha_le⟩).1 :=
          (Finset.mem_filter.mp (eNout.symm _).2).2
        rw [← heq] at hadj
        exact (hG.1 v₀ hadj).elim
    · by_cases h1' : u₁ ∈ Win <;> by_cases h2' : u₂ ∈ Win
      · simp only [f, h1, h1', h2, h2', ↓reduceDIte] at heq
        have hsub := Subtype.ext heq
        have hfin := eNin.symm.injective hsub
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        exact congrArg Subtype.val (eWin.injective (Fin.ext hval))
      · simp only [f, h1, h1', h2, h2', ↓reduceDIte] at heq
        have hadj : G.Adj (eNin.symm ⟨(eWin ⟨u₁, h1'⟩).val, lt_of_lt_of_le (eWin ⟨u₁, h1'⟩).isLt hb_le⟩).1 v₀ :=
          (Finset.mem_filter.mp (eNin.symm _).2).2
        rw [heq] at hadj
        exact (hG.1 v₀ hadj).elim
      · simp only [f, h1, h1', h2, h2', ↓reduceDIte] at heq
        have hadj : G.Adj (eNin.symm ⟨(eWin ⟨u₂, h2'⟩).val, lt_of_lt_of_le (eWin ⟨u₂, h2'⟩).isLt hb_le⟩).1 v₀ :=
          (Finset.mem_filter.mp (eNin.symm _).2).2
        rw [← heq] at hadj
        exact (hG.1 v₀ hadj).elim
      · have hc1 : u₁ = c := by
          by_contra hne
          have : u₁ ∈ Wout ∪ Win := hW_union.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u₁⟩
          exact (Finset.mem_union.mp this).elim h1 h1'
        have hc2 : u₂ = c := by
          by_contra hne
          have : u₂ ∈ Wout ∪ Win := hW_union.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u₂⟩
          exact (Finset.mem_union.mp this).elim h2 h2'
        exact hc1.trans hc2.symm

private lemma small_n_is_star {n : ℕ} (hn : 2 ≤ n) (hle3 : n ≤ 3)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D) :
    ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c := by
  rcases hD with ⟨T, hT, hOri⟩
  by_cases hn2 : n = 2
  · have hcard2 : (Finset.univ : Finset W).card = 2 := by rw [Finset.card_univ, hW, hn2]
    obtain ⟨c₁, c₂, hne, huniv⟩ := Finset.card_eq_two.mp hcard2
    refine ⟨c₁, fun u v huv => ?_⟩
    have huv_ne : u ≠ v := T.ne_of_adj (hOri.1 u v huv)
    have hu : u = c₁ ∨ u = c₂ := by
      have : u ∈ ({c₁, c₂} : Finset W) := huniv ▸ Finset.mem_univ u
      simpa using this
    have hv : v = c₁ ∨ v = c₂ := by
      have : v ∈ ({c₁, c₂} : Finset W) := huniv ▸ Finset.mem_univ v
      simpa using this
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (huv_ne rfl).elim
  · have hn3 : n = 3 := by omega
    have hcard3 : (Finset.univ : Finset W).card = 3 := by rw [Finset.card_univ, hW, hn3]
    obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp hcard3
    have hnot_tri : ¬ (T.Adj x y ∧ T.Adj y z ∧ T.Adj z x) := by
      rintro ⟨h1, h2, h3⟩
      let cyc : T.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
      have hcyc : cyc.IsCycle := by
        refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
        · simp [cyc, hxy, hxz, hyz, hxy.symm, hxz.symm]
        · simp [cyc, hyz, hxy.symm, hxz.symm]
      exact hT.isAcyclic cyc hcyc
    have hmem3 : ∀ w : W, w = x ∨ w = y ∨ w = z := fun w => by
      have : w ∈ ({x, y, z} : Finset W) := huniv ▸ Finset.mem_univ w
      simpa [or_assoc] using this
    by_cases h1 : ¬ T.Adj x y
    · refine ⟨z, fun u v huv => ?_⟩
      have hTuv := hOri.1 u v huv
      have huv_ne := T.ne_of_adj hTuv
      rcases hmem3 u with rfl | rfl | rfl <;> rcases hmem3 v with rfl | rfl | rfl
      · exact (huv_ne rfl).elim
      · exact (h1 hTuv).elim
      · exact Or.inr rfl
      · exact (h1 hTuv.symm).elim
      · exact (huv_ne rfl).elim
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · by_cases h2 : ¬ T.Adj y z
      · refine ⟨x, fun u v huv => ?_⟩
        have hTuv := hOri.1 u v huv
        have huv_ne := T.ne_of_adj hTuv
        rcases hmem3 u with rfl | rfl | rfl <;> rcases hmem3 v with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (huv_ne rfl).elim
        · exact (h2 hTuv).elim
        · exact Or.inr rfl
        · exact (h2 hTuv.symm).elim
        · exact (huv_ne rfl).elim
      · have h3 : ¬ T.Adj z x := fun hzx => hnot_tri ⟨not_not.mp h1, not_not.mp h2, hzx⟩
        refine ⟨y, fun u v huv => ?_⟩
        have hTuv := hOri.1 u v huv
        have huv_ne := T.ne_of_adj hTuv
        rcases hmem3 u with rfl | rfl | rfl <;> rcases hmem3 v with rfl | rfl | rfl
        · exact (huv_ne rfl).elim
        · exact Or.inr rfl
        · exact (h3 hTuv.symm).elim
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact (h3 hTuv).elim
        · exact Or.inr rfl
        · exact (huv_ne rfl).elim

private lemma exists_source_in_subset {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] (hD : IsOrientedTree D)
    (S : Finset W) (hSne : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, ¬ D.Adj u s := by
  rcases hD with ⟨T, hT, hOri⟩
  by_contra hno
  push Not at hno
  have hex_p : ∀ u : S, ∃ w : S, D.Adj w.1 u.1 := fun u => by
    obtain ⟨w, hwS, hwu⟩ := hno u.1 u.2
    exact ⟨⟨w, hwS⟩, hwu⟩
  choose p hp using hex_p
  obtain ⟨u₀, hu₀⟩ := hSne
  let seq : ℕ → S := fun k => p^[k] ⟨u₀, hu₀⟩
  have hstep : ∀ k : ℕ, D.Adj (seq (k + 1)).1 (seq k).1 := fun k => by
    dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hp _
  have hex_rep : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, seq (i + d) = seq i := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j - i, by omega, i, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm⟩
    · exact ⟨i - j, by omega, j, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq⟩
  let d := Nat.find hex_rep
  have hd_spec := Nat.find_spec hex_rep
  have hd1 : 1 ≤ d := hd_spec.1
  obtain ⟨i, hi_eq⟩ := hd_spec.2
  have hd_min : ∀ d' : ℕ, 1 ≤ d' → d' < d → ∀ j : ℕ, seq (j + d') ≠ seq j := by
    intro d' hd'1 hd'lt j hj
    exact Nat.find_min hex_rep hd'lt ⟨hd'1, j, hj⟩
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with hd1' | hd2'
    · have h1 := hstep i
      have hi_eq' : seq (i + 1) = seq i := by change seq (i + d) = seq i at hi_eq; rw [hd1'] at hi_eq; exact hi_eq
      rw [hi_eq'] at h1
      exact T.loopless.irrefl _ (hOri.1 _ _ h1)
    · have h1 := hstep i
      have h2 := hstep (i + 1)
      rw [show i + 1 + 1 = i + d by omega, hi_eq] at h2
      exact (hOri.2 _ _ (hOri.1 _ _ h1)).mp h1 h2
  let pts : Fin d → W := fun k => (seq (i + k.val)).1
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    by_contra hne
    have hseq_eq : seq (i + a.val) = seq (i + b.val) := Subtype.ext hab
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hd_min (b.val - a.val) (by omega) (by omega) (i + a.val)
        (by rw [show i + a.val + (b.val - a.val) = i + b.val by omega]; exact hseq_eq.symm)
    · exact hd_min (a.val - b.val) (by omega) (by omega) (i + b.val)
        (by rw [show i + b.val + (a.val - b.val) = i + a.val by omega]; exact hseq_eq)
  have hwalk : ∀ (l : List W) (hl : l ≠ [])
      (hadj : ∀ k : ℕ, (hk : k + 1 < l.length) → T.Adj l[k] l[k + 1]),
      ∃ q : T.Walk (l.head hl) (l.getLast hl), q.support = l ∧ q.length + 1 = l.length := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro hl hadj
      cases t with
      | nil => exact ⟨Walk.nil, by simp, by simp⟩
      | cons b t' =>
        have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
        obtain ⟨q, hq_sup, hq_len⟩ := ih ht_ne (fun k hk => by
          have h1 := hadj (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
          exact h1)
        have hab : T.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
        refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
            (List.getLast_cons ht_ne).symm,
          by simp only [Walk.support_copy, Walk.support_cons, hq_sup], by rw [Walk.length_copy, Walk.length_cons, hq_len]; rfl⟩
  let l : List W := List.ofFn pts ++ [pts ⟨0, by omega⟩]
  have hl_len : l.length = d + 1 := by simp [l]
  have hl_ne : l ≠ [] := by intro h; have := congrArg List.length h; simp [l] at this
  have hl_get : ∀ k : ℕ, (hk : k < d) → l[k]'(by omega) = pts ⟨k, hk⟩ := fun k hk => by
    dsimp only [l]; rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
  have hl_last : l[d]'(by omega) = pts ⟨0, by omega⟩ := by
    dsimp only [l]; rw [List.getElem_append_right (by simp)]; simp
  have hl_adj : ∀ k : ℕ, (hk : k + 1 < l.length) → T.Adj l[k] l[k + 1] := by
    intro k hk
    by_cases hkd : k + 1 < d
    · rw [hl_get k (by omega), hl_get (k + 1) hkd]
      exact (hOri.1 _ _ (hstep (i + k))).symm
    · have hk_eq : k = d - 1 := by omega
      have h1 : l[k] = (seq (i + (d - 1))).1 := by
        rw [hl_get k (by omega)]; dsimp only [pts]; rw [hk_eq]
      have h2 : l[k + 1] = (seq (i + d)).1 := by
        have : l[k + 1] = l[d]'(by omega) := by congr 1; omega
        rw [this, hl_last]; dsimp only [pts]; rw [Nat.add_zero, hi_eq]
      rw [h1, h2]
      have hst := hstep (i + (d - 1))
      rw [show i + (d - 1) + 1 = i + d by omega] at hst
      exact (hOri.1 _ _ hst).symm
  obtain ⟨q0, hq0_sup, hq0_len⟩ := hwalk l hl_ne hl_adj
  have hl_head : l.head hl_ne = pts ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero, hl_get 0 (by omega)]
  have hl_glast : l.getLast hl_ne = pts ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]
    have : l[l.length - 1]'(by omega) = l[d]'(by omega) := by congr 1; omega
    rw [this, hl_last]
  let q : T.Walk (pts ⟨0, by omega⟩) (pts ⟨0, by omega⟩) := q0.copy hl_head hl_glast
  have hq_sup : q.support = l := by simp [q, hq0_sup]
  have hq_len : q.length = d := by
    have : q.length + 1 = d + 1 := by rw [Walk.length_copy, hq0_len, hl_len]
    omega
  have hq_tail_nodup : q.support.tail.Nodup := by
    rw [hq_sup]
    have hof : List.ofFn pts = pts ⟨0, by omega⟩ :: (List.ofFn pts).tail := by
      have hne : List.ofFn pts ≠ [] := by simp; omega
      have h0 : (List.ofFn pts).head hne = pts ⟨0, by omega⟩ := by
        rw [List.head_eq_getElem_zero, List.getElem_ofFn]
      conv_lhs => rw [← List.cons_head_tail hne, h0]
    have hcons : l = pts ⟨0, by omega⟩ :: ((List.ofFn pts).tail ++ [pts ⟨0, by omega⟩]) := by
      dsimp only [l]; rw [hof]; simp
    rw [hcons, List.tail_cons, List.nodup_append]
    have hnod : (pts ⟨0, by omega⟩ :: (List.ofFn pts).tail).Nodup := by
      rw [← hof, List.nodup_ofFn]; exact hpts_inj
    rw [List.nodup_cons] at hnod
    refine ⟨hnod.2, List.nodup_singleton _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]
    intro hxe; exact hnod.1 (hxe ▸ hx)
  have hq_edges_nodup : q.edges.Nodup := by
    have hlen_e : q.edges.length = d := by rw [Walk.length_edges, hq_len]
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    have hedge : ∀ k : Fin q.edges.length, q.edges[k.val] = s(l[k.val]'(by omega), l[k.val + 1]'(by omega)) := by
      intro k
      have h1 : q.getVert k.val = l[k.val]'(by omega) := by
        rw [Walk.getVert_eq_support_getElem q (by omega)]; simp [hq_sup]
      have h2 : q.getVert (k.val + 1) = l[k.val + 1]'(by omega) := by
        rw [Walk.getVert_eq_support_getElem q (by omega)]; simp [hq_sup]
      rw [← h1, ← h2]; exact Walk.getElem_edges k.isLt
    rw [hedge a, hedge b, Sym2.eq_iff] at hab
    have hl_inj : ∀ x y : ℕ, (hx : x < d) → (hy : y < d) → l[x]'(by omega) = l[y]'(by omega) → x = y := by
      intro x y hx hy hxy; rw [hl_get x hx, hl_get y hy] at hxy; exact congrArg Fin.val (hpts_inj hxy)
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hl_inj a.val b.val (by omega) (by omega) h1)
    · by_cases ha1 : a.val + 1 < d <;> by_cases hb1 : b.val + 1 < d
      · have := hl_inj a.val (b.val + 1) (by omega) hb1 h1
        have := hl_inj (a.val + 1) b.val ha1 (by omega) h2; omega
      · have hb_eq : b.val + 1 = d := by omega
        have h1' : l[a.val]'(by omega) = l[0]'(by omega) := by
          have : l[b.val + 1]'(by omega) = l[d]'(by omega) := by congr 1
          rw [h1, this, hl_last, hl_get 0 (by omega)]
        have := hl_inj a.val 0 (by omega) (by omega) h1'
        have := hl_inj (a.val + 1) b.val ha1 (by omega) h2; omega
      · have ha_eq : a.val + 1 = d := by omega
        have h2' : l[b.val]'(by omega) = l[0]'(by omega) := by
          have : l[a.val + 1]'(by omega) = l[d]'(by omega) := by congr 1
          rw [← h2, this, hl_last, hl_get 0 (by omega)]
        have := hl_inj b.val 0 (by omega) (by omega) h2'
        have := hl_inj a.val (b.val + 1) (by omega) hb1 h1; omega
      · exact Fin.ext (by omega)
  exact hT.isAcyclic q (Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨hq_edges_nodup⟩
    (by intro h; rw [h] at hq_len; simp at hq_len; omega)) hq_tail_nodup)

private lemma forest_embeds {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament) :
    ∀ (q : ℕ), 1 ≤ q → q < n →
      ∀ (S : Finset W), S.card = q →
      ∀ (U : Finset V), max 1 (2 * q - 2) ≤ U.card →
      ∃ f : ↥S → ↥U, Function.Injective f ∧ ∀ u v : ↥S, D.Adj u.1 v.1 → G.Adj (f u).1 (f v).1 := by
  rcases hD with ⟨T, hT, hOri⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ihq =>
    intro hq1 hqn S hS U hU
    by_cases hq_eq1 : q = 1
    · have hU_pos : 0 < U.card := by omega
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hU_pos
      obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp (hS.trans hq_eq1)
      refine ⟨fun _ => ⟨v₀, hv₀⟩, ?_, ?_⟩
      · intro u v _
        exact Subtype.ext ((Finset.mem_singleton.mp u.2).trans (Finset.mem_singleton.mp v.2).symm)
      · intro u v huv
        have heq : u.1 = v.1 := (Finset.mem_singleton.mp u.2).trans (Finset.mem_singleton.mp v.2).symm
        rw [heq] at huv
        exact (T.loopless.irrefl v.1 (hOri.1 v.1 v.1 huv)).elim
    · have hq2 : 2 ≤ q := by omega
      let T_S : SimpleGraph ↥S := T.induce (S : Set W)
      have hT_S_acyc : T_S.IsAcyclic := by
        intro a c hc
        let emb : T_S ↪g T := SimpleGraph.Embedding.induce (S : Set W)
        exact hT.isAcyclic (c.map emb.toHom) (hc.map emb.injective)
      by_cases hconn : T_S.Connected
      · have hT_S_tree : T_S.IsTree := ⟨hconn, hT_S_acyc⟩
        let D_S : Digraph ↥S := ⟨fun u v => D.Adj u.1 v.1⟩
        have hD_S : IsOrientedTree D_S := by
          refine ⟨T_S, hT_S_tree, ?_, ?_⟩
          · intro u v huv; exact hOri.1 u.1 v.1 huv
          · intro u v huv; exact hOri.2 u.1 v.1 huv
        have hU_ge : 2 * q - 2 ≤ U.card := by omega
        obtain ⟨U', hU'_sub, hU'_card⟩ := Finset.exists_subset_card_eq hU_ge
        let G_U' : Digraph ↥U' := ⟨fun x y => G.Adj x.1 y.1⟩
        have hG_U' : G_U'.IsTournament := by
          refine ⟨fun x => hG.1 x.1, fun x y hxy => ?_⟩
          exact hG.2 x.1 y.1 (fun h => hxy (Subtype.ext h))
        obtain ⟨φ, hφ_inj⟩ := ih q hq2 hqn D_S (by rw [Fintype.card_coe, hS]) hD_S
          G_U' (by rw [Fintype.card_coe, hU'_card]) hG_U'
        refine ⟨fun x => ⟨(φ x).1, hU'_sub (φ x).2⟩, ?_, ?_⟩
        · intro u v heq
          exact hφ_inj (Subtype.ext (congrArg (fun x : ↥U => x.1) heq))
        · intro u v huv
          exact φ.2 huv
      · have hS_pos : 0 < S.card := by omega
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hS_pos
        let C : Finset W := S.filter fun w => ∃ hw : w ∈ S, T_S.Reachable ⟨w₀, hw₀⟩ ⟨w, hw⟩
        have hC_sub : C ⊆ S := Finset.filter_subset _ S
        have hw₀_C : w₀ ∈ C := Finset.mem_filter.mpr ⟨hw₀, ⟨hw₀, SimpleGraph.Reachable.refl _⟩⟩
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨w₀, hw₀_C⟩
        have hC_ne_S : C ≠ S := by
          intro hCS
          apply hconn
          have : Nonempty ↥S := ⟨⟨w₀, hw₀⟩⟩
          refine ⟨fun u v => ?_⟩
          have huC : u.1 ∈ C := by rw [hCS]; exact u.2
          have hvC : v.1 ∈ C := by rw [hCS]; exact v.2
          obtain ⟨_, hu_r⟩ := (Finset.mem_filter.mp huC).2
          obtain ⟨_, hv_r⟩ := (Finset.mem_filter.mp hvC).2
          exact hu_r.symm.trans hv_r
        have hSC_pos : 1 ≤ (S \ C).card := by
          have hne : (S \ C).Nonempty := by
            rw [Finset.sdiff_nonempty]
            intro hsub
            exact hC_ne_S (Finset.Subset.antisymm hC_sub hsub)
          exact Finset.card_pos.mpr hne
        have hsum_card : C.card + (S \ C).card = q := by
          rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hC_sub, hS]
        have hC_lt : C.card < q := by omega
        have hSC_lt : (S \ C).card < q := by omega
        have hU_split : max 1 (2 * C.card - 2) ≤ U.card := by omega
        obtain ⟨U₁, hU₁_sub, hU₁_card⟩ := Finset.exists_subset_card_eq hU_split
        have hU₂_card : max 1 (2 * (S \ C).card - 2) ≤ (U \ U₁).card := by
          rw [Finset.card_sdiff_of_subset hU₁_sub, hU₁_card]
          omega
        obtain ⟨f₁, hf₁_inj, hf₁_adj⟩ := ihq C.card hC_lt hC_pos (by omega) C rfl U₁ (by omega)
        obtain ⟨f₂, hf₂_inj, hf₂_adj⟩ := ihq (S \ C).card hSC_lt hSC_pos (by omega) (S \ C) rfl (U \ U₁) hU₂_card
        have hno_cross : ∀ u ∈ C, ∀ v ∈ S \ C, ¬ D.Adj u v ∧ ¬ D.Adj v u := by
          intro u huC v hvSC
          have huS : u ∈ S := hC_sub huC
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hvSC).1
          have hv_notC : v ∉ C := (Finset.mem_sdiff.mp hvSC).2
          obtain ⟨_, hu_r⟩ := (Finset.mem_filter.mp huC).2
          constructor
          · intro huv
            have hadj : T_S.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hOri.1 u v huv
            exact hv_notC (Finset.mem_filter.mpr ⟨hvS, ⟨hvS, hu_r.trans hadj.reachable⟩⟩)
          · intro hvu
            have hadj : T_S.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := (hOri.1 v u hvu).symm
            exact hv_notC (Finset.mem_filter.mpr ⟨hvS, ⟨hvS, hu_r.trans hadj.reachable⟩⟩)
        let f : ↥S → ↥U := fun x =>
          if hx : x.1 ∈ C then ⟨(f₁ ⟨x.1, hx⟩).1, hU₁_sub (f₁ ⟨x.1, hx⟩).2⟩
          else ⟨(f₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1, Finset.sdiff_subset (f₂ _).2⟩
        refine ⟨f, ?_, ?_⟩
        · intro u v heq
          by_cases hu : u.1 ∈ C <;> by_cases hv : v.1 ∈ C
          · simp only [f, hu, hv, ↓reduceDIte] at heq
            have h1 := hf₁_inj (Subtype.ext (congrArg (fun x : ↥U => x.1) heq))
            exact Subtype.ext (congrArg (fun x : ↥C => x.1) h1)
          · simp only [f, hu, hv, ↓reduceDIte] at heq
            have hmem1 : (f₁ ⟨u.1, hu⟩).1 ∈ U₁ := (f₁ _).2
            have hmem2 : (f₂ ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1 ∈ U \ U₁ := (f₂ _).2
            rw [congrArg (fun x : ↥U => x.1) heq] at hmem1
            exact ((Finset.mem_sdiff.mp hmem2).2 hmem1).elim
          · simp only [f, hu, hv, ↓reduceDIte] at heq
            have hmem1 : (f₂ ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩).1 ∈ U \ U₁ := (f₂ _).2
            have hmem2 : (f₁ ⟨v.1, hv⟩).1 ∈ U₁ := (f₁ _).2
            rw [congrArg (fun x : ↥U => x.1) heq] at hmem1
            exact ((Finset.mem_sdiff.mp hmem1).2 hmem2).elim
          · simp only [f, hu, hv, ↓reduceDIte] at heq
            have h1 := hf₂_inj (Subtype.ext (congrArg (fun x : ↥U => x.1) heq))
            exact Subtype.ext (congrArg (fun x : ↥(S \ C) => x.1) h1)
        · intro u v huv
          by_cases hu : u.1 ∈ C <;> by_cases hv : v.1 ∈ C
          · simp only [f, hu, hv, ↓reduceDIte]
            exact hf₁_adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
          · exact ((hno_cross u.1 hu v.1 (Finset.mem_sdiff.mpr ⟨v.2, hv⟩)).1 huv).elim
          · exact ((hno_cross v.1 hv u.1 (Finset.mem_sdiff.mpr ⟨u.2, hu⟩)).2 huv).elim
          · simp only [f, hu, hv, ↓reduceDIte]
            exact hf₂_adj ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩ ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ huv

private lemma reducible_tournament_embeds {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (V₁ : Finset V) (hV₁_ne : V₁.Nonempty) (hV₁c_ne : V₁ᶜ.Nonempty)
    (hcut : ∀ u ∈ V₁, ∀ w ∈ V₁ᶜ, G.Adj u w) : Embeds D G := by
  have htopo : ∀ (k : ℕ) (S : Finset W), S.card = k →
      ∃ f : S ≃ Fin k, ∀ u v : S, D.Adj u.1 v.1 → (f u).val < (f v).val := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have hEmp : S = ∅ := Finset.card_eq_zero.mp hS
      have : IsEmpty S := ⟨fun u => Finset.notMem_empty u.1 (hEmp ▸ u.2)⟩
      refine ⟨Equiv.equivOfIsEmpty S (Fin 0), fun u => (Finset.notMem_empty u.1 (hEmp ▸ u.2)).elim⟩
    | succ k ihk =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s, hsS, hs_src⟩ := exists_source_in_subset D hD S hSne
      have hcard' : (S.erase s).card = k := by rw [Finset.card_erase_of_mem hsS, hS]; omega
      obtain ⟨f', hf'⟩ := ihk (S.erase s) hcard'
      let toF : S → Fin (k + 1) := fun u =>
        if hu : u.1 = s then ⟨0, Nat.succ_pos k⟩
        else ⟨(f' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).val + 1,
          Nat.succ_lt_succ (f' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).isLt⟩
      have htoF_inj : Function.Injective toF := by
        intro u₁ u₂ heq
        dsimp only [toF] at heq
        split_ifs at heq with h1 h2 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · have := congrArg Fin.val heq; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this; omega
        · have hval := congrArg Fin.val heq; dsimp at hval
          have hsub := f'.injective (Fin.ext (show (f' ⟨u₁.1, Finset.mem_erase.mpr ⟨h1, u₁.2⟩⟩).val =
            (f' ⟨u₂.1, Finset.mem_erase.mpr ⟨h2, u₂.2⟩⟩).val by omega))
          exact Subtype.ext (congrArg (fun x : ↥(S.erase s) => x.1) hsub)
      have hbij : Function.Bijective toF :=
        (Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, by rw [Fintype.card_coe, hS, Fintype.card_fin]⟩
      refine ⟨Equiv.ofBijective toF hbij, fun u v huv => ?_⟩
      change (toF u).val < (toF v).val
      dsimp only [toF]
      by_cases hu : u.1 = s <;> by_cases hv : v.1 = s
      · subst hv; exact (hs_src u.1 u.2 huv).elim
      · simp only [hu, hv, ↓reduceDIte]; omega
      · subst hv; exact (hs_src u.1 u.2 huv).elim
      · simp only [hu, hv, ↓reduceDIte]
        have := hf' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ huv
        omega
  obtain ⟨f_univ, hf_univ⟩ := htopo n Finset.univ (by rw [Finset.card_univ, hW])
  have hsumV : V₁.card + V₁ᶜ.card = 2 * n - 2 := by
    rw [Finset.card_compl, hV]
    have hle : V₁.card ≤ 2 * n - 2 := hV ▸ Finset.card_le_univ V₁
    omega
  have hs1_pos : 1 ≤ V₁.card := Finset.card_pos.mpr hV₁_ne
  have hs2_pos : 1 ≤ V₁ᶜ.card := Finset.card_pos.mpr hV₁c_ne
  let q : ℕ := (V₁.card + 1) / 2
  have hq1 : 1 ≤ q := by omega
  have hqn : q < n := by omega
  let W₁ : Finset W := Finset.univ.filter fun w => (f_univ ⟨w, Finset.mem_univ w⟩).val < q
  have hW₁_card : W₁.card = q := by
    have hbij : W₁.card = (Finset.range q).card := by
      refine Finset.card_bij (fun w _ => (f_univ ⟨w, Finset.mem_univ w⟩).val) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
      · intro w₁ _ w₂ _ heq
        exact congrArg Subtype.val (f_univ.injective (Fin.ext heq))
      · intro k hk
        have hkn : k < n := lt_trans (Finset.mem_range.mp hk) hqn
        refine ⟨(f_univ.symm ⟨k, hkn⟩).1, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : f_univ ⟨(f_univ.symm ⟨k, hkn⟩).1, Finset.mem_univ _⟩ = ⟨k, hkn⟩ := by
            convert f_univ.apply_symm_apply ⟨k, hkn⟩
          rw [heq]
          exact Finset.mem_range.mp hk
        · have heq : f_univ ⟨(f_univ.symm ⟨k, hkn⟩).1, Finset.mem_univ _⟩ = ⟨k, hkn⟩ := by
            convert f_univ.apply_symm_apply ⟨k, hkn⟩
          rw [heq]
    rw [hbij, Finset.card_range]
  have hW₁c_card : W₁ᶜ.card = n - q := by
    rw [Finset.card_compl, hW, hW₁_card]
  obtain ⟨φ₁, hφ₁_inj, hφ₁_adj⟩ := forest_embeds ih D hD G hG q hq1 hqn W₁ hW₁_card V₁ (by omega)
  obtain ⟨φ₂, hφ₂_inj, hφ₂_adj⟩ := forest_embeds ih D hD G hG (n - q) (by omega) (by omega) W₁ᶜ hW₁c_card V₁ᶜ (by omega)
  let φ : W → V := fun w =>
    if hw : w ∈ W₁ then (φ₁ ⟨w, hw⟩).1 else (φ₂ ⟨w, Finset.mem_compl.mpr hw⟩).1
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ W₁ <;> by_cases hv : v ∈ W₁
    · simp only [φ, hu, hv, ↓reduceDIte]
      exact hφ₁_adj ⟨u, hu⟩ ⟨v, hv⟩ huv
    · simp only [φ, hu, hv, ↓reduceDIte]
      exact hcut _ (φ₁ ⟨u, hu⟩).2 _ (φ₂ ⟨v, Finset.mem_compl.mpr hv⟩).2
    · have hlt := hf_univ ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv
      have hu_ge : q ≤ (f_univ ⟨u, Finset.mem_univ u⟩).val := by
        simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
        exact hu
      have hv_lt : (f_univ ⟨v, Finset.mem_univ v⟩).val < q := (Finset.mem_filter.mp hv).2
      omega
    · simp only [φ, hu, hv, ↓reduceDIte]
      exact hφ₂_adj ⟨u, Finset.mem_compl.mpr hu⟩ ⟨v, Finset.mem_compl.mpr hv⟩ huv
  · intro u v heq
    by_cases hu : u ∈ W₁ <;> by_cases hv : v ∈ W₁
    · simp only [φ, hu, hv, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hφ₁_inj (Subtype.ext heq))
    · simp only [φ, hu, hv, ↓reduceDIte] at heq
      have h1 : (φ₁ ⟨u, hu⟩).1 ∈ V₁ := (φ₁ _).2
      have h2 : (φ₂ ⟨v, Finset.mem_compl.mpr hv⟩).1 ∈ V₁ᶜ := (φ₂ _).2
      rw [heq] at h1
      exact ((Finset.mem_compl.mp h2) h1).elim
    · simp only [φ, hu, hv, ↓reduceDIte] at heq
      have h1 : (φ₂ ⟨u, Finset.mem_compl.mpr hu⟩).1 ∈ V₁ᶜ := (φ₂ _).2
      have h2 : (φ₁ ⟨v, hv⟩).1 ∈ V₁ := (φ₁ _).2
      rw [heq] at h1
      exact ((Finset.mem_compl.mp h1) h2).elim
    · simp only [φ, hu, hv, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hφ₂_inj (Subtype.ext heq))

def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → n ≤ 9 →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u) →
        Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u) →
        ¬ ((¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
          (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
          ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
            (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
            (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
            (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) ∧
        4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
        n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
        5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) ∧
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2)) →
        Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.H1 := by
  intro h1 h2 n hn ih W _ _ D _ hW hD V _ _ G _ hV hG hneg
  by_cases hstar : ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c
  · rcases hstar with ⟨c, hc⟩
    exact star_embeds hn D hW hD c hc G hV hG
  · have hn4 : 4 ≤ n := by
      by_contra hlt
      exact hstar (small_n_is_star hn (by omega) D hW hD)
    by_cases hcut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w
    · rcases hcut with ⟨S, hS_ne, hSc_ne, hS_cut⟩
      exact reducible_tournament_embeds hn ih D hW hD G hV hG S hS_ne hSc_ne hS_cut
    · have hsc : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u := by
        intro S hS hSc
        by_contra hno
        push Not at hno
        apply hcut
        refine ⟨S, hS, hSc, fun u hu w hw => ?_⟩
        have hne : u ≠ w := fun h => (Finset.mem_compl.mp hw) (h ▸ hu)
        exact (hG.2 u w hne).mpr (hno u hu w hw)
      by_cases hn9 : n ≤ 9
      · exact h1 n hn4 hn9 ih D hW hD hstar G hV hG hsc
      · have hn10 : 10 ≤ n := by omega
        exact h2 n hn10 ih D hW hD hstar G hV hG hsc (fun hcond => hneg ⟨hn10, hcond⟩)

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H1_R1
