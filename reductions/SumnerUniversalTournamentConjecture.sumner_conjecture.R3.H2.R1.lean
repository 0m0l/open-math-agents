import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3

-- Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H2.R1 of step SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H2
-- Credit: @danwahl

/-!
# Star and Transitive-Tournament Elimination for Sumner's Conjecture `R3.H2`

Eliminates two classical families directly from `SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H2`:
1. **All oriented stars** (`star_embeds`): for any oriented star on `n ≥ 2` vertices with `a`
   out-leaves and `b` in-leaves (`a + b = n - 1`), the tournament degree-sum identity gives
   `|{v | outdeg v < a}| ≤ 2a - 1` and `|{v | indeg v < b}| ≤ 2b - 1`, so some vertex `v₀` of
   any tournament on `2n - 2` vertices satisfies `outdeg v₀ ≥ a` and `indeg v₀ ≥ b`, giving an
   explicit embedding. In particular this eliminates `n = 2, 3`, forcing `4 ≤ n`.
2. **All transitive tournaments** (`transitive_tournament_embeds`): every oriented tree is acyclic
   and therefore admits a topological ordering `W ≃ Fin n`; every transitive tournament on
   `2n - 2 ≥ n` vertices is a linear order `Fin (2n - 2) ≃o V`, yielding an immediate embedding.

Splits the remaining non-path, non-star oriented trees on `n ≥ 4` vertices in non-transitive
tournaments into `H1` (reducible tournament: admits a nontrivial source-sink cut `S`) and
`H2` (strongly connected tournament).
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3_H2_R1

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
      -- Since T is connected, there is a path from u to c in T; its first edge (u, w) has u = c ∨ w = c!
      have hreach : T.Reachable u c := hT.isConnected u c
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
    -- T is acyclic so it cannot contain the triangle x-y-z
    have hnot_tri : ¬ (T.Adj x y ∧ T.Adj y z ∧ T.Adj z x) := by
      rintro ⟨h1, h2, h3⟩
      let cyc : T.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
      have hcyc : cyc.IsCycle := by
        refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
        · simp [cyc, Sym2.eq_iff, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
        · simp [cyc, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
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
  -- Every u ∈ S has a predecessor p u ∈ S with D.Adj (p u) u
  have hex_p : ∀ u : S, ∃ w : S, D.Adj w.1 u.1 := fun u => by
    obtain ⟨w, hwS, hwu⟩ := hno u.1 u.2
    exact ⟨⟨w, hwS⟩, hwu⟩
  choose p hp using hex_p
  obtain ⟨u₀, hu₀⟩ := hSne
  let seq : ℕ → S := fun k => p^[k] ⟨u₀, hu₀⟩
  have hstep : ∀ k : ℕ, D.Adj (seq (k + 1)).1 (seq k).1 := fun k => by
    dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hp _
  -- Find minimal period d ≥ 1 with seq (i + d) = seq i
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
  -- Check d ≥ 3: d = 1 violates looplessness, d = 2 violates asymmetry of orientation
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
  -- Build a cycle of length d in T from seq i, seq (i+1), ..., seq (i+d) = seq i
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
  -- Build walk along List.ofFn pts ++ [pts 0]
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

private lemma transitive_tournament_embeds {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (htrans : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z) : Embeds D G := by
  -- Step 1: Topological ordering of D on every subset S : Finset W
  have htopo : ∀ (k : ℕ) (S : Finset W), S.card = k →
      ∃ f : S ≃ Fin k, ∀ u v : S, D.Adj u.1 v.1 → (f u).val < (f v).val := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have hEmp : S = ∅ := Finset.card_eq_zero.mp hS
      haveI : IsEmpty S := ⟨fun u => Finset.notMem_empty u.1 (hEmp ▸ u.2)⟩
      refine ⟨Equiv.equivOfIsEmpty S (Fin 0), fun u => (Finset.notMem_empty u.1 (hEmp ▸ u.2)).elim⟩
    | succ k ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s, hsS, hs_src⟩ := exists_source_in_subset D hD S hSne
      have hcard' : (S.erase s).card = k := by rw [Finset.card_erase_of_mem hsS, hS]; omega
      obtain ⟨f', hf'⟩ := ih (S.erase s) hcard'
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
  -- Step 2: Linear order on transitive tournament G
  letI : LinearOrder V :=
    { le := fun x y => x = y ∨ G.Adj x y
      le_refl := fun _ => Or.inl rfl
      le_trans := by
        rintro x y z (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (htrans x y z h1 h2)
      le_antisymm := by
        rintro x y (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact ((hG.2 x y (fun h => hG.1 x (h ▸ h1))).mp h1 h2).elim
      le_total := fun x y => by
        by_cases h : x = y
        · exact Or.inl (Or.inl h)
        · by_cases hadj : G.Adj x y
          · exact Or.inl (Or.inr hadj)
          · exact Or.inr (Or.inr (not_not.mp fun h' => hadj ((hG.2 x y h).mpr h')))
      toDecidableLE := Classical.decRel _ }
  let g : Fin (2 * n - 2) ≃o V := Fintype.orderIsoFinOfCardEq V hV
  have hg_adj : ∀ i j : Fin (2 * n - 2), i < j → G.Adj (g i) (g j) := by
    intro i j hij
    have hle : g i ≤ g j := g.monotone hij.le
    have hne : g i ≠ g j := fun h => hij.ne (g.injective h)
    exact hle.resolve_left hne
  let emb : W → V := fun w => g ⟨(f_univ ⟨w, Finset.mem_univ w⟩).val, by
    have := (f_univ ⟨w, Finset.mem_univ w⟩).isLt; omega⟩
  refine ⟨⟨emb, fun {u v} huv => ?_⟩, fun u v heq => ?_⟩
  · exact hg_adj _ _ (Fin.mk_lt_mk.mpr (hf_univ ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv))
  · have hfin := g.injective heq
    have hval := congrArg Fin.val hfin; dsimp only at hval
    exact congrArg Subtype.val (f_univ.injective (Fin.ext hval))

def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ f : W ≃ Fin n, ∀ u v, D.Adj u v ↔ (f v : ℕ) = f u + 1) →
      (¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (¬ ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z) →
        (∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) →
        Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ f : W ≃ Fin n, ∀ u v, D.Adj u v ↔ (f v : ℕ) = f u + 1) →
      (¬ ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (¬ ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z) →
        (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u) →
        Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3.H2 := by
  intro h1 h2 n hn W _ _ D _ hW hD hnp V _ _ G _ hV hG
  by_cases hstar : ∃ c : W, ∀ u v : W, D.Adj u v → u = c ∨ v = c
  · rcases hstar with ⟨c, hc⟩
    exact star_embeds hn D hW hD c hc G hV hG
  · have hn4 : 4 ≤ n := by
      by_contra hlt
      exact hstar (small_n_is_star hn (by omega) D hW hD)
    by_cases htr : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z
    · exact transitive_tournament_embeds hn D hW hD G hV hG htr
    · by_cases hcut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w
      · exact h1 n hn4 D hW hD hnp hstar G hV hG htr hcut
      · refine h2 n hn4 D hW hD hnp hstar G hV hG htr (fun S hS hSc => ?_)
        by_contra hno
        push Not at hno
        apply hcut
        refine ⟨S, hS, hSc, fun u hu w hw => ?_⟩
        have hne : u ≠ w := fun h => (Finset.mem_compl.mp hw) (h ▸ hu)
        exact (hG.2 u w hne).mpr (hno u hu w hw)

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3_H2_R1
