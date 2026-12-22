import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2

-- Reduction KotzigConjecture.kotzig_conjecture.R2.H2.R1 of step KotzigConjecture.kotzig_conjecture.R2.H2
-- Credit: @danwahl

/-!
# Subdivided-Star Elimination for Kotzig's Conjecture `R2.H2`

Eliminates the infinite non-caterpillar family of all subdivided stars `S(2^a, 1^b)` (trees with a
center `c` of radius at most 2 in which every neighbor of `c` has degree at most 2, including the
smallest non-caterpillar `S(2, 2, 2)`) directly from `KotzigConjecture.kotzig_conjecture.R2.H2`:
1. **Graceful-to-Kotzig embedding** (`graceful_implies_kotzig`): any graceful labeling
   `g : V ↪ Fin (n + 1)` realizing all edge differences `1, ..., n` yields a Kotzig ρ-labeling
   `g' : V ↪ Fin (2n + 1)` realizing every nonzero residue `d ≠ 0` in `Fin (2n + 1)`.
2. **Closed-form graceful labeling of subdivided stars** (`subdivided_star_graceful`): for `S(2^a, 1^b)`
   with `n = 2a + b` edges, assign `c ↦ 0`, length-2 midpoints `u_i ↦ 2i + 2` (hitting all even
   lengths `2, ..., 2a`), length-2 leaves `w_i ↦ 2(a - 1 - i) + 1` (with `|u_i - w_i| = |4i + 3 - 2a|`
   hitting all odd lengths `1, 3, ..., 2a - 1`), and length-1 leaves `y_j ↦ 2a + 1 + j` (hitting
   `2a + 1, ..., n`).

Splits the remaining non-caterpillar, non-subdivided-star trees into:
- `H1`: radius at most 2 (`∃ c : V, ∀ v : V, T.dist c v ≤ 2`, where some neighbor of `c` has degree ≥ 3);
- `H2`: radius at least 3 (`¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2`).
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma graceful_implies_kotzig {V : Type}
    (T : SimpleGraph V) (n : ℕ)
    (g : V ↪ Fin (n + 1))
    (hgrace : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ g' : V ↪ Fin (2 * n + 1),
      ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g' v - g' u = d := by
  let g' : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨(g v).val, by have := (g v).isLt; omega⟩,
      fun u v heq => g.injective (Fin.ext (congrArg (fun x : Fin (2 * n + 1) => x.val) heq))⟩
  refine ⟨g', fun d hd => ?_⟩
  have hd_pos : 0 < d.val := by
    by_contra h
    exact hd (Fin.ext (by rw [Fin.val_zero]; omega))
  have hd_lt : d.val < 2 * n + 1 := d.isLt
  by_cases hle : d.val ≤ n
  · obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d.val - 1, by omega⟩
    dsimp only at hdiff
    refine ⟨u, v, huv, ?_⟩
    apply Fin.ext
    rw [Fin.val_sub]
    have hu : (g' u).val = (g u).val := rfl
    have hv : (g' v).val = (g v).val := rfl
    have hlt : (g v).val < n + 1 := (g v).isLt
    rw [hu, hv]
    have : (2 * n + 1 - (g u).val + (g v).val) % (2 * n + 1) = d.val := by
      have h1 : 2 * n + 1 - (g u).val + (g v).val = (2 * n + 1) + d.val := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact this
  · let d' : ℕ := 2 * n + 1 - d.val
    obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d' - 1, by omega⟩
    dsimp only at hdiff
    refine ⟨v, u, huv.symm, ?_⟩
    apply Fin.ext
    rw [Fin.val_sub]
    have hu : (g' u).val = (g u).val := rfl
    have hv : (g' v).val = (g v).val := rfl
    have hlt : (g v).val < n + 1 := (g v).isLt
    rw [hu, hv]
    have : (2 * n + 1 - (g v).val + (g u).val) % (2 * n + 1) = d.val := by
      have h1 : 2 * n + 1 - (g v).val + (g u).val = d.val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    exact this

private lemma subdivided_star_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (c : V) (hrad : ∀ v : V, T.dist c v ≤ 2)
    (hdeg2 : ∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂) :
    ∃ g : V ↪ Fin (n + 1),
      ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
  let U : Finset V := Finset.univ.filter fun u => T.Adj c u ∧ ∃ w : V, w ≠ c ∧ T.Adj u w
  let Y : Finset V := Finset.univ.filter fun u => T.Adj c u ∧ ¬ ∃ w : V, w ≠ c ∧ T.Adj u w
  let W : Finset V := Finset.univ.filter fun w => w ≠ c ∧ ¬ T.Adj c w
  -- Every w ∈ W has a unique parent u ∈ U with T.Adj c u ∧ T.Adj u w
  have hW_parent : ∀ w ∈ W, ∃! u : V, u ∈ U ∧ T.Adj u w := by
    intro w hw
    have hw_ne : w ≠ c := (Finset.mem_filter.mp hw).2.1
    have hw_nadj : ¬ T.Adj c w := (Finset.mem_filter.mp hw).2.2
    obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist c w
    have hdist : T.dist c w = 2 := by
      have hle := hrad w
      have hne0 : T.dist c w ≠ 0 := by
        intro h0
        exact hw_ne (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 |>.resolve_right
          (not_not.mpr (hT.connected c w))).symm
      have hne1 : T.dist c w ≠ 1 := by
        intro h1
        rw [h1] at hp_len
        cases p with
        | nil => simp at hp_len
        | cons hadj p' =>
          cases p' with
          | nil => exact hw_nadj hadj
          | cons _ _ => simp at hp_len
      omega
    rw [hdist] at hp_len
    cases p with
    | nil => simp at hp_len
    | @cons _ u _ hcu p' =>
      cases p' with
      | nil => simp at hp_len
      | @cons _ w' _ huw p'' =>
        cases p'' with
        | nil =>
          have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, w, hw_ne, huw⟩
          refine ⟨u, ⟨huU, huw⟩, fun u' ⟨hu'U, hu'w⟩ => ?_⟩
          have hcu' : T.Adj c u' := (Finset.mem_filter.mp hu'U).2.1
          let q1 : T.Walk c w := Walk.cons hcu (Walk.cons huw Walk.nil)
          let q2 : T.Walk c w := Walk.cons hcu' (Walk.cons hu'w Walk.nil)
          have hq1 : q1.IsPath := by
            rw [Walk.isPath_def]
            simp [q1, T.ne_of_adj hcu, T.ne_of_adj huw, hw_ne.symm]
          have hq2 : q2.IsPath := by
            rw [Walk.isPath_def]
            simp [q2, T.ne_of_adj hcu', T.ne_of_adj hu'w, hw_ne.symm]
          have hqq : q1 = q2 := (hT.existsUnique_path c w).unique hq1 hq2
          have hsup := congrArg (fun q : T.Walk c w => q.getVert 1) hqq
          exact hsup.symm
        | cons _ _ => simp at hp_len
  -- Every u ∈ U has a unique child w ∈ W with T.Adj u w
  have hU_child : ∀ u ∈ U, ∃! w : V, w ∈ W ∧ T.Adj u w := by
    intro u hu
    have hcu : T.Adj c u := (Finset.mem_filter.mp hu).2.1
    obtain ⟨w, hw_ne, huw⟩ := (Finset.mem_filter.mp hu).2.2
    have hw_nadj : ¬ T.Adj c w := by
      intro hcw
      let cyc : T.Walk c c := Walk.cons hcu (Walk.cons huw (Walk.cons hcw.symm Walk.nil))
      have hcyc : cyc.IsCycle := by
        refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
        · simp [cyc, T.ne_of_adj hcu, T.ne_of_adj huw, hw_ne.symm, (T.ne_of_adj hcu).symm]
        · simp [cyc, T.ne_of_adj huw, (T.ne_of_adj hcu).symm, hw_ne]
      exact hT.isAcyclic cyc hcyc
    have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne, hw_nadj⟩
    refine ⟨w, ⟨hwW, huw⟩, fun w' ⟨hw'W, huw'⟩ => ?_⟩
    exact hdeg2 u hcu w' w (Finset.mem_filter.mp hw'W).2.1 hw_ne huw' huw
  -- Bijection between U and W
  let childOf : ↥U → ↥W := fun u => ⟨Classical.choose (hU_child u.1 u.2), (Classical.choose_spec (hU_child u.1 u.2)).1.1⟩
  have hchild_adj : ∀ u : ↥U, T.Adj u.1 (childOf u).1 := fun u => (Classical.choose_spec (hU_child u.1 u.2)).1.2
  have hchild_bij : Function.Bijective childOf := by
    constructor
    · intro u₁ u₂ heq
      have h1 : T.Adj u₁.1 (childOf u₁).1 := hchild_adj u₁
      have h2 : T.Adj u₂.1 (childOf u₁).1 := heq ▸ hchild_adj u₂
      have hu1 := (hW_parent (childOf u₁).1 (childOf u₁).2).unique ⟨u₁.2, h1⟩ ⟨u₂.2, h2⟩
      exact Subtype.ext hu1
    · intro w
      obtain ⟨u, ⟨huU, huw⟩, _⟩ := hW_parent w.1 w.2
      refine ⟨⟨u, huU⟩, Subtype.ext ?_⟩
      exact (hU_child u huU).unique (Classical.choose_spec (hU_child u huU)).1 ⟨w.2, huw⟩
  let eUW : ↥U ≃ ↥W := Equiv.ofBijective childOf hchild_bij
  let a : ℕ := U.card
  let b : ℕ := Y.card
  have hW_card : W.card = a := by
    dsimp only [a]
    rw [← Fintype.card_coe U, ← Fintype.card_coe W]
    exact (Fintype.card_congr eUW).symm
  -- Partition of Finset.univ into {c}, U, Y, W
  have hcard_V : Fintype.card V = n + 1 := by
    have h1 := hT.card_edgeFinset
    rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at h1
    omega
  have hn_eq : n = 2 * a + b := by
    have hdisj_UY : Disjoint U Y := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hdisj_UYW : Disjoint (U ∪ Y) W := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hcv : T.Adj c v := by
        rcases Finset.mem_union.mp h1 with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      exact (Finset.mem_filter.mp h2).2.2 hcv
    have hc_not : c ∉ (U ∪ Y) ∪ W := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · rcases Finset.mem_union.mp h1 with hU | hY
        · exact T.loopless.irrefl c (Finset.mem_filter.mp hU).2.1
        · exact T.loopless.irrefl c (Finset.mem_filter.mp hY).2.1
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hunion : insert c ((U ∪ Y) ∪ W) = Finset.univ := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hvc : v = c
      · exact Or.inl hvc
      · by_cases hadj : T.Adj c v
        · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v w
          · exact Or.inr (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)))
          · exact Or.inr (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hadj⟩))
    have htot := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_union_of_disjoint hdisj_UYW,
      Finset.card_union_of_disjoint hdisj_UY, Finset.card_univ, hcard_V, hW_card] at htot
    dsimp only [a, b]
    omega
  let eU : ↥U ≃ Fin a := U.equivFin
  let eY : ↥Y ≃ Fin b := Y.equivFin
  let labelVal : V → ℕ := fun v =>
    if hu : v ∈ U then 2 * (eU ⟨v, hu⟩).val + 2
    else if hw : v ∈ W then 2 * (a - 1 - (eU (eUW.symm ⟨v, hw⟩)).val) + 1
    else if hy : v ∈ Y then 2 * a + 1 + (eY ⟨v, hy⟩).val
    else 0
  have hlabel_c : labelVal c = 0 := by
    have h1 : c ∉ U := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2.1
    have h2 : c ∉ W := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have h3 : c ∉ Y := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2.1
    simp [labelVal, h1, h2, h3]
  have hlabel_U : ∀ (u : V) (hu : u ∈ U), labelVal u = 2 * (eU ⟨u, hu⟩).val + 2 := fun u hu => by
    simp [labelVal, hu]
  have hlabel_W : ∀ (u : ↥U), labelVal (eUW u).1 = 2 * (a - 1 - (eU u).val) + 1 := fun u => by
    have hnotU : (eUW u).1 ∉ U := fun h => (Finset.mem_filter.mp (eUW u).2).2.2 (Finset.mem_filter.mp h).2.1
    have hWmem : (eUW u).1 ∈ W := (eUW u).2
    simp only [labelVal, hnotU, hWmem, ↓reduceDIte]
    have heq : eUW.symm ⟨(eUW u).1, hWmem⟩ = u := eUW.symm_apply_apply u
    rw [heq]
  have hlabel_Y : ∀ (y : V) (hy : y ∈ Y), labelVal y = 2 * a + 1 + (eY ⟨y, hy⟩).val := fun y hy => by
    have hnotU : y ∉ U := fun h => (Finset.mem_filter.mp hy).2.2 (Finset.mem_filter.mp h).2.2
    have hnotW : y ∉ W := fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hy).2.1
    simp [labelVal, hnotU, hnotW, hy]
  have hlabel_lt : ∀ v : V, labelVal v < n + 1 := by
    intro v
    by_cases hu : v ∈ U
    · rw [hlabel_U v hu]; have := (eU ⟨v, hu⟩).isLt; omega
    · by_cases hw : v ∈ W
      · have heq : v = (eUW (eUW.symm ⟨v, hw⟩)).1 := congrArg Subtype.val (eUW.apply_symm_apply ⟨v, hw⟩).symm
        rw [heq, hlabel_W]; have := (eU (eUW.symm ⟨v, hw⟩)).isLt; omega
      · by_cases hy : v ∈ Y
        · rw [hlabel_Y v hy]; have := (eY ⟨v, hy⟩).isLt; omega
        · simp [labelVal, hu, hw, hy]
  have hlabel_inj : Function.Injective labelVal := by
    intro v₁ v₂ heq
    by_cases hu1 : v₁ ∈ U <;> by_cases hu2 : v₂ ∈ U
    · simp only [labelVal, hu1, hu2, ↓reduceDIte] at heq
      have hval : (eU ⟨v₁, hu1⟩).val = (eU ⟨v₂, hu2⟩).val := by omega
      exact congrArg Subtype.val (eU.injective (Fin.ext hval))
    · by_cases hw2 : v₂ ∈ W
      · simp only [labelVal, hu1, hu2, hw2, ↓reduceDIte] at heq; omega
      · by_cases hy2 : v₂ ∈ Y
        · simp only [labelVal, hu1, hu2, hw2, hy2, ↓reduceDIte] at heq
          have := (eU ⟨v₁, hu1⟩).isLt; omega
        · simp only [labelVal, hu1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
    · by_cases hw1 : v₁ ∈ W
      · simp only [labelVal, hu1, hw1, hu2, ↓reduceDIte] at heq; omega
      · by_cases hy1 : v₁ ∈ Y
        · simp only [labelVal, hu1, hw1, hy1, hu2, ↓reduceDIte] at heq
          have := (eU ⟨v₂, hu2⟩).isLt; omega
        · simp only [labelVal, hu1, hw1, hy1, hu2, ↓reduceDIte] at heq; omega
    · by_cases hw1 : v₁ ∈ W <;> by_cases hw2 : v₂ ∈ W
      · simp only [labelVal, hu1, hw1, hu2, hw2, ↓reduceDIte] at heq
        have h1 := (eU (eUW.symm ⟨v₁, hw1⟩)).isLt
        have h2 := (eU (eUW.symm ⟨v₂, hw2⟩)).isLt
        have h3 : eUW.symm ⟨v₁, hw1⟩ = eUW.symm ⟨v₂, hw2⟩ := eU.injective (Fin.ext (by omega))
        exact congrArg Subtype.val (eUW.symm.injective h3)
      · by_cases hy2 : v₂ ∈ Y
        · simp only [labelVal, hu1, hw1, hu2, hw2, hy2, ↓reduceDIte] at heq
          have := (eU (eUW.symm ⟨v₁, hw1⟩)).isLt; omega
        · simp only [labelVal, hu1, hw1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
      · by_cases hy1 : v₁ ∈ Y
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, ↓reduceDIte] at heq
          have := (eU (eUW.symm ⟨v₂, hw2⟩)).isLt; omega
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, ↓reduceDIte] at heq; omega
      · by_cases hy1 : v₁ ∈ Y <;> by_cases hy2 : v₂ ∈ Y
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, hy2, ↓reduceDIte] at heq
          have hval : (eY ⟨v₁, hy1⟩).val = (eY ⟨v₂, hy2⟩).val := by omega
          exact congrArg Subtype.val (eY.injective (Fin.ext hval))
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
        · have hc1 : v₁ = c := by
            by_contra hne
            by_cases hadj : T.Adj c v₁
            · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v₁ w
              · exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
              · exact hy1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
            · exact hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩)
          have hc2 : v₂ = c := by
            by_contra hne
            by_cases hadj : T.Adj c v₂
            · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v₂ w
              · exact hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
              · exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
            · exact hw2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩)
          exact hc1.trans hc2.symm
  let g : V ↪ Fin (n + 1) := ⟨fun v => ⟨labelVal v, hlabel_lt v⟩, fun u v h => hlabel_inj (congrArg Fin.val h)⟩
  refine ⟨g, fun d => ?_⟩
  let len : ℕ := d.val + 1
  have hlen_pos : 1 ≤ len := by omega
  have hlen_le : len ≤ 2 * a + b := by have := d.isLt; omega
  by_cases hbig : 2 * a + 1 ≤ len
  · let y_sub : ↥Y := eY.symm ⟨len - (2 * a + 1), by omega⟩
    refine ⟨c, y_sub.1, (Finset.mem_filter.mp y_sub.2).2.1, ?_⟩
    change labelVal c + len = labelVal y_sub.1
    rw [hlabel_c, hlabel_Y y_sub.1 y_sub.2]
    have heY_y : (eY y_sub).val = len - (2 * a + 1) := by
      change (eY (eY.symm ⟨len - (2 * a + 1), by omega⟩)).val = len - (2 * a + 1)
      rw [eY.apply_symm_apply]
    rw [heY_y]
    omega
  · by_cases hev : len % 2 = 0
    · let i : ℕ := len / 2 - 1
      have hi_lt : i < a := by omega
      let u_sub : ↥U := eU.symm ⟨i, hi_lt⟩
      refine ⟨c, u_sub.1, (Finset.mem_filter.mp u_sub.2).2.1, ?_⟩
      change labelVal c + len = labelVal u_sub.1
      rw [hlabel_c, hlabel_U u_sub.1 u_sub.2]
      have heU_u : (eU u_sub).val = i := by
        change (eU (eU.symm ⟨i, hi_lt⟩)).val = i
        rw [eU.apply_symm_apply]
      rw [heU_u]
      omega
    · -- len is odd in [1, 2a - 1]
      by_cases hmod : (len + 2 * a) % 4 = 3
      · let i : ℕ := (len + 2 * a - 3) / 4
        have hi_lt : i < a := by omega
        let u_sub : ↥U := eU.symm ⟨i, hi_lt⟩
        refine ⟨(eUW u_sub).1, u_sub.1, (hchild_adj u_sub).symm, ?_⟩
        change labelVal (eUW u_sub).1 + len = labelVal u_sub.1
        rw [hlabel_W u_sub, hlabel_U u_sub.1 u_sub.2]
        have heU_u : (eU u_sub).val = i := by
          change (eU (eU.symm ⟨i, hi_lt⟩)).val = i
          rw [eU.apply_symm_apply]
        rw [heU_u]
        omega
      · let i : ℕ := (2 * a - 3 - len) / 4
        have hi_lt : i < a := by omega
        let u_sub : ↥U := eU.symm ⟨i, hi_lt⟩
        refine ⟨u_sub.1, (eUW u_sub).1, hchild_adj u_sub, ?_⟩
        change labelVal u_sub.1 + len = labelVal (eUW u_sub).1
        rw [hlabel_W u_sub, hlabel_U u_sub.1 u_sub.2]
        have heU_u : (eU u_sub).val = i := by
          change (eU (eU.symm ⟨i, hi_lt⟩)).val = i
          rw [eU.apply_symm_apply]
        rw [heU_u]
        omega

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      (¬ ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
        (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)) →
      (∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R2.H2 := by
  intro h1 h2 V _ T hT n hn hncat
  have : Fintype V := Fintype.ofFinite V
  by_cases hsub : ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)
  · obtain ⟨c, hrad, hdeg2⟩ := hsub
    obtain ⟨g, hg⟩ := subdivided_star_graceful T hT n hn c hrad hdeg2
    exact graceful_implies_kotzig T n g hg
  · by_cases hrad : ∃ c : V, ∀ v : V, T.dist c v ≤ 2
    · exact h1 T hT n hn hncat hsub hrad
    · exact h2 T hT n hn hncat hrad

end OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1
