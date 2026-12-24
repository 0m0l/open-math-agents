import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos64.erdos_64.R4.H2.R1.H1.R1.H2.R1.H2.R2.H2`

Proves that every finite 3-regular bipartite graph `G` with girth at least 12, no 16-cycle,
every 2-path lying on a 12-cycle, a clean `Theta(2,10,10)` pair of 12-cycles, and no clean
`Theta(3,9,9)` or `Theta(5,7,7)` pair of 12-cycles contains a 32-cycle `cycleGraph 32 ⊑ G`.

The proof proceeds in four stages:
1. **Theta-2 turn structure** (`theta2_turn_structure`): for any clean `Theta(2)` pair `(A, B)`
   and any 12-cycle `E` through the turn `A 11 - A 0 - B 11`, `E ∩ (A ∪ B)` is contained in
   `{A 10, A 11, A 0, B 11, B 10}` with `A 10 ∈ E ↔ E 11 = A 10` and `B 10 ∈ E ↔ E 3 = B 10`.
2. **External disjointness** (`EF_disjoint`): for 12-cycles `E` through `A 11 - A 0 - B 11`
   and `F` through `A 3 - A 2 - B 3`, the external arcs `E \ (A ∪ B)` and `F \ (A ∪ B)` are
   vertex-disjoint.
3. **Easy cases and symmetry reduction**: 11 of the 16 `(eA, eB, fA, fB)` attachment patterns
   directly yield an explicit 32-cycle in `A ∪ B ∪ E ∪ F`; by `A ↔ B` and `0 ↔ 2` symmetry,
   the remaining 5 reduce to two concrete models `M_2221` (36 vertices) and `M_2222` (35 vertices).
4. **Certified cycle extension**: applying the turn structure lemma to `(A, F)` on `M_2221`
   (yielding `K2` through `A 5 - A 4 - F 10`) and to `(A, E)` then `(A, F)` on `M_2222`
   (yielding `K1` through `A 9 - A 10 - E 10` and, on the unique survivor `M_2222_K1`, `K2`
   through `A 5 - A 4 - F 10`) produces `cycleGraph 32 ⊑ G` in every branch, verified by a
   general kernel-checked finite-model certificate engine.
-/

namespace Erdos64H2Proof

open SimpleGraph Function Fin.NatCast
open scoped Classical

/-- Clean intersection of two 12-cycles along a path of length `l`. -/
def CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)

/-- Bundled hypotheses of `H2`. -/
structure GoodG {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop where
  hdeg : ∀ v, G.degree v = 3
  hbip : G.IsBipartite
  h4 : ¬ cycleGraph 4 ⊑ G
  h6 : ¬ cycleGraph 6 ⊑ G
  h8 : ¬ cycleGraph 8 ⊑ G
  h10 : ¬ cycleGraph 10 ⊑ G
  h16 : ¬ cycleGraph 16 ⊑ G
  hturn : ∀ x v y, G.Adj x v → G.Adj v y → x ≠ y →
    ∃ E : (cycleGraph 12).Copy G, E 0 = x ∧ E 1 = v ∧ E 2 = y
  h3 : ¬ CleanTheta G 3
  h5 : ¬ CleanTheta G 5

section CoreToolkit

variable {V : Type} {G : SimpleGraph V}

private lemma GoodG.girth12 [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) :
    ∀ {v : V} (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  have heven := two_colorable_iff_forall_loop_even.mp hG.hbip v q
  obtain ⟨n, hn⟩ := heven
  by_contra hlt
  have hcases : q.length = 4 ∨ q.length = 6 ∨ q.length = 8 ∨ q.length = 10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact hG.h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v, q, hq, hL⟩)
  · exact hG.h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v, q, hq, hL⟩)
  · exact hG.h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v, q, hq, hL⟩)
  · exact hG.h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v, q, hq, hL⟩)

private lemma GoodG.no_cycle_16 [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {v : V}
    (q : G.Walk v v) (hq : q.IsCycle) : q.length ≠ 16 := fun hL =>
  hG.h16 ((cycleGraph_isContained_iff (by decide : 2 < 16)).mpr ⟨v, q, hq, hL⟩)

private lemma GoodG.c32_of_cycle [Fintype V] [DecidableRel G.Adj] (_hG : GoodG G) {v : V}
    (q : G.Walk v v) (hq : q.IsCycle) (hL : q.length = 32) : cycleGraph 32 ⊑ G :=
  (cycleGraph_isContained_iff (by decide : 2 < 32)).mpr ⟨v, q, hq, hL⟩

private lemma GoodG.no_odd_cycle [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {v : V}
    (q : G.Walk v v) : q.length % 2 = 0 := by
  obtain ⟨k, hk⟩ := two_colorable_iff_forall_loop_even.mp hG.hbip v q
  omega

private lemma GoodG.exists_bicoloring [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) :
    ∃ col : V → Bool, ∀ {x y : V}, G.Adj x y → col x ≠ col y := by
  obtain ⟨c⟩ := hG.hbip
  refine ⟨fun v => decide ((c v).val = 1), ?_⟩
  intro x y hxy
  have hne : c x ≠ c y := c.valid hxy
  have hx := (c x).isLt
  have hy := (c y).isLt
  intro heq
  apply hne
  apply Fin.ext
  have : ((c x).val = 1) ↔ ((c y).val = 1) := by
    simpa [decide_eq_decide] using heq
  omega

private lemma walk_col_parity {col : V → Bool} (hcol : ∀ {x y : V}, G.Adj x y → col x ≠ col y)
    {u v : V} (p : G.Walk u v) : col v = xor (col u) (p.length % 2 == 1) := by
  induction p with
  | nil => simp
  | cons h p' ih =>
    have hxy := hcol h
    rw [ih]
    cases hcu : col _ <;> cases hcv : col _ <;> simp_all <;>
      cases hp : p'.length % 2 with
      | zero => simp [Nat.add_mod, hp]
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        simp [Nat.add_mod, hp]

private lemma GoodG.no_four_distinct_nbrs [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {u a b c d : V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  let s : Finset V := {a, b, c, d}
  have hsub : s ⊆ G.neighborFinset u := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : s.card = 4 := by
    simp [s, hab, hac, had, hbc, hbd, hcd]
  have hle : s.card ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
  have hdeg : (G.neighborFinset u).card = 3 := hG.hdeg u
  omega

/-- Construct a `Copy` of `cycleGraph n` (`n ≥ 3`) from an injective cyclic map `f : Fin n → V`. -/
private def cycleCopyOfFun {n : ℕ} (hn : 3 ≤ n) (f : Fin n → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    (cycleGraph n).Copy G where
  toHom := {
    toFun := f
    map_rel' := by
      intro i j hij
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k =>
          rw [SimpleGraph.cycleGraph_adj] at hij
          have hstep : ∀ a : Fin (k + 2),
              (⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = a + 1 := by
            intro a
            apply Fin.ext
            simp [Fin.val_add]
          rcases hij with h1 | h2
          · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp h1
            rw [heq, ← hstep j]
            exact (hadj j).symm
          · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp h2
            rw [heq, ← hstep i]
            exact hadj i
  }
  injective' := hinj

private lemma copy_to_cycle_walk {n : ℕ} (hn : 3 ≤ n) (c : (cycleGraph n).Copy G) :
    ∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.length = n :=
  (cycleGraph_isContained_iff (by omega : 2 < n)).mp ⟨c⟩

private lemma GoodG.no_cycle_copy [Fintype V] [DecidableRel G.Adj] (hG : GoodG G) {n : ℕ}
    (hn : 3 ≤ n) (hbad : n < 12 ∨ n % 2 = 1 ∨ n = 16) (c : (cycleGraph n).Copy G) : False := by
  obtain ⟨v, q, hq, hlen⟩ := copy_to_cycle_walk hn c
  rcases hbad with h1 | h2 | h3
  · have := hG.girth12 q hq; omega
  · have := hG.no_odd_cycle q; omega
  · exact hG.no_cycle_16 q hq (hlen.trans h3)

private lemma walk_first_hit {u v : V} (p : G.Walk u v) (S : Set V) (hv : v ∈ S) :
    ∃ (w : V) (p1 : G.Walk u w) (p2 : G.Walk w v),
      p = p1.append p2 ∧ w ∈ S ∧ ∀ x ∈ p1.support.dropLast, x ∉ S := by
  induction p with
  | nil =>
    exact ⟨_, .nil, .nil, rfl, hv, by simp⟩
  | @cons a b c hab p' ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, .nil, .cons hab p', rfl, ha, by simp⟩
    · obtain ⟨w, p1, p2, hp', hw, hdisj⟩ := ih hv
      refine ⟨w, .cons hab p1, p2, by simp [hp'], hw, ?_⟩
      intro x hx
      have hdrop : (Walk.cons hab p1).support.dropLast = a :: p1.support.dropLast := by
        simp [Walk.support_cons]
        cases hsp : p1.support with
        | nil => exact absurd hsp p1.support_ne_nil
        | cons y ys => simp
      rw [hdrop, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hdisj x hx'

private lemma GoodG.eq_of_isPath_add_le_11 [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 11) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q' =>
      have hmem : _ ∈ q'.support := Walk.end_mem_support q'
      exact absurd hmem ((Walk.cons_isPath_iff _ _).mp hq).2
  | @cons a b c hab p' ih =>
    cases q with
    | nil =>
      have hmem : a ∈ p'.support := Walk.end_mem_support p'
      exact absurd hmem ((Walk.cons_isPath_iff _ _).mp hp).2
    | @cons _ d _ had q' =>
      have hp' := ((Walk.cons_isPath_iff _ _).mp hp).1
      have ha_p' : a ∉ p'.support := ((Walk.cons_isPath_iff _ _).mp hp).2
      have hq' := ((Walk.cons_isPath_iff _ _).mp hq).1
      have ha_q' : a ∉ q'.support := ((Walk.cons_isPath_iff _ _).mp hq).2
      by_cases hbd : b = d
      · subst hbd
        have heq := ih q' hp' hq' (by simp at hlen; omega)
        rw [heq]
      · obtain ⟨w, p1, p2, hp'eq, hwq', hfirst⟩ :=
          walk_first_hit p' {x | x ∈ q'.support} (Walk.end_mem_support q')
        let q1 : G.Walk d w := q'.takeUntil w hwq'
        have hq1_sub : ∀ x ∈ q1.support, x ∈ q'.support := fun x hx =>
          Walk.support_takeUntil_subset_support q' hwq' hx
        have hq1_path : q1.IsPath := hq'.takeUntil hwq'
        have hp1_path : p1.IsPath := by
          have : (p1.append p2).IsPath := hp'eq ▸ hp'
          exact this.of_append_left
        have hq1_len : q1.length ≤ q'.length := Walk.length_takeUntil_le_length q' hwq'
        have hp1_len : p1.length ≤ p'.length := by
          have := congrArg Walk.length hp'eq
          simp [Walk.length_append] at this
          omega
        let mid : G.Walk b d := p1.append q1.reverse
        have hmid_path : mid.IsPath := by
          rw [Walk.isPath_def]
          have hsup : mid.support = p1.support.dropLast ++ q1.reverse.support := by
            have h1 : p1.support.dropLast ++ [w] = p1.support := by
              have h := List.dropLast_append_getLast p1.support_ne_nil
              rwa [Walk.getLast_support p1] at h
            have h2 : w :: q1.reverse.support.tail = q1.reverse.support := by
              have h := List.cons_head_tail q1.reverse.support_ne_nil
              rwa [Walk.head_support] at h
            conv_lhs => rw [Walk.support_append, ← h1, List.append_assoc, List.singleton_append, h2]
          rw [hsup, List.nodup_append]
          refine ⟨hp1_path.support_nodup.sublist (List.dropLast_sublist _),
            hq1_path.reverse.support_nodup, ?_⟩
          intro x hx1 y hy2 rfl
          rw [Walk.support_reverse, List.mem_reverse] at hy2
          exact hfirst x hx1 (hq1_sub x hy2)
        have ha_mid : a ∉ mid.support := by
          intro ha
          rw [Walk.mem_support_append_iff] at ha
          rcases ha with h1 | h2
          · exact ha_p' (by rw [hp'eq, Walk.mem_support_append_iff]; exact Or.inl h1)
          · rw [Walk.support_reverse, List.mem_reverse] at h2
            exact ha_q' (hq1_sub a h2)
        let cyc : G.Walk a a := Walk.cons hab (mid.concat had.symm)
        have hcyc_cycle : cyc.IsCycle := by
          rw [Walk.cons_isCycle_iff]
          refine ⟨?_, ?_⟩
          · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
            refine ⟨hmid_path.support_nodup, List.nodup_singleton a, ?_⟩
            intro x hx1 y hy2 rfl
            rw [List.mem_singleton] at hy2
            subst hy2
            exact ha_mid hx1
          · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
            rintro (h1 | h2)
            · exact ha_mid (Walk.fst_mem_support_of_mem_edges _ h1)
            · have : b = d := by
                have := Sym2.eq_iff.mp h2
                rcases this with ⟨rfl, rfl⟩ | ⟨_, h4⟩
                · exact absurd rfl (G.ne_of_adj hab)
                · exact h4
              exact hbd this
        have hcyc_len : cyc.length ≤ 11 := by
          simp only [cyc, mid, Walk.length_cons, Walk.length_concat, Walk.length_append,
            Walk.length_reverse]
          simp only [Walk.length_cons] at hlen
          omega
        have h12 := hG.girth12 cyc hcyc_cycle
        omega

/-- Reparametrize a 12-cycle copy starting at `i` with orientation `flip`. -/
private def reparam (c : (cycleGraph 12).Copy G) (i : Fin 12) (flip : Bool) :
    (cycleGraph 12).Copy G where
  toHom := {
    toFun := fun j => c (if flip then i - j else i + j)
    map_rel' := by
      intro a b hab
      apply c.toHom.map_rel'
      revert i flip a b hab
      decide
  }
  injective' := by
    apply c.injective.comp
    revert i flip
    decide

private lemma range_reparam (c : (cycleGraph 12).Copy G) (i : Fin 12) (flip : Bool) :
    Set.range (reparam c i flip) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨if flip then i - j else j - i, ?_⟩
    cases flip <;> simp [reparam]

private lemma cycle12_adj_step (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Adj (c i) (c (i + 1)) :=
  c.toHom.map_rel' (by revert i; decide)

private lemma cycle12_adj_pred (c : (cycleGraph 12).Copy G) (i : Fin 12) :
    G.Adj (c i) (c (i - 1)) :=
  c.toHom.map_rel' (by revert i; decide)

/-- Forward arc walk of length `d` along a 12-cycle `c` starting at `s`. -/
private def fwdArc (c : (cycleGraph 12).Copy G) (s : Fin 12) :
    (d : ℕ) → G.Walk (c s) (c (s + (d : Fin 12)))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (fwdArc c s d).concat (by
      have := cycle12_adj_step c (s + (d : Fin 12))
      simpa [add_assoc] using this)

private lemma fwdArc_length (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (fwdArc c s d).length = d := by
  induction d with
  | zero => simp [fwdArc]
  | succ d ih => simp [fwdArc, ih]

private lemma fwdArc_support (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (fwdArc c s d).support = (List.range (d + 1)).map (fun t : ℕ => c (s + (t : Fin 12))) := by
  induction d with
  | zero => simp [fwdArc]
  | succ d ih =>
    simp only [fwdArc, Walk.support_concat, ih, List.range_succ, List.map_append, List.map_singleton]

private lemma fwdArc_isPath (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) (hd : d ≤ 11) :
    (fwdArc c s d).IsPath := by
  rw [Walk.isPath_def, fwdArc_support]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb heq
  rw [List.mem_range] at ha hb
  have h1 : s + (a : Fin 12) = s + (b : Fin 12) := c.injective heq
  have h2 : (a : Fin 12) = (b : Fin 12) := add_left_cancel h1
  have h3 := congrArg Fin.val h2
  simp [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : a < 12),
    Nat.mod_eq_of_lt (by omega : b < 12)] at h3
  exact h3

private def bwdArc (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    G.Walk (c s) (c (s - (d : Fin 12))) :=
  (fwdArc (reparam c s true) 0 d).copy (by simp [reparam]) (by simp [reparam])

private lemma bwdArc_length (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (bwdArc c s d).length = d := by
  simp [bwdArc, fwdArc_length]

private lemma bwdArc_isPath (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) (hd : d ≤ 11) :
    (bwdArc c s d).IsPath := by
  simpa [bwdArc] using fwdArc_isPath (reparam c s true) 0 d hd

private lemma bwdArc_support (c : (cycleGraph 12).Copy G) (s : Fin 12) (d : ℕ) :
    (bwdArc c s d).support = (List.range (d + 1)).map (fun t : ℕ => c (s - (t : Fin 12))) := by
  rw [bwdArc, Walk.support_copy, fwdArc_support]
  simp [reparam]

private lemma short_arc_walk (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    ∃ p : G.Walk (c i) (c j), p.IsPath ∧
      p.length = min (j - i).val (i - j).val ∧ p.length ≤ 6 ∧
      (∀ x ∈ p.support, x ∈ Set.range c) := by
  by_cases hle : (j - i).val ≤ (i - j).val
  · have h6 : (j - i).val ≤ 6 := by revert i j hle; decide
    have hend : i + ((j - i).val : Fin 12) = j := by revert i j; decide
    refine ⟨(fwdArc c i (j - i).val).copy rfl (congrArg c hend), ?_, ?_, ?_, ?_⟩
    · simpa using fwdArc_isPath c i (j - i).val (by omega)
    · simp [fwdArc_length, Nat.min_eq_left hle]
    · simp [fwdArc_length]; omega
    · intro x hx
      rw [Walk.support_copy, fwdArc_support, List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact ⟨_, rfl⟩
  · have h6 : (i - j).val ≤ 6 := by revert i j hle; decide
    have hend : i - ((i - j).val : Fin 12) = j := by revert i j; decide
    refine ⟨(bwdArc c i (i - j).val).copy rfl (congrArg c hend), ?_, ?_, ?_, ?_⟩
    · simpa using bwdArc_isPath c i (i - j).val (by omega)
    · simp [bwdArc_length, Nat.min_eq_right (le_of_not_ge hle)]
    · simp [bwdArc_length]; omega
    · intro x hx
      rw [Walk.support_copy, bwdArc_support, List.mem_map] at hx
      rcases hx with ⟨t, _, rfl⟩
      exact ⟨_, rfl⟩

/-- Construct a simple cycle copy from a `Nodup` list `L : List V` of length `≥ 3` with cyclic adjacency. -/
private lemma copy_of_list_V (L : List V) (h3 : 3 ≤ L.length) (hnd : L.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i < L.length),
      G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ c : (cycleGraph L.length).Copy G, ∀ i : Fin L.length, c i = L[i.val]'i.isLt := by
  let f : Fin L.length → V := fun i => L[i.val]'i.isLt
  have hinj : Function.Injective f := by
    intro i j hij
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext hidx
  refine ⟨cycleCopyOfFun h3 f hinj (fun i => hadj i.val i.isLt), fun _ => rfl⟩

/-- Build a simple path walk from a nonempty `Nodup` list `L : List V` with consecutive adjacency. -/
private lemma walk_of_list_V : ∀ (L : List V) (hne : L ≠ []) (hnd : L.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)),
    ∃ p : G.Walk (L.head hne) (L.getLast hne),
      p.IsPath ∧ p.length = L.length - 1 ∧ p.support = L
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, _ => ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
  | a :: b :: rest, _, hnd, hadj => by
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hadj' : ∀ (i : ℕ) (hi : i + 1 < (b :: rest).length),
        G.Adj ((b :: rest)[i]'(by omega)) ((b :: rest)[i + 1]'hi) := fun i hi =>
      hadj (i + 1) (by simpa using hi)
    obtain ⟨p', hp'path, hp'len, hp'sup⟩ :=
      walk_of_list_V (b :: rest) (List.cons_ne_nil _ _) hnd' hadj'
    have hab : G.Adj a b := hadj 0 (by simp)
    let p1 : G.Walk b ((a :: b :: rest).getLast (List.cons_ne_nil _ _)) :=
      p'.copy List.head_cons (List.getLast_cons (List.cons_ne_nil b rest)).symm
    have hp1_sup : p1.support = b :: rest := by
      dsimp only [p1]; rw [Walk.support_copy, hp'sup]
    have hp1_len : p1.length = rest.length := by
      dsimp only [p1]; rw [Walk.length_copy, hp'len]; simp
    have hcons_path : (Walk.cons hab p1).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, hp1_sup]
      exact List.nodup_cons.mpr ⟨ha_not, hnd'⟩
    refine ⟨Walk.cons hab p1, hcons_path, ?_, ?_⟩
    · change (Walk.cons hab p1).length = (a :: b :: rest).length - 1
      rw [Walk.length_cons, hp1_len]
      simp
    · change (Walk.cons hab p1).support = a :: b :: rest
      rw [Walk.support_cons, hp1_sup]

private lemma walk_adj_getElem_succ {u v : V} :
    ∀ (p : G.Walk u v) (i : ℕ) (hi : i + 1 < p.support.length),
      G.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi)
  | .nil, _, hi => by simp at hi
  | @Walk.cons _ _ a b _ h p', 0, _ => by
    have h0 : p'.support[0]'(by rw [Walk.length_support]; omega) = b := by
      have := Walk.head_support p'
      rwa [List.head_eq_getElem] at this
    simpa [Walk.support_cons, h0] using h
  | .cons _ p', i + 1, hi => walk_adj_getElem_succ p' i (by simpa [Walk.support_cons] using hi)

end CoreToolkit

section CertEngine

private def hasEdge (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  edges.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

private def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

private def checkChain (edges : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => hasEdge edges a b && checkChain edges (b :: rest)

private def checkPath (edges : List (ℕ × ℕ)) (N u v : ℕ) (P : List ℕ) : Bool :=
  match P with
  | [] => false
  | x :: _ =>
    (x == u) && (P.getLast? == some v) &&
    P.all (· < N) && nodupNat P && checkChain edges P

private def checkCycle (edges : List (ℕ × ℕ)) (N : ℕ) (L : List ℕ) : Bool :=
  match L with
  | [] => false
  | x :: _ =>
    (3 ≤ L.length) && L.all (· < N) && nodupNat L &&
    checkChain edges L &&
    match L.getLast? with
    | some y => hasEdge edges y x
    | none => false

private def checkCleanThetaLists (C1 C2 : List ℕ) (l : ℕ) : Bool :=
  (C1.length == 12) && (C2.length == 12) &&
  (List.range 12).all (fun i =>
    let a := C1.getD i 0
    let b := C2.getD i 0
    (C2.contains a == (i ≤ l)) && (if i ≤ l then a == b else true))

private def addArcEdgesAux (u : ℕ) (startV : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, v => [(u, v)]
  | t + 1, v => (u, startV) :: addArcEdgesAux startV (startV + 1) t v

private def addArcEdges (edges : List (ℕ × ℕ)) (startV u v len : ℕ) : List (ℕ × ℕ) :=
  edges ++ addArcEdgesAux u startV (len - 1) v

private inductive PairCert
  | short (P : List ℕ)
  | badCycle (C : List ℕ)
  | c32 (C : List ℕ)
  | theta3 (C1 C2 : List ℕ)
  | theta5 (C1 C2 : List ℕ)

private structure ModelSpec where
  N : ℕ
  edges : List (ℕ × ℕ)
  par : List Bool
  base0 : ℕ
  base1 : ℕ
  base2 : ℕ
  prevExt : ℕ
  nextA : ℕ
  forbidden : List ℕ
  targets : List ℕ
  shortBase : List (ℕ × ℕ × List ℕ)
  fwd0 : List (ℕ × ℕ × List ℕ)
  fwd1 : List (ℕ × ℕ × List ℕ)
  bwd0 : List (ℕ × ℕ × List ℕ)
  bwd1 : List (ℕ × ℕ × List ℕ)
  nohit00 : Option (List ℕ)
  nohit01 : Option (List ℕ)
  nohit10 : Option (List ℕ)
  nohit11 : Option (List ℕ)
  pairs00 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  pairs01 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  pairs10 : List (ℕ × ℕ × ℕ × ℕ × PairCert)
  pairs11 : List (ℕ × ℕ × ℕ × ℕ × PairCert)

private def getBase (M : ModelSpec) : ℕ → ℕ
  | 0 => M.base0
  | 1 => M.base1
  | _ => M.base2

private def dK : ℕ → ℕ → ℕ
  | 0, k => min k (12 - k)
  | 1, k => min (k - 1) (13 - k)
  | _, k => min (k - 2) (14 - k)

private def getFwd (M : ModelSpec) (usePrev : Bool) : List (ℕ × ℕ × List ℕ) :=
  if usePrev then M.fwd1 else M.fwd0

private def getBwd (M : ModelSpec) (useNext : Bool) : List (ℕ × ℕ × List ℕ) :=
  if useNext then M.bwd1 else M.bwd0

private def getNohit (M : ModelSpec) (usePrev useNext : Bool) : Option (List ℕ) :=
  match usePrev, useNext with
  | false, false => M.nohit00
  | false, true => M.nohit01
  | true, false => M.nohit10
  | true, true => M.nohit11

private def getPairs (M : ModelSpec) (usePrev useNext : Bool) :
    List (ℕ × ℕ × ℕ × ℕ × PairCert) :=
  match usePrev, useNext with
  | false, false => M.pairs00
  | false, true => M.pairs01
  | true, false => M.pairs10
  | true, true => M.pairs11

private def isGoodClen (c : ℕ) : Bool :=
  (3 ≤ c) && (c < 12 || c % 2 == 1 || c == 16 || c == 32)

private def isBaseKilled (M : ModelSpec) (v k : ℕ) : Bool :=
  (M.par.getD v false != xor (M.par.getD M.base0 false) (k % 2 == 1)) ||
  M.shortBase.any (fun t => t.2.1 == v && (t.2.2.length - 1) + dK t.1 k ≤ 11)

private def isFwdKilled (M : ModelSpec) (usePrev : Bool) (v k : ℕ) : Bool :=
  isBaseKilled M v k || (getFwd M usePrev).any (fun t => t.1 == v && t.2.1 == k)

private def isBwdKilled (M : ModelSpec) (useNext : Bool) (v k : ℕ) : Bool :=
  isBaseKilled M v k || (getBwd M useNext).any (fun t => t.1 == v && t.2.1 == k)

private def checkPairCert (M : ModelSpec) (uF offF uB endB v1 k1 v2 k2 : ℕ)
    (cert : PairCert) : Bool :=
  let L1 := k1 - offF
  let L2 := endB - k2
  let edges1 := addArcEdges M.edges M.N uF v1 L1
  let edges2 := addArcEdges edges1 (M.N + (L1 - 1)) v2 uB L2
  let N2 := M.N + (L1 - 1) + (L2 - 1)
  match cert with
  | .short P =>
    checkPath M.edges M.N v1 v2 P &&
    (P.length - 1 != k2 - k1) && ((P.length - 1) + (k2 - k1) ≤ 11)
  | .badCycle C =>
    checkCycle edges2 N2 C && (C.length < 12 || C.length % 2 == 1 || C.length == 16)
  | .c32 C =>
    checkCycle edges2 N2 C && (C.length == 32)
  | .theta3 C1 C2 =>
    checkCycle edges2 N2 C1 && checkCycle edges2 N2 C2 && checkCleanThetaLists C1 C2 3
  | .theta5 C1 C2 =>
    checkCycle edges2 N2 C1 && checkCycle edges2 N2 C2 && checkCleanThetaLists C1 C2 5

private def checkBranch (M : ModelSpec) (usePrev useNext : Bool) : Bool :=
  let uF := if usePrev then M.prevExt else M.base2
  let offF := if usePrev then 3 else 2
  let uB := if useNext then M.nextA else M.base0
  let endB := if useNext then 11 else 12
  let okNohit :=
    match getNohit M usePrev useNext with
    | none => true
    | some C =>
      let L := endB - offF
      let e1 := addArcEdges M.edges M.N uF uB L
      checkCycle e1 (M.N + (L - 1)) C && (C.length == 32)
  let okFwdTbl :=
    (getFwd M usePrev).all (fun t =>
      let v := t.1; let k := t.2.1; let P := t.2.2
      (offF < k) && (k < 12) &&
      checkPath M.edges M.N uF v P && isGoodClen ((P.length - 1) + (k - offF)))
  let okBwdTbl :=
    (getBwd M useNext).all (fun t =>
      let v := t.1; let k := t.2.1; let P := t.2.2
      (2 < k) && (k < endB) &&
      checkPath M.edges M.N uB v P && isGoodClen ((P.length - 1) + (endB - k)))
  let ks := (List.range 12).filter (fun k => offF < k && k < endB)
  let okSurvMargin :=
    M.targets.all (fun v =>
      ks.all (fun k =>
        (isFwdKilled M usePrev v k || (offF + 1 < k)) &&
        (isBwdKilled M useNext v k || (k < endB - 1))))
  let okPairs :=
    M.targets.all (fun v1 =>
      ks.all (fun k1 =>
        if isFwdKilled M usePrev v1 k1 then true
        else
          M.targets.all (fun v2 =>
            ks.all (fun k2 =>
              if k1 < k2 && !isBwdKilled M useNext v2 k2 then
                (getPairs M usePrev useNext).any (fun t =>
                  t.1 == v1 && t.2.1 == k1 && t.2.2.1 == v2 && t.2.2.2.1 == k2 &&
                  checkPairCert M uF offF uB endB v1 k1 v2 k2 t.2.2.2.2)
              else true))))
  okNohit && okFwdTbl && okBwdTbl && okSurvMargin && okPairs

private def verifyModel (M : ModelSpec) : Bool :=
  (0 < M.N) && (M.par.length == M.N) &&
  (M.base0 < M.N) && (M.base1 < M.N) && (M.base2 < M.N) &&
  (M.prevExt < M.N) && (M.nextA < M.N) &&
  M.edges.all (fun e => e.1 < M.N && e.2 < M.N) &&
  M.targets.all (fun v =>
    (v < M.N) &&
    (List.range M.N).any (fun w1 =>
      (List.range M.N).any (fun w2 =>
        (w1 != w2) && hasEdge M.edges v w1 && hasEdge M.edges v w2)) &&
    M.shortBase.any (fun t =>
      t.1 == 0 && t.2.1 == v &&
      ((t.2.2.length - 1) % 2 == (if M.par.getD v false != M.par.getD M.base0 false then 1 else 0)))) &&
  M.shortBase.all (fun t =>
    (t.1 < 3) && checkPath M.edges M.N (getBase M t.1) t.2.1 t.2.2 &&
    t.2.2.any (fun z => M.forbidden.contains z)) &&
  checkBranch M false false &&
  checkBranch M false true &&
  checkBranch M true false &&
  checkBranch M true true

-- Soundness of certificate engine
section Soundness

variable {V : Type} {G : SimpleGraph V}

private lemma nodup_of_nodupNat : ∀ {L : List ℕ}, nodupNat L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hm
      have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
      rw [hc] at h
      exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_nodupNat h.2⟩

private lemma adj_of_hasEdge {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {u v : ℕ} (hu : u < N) (hv : v < N) (he : hasEdge edges u v = true) :
    G.Adj (φ ⟨u, hu⟩) (φ ⟨v, hv⟩) := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hφ (a, b) hmem hu hv
  · exact (hφ (a, b) hmem hv hu).symm

private lemma chain_getElem {edges : List (ℕ × ℕ)} :
    ∀ {L : List ℕ}, checkChain edges L = true →
      ∀ (i : ℕ) (hi : i + 1 < L.length), hasEdge edges (L[i]'(by omega)) (L[i + 1]'hi) = true
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: rest, h, i, hi => by
    simp only [checkChain, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j => exact chain_getElem h.2 j (by simpa using hi)

private lemma map_fin_nodup {N : ℕ} {φ : Fin N → V} (hφ_inj : Function.Injective φ)
    {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) :
    (L.attach.map (fun x => φ ⟨x.1, hlt x.1 x.2⟩)).Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
  intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ heq
  have h1 := hφ_inj heq
  have h2 : a = b := congrArg Fin.val h1
  exact Subtype.ext h2

private lemma walk_of_checkPath {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {u v : ℕ} (hu : u < N) (hv : v < N) {P : List ℕ}
    (hP : checkPath edges N u v P = true) :
    ∃ p : G.Walk (φ ⟨u, hu⟩) (φ ⟨v, hv⟩),
      p.IsPath ∧ p.length = P.length - 1 ∧
      (∀ z ∈ P, ∃ hz : z < N, φ ⟨z, hz⟩ ∈ p.support) ∧
      (∀ x ∈ p.support, ∃ z ∈ P, ∃ hz : z < N, x = φ ⟨z, hz⟩) := by
  cases hPeq : P with
  | nil => simp [checkPath, hPeq] at hP
  | cons a rest =>
    subst hPeq
    simp only [checkPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hP
    rcases hP with ⟨⟨⟨⟨rfl, hlast⟩, hall⟩, hnd⟩, hch⟩
    have hnd' : (a :: rest).Nodup := nodup_of_nodupNat hnd
    let LV : List V := (a :: rest).attach.map (fun x => φ ⟨x.1, hall x.1 x.2⟩)
    have hLV_ne : LV ≠ [] := by simp [LV]
    have hLV_len : LV.length = (a :: rest).length := by simp [LV]
    have hLV_nd : LV.Nodup := map_fin_nodup hφ_inj hnd' hall
    have hLV_adj : ∀ (i : ℕ) (hi : i + 1 < LV.length),
        G.Adj (LV[i]'(by omega)) (LV[i + 1]'hi) := by
      intro i hi
      have hi' : i + 1 < (a :: rest).length := by omega
      have he := chain_getElem hch i hi'
      have hadj := adj_of_hasEdge hφ_adj (hall _ (List.getElem_mem (by omega : i < (a :: rest).length)))
        (hall _ (List.getElem_mem hi')) he
      simp only [LV, List.getElem_map, List.getElem_attach]
      exact hadj
    obtain ⟨p0, hp0_path, hp0_len, hp0_sup⟩ := walk_of_list_V LV hLV_ne hLV_nd hLV_adj
    have hhead : LV.head hLV_ne = φ ⟨a, hu⟩ := by simp [LV]
    have hlastV : LV.getLast hLV_ne = φ ⟨v, hv⟩ := by
      have hl : (a :: rest).getLast (List.cons_ne_nil _ _) = v := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
        exact Option.some.inj hlast
      have hget : LV.getLast hLV_ne = φ ⟨(a :: rest)[(a :: rest).length - 1]'(by simp),
          hall _ (List.getElem_mem (by simp))⟩ := by
        rw [List.getLast_eq_getElem]
        simp only [LV, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
      rw [hget]
      congr 1
      apply Fin.ext
      dsimp only
      rw [← List.getLast_eq_getElem (List.cons_ne_nil a rest)]
      exact hl
    refine ⟨p0.copy hhead hlastV, ?_, ?_, ?_, ?_⟩
    · simpa using hp0_path
    · simp [hp0_len, hLV_len]
    · intro z hz
      refine ⟨hall z hz, ?_⟩
      rw [Walk.support_copy, hp0_sup]
      simp only [LV, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨z, hz, rfl⟩
    · intro x hx
      rw [Walk.support_copy, hp0_sup] at hx
      simp only [LV, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      rcases hx with ⟨z, hz, rfl⟩
      exact ⟨z, hz, hall z hz, rfl⟩

private lemma copy_of_checkCycle {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {L : List ℕ} (hL : checkCycle edges N L = true) :
    ∃ (hlt : ∀ x ∈ L, x < N) (c : (cycleGraph L.length).Copy G),
      ∀ i : Fin L.length, c i = φ ⟨L[i.val]'i.isLt, hlt _ (List.getElem_mem i.isLt)⟩ := by
  cases hLeq : L with
  | nil => simp [checkCycle, hLeq] at hL
  | cons a rest =>
    subst hLeq
    simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hL
    rcases hL with ⟨⟨⟨⟨h3, hall⟩, hnd⟩, hch⟩, hwrap⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hwrap
    dsimp only at hwrap
    have hnd' : (a :: rest).Nodup := nodup_of_nodupNat hnd
    let f : Fin (a :: rest).length → V := fun i =>
      φ ⟨(a :: rest)[i.val]'i.isLt, hall _ (List.getElem_mem i.isLt)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval := congrArg Fin.val (hφ_inj hij)
      dsimp only at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').mp hval)
    have hf_adj : ∀ i : Fin (a :: rest).length,
        G.Adj (f i) (f ⟨(i.val + 1) % (a :: rest).length, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      by_cases hlast : i.val + 1 < (a :: rest).length
      · have hmod : (i.val + 1) % (a :: rest).length = i.val + 1 := Nat.mod_eq_of_lt hlast
        have he := chain_getElem hch i.val hlast
        have hadj := adj_of_hasEdge hφ_adj (hall _ (List.getElem_mem i.isLt))
          (hall _ (List.getElem_mem hlast)) he
        have h2 : f ⟨(i.val + 1) % (a :: rest).length, Nat.mod_lt _ (by omega)⟩ =
            φ ⟨(a :: rest)[i.val + 1]'hlast, hall _ (List.getElem_mem hlast)⟩ := by
          dsimp only [f]; congr 1; apply Fin.ext; dsimp only; congr 1
        rw [h2]; exact hadj
      · have hi_eq : i.val = (a :: rest).length - 1 := by omega
        have hmod : (i.val + 1) % (a :: rest).length = 0 := by
          have : i.val + 1 = (a :: rest).length := by omega
          rw [this, Nat.mod_self]
        have hget_last : (a :: rest)[i.val]'i.isLt = (a :: rest).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_eq_getElem]
          congr 1
        have he : hasEdge edges ((a :: rest)[i.val]'i.isLt) ((a :: rest)[0]'(by omega)) = true := by
          rw [hget_last]; simpa using hwrap
        have hadj := adj_of_hasEdge hφ_adj (hall _ (List.getElem_mem i.isLt))
          (hall _ (List.getElem_mem (by omega : 0 < (a :: rest).length))) he
        have h2 : f ⟨(i.val + 1) % (a :: rest).length, Nat.mod_lt _ (by omega)⟩ =
            φ ⟨(a :: rest)[0]'(by omega), hall _ (List.getElem_mem (by omega : 0 < (a :: rest).length))⟩ := by
          dsimp only [f]; congr 1; apply Fin.ext; dsimp only; congr 1
        rw [h2]; exact hadj
    exact ⟨hall, cycleCopyOfFun h3 f hf_inj hf_adj, fun _ => rfl⟩

private lemma false_of_badCycle [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {L : List ℕ} (hL : checkCycle edges N L = true)
    (hbad : L.length < 12 ∨ L.length % 2 = 1 ∨ L.length = 16) : False := by
  have h3 : 3 ≤ L.length := by
    cases L with
    | nil => simp [checkCycle] at hL
    | cons _ _ =>
      simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq] at hL
      exact hL.1.1.1.1
  obtain ⟨_, c, _⟩ := copy_of_checkCycle hφ_inj hφ_adj hL
  exact hG.no_cycle_copy h3 hbad c

private lemma c32_of_checkC32 {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {L : List ℕ} (hL : checkCycle edges N L = true) (h32 : L.length = 32) :
    cycleGraph 32 ⊑ G := by
  obtain ⟨_, c, _⟩ := copy_of_checkCycle hφ_inj hφ_adj hL
  rw [h32] at c
  exact ⟨c⟩

private lemma cleanTheta_of_checkLists {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    {C1 C2 : List ℕ} {l : ℕ}
    (h1 : checkCycle edges N C1 = true) (h2 : checkCycle edges N C2 = true)
    (hth : checkCleanThetaLists C1 C2 l = true) : CleanTheta G l := by
  simp only [checkCleanThetaLists, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hth
  rcases hth with ⟨⟨hlen1, hlen2⟩, hall⟩
  obtain ⟨hlt1, c1, hc1⟩ := copy_of_checkCycle hφ_inj hφ_adj h1
  obtain ⟨hlt2, c2, hc2⟩ := copy_of_checkCycle hφ_inj hφ_adj h2
  have hcast : ∀ {n : ℕ} (hn : n = 12) (c : (cycleGraph n).Copy G)
      (L : List ℕ) (hLlen : L.length = n) (hlt : ∀ x ∈ L, x < N)
      (hc : ∀ i : Fin n, c i = φ ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩),
      ∃ A : (cycleGraph 12).Copy G,
        ∀ i : Fin 12, A i = φ ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ := by
    intro n hn c L hLlen hlt hc
    subst hn
    exact ⟨c, hc⟩
  obtain ⟨A, hA_eq⟩ := hcast hlen1 c1 C1 rfl hlt1 hc1
  obtain ⟨B, hB_eq⟩ := hcast hlen2 c2 C2 rfl hlt2 hc2
  refine ⟨A, B, ?_, ?_⟩
  · intro i
    have hi := hall i.val i.isLt
    have hget1 : C1.getD i.val 0 = C1[i.val]'(by omega) := by
      change (C1[i.val]?).getD 0 = C1[i.val]'(by omega)
      rw [List.getElem?_eq_getElem (by omega : i.val < C1.length)]
      rfl
    rw [hget1] at hi
    have hmem_iff : (C1[i.val]'(by omega) ∈ C2) ↔ i.val ≤ l := by
      have := hi.1
      simpa [List.contains_iff_mem] using this
    rw [← hmem_iff, hA_eq i]
    constructor
    · rintro ⟨j, hj⟩
      rw [hB_eq j] at hj
      have heq := congrArg Fin.val (hφ_inj hj)
      dsimp only at heq
      rw [← heq]
      exact List.getElem_mem _
    · intro hmem
      obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨j, by omega⟩, ?_⟩
      rw [hB_eq ⟨j, by omega⟩]
      congr 1
      exact Fin.ext hjEq
  · intro i hil
    have hi := hall i.val i.isLt
    have hget1 : C1.getD i.val 0 = C1[i.val]'(by omega) := by
      change (C1[i.val]?).getD 0 = C1[i.val]'(by omega)
      rw [List.getElem?_eq_getElem (by omega : i.val < C1.length)]
      rfl
    have hget2 : C2.getD i.val 0 = C2[i.val]'(by omega) := by
      change (C2[i.val]?).getD 0 = C2[i.val]'(by omega)
      rw [List.getElem?_eq_getElem (by omega : i.val < C2.length)]
      rfl
    have heq : C1[i.val]'(by omega) = C2[i.val]'(by omega) := by
      have := hi.2
      rw [if_pos hil, beq_iff_eq, hget1, hget2] at this
      exact this
    rw [hA_eq i, hB_eq i]
    congr 1
    exact Fin.ext heq

/-- Helper lemma: adjacency preservation for `addArcEdgesAux`. -/
private lemma addArcEdgesAux_adj {M : ℕ} {ψ : Fin M → V} {K : (cycleGraph 12).Copy G}
    {u v : ℕ} (hu : u < M) (hv : v < M) :
    ∀ (t startV baseIdx : ℕ) (hbound : startV + t ≤ M)
      (hstart_eq : ψ ⟨u, hu⟩ = K (baseIdx : Fin 12))
      (hend_eq : ψ ⟨v, hv⟩ = K ((baseIdx + t + 1 : ℕ) : Fin 12))
      (hmid : ∀ (j : ℕ) (hj : j < t) (hM : startV + j < M),
        ψ ⟨startV + j, hM⟩ = K ((baseIdx + j + 1 : ℕ) : Fin 12)),
      ∀ e ∈ addArcEdgesAux u startV t v,
        ∀ (h1 : e.1 < M) (h2 : e.2 < M), G.Adj (ψ ⟨e.1, h1⟩) (ψ ⟨e.2, h2⟩)
  | 0, startV, baseIdx, _, hstart_eq, hend_eq, _, e, he, h1, h2 => by
    simp only [addArcEdgesAux, List.mem_singleton] at he
    subst he
    have hu' : (⟨u, h1⟩ : Fin M) = ⟨u, hu⟩ := rfl
    have hv' : (⟨v, h2⟩ : Fin M) = ⟨v, hv⟩ := rfl
    rw [hu', hv', hstart_eq, hend_eq]
    simpa [Nat.cast_add, add_assoc] using cycle12_adj_step K (baseIdx : Fin 12)
  | t + 1, startV, baseIdx, hbound, hstart_eq, hend_eq, hmid, e, he, h1, h2 => by
    simp only [addArcEdgesAux, List.mem_cons] at he
    rcases he with rfl | he'
    · have hu' : (⟨u, h1⟩ : Fin M) = ⟨u, hu⟩ := rfl
      have hmid0 := hmid 0 (Nat.zero_lt_succ t) h2
      rw [hu', hstart_eq]
      have hs0 : (⟨startV, h2⟩ : Fin M) = ⟨startV + 0, by simpa using h2⟩ := by
        apply Fin.ext; simp
      rw [hs0, hmid0]
      simpa [Nat.cast_add, add_assoc] using cycle12_adj_step K (baseIdx : Fin 12)
    · have hstM : startV < M := by omega
      exact addArcEdgesAux_adj hstM hv t (startV + 1) (baseIdx + 1) (by omega)
        (by
          have hs0 : (⟨startV, hstM⟩ : Fin M) = ⟨startV + 0, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hs0]
          simpa using hmid 0 (Nat.zero_lt_succ t) (by omega))
        (by
          rw [hend_eq]
          congr 1; exact congrArg (fun n : ℕ => (n : Fin 12)) (by omega))
        (fun j hj hM' => by
          have := hmid (j + 1) (by omega) (by omega)
          have heq : (⟨startV + 1 + j, hM'⟩ : Fin M) = ⟨startV + (j + 1), by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [heq, this]
          congr 1; exact congrArg (fun n : ℕ => (n : Fin 12)) (by omega))
        e he' h1 h2

/-- Single-arc embedding extension for `nohit`. -/
private lemma extend_one_arc {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (h_elt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G) {uF uB offF endB : ℕ}
    (huF : uF < N) (huB : uB < N) (hoff : offF < endB) (hend : endB ≤ 12)
    (hKF : K (offF : Fin 12) = φ ⟨uF, huF⟩)
    (hKB : K (endB : Fin 12) = φ ⟨uB, huB⟩)
    (hdisj : ∀ j : ℕ, offF < j → j < endB → K (j : Fin 12) ∉ Set.range φ) :
    ∃ ψ : Fin (N + (endB - offF - 1)) → V,
      Function.Injective ψ ∧
      (∀ e ∈ addArcEdges edges N uF uB (endB - offF),
        ∀ (h1 : e.1 < N + (endB - offF - 1)) (h2 : e.2 < N + (endB - offF - 1)),
        G.Adj (ψ ⟨e.1, h1⟩) (ψ ⟨e.2, h2⟩)) ∧
      (∀ (i : ℕ) (hi : i < N), ψ ⟨i, by omega⟩ = φ ⟨i, hi⟩) ∧
      (∀ (t : ℕ) (ht : t < endB - offF - 1), ψ ⟨N + t, by omega⟩ = K ((offF + t + 1 : ℕ) : Fin 12)) := by
  let L := endB - offF
  let M := N + (L - 1)
  let ψ : Fin M → V := fun i =>
    if h : i.val < N then φ ⟨i.val, h⟩
    else K ((offF + (i.val - N) + 1 : ℕ) : Fin 12)
  have hψ_old : ∀ (i : ℕ) (hi : i < N), ψ ⟨i, by omega⟩ = φ ⟨i, hi⟩ := fun i hi => by
    simp [ψ, hi]
  have hψ_new : ∀ (t : ℕ) (ht : t < L - 1), ψ ⟨N + t, by omega⟩ = K ((offF + t + 1 : ℕ) : Fin 12) := by
    intro t ht
    have hge : ¬ (N + t < N) := by omega
    simp only [ψ, hge, dite_false]
    congr 1
    have : N + t - N = t := by omega
    rw [this]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    by_cases ha : a.val < N <;> by_cases hb : b.val < N
    · simp only [ψ, ha, hb, dite_true] at hab
      have hval := congrArg Fin.val (hφ_inj hab)
      exact Fin.ext hval
    · simp only [ψ, ha, hb, dite_true, dite_false] at hab
      have hj1 : offF < offF + (b.val - N) + 1 := by omega
      have hj2 : offF + (b.val - N) + 1 < endB := by omega
      exact absurd ⟨⟨a.val, ha⟩, hab⟩ (hdisj _ hj1 hj2)
    · simp only [ψ, ha, hb, dite_true, dite_false] at hab
      have hj1 : offF < offF + (a.val - N) + 1 := by omega
      have hj2 : offF + (a.val - N) + 1 < endB := by omega
      exact absurd ⟨⟨b.val, hb⟩, hab.symm⟩ (hdisj _ hj1 hj2)
    · simp only [ψ, ha, hb, dite_false] at hab
      have hfin := K.injective hab
      have hval := congrArg Fin.val hfin
      have ha12 : offF + (a.val - N) + 1 < 12 := by omega
      have hb12 : offF + (b.val - N) + 1 < 12 := by omega
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha12, Nat.mod_eq_of_lt hb12] at hval
      exact Fin.ext (by omega)
  refine ⟨ψ, hψ_inj, ?_, hψ_old, hψ_new⟩
  intro e he h1 h2
  simp only [addArcEdges, List.mem_append] at he
  rcases he with he1 | he2
  · obtain ⟨hu, hv⟩ := h_elt e he1
    rw [hψ_old e.1 hu, hψ_old e.2 hv]
    exact hφ_adj e he1 hu hv
  · exact addArcEdgesAux_adj (by omega : uF < M) (by omega : uB < M) (L - 1) N offF (by omega)
      (by rw [hψ_old uF huF, hKF])
      (by
        rw [hψ_old uB huB, ← hKB]
        congr 1
        have : offF + (L - 1) + 1 = endB := by omega
        rw [this])
      (fun j hj _ => hψ_new j hj)
      e he2 h1 h2

/-- Two-arc embedding extension for pair certificates (`offF < k1 < k2 < endB`). -/
private lemma extend_two_arcs {N : ℕ} {edges : List (ℕ × ℕ)} {φ : Fin N → V}
    (hφ_inj : Function.Injective φ)
    (h_elt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hφ_adj : ∀ e ∈ edges, ∀ (hu : e.1 < N) (hv : e.2 < N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G) {uF uB v1 v2 offF k1 k2 endB : ℕ}
    (huF : uF < N) (huB : uB < N) (hv1 : v1 < N) (hv2 : v2 < N)
    (hk1 : offF < k1) (hk12 : k1 < k2) (hk2 : k2 < endB) (hend : endB ≤ 12)
    (hKF : K (offF : Fin 12) = φ ⟨uF, huF⟩)
    (hK1 : K (k1 : Fin 12) = φ ⟨v1, hv1⟩)
    (hK2 : K (k2 : Fin 12) = φ ⟨v2, hv2⟩)
    (hKB : K (endB : Fin 12) = φ ⟨uB, huB⟩)
    (hdisj1 : ∀ j : ℕ, offF < j → j < k1 → K (j : Fin 12) ∉ Set.range φ)
    (hdisj2 : ∀ j : ℕ, k2 < j → j < endB → K (j : Fin 12) ∉ Set.range φ) :
    let L1 := k1 - offF
    let L2 := endB - k2
    let M := N + (L1 - 1) + (L2 - 1)
    let edges2 := addArcEdges (addArcEdges edges N uF v1 L1) (N + (L1 - 1)) v2 uB L2
    ∃ ψ : Fin M → V,
      Function.Injective ψ ∧
      (∀ e ∈ edges2, ∀ (h1 : e.1 < M) (h2 : e.2 < M), G.Adj (ψ ⟨e.1, h1⟩) (ψ ⟨e.2, h2⟩)) := by
  intro L1 L2 M edges2
  let N1 := N + (L1 - 1)
  let ψ : Fin M → V := fun i =>
    if h1 : i.val < N then φ ⟨i.val, h1⟩
    else if h2 : i.val < N1 then K ((offF + (i.val - N) + 1 : ℕ) : Fin 12)
    else K ((k2 + (i.val - N1) + 1 : ℕ) : Fin 12)
  have hψ_old : ∀ (i : ℕ) (hi : i < N), ψ ⟨i, by omega⟩ = φ ⟨i, hi⟩ := fun i hi => by
    simp [ψ, hi]
  have hψ_a1 : ∀ (t : ℕ) (ht : t < L1 - 1), ψ ⟨N + t, by omega⟩ = K ((offF + t + 1 : ℕ) : Fin 12) := by
    intro t ht
    have h1 : ¬ (N + t < N) := by omega
    have h2 : N + t < N1 := by omega
    simp only [ψ, h1, h2, dite_false, dite_true]
    have : N + t - N = t := by omega
    rw [this]
  have hψ_a2 : ∀ (t : ℕ) (ht : t < L2 - 1), ψ ⟨N1 + t, by omega⟩ = K ((k2 + t + 1 : ℕ) : Fin 12) := by
    intro t ht
    have h1 : ¬ (N1 + t < N) := by omega
    have h2 : ¬ (N1 + t < N1) := by omega
    simp only [ψ, h1, h2, dite_false]
    have : N1 + t - N1 = t := by omega
    rw [this]
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    by_cases ha1 : a.val < N <;> by_cases hb1 : b.val < N
    · simp only [ψ, ha1, hb1, dite_true] at hab
      have hval := congrArg Fin.val (hφ_inj hab)
      exact Fin.ext hval
    · by_cases hb2 : b.val < N1
      · simp only [ψ, ha1, hb1, hb2, dite_true, dite_false] at hab
        exact absurd ⟨⟨a.val, ha1⟩, hab⟩ (hdisj1 _ (by omega) (by omega))
      · simp only [ψ, ha1, hb1, hb2, dite_true, dite_false] at hab
        exact absurd ⟨⟨a.val, ha1⟩, hab⟩ (hdisj2 _ (by omega) (by omega))
    · by_cases ha2 : a.val < N1
      · simp only [ψ, ha1, ha2, hb1, dite_true, dite_false] at hab
        exact absurd ⟨⟨b.val, hb1⟩, hab.symm⟩ (hdisj1 _ (by omega) (by omega))
      · simp only [ψ, ha1, ha2, hb1, dite_true, dite_false] at hab
        exact absurd ⟨⟨b.val, hb1⟩, hab.symm⟩ (hdisj2 _ (by omega) (by omega))
    · by_cases ha2 : a.val < N1 <;> by_cases hb2 : b.val < N1
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false, dite_true] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : offF + (a.val - N) + 1 < 12 := by omega
        have h12b : offF + (b.val - N) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        exact Fin.ext (by omega)
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false, dite_true] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : offF + (a.val - N) + 1 < 12 := by omega
        have h12b : k2 + (b.val - N1) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        omega
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false, dite_true] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : k2 + (a.val - N1) + 1 < 12 := by omega
        have h12b : offF + (b.val - N) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        omega
      · simp only [ψ, ha1, ha2, hb1, hb2, dite_false] at hab
        have hval := congrArg Fin.val (K.injective hab)
        have h12a : k2 + (a.val - N1) + 1 < 12 := by omega
        have h12b : k2 + (b.val - N1) + 1 < 12 := by omega
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hval
        exact Fin.ext (by omega)
  refine ⟨ψ, hψ_inj, ?_⟩
  intro e he h1 h2
  simp only [edges2, addArcEdges, List.mem_append] at he
  rcases he with (he0 | he1) | he2
  · obtain ⟨hu, hv⟩ := h_elt e he0
    rw [hψ_old e.1 hu, hψ_old e.2 hv]
    exact hφ_adj e he0 hu hv
  · exact addArcEdgesAux_adj (by omega : uF < M) (by omega : v1 < M) (L1 - 1) N offF (by omega)
      (by rw [hψ_old uF huF, hKF])
      (by
        rw [hψ_old v1 hv1, ← hK1]
        have : offF + (L1 - 1) + 1 = k1 := by omega
        rw [this])
      (fun j hj _ => hψ_a1 j hj)
      e he1 h1 h2
  · exact addArcEdgesAux_adj (by omega : v2 < M) (by omega : uB < M) (L2 - 1) N1 k2 (by omega)
      (by rw [hψ_old v2 hv2, hK2])
      (by
        rw [hψ_old uB huB, ← hKB]
        have : k2 + (L2 - 1) + 1 = endB := by omega
        rw [this])
      (fun j hj _ => hψ_a2 j hj)
      e he2 h1 h2

/-- Combine a simple path `p` inside `Set.range φ` from `φ u` to `φ v` with a fresh arc of `K` between `s` and `t` (`s < t ≤ 12`). -/
private lemma single_hit_cycle_walk [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    {N : ℕ} {φ : Fin N → V} (K : (cycleGraph 12).Copy G) {u v s t : ℕ}
    (hu : u < N) (hv : v < N) (hst : s < t) (ht12 : t ≤ 12)
    (p : G.Walk (φ ⟨u, hu⟩) (φ ⟨v, hv⟩)) (hp_path : p.IsPath)
    (hp_sup : ∀ x ∈ p.support, x ∈ Set.range φ)
    (hKs : K (s : Fin 12) = φ ⟨u, hu⟩)
    (hKt : K (t : Fin 12) = φ ⟨v, hv⟩)
    (hdisj : ∀ j : ℕ, s < j → j < t → K (j : Fin 12) ∉ Set.range φ)
    (hgood : isGoodClen (p.length + (t - s)) = true) :
    cycleGraph 32 ⊑ G := by
  let arcL : List V := (List.range (t - s - 1)).map (fun j => K ((t - 1 - j : ℕ) : Fin 12))
  let cycL : List V := p.support ++ arcL
  have hlen : cycL.length = p.length + (t - s) := by
    simp only [cycL, arcL, List.length_append, List.length_map, List.length_range, Walk.length_support]
    omega
  have hnd : cycL.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp_path.support_nodup, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      have hval := congrArg Fin.val (K.injective heq)
      have ha12 : t - 1 - a < 12 := by omega
      have hb12 : t - 1 - b < 12 := by omega
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha12, Nat.mod_eq_of_lt hb12] at hval
      omega
    · intro x hx1 y hy2 rfl
      have hxR := hp_sup x hx1
      rw [List.mem_map] at hy2
      rcases hy2 with ⟨j, hj, hjEq⟩
      rw [List.mem_range] at hj
      exact hdisj (t - 1 - j) (by omega) (by omega) (hjEq.symm ▸ hxR)
  have hgood' := hgood
  simp only [isGoodClen, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hgood'
  have h3 : 3 ≤ cycL.length := by omega
  have hp_ne : p.support ≠ [] := Walk.support_ne_nil p
  have hclen_split : cycL.length = p.support.length + (t - s - 1) := by
    simp [cycL, arcL]
  have hps_pos : 1 ≤ p.support.length := by rw [Walk.length_support]; omega
  have hadj : ∀ (i : ℕ) (hi : i < cycL.length),
      G.Adj (cycL[i]'hi) (cycL[(i + 1) % cycL.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    by_cases hi1 : i + 1 < p.support.length
    · have hmod : (i + 1) % cycL.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [cycL, hmod, List.getElem_append_left (by omega : i < p.support.length),
        List.getElem_append_left hi1]
      exact walk_adj_getElem_succ p i hi1
    · by_cases hi2 : i < p.support.length
      · have hi_eq : i = p.support.length - 1 := by omega
        have hlast : p.support[i]'hi2 = φ ⟨v, hv⟩ := by
          have := Walk.getLast_support p
          rw [List.getLast_eq_getElem] at this
          simpa [hi_eq] using this
        by_cases harc0 : t - s - 1 = 0
        · have hmod : (i + 1) % cycL.length = 0 := by
            have : i + 1 = cycL.length := by omega
            rw [this, Nat.mod_self]
          have h0 : p.support[0]'(by omega) = φ ⟨u, hu⟩ := by
            have := Walk.head_support p
            rw [List.head_eq_getElem] at this
            exact this
          simp only [cycL, hmod, List.getElem_append_left hi2,
            List.getElem_append_left (by omega : 0 < p.support.length), hlast, h0, ← hKt, ← hKs]
          have ht_eq : (t : Fin 12) = (s : Fin 12) + 1 := by
            apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
          rw [ht_eq]
          exact (cycle12_adj_step K (s : Fin 12)).symm
        · have hmod : (i + 1) % cycL.length = p.support.length := by
            have h1 : i + 1 = p.support.length := by omega
            have h2 : p.support.length < cycL.length := by omega
            rw [h1, Nat.mod_eq_of_lt h2]
          simp only [cycL, hmod, List.getElem_append_left hi2,
            List.getElem_append_right (le_refl p.support.length), Nat.sub_self, hlast, ← hKt]
          simp only [arcL, List.getElem_map, List.getElem_range, Nat.sub_zero]
          have hstep : ((t - 1 : ℕ) : Fin 12) + 1 = (t : Fin 12) := by
            apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
          rw [← hstep]
          exact (cycle12_adj_step K ((t - 1 : ℕ) : Fin 12)).symm
      · let j := i - p.support.length
        have hjlt : j < t - s - 1 := by omega
        by_cases hjlast : j + 1 < t - s - 1
        · have hmod : (i + 1) % cycL.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [cycL, hmod, List.getElem_append_right (le_of_not_gt hi2),
            List.getElem_append_right (by omega : p.support.length ≤ i + 1),
            arcL, List.getElem_map, List.getElem_range]
          have hidx : i + 1 - p.support.length = j + 1 := by omega
          rw [hidx]
          have hstep : ((t - 1 - (j + 1) : ℕ) : Fin 12) + 1 = ((t - 1 - j : ℕ) : Fin 12) := by
            apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
          rw [← hstep]
          exact (cycle12_adj_step K ((t - 1 - (j + 1) : ℕ) : Fin 12)).symm
        · have hmod : (i + 1) % cycL.length = 0 := by
            have : i + 1 = cycL.length := by omega
            rw [this, Nat.mod_self]
          have h0 : p.support[0]'(by omega) = φ ⟨u, hu⟩ := by
            have := Walk.head_support p
            rw [List.head_eq_getElem] at this
            exact this
          simp only [cycL, hmod, List.getElem_append_right (le_of_not_gt hi2),
            List.getElem_append_left (by omega : 0 < p.support.length),
            arcL, List.getElem_map, List.getElem_range, h0, ← hKs]
          have hjeq : t - 1 - (i - p.support.length) = s + 1 := by omega
          rw [hjeq]
          simpa [Nat.cast_add] using (cycle12_adj_step K (s : Fin 12)).symm
  obtain ⟨c, _⟩ := copy_of_list_V cycL h3 hnd hadj
  rcases hgood'.2 with ((h12 | hodd) | h16) | h32
  · exact absurd (hG.no_cycle_copy h3 (Or.inl (by omega)) c) id
  · exact absurd (hG.no_cycle_copy h3 (Or.inr (Or.inl (by omega))) c) id
  · exact absurd (hG.no_cycle_copy h3 (Or.inr (Or.inr (by omega))) c) id
  · have h32' : cycL.length = 32 := by omega
    rw [h32'] at c
    exact ⟨c⟩

/-- Master certified extension resolver for any verified `ModelSpec`. -/
private theorem resolve_model_extension [Fintype V] [DecidableRel G.Adj] (hG : GoodG G)
    (M : ModelSpec) (hM : verifyModel M = true)
    (φ : Fin M.N → V) (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ e ∈ M.edges, ∀ (hu : e.1 < M.N) (hv : e.2 < M.N), G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩))
    (K : (cycleGraph 12).Copy G)
    (hK0 : ∀ (h0 : M.base0 < M.N), K 0 = φ ⟨M.base0, h0⟩)
    (hK1 : ∀ (h1 : M.base1 < M.N), K 1 = φ ⟨M.base1, h1⟩)
    (hK2 : ∀ (h2 : M.base2 < M.N), K 2 = φ ⟨M.base2, h2⟩)
    (hforb : ∀ z ∈ M.forbidden, ∀ (hz : z < M.N), φ ⟨z, hz⟩ ∉ Set.range K)
    (hcover : ∀ i : Fin M.N,
      i.val = M.base0 ∨ i.val = M.base1 ∨ i.val = M.base2 ∨
      i.val = M.prevExt ∨ i.val = M.nextA ∨
      i.val ∈ M.forbidden ∨ i.val ∈ M.targets)
    (hprev : ∀ (hp : M.prevExt < M.N), φ ⟨M.prevExt, hp⟩ ∈ Set.range K → K 3 = φ ⟨M.prevExt, hp⟩)
    (hnext : ∀ (hn : M.nextA < M.N), φ ⟨M.nextA, hn⟩ ∈ Set.range K → K 11 = φ ⟨M.nextA, hn⟩)
    (hnohit_none : ∀ (usePrev useNext : Bool),
      getNohit M usePrev useNext = none →
      (usePrev = true ↔ ∀ (hp : M.prevExt < M.N), φ ⟨M.prevExt, hp⟩ ∈ Set.range K) →
      (useNext = true ↔ ∀ (hn : M.nextA < M.N), φ ⟨M.nextA, hn⟩ ∈ Set.range K) →
      (∀ j : ℕ, (if usePrev then 3 else 2) < j → j < (if useNext then 11 else 12) →
        K (j : Fin 12) ∉ Set.range φ) →
      cycleGraph 32 ⊑ G) :
    cycleGraph 32 ⊑ G := by
  -- Unpack verifyModel M = true
  have hM' := hM
  simp only [verifyModel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hM'
  rcases hM' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNpos, hpar_len⟩, hb0lt⟩, hb1lt⟩, hb2lt⟩, hprevlt⟩, hnextlt⟩,
    hedges_lt⟩, htargets_ok⟩, hshort_ok⟩, hbr00⟩, hbr01⟩, hbr10⟩, hbr11⟩
  have h_elt : ∀ e ∈ M.edges, e.1 < M.N ∧ e.2 < M.N := fun e he => hedges_lt e he
  let usePrev : Bool := decide (φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K)
  let useNext : Bool := decide (φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K)
  have hbr : checkBranch M usePrev useNext = true := by
    cases usePrev <;> cases useNext <;> assumption
  let uF : ℕ := if usePrev then M.prevExt else M.base2
  let offF : ℕ := if usePrev then 3 else 2
  let uB : ℕ := if useNext then M.nextA else M.base0
  let endB : ℕ := if useNext then 11 else 12
  have huF_lt : uF < M.N := by dsimp [uF]; split_ifs <;> assumption
  have huB_lt : uB < M.N := by dsimp [uB]; split_ifs <;> assumption
  have hoff_lt_end : offF < endB := by dsimp [offF, endB]; split_ifs <;> omega
  have hend_le : endB ≤ 12 := by dsimp [endB]; split_ifs <;> omega
  have hoff_ge2 : 2 ≤ offF := by dsimp [offF]; split_ifs <;> omega
  have hKF : K (offF : Fin 12) = φ ⟨uF, huF_lt⟩ := by
    by_cases hp : φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K
    · have hup : usePrev = true := decide_eq_true hp
      simpa [uF, offF, hup] using hprev hprevlt hp
    · have hup : usePrev = false := decide_eq_false hp
      simpa [uF, offF, hup] using hK2 hb2lt
  have hKB : K (endB : Fin 12) = φ ⟨uB, huB_lt⟩ := by
    by_cases hn : φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K
    · have hun : useNext = true := decide_eq_true hn
      simpa [uB, endB, hun] using hnext hnextlt hn
    · have hun : useNext = false := decide_eq_false hn
      simpa [uB, endB, hun] using hK0 hb0lt
  -- Unpack checkBranch
  have hbr' := hbr
  simp only [checkBranch, Bool.and_eq_true] at hbr'
  rcases hbr' with ⟨⟨⟨⟨hokNohit, hokFwdTbl⟩, hokBwdTbl⟩, hokSurvMargin⟩, hokPairs⟩
  -- Any K j with offF < j < endB that lies in Set.range φ must equal φ v for some v ∈ M.targets
  have hhit_target : ∀ j : ℕ, offF < j → j < endB → ∀ i : Fin M.N, K (j : Fin 12) = φ i →
      i.val ∈ M.targets := by
    intro j hj1 hj2 i hEq
    have h12 : j < 12 := by omega
    have hnot_fin : ∀ t : ℕ, t < 12 → j ≠ t → K (j : Fin 12) ≠ K (t : Fin 12) := by
      intro t ht hne hKeq
      have hv := congrArg Fin.val (K.injective hKeq)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt ht] at hv
      exact hne hv
    rcases hcover i with h0 | h1 | h2 | hp | hn | hf | ht
    · have : φ i = K 0 := by rw [hK0 hb0lt]; congr 1; exact Fin.ext h0
      exact absurd (hEq.trans this) (hnot_fin 0 (by omega) (by omega))
    · have : φ i = K 1 := by rw [hK1 hb1lt]; congr 1; exact Fin.ext h1
      exact absurd (hEq.trans this) (hnot_fin 1 (by omega) (by omega))
    · have : φ i = K 2 := by rw [hK2 hb2lt]; congr 1; exact Fin.ext h2
      exact absurd (hEq.trans this) (hnot_fin 2 (by omega) (by omega))
    · have hmem : φ ⟨M.prevExt, hprevlt⟩ ∈ Set.range K :=
        ⟨(j : Fin 12), by rw [hEq]; congr 1; exact Fin.ext hp⟩
      have hup : usePrev = true := decide_eq_true hmem
      have h3 : K 3 = φ i := by rw [hprev hprevlt hmem]; congr 1; exact Fin.ext hp.symm
      have hj3 : j ≠ 3 := by dsimp [offF] at hj1; rw [hup] at hj1; simp at hj1; omega
      exact absurd (hEq.trans h3.symm) (hnot_fin 3 (by omega) hj3)
    · have hmem : φ ⟨M.nextA, hnextlt⟩ ∈ Set.range K :=
        ⟨(j : Fin 12), by rw [hEq]; congr 1; exact Fin.ext hn⟩
      have hun : useNext = true := decide_eq_true hmem
      have h11 : K 11 = φ i := by rw [hnext hnextlt hmem]; congr 1; exact Fin.ext hn.symm
      have hj11 : j ≠ 11 := by dsimp [endB] at hj2; rw [hun] at hj2; simp at hj2; omega
      exact absurd (hEq.trans h11.symm) (hnot_fin 11 (by omega) hj11)
    · exact absurd ⟨(j : Fin 12), hEq⟩ (hforb i.val hf i.isLt)
    · exact ht
  -- Helper: isBaseKilled M v k = true gives False when K k = φ v (for v ∈ M.targets)
  have hbase_kill : ∀ (v k : ℕ) (hv : v < M.N), v ∈ M.targets → offF < k → k < endB →
      K (k : Fin 12) = φ ⟨v, hv⟩ → isBaseKilled M v k = true → False := by
    intro v k hv hvT hk1 hk2 hKv hbk
    simp only [isBaseKilled, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hbk
    rcases hbk with hpar | ⟨⟨bi, v', P⟩, hmem_sb, hv_eq, hlen_le⟩
    · -- Parity contradiction using (0, v, P) ∈ M.shortBase
      obtain ⟨col, hcol⟩ := hG.exists_bicoloring
      have htok := htargets_ok v hvT
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at htok
      obtain ⟨⟨bi0, v0, P0⟩, hsb0, ⟨hbi0, hv0⟩, hparP⟩ := htok.2
      subst hbi0 hv0
      have hP0_ok := hshort_ok (0, v0, P0) hsb0
      obtain ⟨p0, _, hp0_len, _, _⟩ := walk_of_checkPath hφ_inj hφ_adj hb0lt hv hP0_ok.1.2
      have hcol_v : col (φ ⟨v0, hv⟩) = xor (col (φ ⟨M.base0, hb0lt⟩)) ((P0.length - 1) % 2 == 1) := by
        rw [← hp0_len]; exact walk_col_parity hcol p0
      have hcol_K : col (K (k : Fin 12)) = xor (col (K 0)) (k % 2 == 1) := by
        have := walk_col_parity hcol (fwdArc K 0 k)
        simpa [fwdArc_length] using this
      rw [hKv, hK0 hb0lt] at hcol_K
      rw [hcol_v] at hcol_K
      have hxor : ((P0.length - 1) % 2 == 1) = (k % 2 == 1) := by
        have aux : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
        exact aux _ _ _ hcol_K
      have hcontra : ∀ (pb pv : Bool) (r1 r2 : ℕ),
          (pv != xor pb (r2 % 2 == 1)) = true →
          (r1 % 2 = if (pv != pb) = true then 1 else 0) →
          (r1 % 2 == 1) = (r2 % 2 == 1) → False := by
        intro pb pv r1 r2 h1 h2 h3
        have hr1 : r1 % 2 = 0 ∨ r1 % 2 = 1 := by omega
        have hr2 : r2 % 2 = 0 ∨ r2 % 2 = 1 := by omega
        cases pb <;> cases pv <;> rcases hr1 with h1' | h1' <;> rcases hr2 with h2' | h2' <;>
          simp [h1', h2'] at h1 h2 h3
      exact hcontra (M.par.getD M.base0 false) (M.par.getD v0 false) (P0.length - 1) k
        hpar hparP hxor
    · -- Short base path from base_bi to v hits forbidden, yet sum ≤ 11 forces it onto K
      subst hv_eq
      have hP_ok := hshort_ok (bi, v', P) hmem_sb
      simp only [List.any_eq_true, List.contains_iff_mem] at hP_ok
      rcases hP_ok with ⟨⟨hbi3, hPpath⟩, ⟨z, hzP, hzforb⟩⟩
      have hblt : getBase M bi < M.N := by
        cases bi with
        | zero => exact hb0lt
        | succ m => cases m with | zero => exact hb1lt | succ _ => exact hb2lt
      obtain ⟨pM, hpM_path, hpM_len, hpM_mem, _⟩ := walk_of_checkPath hφ_inj hφ_adj hblt hv hPpath
      have hKb : K (bi : Fin 12) = φ ⟨getBase M bi, hblt⟩ := by
        cases bi with
        | zero => exact hK0 hb0lt
        | succ m =>
          cases m with
          | zero => exact hK1 hb1lt
          | succ m' =>
            have : m' = 0 := by omega
            subst this; exact hK2 hb2lt
      obtain ⟨pK, hpK_path, hpK_len, _, hpK_sup⟩ := short_arc_walk K (bi : Fin 12) (k : Fin 12)
      have hdK_eq : min ((k : Fin 12) - (bi : Fin 12)).val ((bi : Fin 12) - (k : Fin 12)).val = dK bi k := by
        have hk12 : k < 12 := by omega
        have hk3 : 3 ≤ k := by omega
        have hbi_cases : bi = 0 ∨ bi = 1 ∨ bi = 2 := by omega
        rcases hbi_cases with rfl | rfl | rfl <;>
          (have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
           rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      let pK' : G.Walk (φ ⟨getBase M bi, hblt⟩) (φ ⟨v', hv⟩) := pK.copy hKb hKv
      have hpK'_len : pK'.length = dK bi k := by
        dsimp only [pK']; rw [Walk.length_copy, hpK_len, hdK_eq]
      have heq : pM = pK' :=
        hG.eq_of_isPath_add_le_11 pM pK' hpM_path (by simpa [pK'] using hpK_path)
          (by dsimp only at hlen_le; omega)
      obtain ⟨hzlt, hzsup⟩ := hpM_mem z hzP
      rw [heq] at hzsup
      exact hforb z hzforb hzlt (hpK_sup _ (by simpa [pK'] using hzsup))
  -- Case split: does K hit Set.range φ strictly between offF and endB?
  by_cases hhit : ∃ j : ℕ, offF < j ∧ j < endB ∧ K (j : Fin 12) ∈ Set.range φ
  · -- Extract minimum k1 and maximum k2 in the finite nonempty set of hits
    let S : Finset ℕ := (Finset.range 12).filter (fun j => offF < j ∧ j < endB ∧ K (j : Fin 12) ∈ Set.range φ)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj1, hj2, hjm⟩ := hhit
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj1, hj2, hjm⟩⟩
    let k1 := S.min' hSne
    let k2 := S.max' hSne
    have hk1_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hk2_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hk1_gt : offF < k1 := hk1_mem.2.1
    have hk1_lt : k1 < endB := hk1_mem.2.2.1
    have hk2_gt : offF < k2 := hk2_mem.2.1
    have hk2_lt : k2 < endB := hk2_mem.2.2.1
    have hk1_le_k2 : k1 ≤ k2 := Finset.min'_le S k2 (Finset.max'_mem S hSne)
    obtain ⟨i1, hi1⟩ := hk1_mem.2.2.2
    obtain ⟨i2, hi2⟩ := hk2_mem.2.2.2
    have hv1T : i1.val ∈ M.targets := hhit_target k1 hk1_gt hk1_lt i1 hi1.symm
    have hv2T : i2.val ∈ M.targets := hhit_target k2 hk2_gt hk2_lt i2 hi2.symm
    have hdisj1 : ∀ j : ℕ, offF < j → j < k1 → K (j : Fin 12) ∉ Set.range φ := by
      intro j hj1 hj2 hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj1, by omega, hmem⟩
      have := Finset.min'_le S j hjS
      omega
    have hdisj2 : ∀ j : ℕ, k2 < j → j < endB → K (j : Fin 12) ∉ Set.range φ := by
      intro j hj1 hj2 hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hj2, hmem⟩
      have := Finset.le_max' S j hjS
      omega
    -- Check if (i1, k1) is fwd-killed
    by_cases hfk : isFwdKilled M usePrev i1.val k1 = true
    · simp only [isFwdKilled, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hfk
      rcases hfk with hbk | ⟨⟨v', k', P⟩, hmem_f, rfl, rfl⟩
      · exact False.elim (hbase_kill i1.val k1 i1.isLt hv1T hk1_gt hk1_lt hi1.symm hbk)
      · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hokFwdTbl
        have hPf := hokFwdTbl (i1.val, k1, P) hmem_f
        obtain ⟨p, hp_path, hp_len, _, hp_sup⟩ := walk_of_checkPath hφ_inj hφ_adj huF_lt i1.isLt hPf.1.2
        exact single_hit_cycle_walk hG K huF_lt i1.isLt hk1_gt (by omega) p hp_path
          (fun x hx => by obtain ⟨z, _, hz, rfl⟩ := hp_sup x hx; exact ⟨⟨z, hz⟩, rfl⟩)
          hKF hi1.symm hdisj1 (by rw [hp_len]; exact hPf.2)
    · -- Check if (i2, k2) is bwd-killed
      by_cases hbk2 : isBwdKilled M useNext i2.val k2 = true
      · simp only [isBwdKilled, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbk2
        rcases hbk2 with hbk | ⟨⟨v', k', P⟩, hmem_b, rfl, rfl⟩
        · exact False.elim (hbase_kill i2.val k2 i2.isLt hv2T hk2_gt hk2_lt hi2.symm hbk)
        · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hokBwdTbl
          have hPb := hokBwdTbl (i2.val, k2, P) hmem_b
          obtain ⟨p, hp_path, hp_len, _, hp_sup⟩ := walk_of_checkPath hφ_inj hφ_adj huB_lt i2.isLt hPb.1.2
          exact single_hit_cycle_walk hG K i2.isLt huB_lt hk2_lt hend_le p.reverse hp_path.reverse
            (fun x hx => by
              rw [Walk.support_reverse, List.mem_reverse] at hx
              obtain ⟨z, _, hz, rfl⟩ := hp_sup x hx
              exact ⟨⟨z, hz⟩, rfl⟩)
            hi2.symm hKB hdisj2 (by rw [Walk.length_reverse, hp_len]; exact hPb.2)
      · -- Both (i1, k1) and (i2, k2) survived!
        have hfk_f : isFwdKilled M usePrev i1.val k1 = false := Bool.eq_false_iff.mpr hfk
        have hbk_f : isBwdKilled M useNext i2.val k2 = false := Bool.eq_false_iff.mpr hbk2
        -- Check margin: offF + 1 < k1 and k2 < endB - 1
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hokSurvMargin
        have hk1_margin : offF + 1 < k1 := by
          have hm := hokSurvMargin i1.val hv1T k1 ⟨by omega, hk1_gt, hk1_lt⟩
          rcases hm.1 with h | h
          · exact absurd h hfk
          · exact h
        have hk2_margin : k2 < endB - 1 := by
          have hm := hokSurvMargin i2.val hv2T k2 ⟨by omega, hk2_gt, hk2_lt⟩
          rcases hm.2 with h | h
          · exact absurd h hbk2
          · exact h
        -- Rule out k1 = k2 by degree 3!
        have hk1_lt_k2 : k1 < k2 := by
          by_contra hge
          have hkeq : k1 = k2 := by omega
          have htok := htargets_ok i1.val hv1T
          simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, bne_iff_ne] at htok
          rcases htok.1.2 with ⟨w1, hw1lt, w2, hw2lt, ⟨hw12, he1⟩, he2⟩
          have hadj1 : G.Adj (φ i1) (φ ⟨w1, hw1lt⟩) := adj_of_hasEdge hφ_adj i1.isLt hw1lt he1
          have hadj2 : G.Adj (φ i1) (φ ⟨w2, hw2lt⟩) := adj_of_hasEdge hφ_adj i1.isLt hw2lt he2
          have hadj3 : G.Adj (φ i1) (K ((k1 - 1 : ℕ) : Fin 12)) := by
            rw [hi1]
            have : ((k1 - 1 : ℕ) : Fin 12) + 1 = (k1 : Fin 12) := by
              apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]; omega
            rw [← this]
            exact (cycle12_adj_step K ((k1 - 1 : ℕ) : Fin 12)).symm
          have hadj4 : G.Adj (φ i1) (K ((k1 + 1 : ℕ) : Fin 12)) := by
            rw [hi1]
            simpa [Nat.cast_add] using cycle12_adj_step K (k1 : Fin 12)
          have hn3 : K ((k1 - 1 : ℕ) : Fin 12) ∉ Set.range φ := hdisj1 (k1 - 1) (by omega) (by omega)
          have hn4 : K ((k1 + 1 : ℕ) : Fin 12) ∉ Set.range φ := hdisj2 (k1 + 1) (by omega) (by omega)
          have hne12 : φ ⟨w1, hw1lt⟩ ≠ φ ⟨w2, hw2lt⟩ := fun h => hw12 (congrArg Fin.val (hφ_inj h))
          have hne13 : φ ⟨w1, hw1lt⟩ ≠ K ((k1 - 1 : ℕ) : Fin 12) := fun h => hn3 ⟨_, h⟩
          have hne14 : φ ⟨w1, hw1lt⟩ ≠ K ((k1 + 1 : ℕ) : Fin 12) := fun h => hn4 ⟨_, h⟩
          have hne23 : φ ⟨w2, hw2lt⟩ ≠ K ((k1 - 1 : ℕ) : Fin 12) := fun h => hn3 ⟨_, h⟩
          have hne24 : φ ⟨w2, hw2lt⟩ ≠ K ((k1 + 1 : ℕ) : Fin 12) := fun h => hn4 ⟨_, h⟩
          have hne34 : K ((k1 - 1 : ℕ) : Fin 12) ≠ K ((k1 + 1 : ℕ) : Fin 12) := by
            intro h
            have hv := congrArg Fin.val (K.injective h)
            have h12a : k1 - 1 < 12 := by omega
            have h12b : k1 + 1 < 12 := by omega
            simp only [Fin.val_natCast, Nat.mod_eq_of_lt h12a, Nat.mod_eq_of_lt h12b] at hv
            omega
          exact hG.no_four_distinct_nbrs hadj1 hadj2 hadj3 hadj4 hne12 hne13 hne14 hne23 hne24 hne34
        -- Apply pair certificate from hokPairs!
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hokPairs
        have hpair_any := hokPairs i1.val hv1T k1 ⟨by omega, hk1_gt, hk1_lt⟩
        rw [if_neg hfk] at hpair_any
        simp only [List.all_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hpair_any
        have hpair_any2 := hpair_any i2.val hv2T k2 ⟨by omega, hk2_gt, hk2_lt⟩
        have hcond : k1 < k2 ∧ (!isBwdKilled M useNext i2.val k2) = true := ⟨hk1_lt_k2, by simp [hbk_f]⟩
        rw [if_pos hcond] at hpair_any2
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair_any2
        obtain ⟨⟨v1', k1', v2', k2', cert⟩, _, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hcert⟩⟩ := hpair_any2
        cases cert with
        | short P =>
          simp only [checkPairCert, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcert
          obtain ⟨pM, hpM_path, hpM_len, _, _⟩ := walk_of_checkPath hφ_inj hφ_adj i1.isLt i2.isLt hcert.1.1
          let pK : G.Walk (φ i1) (φ i2) :=
            (fwdArc K (k1 : Fin 12) (k2 - k1)).copy hi1.symm (by
              have : (k1 : Fin 12) + ((k2 - k1 : ℕ) : Fin 12) = (k2 : Fin 12) := by
                rw [← Nat.cast_add]; congr 1; omega
              rw [this]; exact hi2.symm)
          have heq := hG.eq_of_isPath_add_le_11 pM pK hpM_path
            (by simpa [pK] using fwdArc_isPath K (k1 : Fin 12) (k2 - k1) (by omega))
            (by simp only [pK, Walk.length_copy, hpM_len, fwdArc_length]; omega)
          have hlen_eq := congrArg Walk.length heq
          simp only [pK, Walk.length_copy, hpM_len, fwdArc_length] at hlen_eq
          exact False.elim (hcert.1.2 hlen_eq)
        | badCycle C =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hcert
          exact False.elim (false_of_badCycle hG hψ_inj hψ_adj hcert.1 (by rcases hcert.2 with (h | h) | h <;> tauto))
        | c32 C =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true, beq_iff_eq] at hcert
          exact c32_of_checkC32 hψ_inj hψ_adj hcert.1 hcert.2
        | theta3 C1 C2 =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true] at hcert
          exact False.elim (hG.h3 (cleanTheta_of_checkLists hψ_inj hψ_adj hcert.1.1 hcert.1.2 hcert.2))
        | theta5 C1 C2 =>
          obtain ⟨ψ, hψ_inj, hψ_adj⟩ := extend_two_arcs hφ_inj h_elt hφ_adj K
            huF_lt huB_lt i1.isLt i2.isLt hk1_gt hk1_lt_k2 hk2_lt hend_le
            hKF hi1.symm hi2.symm hKB hdisj1 hdisj2
          simp only [checkPairCert, Bool.and_eq_true] at hcert
          exact False.elim (hG.h5 (cleanTheta_of_checkLists hψ_inj hψ_adj hcert.1.1 hcert.1.2 hcert.2))
  · -- No hit between offF and endB!
    have hdisj : ∀ j : ℕ, offF < j → j < endB → K (j : Fin 12) ∉ Set.range φ := fun j hj1 hj2 hm =>
      hhit ⟨j, hj1, hj2, hm⟩
    cases hnh : getNohit M usePrev useNext with
    | none =>
      exact hnohit_none usePrev useNext hnh
        ⟨fun h _ => of_decide_eq_true h, fun h => decide_eq_true (h hprevlt)⟩
        ⟨fun h _ => of_decide_eq_true h, fun h => decide_eq_true (h hnextlt)⟩
        hdisj
    | some C =>
      rw [hnh] at hokNohit
      simp only [Bool.and_eq_true, beq_iff_eq] at hokNohit
      obtain ⟨ψ, hψ_inj, hψ_adj, _, _⟩ := extend_one_arc hφ_inj h_elt hφ_adj K
        huF_lt huB_lt hoff_lt_end hend_le hKF hKB hdisj
      exact c32_of_checkC32 hψ_inj hψ_adj hokNohit.1 hokNohit.2

end Soundness

end CertEngine



section Stage1

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Clean `Theta(2)` hypothesis bundled for a pair of 12-cycles `(A, B)`. -/
private structure IsTheta2 (A B : (cycleGraph 12).Copy G) : Prop where
  mem_iff : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 2
  eq_le : ∀ i : Fin 12, i.val ≤ 2 → A i = B i

private lemma IsTheta2.symm {A B : (cycleGraph 12).Copy G} (h : IsTheta2 A B) :
    IsTheta2 B A where
  mem_iff := by
    intro j
    constructor
    · rintro ⟨i, hi⟩
      have hi2 : i.val ≤ 2 := (h.mem_iff i).mp ⟨j, hi.symm⟩
      have hBi : B i = B j := (h.eq_le i hi2).symm.trans hi
      have hij : i = j := B.injective hBi
      subst hij; exact hi2
    · intro hj
      exact ⟨j, h.eq_le j hj⟩
  eq_le := fun j hj => (h.eq_le j hj).symm

private lemma IsTheta2.flip {A B : (cycleGraph 12).Copy G} (h : IsTheta2 A B) :
    IsTheta2 (reparam A 2 true) (reparam B 2 true) where
  mem_iff := by
    intro i
    rw [range_reparam]
    change A (2 - i) ∈ Set.range B ↔ i.val ≤ 2
    rw [h.mem_iff]
    exact (by decide : ∀ i : Fin 12, (2 - i).val ≤ 2 ↔ i.val ≤ 2) i
  eq_le := by
    intro i hi
    change A (2 - i) = B (2 - i)
    apply h.eq_le
    exact (by decide : ∀ i : Fin 12, i.val ≤ 2 → (2 - i).val ≤ 2) i hi

private lemma fin12_cast_val (i : Fin 12) : (i.val : Fin 12) = i := by
  fin_cases i <;> decide

/-- A 12-cycle in a girth-12 graph has no chords. -/
private lemma cycle12_no_chord (hG : GoodG G) (c : (cycleGraph 12).Copy G) {i j : Fin 12}
    (hadj : G.Adj (c i) (c j)) : j = i + 1 ∨ j = i - 1 := by
  obtain ⟨p, hp_path, hp_len, hp_le6, _⟩ := short_arc_walk c i j
  let e : G.Walk (c i) (c j) := Walk.cons hadj Walk.nil
  have he_path : e.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simpa using G.ne_of_adj hadj⟩
  have heq := hG.eq_of_isPath_add_le_11 e p he_path hp_path (by simp [e]; omega)
  have hlen1 : p.length = 1 := by
    have := congrArg Walk.length heq
    simpa [e] using this.symm
  rw [hp_len] at hlen1
  exact (by decide : ∀ i j : Fin 12, min (j - i).val (i - j).val = 1 → j = i + 1 ∨ j = i - 1) i j hlen1

/-- Helper: if `x = c i` and `y ∈ range c` with `G.Adj x y` and `y ≠ c (i + 1)`, then `y = c (i - 1)`. -/
private lemma cycle12_step_bwd (hG : GoodG G) (c : (cycleGraph 12).Copy G) {i : Fin 12} {y : V}
    (hy : y ∈ Set.range c) (hadj : G.Adj (c i) y) (hne : y ≠ c (i + 1)) : y = c (i - 1) := by
  obtain ⟨j, rfl⟩ := hy
  rcases cycle12_no_chord hG c hadj with rfl | rfl
  · exact absurd rfl hne
  · rfl

private lemma cycle12_step_fwd (hG : GoodG G) (c : (cycleGraph 12).Copy G) {i : Fin 12} {y : V}
    (hy : y ∈ Set.range c) (hadj : G.Adj (c i) y) (hne : y ≠ c (i - 1)) : y = c (i + 1) := by
  obtain ⟨j, rfl⟩ := hy
  rcases cycle12_no_chord hG c hadj with rfl | rfl
  · rfl
  · exact absurd rfl hne

/-- Vertices `A 1..A 5` cannot lie on `E` (when `E 0 = A 11, E 1 = A 0, E 2 = B 11`). -/
private lemma turn_avoids_A1_5 (hG : GoodG G) {A B E : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE0 : E 0 = A 11) (hE1 : E 1 = A 0) (hE2 : E 2 = B 11)
    {i : Fin 12} (hi1 : 1 ≤ i.val) (hi5 : i.val ≤ 5) : A i ∉ Set.range E := by
  rintro ⟨k, hk⟩
  have hendA : (0 : Fin 12) + (i.val : Fin 12) = i := by
    apply Fin.ext; simp [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]
  let pA : G.Walk (A 0) (A i) := (fwdArc A 0 i.val).copy rfl (congrArg A hendA)
  have hpA_path : pA.IsPath := by simpa [pA] using fwdArc_isPath A 0 i.val (by omega)
  have hpA_len : pA.length = i.val := by simp [pA, fwdArc_length]
  obtain ⟨pE0, hpE0_path, _, hpE0_le6, hpE0_sup⟩ := short_arc_walk E 1 k
  let pE : G.Walk (A 0) (A i) := pE0.copy hE1 hk
  have heq : pA = pE := hG.eq_of_isPath_add_le_11 pA pE hpA_path
    (by simpa [pE] using hpE0_path) (by simp [pE, hpA_len]; omega)
  have hA1_mem : A 1 ∈ pA.support := by
    rw [Walk.support_copy, fwdArc_support, List.mem_map]
    exact ⟨1, List.mem_range.mpr (by omega), by simp⟩
  rw [heq, Walk.support_copy] at hA1_mem
  obtain ⟨m, hm⟩ := hpE0_sup (A 1) hA1_mem
  have hadj : G.Adj (E 1) (E m) := by
    rw [hE1, hm]
    exact cycle12_adj_step A 0
  rcases cycle12_no_chord hG E hadj with hm2 | hm0
  · subst hm2
    have h1 : B 11 = A 1 := hE2.symm.trans hm
    have h2 : B 11 = B 1 := h1.trans (hAB.eq_le 1 (by decide))
    exact absurd (B.injective h2) (by decide)
  · subst hm0
    have h1 : A 11 = A 1 := hE0.symm.trans hm
    exact absurd (A.injective h1) (by decide)

/-- If `A (12 - d) ∈ range E` for `1 ≤ d ≤ 5`, then `E (1 - t) = A (12 - t)` for all `t ≤ d`. -/
private lemma turn_prefix_A (hG : GoodG G) {A E : (cycleGraph 12).Copy G}
    (hE0 : E 0 = A 11) (hE1 : E 1 = A 0)
    {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5)
    (hmem : A (0 - (d : Fin 12)) ∈ Set.range E) :
    ∀ t : ℕ, t ≤ d → E (1 - (t : Fin 12)) = A (0 - (t : Fin 12)) := by
  obtain ⟨k, hk⟩ := hmem
  let pA : G.Walk (A 0) (A (0 - (d : Fin 12))) := bwdArc A 0 d
  have hpA_path : pA.IsPath := bwdArc_isPath A 0 d (by omega)
  obtain ⟨pE0, hpE0_path, _, hpE0_le6, hpE0_sup⟩ := short_arc_walk E 1 k
  let pE : G.Walk (A 0) (A (0 - (d : Fin 12))) := pE0.copy hE1 hk
  have heq : pA = pE := hG.eq_of_isPath_add_le_11 pA pE hpA_path
    (by simpa [pE] using hpE0_path) (by simp [pA, pE, bwdArc_length]; omega)
  have hall_mem : ∀ t : ℕ, t ≤ d → A (0 - (t : Fin 12)) ∈ Set.range E := by
    intro t ht
    have hsup : A (0 - (t : Fin 12)) ∈ pA.support := by
      rw [bwdArc_support, List.mem_map]
      exact ⟨t, List.mem_range.mpr (by omega), rfl⟩
    rw [heq, Walk.support_copy] at hsup
    exact hpE0_sup _ hsup
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    cases t with
    | zero => simpa using hE1
    | succ s =>
      cases s with
      | zero => simpa [show (-1 : Fin 12) = 11 by decide] using hE0
      | succ r =>
        have hprev : E (1 - ((r + 1 : ℕ) : Fin 12)) = A (0 - ((r + 1 : ℕ) : Fin 12)) :=
          ih (r + 1) (by omega) (by omega)
        have hprev0 : E (1 - (r : Fin 12)) = A (0 - (r : Fin 12)) :=
          ih r (by omega) (by omega)
        have hcur_mem := hall_mem (r + 2) ht
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        have hadj : G.Adj (E (1 - ((r + 1 : ℕ) : Fin 12))) (A (0 - ((r + 2 : ℕ) : Fin 12))) := by
          rw [hprev]
          have hstep : (0 : Fin 12) - ((r + 2 : ℕ) : Fin 12) = (0 - ((r + 1 : ℕ) : Fin 12)) - 1 := by
            rcases hr_cases with rfl | rfl | rfl | rfl <;> decide
          rw [hstep]
          exact cycle12_adj_pred A _
        have hne : A (0 - ((r + 2 : ℕ) : Fin 12)) ≠ E ((1 - ((r + 1 : ℕ) : Fin 12)) + 1) := by
          have hidx : (1 - ((r + 1 : ℕ) : Fin 12)) + 1 = 1 - (r : Fin 12) := by
            rcases hr_cases with rfl | rfl | rfl | rfl <;> decide
          rw [hidx, hprev0]
          intro hEq
          have hfin := A.injective hEq
          rcases hr_cases with rfl | rfl | rfl | rfl <;> exact absurd hfin (by decide)
        have hres := cycle12_step_bwd hG E hcur_mem hadj hne
        have hidx2 : (1 - ((r + 1 : ℕ) : Fin 12)) - 1 = 1 - ((r + 2 : ℕ) : Fin 12) := by
          rcases hr_cases with rfl | rfl | rfl | rfl <;> decide
        rw [hidx2] at hres
        exact hres.symm

/-- Symmetric prefix lemma on `B`. -/
private lemma turn_prefix_B (hG : GoodG G) {B E : (cycleGraph 12).Copy G}
    (hE1 : E 1 = B 0) (hE2 : E 2 = B 11)
    {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5)
    (hmem : B (0 - (d : Fin 12)) ∈ Set.range E) :
    ∀ t : ℕ, t ≤ d → E (1 + (t : Fin 12)) = B (0 - (t : Fin 12)) := by
  let E' := reparam E 2 true
  have hE'0 : E' 0 = B 11 := by simpa [E', reparam] using hE2
  have hE'1 : E' 1 = B 0 := by simpa [E', reparam] using hE1
  have hmem' : B (0 - (d : Fin 12)) ∈ Set.range E' := by
    rw [range_reparam]; exact hmem
  have h := turn_prefix_A hG hE'0 hE'1 hd1 hd5 hmem'
  intro t ht
  have ht' := h t ht
  change E (2 - (1 - (t : Fin 12))) = B (0 - (t : Fin 12)) at ht'
  have hidx : (2 : Fin 12) - (1 - (t : Fin 12)) = 1 + (t : Fin 12) :=
    (by decide : ∀ x : Fin 12, (2 : Fin 12) - (1 - x) = 1 + x) (t : Fin 12)
  rwa [hidx] at ht'

/-- Helper: given two 12-cycles `C, D` intersecting in a consecutive path of length `4`
(`C i = D i` for `i ≤ 4`, and `C i ∈ range D ↔ i ≤ 4`), their symmetric difference is a 16-cycle,
contradicting `hG.h16`. -/
private lemma no_clean_theta4 (hG : GoodG G) {C D : (cycleGraph 12).Copy G}
    (hmem : ∀ i : Fin 12, C i ∈ Set.range D ↔ i.val ≤ 4)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i) : False := by
  -- 16-cycle: [C 4, C 5, C 6, C 7, C 8, C 9, C 10, C 11, C 0, D 11, D 10, D 9, D 8, D 7, D 6, D 5]
  let f : Fin 16 → V := fun i =>
    if i.val ≤ 8 then C ((i.val + 4 : ℕ) : Fin 12)
    else D ((20 - i.val : ℕ) : Fin 12)
  have hD_not_C : ∀ j : Fin 12, 5 ≤ j.val → D j ∉ Set.range C := by
    intro j hj ⟨i, hi⟩
    have hi4 : i.val ≤ 4 := (hmem i).mp ⟨j, hi.symm⟩
    have hDj : D i = D j := (heq i hi4).symm.trans hi
    have hij := D.injective hDj
    subst hij; omega
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val ≤ 8 <;> by_cases hb : b.val ≤ 8
    · simp only [f, ha, hb, ite_true] at hab
      have hfin := C.injective hab
      exact (by decide : ∀ a b : Fin 16, a.val ≤ 8 → b.val ≤ 8 →
        ((a.val + 4 : ℕ) : Fin 12) = ((b.val + 4 : ℕ) : Fin 12) → a = b) a b ha hb hfin
    · simp only [f, ha, hb, ite_true, ite_false] at hab
      have hj5 : 5 ≤ ((20 - b.val : ℕ) : Fin 12).val :=
        (by decide : ∀ b : Fin 16, ¬ b.val ≤ 8 → 5 ≤ ((20 - b.val : ℕ) : Fin 12).val) b hb
      exact absurd ⟨_, hab⟩ (hD_not_C _ hj5)
    · simp only [f, ha, hb, ite_true, ite_false] at hab
      have hj5 : 5 ≤ ((20 - a.val : ℕ) : Fin 12).val :=
        (by decide : ∀ a : Fin 16, ¬ a.val ≤ 8 → 5 ≤ ((20 - a.val : ℕ) : Fin 12).val) a ha
      exact absurd ⟨_, hab.symm⟩ (hD_not_C _ hj5)
    · simp only [f, ha, hb, ite_false] at hab
      have hfin := D.injective hab
      exact (by decide : ∀ a b : Fin 16, ¬ a.val ≤ 8 → ¬ b.val ≤ 8 →
        ((20 - a.val : ℕ) : Fin 12) = ((20 - b.val : ℕ) : Fin 12) → a = b) a b ha hb hfin
  have hadj : ∀ i : Fin 16, G.Adj (f i) (f ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    fin_cases i
    · exact cycle12_adj_step C 4
    · exact cycle12_adj_step C 5
    · exact cycle12_adj_step C 6
    · exact cycle12_adj_step C 7
    · exact cycle12_adj_step C 8
    · exact cycle12_adj_step C 9
    · exact cycle12_adj_step C 10
    · exact cycle12_adj_step C 11
    · change G.Adj (C 0) (D 11); rw [heq 0 (by decide)]; exact cycle12_adj_pred D 0
    · exact cycle12_adj_pred D 11
    · exact cycle12_adj_pred D 10
    · exact cycle12_adj_pred D 9
    · exact cycle12_adj_pred D 8
    · exact cycle12_adj_pred D 7
    · exact cycle12_adj_pred D 6
    · change G.Adj (D 5) (C 4); rw [heq 4 (by decide)]; exact cycle12_adj_pred D 5
  exact hG.no_cycle_copy (by decide : 3 ≤ 16) (Or.inr (Or.inr rfl))
    (cycleCopyOfFun (by decide : 3 ≤ 16) f hinj hadj)

/-- Stage 1 main theorem: any 12-cycle `E` through `A 11 - A 0 - B 11` of a clean `Theta(2)`
pair `(A, B)` intersects `A ∪ B` only in `{A 10, A 11, A 0, B 11, B 10}`. -/
private theorem theta2_turn_structure (hG : GoodG G) {A B E : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE0 : E 0 = A 11) (hE1 : E 1 = A 0) (hE2 : E 2 = B 11) :
    (∀ i : Fin 12, A i ∈ Set.range E → i = 10 ∨ i = 11 ∨ i = 0) ∧
    (∀ j : Fin 12, B j ∈ Set.range E → j = 10 ∨ j = 11 ∨ j = 0) ∧
    (A 10 ∈ Set.range E ↔ E 11 = A 10) ∧
    (B 10 ∈ Set.range E ↔ E 3 = B 10) := by
  have hB0 : E 1 = B 0 := hE1.trans (hAB.eq_le 0 (by decide))
  -- 1. A 1..5 and B 1..5 are avoided
  have hA15 : ∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 5 → A i ∉ Set.range E := fun i h1 h5 =>
    turn_avoids_A1_5 hG hAB hE0 hE1 hE2 h1 h5
  have hB15 : ∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 5 → B j ∉ Set.range E := by
    intro j h1 h5
    let E' := reparam E 2 true
    have hE'0 : E' 0 = B 11 := by simpa [E', reparam] using hE2
    have hE'1 : E' 1 = B 0 := by simpa [E', reparam] using hB0
    have hE'2 : E' 2 = A 11 := by simpa [E', reparam] using hE0
    have hnot := turn_avoids_A1_5 hG hAB.symm hE'0 hE'1 hE'2 h1 h5
    rwa [range_reparam] at hnot
  -- Helper: A 6 ∉ Set.range E (same works for B 6 by symmetry!)
  have hno6 : ∀ (A' B' E' : (cycleGraph 12).Copy G), IsTheta2 A' B' →
      E' 0 = A' 11 → E' 1 = A' 0 → E' 2 = B' 11 →
      (∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 5 → A' i ∉ Set.range E') →
      (∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 5 → B' j ∉ Set.range E') →
      A' 6 ∉ Set.range E' := by
    intro A' B' E' hAB' hE'0 hE'1 hE'2 hA'15 hB'15 h6
    have hB'0 : E' 1 = B' 0 := hE'1.trans (hAB'.eq_le 0 (by decide))
    obtain ⟨k6, hk6⟩ := h6
    -- A' 6 has neighbors A' 5, A' 7 on A' and E' (k6-1), E' (k6+1) on E'; since A' 5 ∉ E', A' 7 ∈ E'!
    have h7 : A' 7 ∈ Set.range E' := by
      by_contra h7n
      have h5n := hA'15 5 (by decide) (by decide)
      exact hG.no_four_distinct_nbrs
        (cycle12_adj_pred A' 6) (cycle12_adj_step A' 6)
        (hk6 ▸ cycle12_adj_pred E' k6) (hk6 ▸ cycle12_adj_step E' k6)
        (fun h => absurd (A'.injective h) (by decide))
        (fun h => h5n ⟨_, h.symm⟩)
        (fun h => h5n ⟨_, h.symm⟩)
        (fun h => h7n ⟨_, h.symm⟩)
        (fun h => h7n ⟨_, h.symm⟩)
        (fun h => absurd (E'.injective h) ((by decide : ∀ k : Fin 12, k - 1 ≠ k + 1) k6))
    have hprefA := turn_prefix_A hG hE'0 hE'1 (d := 5) (by decide) (by decide)
      (by rwa [show (0 : Fin 12) - ((5 : ℕ) : Fin 12) = 7 by decide])
    have hE8 : E' 8 = A' 7 := by
      have h := hprefA 5 (by decide)
      rwa [show (1 : Fin 12) - ((5 : ℕ) : Fin 12) = 8 by decide,
        show (0 : Fin 12) - ((5 : ℕ) : Fin 12) = 7 by decide] at h
    have hE9 : E' 9 = A' 8 := by
      have h := hprefA 4 (by decide)
      rwa [show (1 : Fin 12) - ((4 : ℕ) : Fin 12) = 9 by decide,
        show (0 : Fin 12) - ((4 : ℕ) : Fin 12) = 8 by decide] at h
    have hE10 : E' 10 = A' 9 := by
      have h := hprefA 3 (by decide)
      rwa [show (1 : Fin 12) - ((3 : ℕ) : Fin 12) = 10 by decide,
        show (0 : Fin 12) - ((3 : ℕ) : Fin 12) = 9 by decide] at h
    have hE11 : E' 11 = A' 10 := by
      have h := hprefA 2 (by decide)
      rwa [show (1 : Fin 12) - ((2 : ℕ) : Fin 12) = 11 by decide,
        show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide] at h
    have hE7 : E' 7 = A' 6 := by
      have hadj : G.Adj (E' 8) (A' 6) := by rw [hE8]; exact cycle12_adj_pred A' 7
      have hne : A' 6 ≠ E' (8 + 1) := by
        rw [show (8 : Fin 12) + 1 = 9 by decide, hE9]
        exact fun h => absurd (A'.injective h) (by decide)
      exact (cycle12_step_bwd hG E' ⟨k6, hk6⟩ hadj hne).symm
    -- Now check B' 7, B' 8, B' 9, B' 10 ∈ Set.range E'!
    -- First note B' 6 ∉ Set.range E': all of E' 7..11, 0, 1 are in A', and E' 2..6 have dist ≤ 5 from B' 0
    have hB6 : B' 6 ∉ Set.range E' := by
      rintro ⟨k, hk⟩
      have hnot_A : B' 6 ∉ Set.range A' := fun ⟨i, hi⟩ => by
        have := (hAB'.symm.mem_iff 6).mp ⟨i, hi⟩; simp at this
      have hk_in : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        fin_cases k
        · exact absurd ⟨11, hE'0.symm.trans hk⟩ hnot_A
        · exact absurd ⟨0, hE'1.symm.trans hk⟩ hnot_A
        · exact absurd (B'.injective (hE'2.symm.trans hk)) (by decide)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd ⟨6, hE7.symm.trans hk⟩ hnot_A
        · exact absurd ⟨7, hE8.symm.trans hk⟩ hnot_A
        · exact absurd ⟨8, hE9.symm.trans hk⟩ hnot_A
        · exact absurd ⟨9, hE10.symm.trans hk⟩ hnot_A
        · exact absurd ⟨10, hE11.symm.trans hk⟩ hnot_A
      -- For k ∈ {3, 4, 5, 6}, dist_E'(1, k) = k - 1 ≤ 5, while dist_B'(0, 6) = 6, so two distinct walks sum ≤ 11!
      -- Specifically B' 6 has TWO length-6 paths to B' 0 on B', one via B' 1 (∉ E'!), so sum ≤ 11 gives B' 1 ∈ E'!
      let pB : G.Walk (B' 0) (B' 6) := (fwdArc B' 0 6).copy rfl (by simp)
      have hpB_path : pB.IsPath := by simpa [pB] using fwdArc_isPath B' 0 6 (by decide)
      obtain ⟨pE0, hpE0_path, hpE0_len, _, hpE0_sup⟩ := short_arc_walk E' 1 k
      have hpE0_le5 : pE0.length ≤ 5 := by
        rw [hpE0_len]; rcases hk_in with rfl | rfl | rfl | rfl <;> decide
      let pE : G.Walk (B' 0) (B' 6) := pE0.copy hB'0 hk
      have heq := hG.eq_of_isPath_add_le_11 pB pE hpB_path
        (by simpa [pE] using hpE0_path) (by simp [pB, pE, fwdArc_length]; omega)
      have hB1_mem : B' 1 ∈ pB.support := by
        rw [Walk.support_copy, fwdArc_support, List.mem_map]
        exact ⟨1, List.mem_range.mpr (by decide), by simp⟩
      rw [heq, Walk.support_copy] at hB1_mem
      exact hB'15 1 (by decide) (by decide) (hpE0_sup _ hB1_mem)
    -- Now split on B' 7, B' 8, B' 9, B' 10 ∈ Set.range E'!
    by_cases hB7 : B' 7 ∈ Set.range E'
    · have hprefB := turn_prefix_B hG hB'0 hE'2 (d := 5) (by decide) (by decide)
        (by rwa [show (0 : Fin 12) - ((5 : ℕ) : Fin 12) = 7 by decide])
      -- B' and E' form CleanTheta 5!
      let C1 := reparam B' 0 true
      let C2 := reparam E' 1 false
      have hC_eq : ∀ i : Fin 12, i.val ≤ 5 → C1 i = C2 i := by
        intro i hi
        change B' (0 - i) = E' (1 + i)
        have := hprefB i.val hi
        rw [fin12_cast_val] at this
        exact this.symm
      have hC_mem : ∀ i : Fin 12, C1 i ∈ Set.range C2 ↔ i.val ≤ 5 := by
        intro i
        rw [range_reparam]
        change B' (0 - i) ∈ Set.range E' ↔ i.val ≤ 5
        constructor
        · intro hm
          by_contra hgt
          have h611 : (0 - i).val = 6 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 5) :=
            (by decide : ∀ i : Fin 12, ¬ i.val ≤ 5 → (0 - i).val = 6 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 5)) i hgt
          rcases h611 with h6' | ⟨h1', h5'⟩
          · have : 0 - i = 6 := Fin.ext h6'; rw [this] at hm; exact hB6 hm
          · exact hB'15 (0 - i) h1' h5' hm
        · intro hi; exact ⟨1 + i, (hC_eq i hi).symm⟩
      exact hG.h5 ⟨C1, C2, hC_mem, hC_eq⟩
    · by_cases hB8 : B' 8 ∈ Set.range E'
      · have hprefB := turn_prefix_B hG hB'0 hE'2 (d := 4) (by decide) (by decide)
          (by rwa [show (0 : Fin 12) - ((4 : ℕ) : Fin 12) = 8 by decide])
        let C1 := reparam B' 0 true
        let C2 := reparam E' 1 false
        have hC_eq : ∀ i : Fin 12, i.val ≤ 4 → C1 i = C2 i := by
          intro i hi; change B' (0 - i) = E' (1 + i)
          have := hprefB i.val hi; rw [fin12_cast_val] at this; exact this.symm
        have hC_mem : ∀ i : Fin 12, C1 i ∈ Set.range C2 ↔ i.val ≤ 4 := by
          intro i; rw [range_reparam]; change B' (0 - i) ∈ Set.range E' ↔ i.val ≤ 4
          constructor
          · intro hm; by_contra hgt
            have : 0 - i = 7 ∨ 0 - i = 6 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 5) :=
              (by decide : ∀ i : Fin 12, ¬ i.val ≤ 4 →
                0 - i = 7 ∨ 0 - i = 6 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 5)) i hgt
            rcases this with h7' | h6' | ⟨h1', h5'⟩
            · rw [h7'] at hm; exact hB7 hm
            · rw [h6'] at hm; exact hB6 hm
            · exact hB'15 (0 - i) h1' h5' hm
          · intro hi; exact ⟨1 + i, (hC_eq i hi).symm⟩
        exact no_clean_theta4 hG hC_mem hC_eq
      · by_cases hB9 : B' 9 ∈ Set.range E'
        · have hprefB := turn_prefix_B hG hB'0 hE'2 (d := 3) (by decide) (by decide)
            (by rwa [show (0 : Fin 12) - ((3 : ℕ) : Fin 12) = 9 by decide])
          let C1 := reparam B' 0 true
          let C2 := reparam E' 1 false
          have hC_eq : ∀ i : Fin 12, i.val ≤ 3 → C1 i = C2 i := by
            intro i hi; change B' (0 - i) = E' (1 + i)
            have := hprefB i.val hi; rw [fin12_cast_val] at this; exact this.symm
          have hC_mem : ∀ i : Fin 12, C1 i ∈ Set.range C2 ↔ i.val ≤ 3 := by
            intro i; rw [range_reparam]; change B' (0 - i) ∈ Set.range E' ↔ i.val ≤ 3
            constructor
            · intro hm; by_contra hgt
              have : 0 - i = 8 ∨ 0 - i = 7 ∨ 0 - i = 6 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 5) :=
                (by decide : ∀ i : Fin 12, ¬ i.val ≤ 3 →
                  0 - i = 8 ∨ 0 - i = 7 ∨ 0 - i = 6 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 5)) i hgt
              rcases this with h8' | h7' | h6' | ⟨h1', h5'⟩
              · rw [h8'] at hm; exact hB8 hm
              · rw [h7'] at hm; exact hB7 hm
              · rw [h6'] at hm; exact hB6 hm
              · exact hB'15 (0 - i) h1' h5' hm
            · intro hi; exact ⟨1 + i, (hC_eq i hi).symm⟩
          exact hG.h3 ⟨C1, C2, hC_mem, hC_eq⟩
        · -- Build the 12-cycle C' := [B' 11, A' 0, A' 1, A' 2, A' 3, A' 4, A' 5, A' 6, E' 6, E' 5, E' 4, E' 3]
          -- Note E' 3..6 are disjoint from A' (since E' 7..11,0,1 = A' 6..11,0 and A' 1..5 ∉ E')
          -- And their only possible B'-vertex is E' 3 = B' 10!
          let fC' : Fin 12 → V := fun i =>
            if i.val = 0 then B' 11
            else if i.val ≤ 7 then A' ((i.val - 1 : ℕ) : Fin 12)
            else E' ((14 - i.val : ℕ) : Fin 12)
          have hE36_notA : ∀ j : Fin 12, 3 ≤ j.val → j.val ≤ 6 → E' j ∉ Set.range A' := by
            intro j hj3 hj6 ⟨a, ha⟩
            have ha_cases : a = 0 ∨ (1 ≤ a.val ∧ a.val ≤ 5) ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 := by
              have := a.isLt; omega
            rcases ha_cases with rfl | ⟨h1, h5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (E'.injective (ha.symm.trans hE'1.symm)) (by omega)
            · exact hA'15 a h1 h5 ⟨j, ha.symm⟩
            · exact absurd (E'.injective (ha.symm.trans hE7.symm)) (by omega)
            · exact absurd (E'.injective (ha.symm.trans hE8.symm)) (by omega)
            · exact absurd (E'.injective (ha.symm.trans hE9.symm)) (by omega)
            · exact absurd (E'.injective (ha.symm.trans hE10.symm)) (by omega)
            · exact absurd (E'.injective (ha.symm.trans hE11.symm)) (by omega)
            · exact absurd (E'.injective (ha.symm.trans hE'0.symm)) (by omega)
          have hfC'_inj : Function.Injective fC' := by
            intro a b hab
            have hB11_notA : B' 11 ∉ Set.range A' := fun ⟨i, hi⟩ => by
              have := (hAB'.symm.mem_iff 11).mp ⟨i, hi⟩; simp at this
            by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
            · exact Fin.ext (by omega)
            · by_cases hb7 : b.val ≤ 7
              · simp only [fC', ha0, hb0, hb7, ite_true, ite_false] at hab
                exact absurd ⟨_, hab.symm⟩ hB11_notA
              · simp only [fC', ha0, hb0, hb7, ite_true, ite_false] at hab
                have hfin := E'.injective (hE'2.trans hab)
                exact absurd hfin ((by decide : ∀ b : Fin 12, ¬ b.val = 0 → ¬ b.val ≤ 7 →
                  (2 : Fin 12) ≠ ((14 - b.val : ℕ) : Fin 12)) b hb0 hb7)
            · by_cases ha7 : a.val ≤ 7
              · simp only [fC', ha0, ha7, hb0, ite_true, ite_false] at hab
                exact absurd ⟨_, hab⟩ hB11_notA
              · simp only [fC', ha0, ha7, hb0, ite_true, ite_false] at hab
                have hfin := E'.injective (hE'2.trans hab.symm)
                exact absurd hfin ((by decide : ∀ a : Fin 12, ¬ a.val = 0 → ¬ a.val ≤ 7 →
                  (2 : Fin 12) ≠ ((14 - a.val : ℕ) : Fin 12)) a ha0 ha7)
            · by_cases ha7 : a.val ≤ 7 <;> by_cases hb7 : b.val ≤ 7
              · simp only [fC', ha0, ha7, hb0, hb7, ite_true, ite_false] at hab
                have hfin := A'.injective hab
                exact (by decide : ∀ a b : Fin 12, ¬ a.val = 0 → a.val ≤ 7 → ¬ b.val = 0 → b.val ≤ 7 →
                  ((a.val - 1 : ℕ) : Fin 12) = ((b.val - 1 : ℕ) : Fin 12) → a = b) a b ha0 ha7 hb0 hb7 hfin
              · simp only [fC', ha0, ha7, hb0, hb7, ite_true, ite_false] at hab
                have hj3 : 3 ≤ ((14 - b.val : ℕ) : Fin 12).val :=
                  (by decide : ∀ b : Fin 12, ¬ b.val ≤ 7 → 3 ≤ ((14 - b.val : ℕ) : Fin 12).val) b hb7
                have hj6 : ((14 - b.val : ℕ) : Fin 12).val ≤ 6 :=
                  (by decide : ∀ b : Fin 12, ¬ b.val ≤ 7 → ((14 - b.val : ℕ) : Fin 12).val ≤ 6) b hb7
                exact absurd ⟨_, hab⟩ (hE36_notA _ hj3 hj6)
              · simp only [fC', ha0, ha7, hb0, hb7, ite_true, ite_false] at hab
                have hj3 : 3 ≤ ((14 - a.val : ℕ) : Fin 12).val :=
                  (by decide : ∀ a : Fin 12, ¬ a.val ≤ 7 → 3 ≤ ((14 - a.val : ℕ) : Fin 12).val) a ha7
                have hj6 : ((14 - a.val : ℕ) : Fin 12).val ≤ 6 :=
                  (by decide : ∀ a : Fin 12, ¬ a.val ≤ 7 → ((14 - a.val : ℕ) : Fin 12).val ≤ 6) a ha7
                exact absurd ⟨_, hab.symm⟩ (hE36_notA _ hj3 hj6)
              · simp only [fC', ha0, ha7, hb0, hb7, ite_false] at hab
                have hfin := E'.injective hab
                exact (by decide : ∀ a b : Fin 12, ¬ a.val ≤ 7 → ¬ b.val ≤ 7 →
                  ((14 - a.val : ℕ) : Fin 12) = ((14 - b.val : ℕ) : Fin 12) → a = b) a b ha7 hb7 hfin
          have hfC'_adj : ∀ i : Fin 12, G.Adj (fC' i) (fC' ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩) := by
            intro i; fin_cases i
            · change G.Adj (B' 11) (A' 0); rw [hAB'.eq_le 0 (by decide)]; exact cycle12_adj_step B' 11
            · exact cycle12_adj_step A' 0
            · exact cycle12_adj_step A' 1
            · exact cycle12_adj_step A' 2
            · exact cycle12_adj_step A' 3
            · exact cycle12_adj_step A' 4
            · exact cycle12_adj_step A' 5
            · change G.Adj (A' 6) (E' 6); rw [← hE7]; exact cycle12_adj_pred E' 7
            · exact cycle12_adj_pred E' 6
            · exact cycle12_adj_pred E' 5
            · exact cycle12_adj_pred E' 4
            · change G.Adj (E' 3) (B' 11); rw [← hE'2]; exact cycle12_adj_pred E' 3
          let C' : (cycleGraph 12).Copy G := cycleCopyOfFun (by decide : 3 ≤ 12) fC' hfC'_inj hfC'_adj
          by_cases hB10 : B' 10 ∈ Set.range E'
          · -- E' 3 = B' 10, so C' and B' share {B' 10, B' 11, B' 0, B' 1, B' 2} (length 4 -> C_16)!
            have hE3 : E' 3 = B' 10 := by
              have h := turn_prefix_B hG hB'0 hE'2 (d := 2) (by decide) (by decide)
                (by rwa [show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide]) 2 (by decide)
              rwa [show (1 : Fin 12) + ((2 : ℕ) : Fin 12) = 3 by decide,
                show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide] at h
            let D1 := reparam C' 11 false
            let D2 := reparam B' 10 false
            have hD_eq : ∀ i : Fin 12, i.val ≤ 4 → D1 i = D2 i := by
              intro i hi
              fin_cases i
              · simpa [D1, D2, reparam, C', cycleCopyOfFun, fC'] using hE3
              · rfl
              · exact hAB'.eq_le 0 (by decide)
              · exact hAB'.eq_le 1 (by decide)
              · exact hAB'.eq_le 2 (by decide)
              all_goals exact absurd hi (by decide)
            have hD_mem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 4 := by
              intro i; rw [range_reparam]
              constructor
              · intro hm; by_contra hgt
                have h511 : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 :=
                  (by decide : ∀ i : Fin 12, ¬ i.val ≤ 4 →
                    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) i hgt
                rcases h511 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · change A' 3 ∈ Set.range B' at hm; exact absurd ((hAB'.mem_iff 3).mp hm) (by decide)
                · change A' 4 ∈ Set.range B' at hm; exact absurd ((hAB'.mem_iff 4).mp hm) (by decide)
                · change A' 5 ∈ Set.range B' at hm; exact absurd ((hAB'.mem_iff 5).mp hm) (by decide)
                · change A' 6 ∈ Set.range B' at hm; exact absurd ((hAB'.mem_iff 6).mp hm) (by decide)
                · change E' 6 ∈ Set.range B' at hm
                  obtain ⟨j, hj⟩ := hm
                  have hj_cases : j = 0 ∨ (1 ≤ j.val ∧ j.val ≤ 5) ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
                    have := j.isLt; omega
                  rcases hj_cases with rfl | ⟨h1, h5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd (E'.injective (hj.symm.trans hB'0.symm)) (by decide)
                  · exact hB'15 j h1 h5 ⟨6, hj.symm⟩
                  · exact hB6 ⟨6, hj.symm⟩
                  · exact hB7 ⟨6, hj.symm⟩
                  · exact hB8 ⟨6, hj.symm⟩
                  · exact hB9 ⟨6, hj.symm⟩
                  · exact absurd (E'.injective (hj.symm.trans hE3.symm)) (by decide)
                  · exact absurd (E'.injective (hj.symm.trans hE'2.symm)) (by decide)
                · change E' 5 ∈ Set.range B' at hm
                  obtain ⟨j, hj⟩ := hm
                  have hj_cases : j = 0 ∨ (1 ≤ j.val ∧ j.val ≤ 5) ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
                    have := j.isLt; omega
                  rcases hj_cases with rfl | ⟨h1, h5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd (E'.injective (hj.symm.trans hB'0.symm)) (by decide)
                  · exact hB'15 j h1 h5 ⟨5, hj.symm⟩
                  · exact hB6 ⟨5, hj.symm⟩
                  · exact hB7 ⟨5, hj.symm⟩
                  · exact hB8 ⟨5, hj.symm⟩
                  · exact hB9 ⟨5, hj.symm⟩
                  · exact absurd (E'.injective (hj.symm.trans hE3.symm)) (by decide)
                  · exact absurd (E'.injective (hj.symm.trans hE'2.symm)) (by decide)
                · change E' 4 ∈ Set.range B' at hm
                  obtain ⟨j, hj⟩ := hm
                  have hj_cases : j = 0 ∨ (1 ≤ j.val ∧ j.val ≤ 5) ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
                    have := j.isLt; omega
                  rcases hj_cases with rfl | ⟨h1, h5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd (E'.injective (hj.symm.trans hB'0.symm)) (by decide)
                  · exact hB'15 j h1 h5 ⟨4, hj.symm⟩
                  · exact hB6 ⟨4, hj.symm⟩
                  · exact hB7 ⟨4, hj.symm⟩
                  · exact hB8 ⟨4, hj.symm⟩
                  · exact hB9 ⟨4, hj.symm⟩
                  · exact absurd (E'.injective (hj.symm.trans hE3.symm)) (by decide)
                  · exact absurd (E'.injective (hj.symm.trans hE'2.symm)) (by decide)
              · intro hi; exact ⟨10 + i, (hD_eq i hi).symm⟩
            exact no_clean_theta4 hG hD_mem hD_eq
          · -- B' 10 ∉ E', so C' and B' share {B' 11, B' 0, B' 1, B' 2} (CleanTheta 3)!
            let D2 := reparam B' 11 false
            have hD_eq : ∀ i : Fin 12, i.val ≤ 3 → C' i = D2 i := by
              intro i hi
              fin_cases i
              · rfl
              · exact hAB'.eq_le 0 (by decide)
              · exact hAB'.eq_le 1 (by decide)
              · exact hAB'.eq_le 2 (by decide)
              all_goals exact absurd hi (by decide)
            have hD_mem : ∀ i : Fin 12, C' i ∈ Set.range D2 ↔ i.val ≤ 3 := by
              intro i; rw [range_reparam]
              constructor
              · intro hm; by_contra hgt
                have hE_notB : ∀ t : Fin 12, t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 → E' t ∉ Set.range B' := by
                  intro t ht ⟨j, hj⟩
                  have hj_cases : j = 0 ∨ (1 ≤ j.val ∧ j.val ≤ 5) ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
                    have := j.isLt; omega
                  rcases hj_cases with rfl | ⟨h1, h5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
                  · have := E'.injective (hj.symm.trans hB'0.symm); rcases ht with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
                  · exact hB'15 j h1 h5 ⟨t, hj.symm⟩
                  · exact hB6 ⟨t, hj.symm⟩
                  · exact hB7 ⟨t, hj.symm⟩
                  · exact hB8 ⟨t, hj.symm⟩
                  · exact hB9 ⟨t, hj.symm⟩
                  · exact hB10 ⟨t, hj.symm⟩
                  · have := E'.injective (hj.symm.trans hE'2.symm); rcases ht with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
                have h411 : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 :=
                  (by decide : ∀ i : Fin 12, ¬ i.val ≤ 3 →
                    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) i hgt
                rcases h411 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd ((hAB'.mem_iff 3).mp hm) (by decide)
                · exact absurd ((hAB'.mem_iff 4).mp hm) (by decide)
                · exact absurd ((hAB'.mem_iff 5).mp hm) (by decide)
                · exact absurd ((hAB'.mem_iff 6).mp hm) (by decide)
                · exact hE_notB 6 (Or.inr (Or.inr (Or.inr rfl))) hm
                · exact hE_notB 5 (Or.inr (Or.inr (Or.inl rfl))) hm
                · exact hE_notB 4 (Or.inr (Or.inl rfl)) hm
                · exact hE_notB 3 (Or.inl rfl) hm
              · intro hi; exact ⟨11 + i, (hD_eq i hi).symm⟩
            exact hG.h3 ⟨C', D2, hD_mem, hD_eq⟩
  -- Apply hno6 to A and B
  have hA6 : A 6 ∉ Set.range E := hno6 A B E hAB hE0 hE1 hE2 hA15 hB15
  have hB6 : B 6 ∉ Set.range E := by
    let E' := reparam E 2 true
    have hE'0 : E' 0 = B 11 := by simpa [E', reparam] using hE2
    have hE'1 : E' 1 = B 0 := by simpa [E', reparam] using hB0
    have hE'2 : E' 2 = A 11 := by simpa [E', reparam] using hE0
    have hA'15 : ∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 5 → B j ∉ Set.range E' := by
      intro j h1 h5; rw [range_reparam]; exact hB15 j h1 h5
    have hB'15 : ∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 5 → A i ∉ Set.range E' := by
      intro i h1 h5; rw [range_reparam]; exact hA15 i h1 h5
    have h := hno6 B A E' hAB.symm hE'0 hE'1 hE'2 hA'15 hB'15
    rwa [range_reparam] at h
  -- Helper: given A' 1..6 ∉ E', also A' 7, A' 8, A' 9 ∉ E'!
  have hno789 : ∀ (A' E' : (cycleGraph 12).Copy G),
      E' 0 = A' 11 → E' 1 = A' 0 →
      (∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 6 → A' i ∉ Set.range E') →
      A' 7 ∉ Set.range E' ∧ A' 8 ∉ Set.range E' ∧ A' 9 ∉ Set.range E' := by
    intro A' E' h0 h1 h16
    have h7 : A' 7 ∉ Set.range E' := by
      intro hm
      have hp := turn_prefix_A hG h0 h1 (d := 5) (by decide) (by decide)
        (by rwa [show (0 : Fin 12) - ((5 : ℕ) : Fin 12) = 7 by decide])
      let C1 := reparam A' 0 true
      let C2 := reparam E' 1 true
      have hEq : ∀ i : Fin 12, i.val ≤ 5 → C1 i = C2 i := by
        intro i hi; change A' (0 - i) = E' (1 - i)
        have := hp i.val hi; rw [fin12_cast_val] at this; exact this.symm
      have hMem : ∀ i : Fin 12, C1 i ∈ Set.range C2 ↔ i.val ≤ 5 := by
        intro i; rw [range_reparam]; change A' (0 - i) ∈ Set.range E' ↔ i.val ≤ 5
        constructor
        · intro h; by_contra hgt
          exact h16 (0 - i)
            ((by decide : ∀ i : Fin 12, ¬ i.val ≤ 5 → 1 ≤ (0 - i).val) i hgt)
            ((by decide : ∀ i : Fin 12, ¬ i.val ≤ 5 → (0 - i).val ≤ 6) i hgt) h
        · intro hi; exact ⟨1 - i, (hEq i hi).symm⟩
      exact hG.h5 ⟨C1, C2, hMem, hEq⟩
    have h8 : A' 8 ∉ Set.range E' := by
      intro hm
      have hp := turn_prefix_A hG h0 h1 (d := 4) (by decide) (by decide)
        (by rwa [show (0 : Fin 12) - ((4 : ℕ) : Fin 12) = 8 by decide])
      let C1 := reparam A' 0 true
      let C2 := reparam E' 1 true
      have hEq : ∀ i : Fin 12, i.val ≤ 4 → C1 i = C2 i := by
        intro i hi; change A' (0 - i) = E' (1 - i)
        have := hp i.val hi; rw [fin12_cast_val] at this; exact this.symm
      have hMem : ∀ i : Fin 12, C1 i ∈ Set.range C2 ↔ i.val ≤ 4 := by
        intro i; rw [range_reparam]; change A' (0 - i) ∈ Set.range E' ↔ i.val ≤ 4
        constructor
        · intro h; by_contra hgt
          have : 0 - i = 7 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 6) :=
            (by decide : ∀ i : Fin 12, ¬ i.val ≤ 4 →
              0 - i = 7 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 6)) i hgt
          rcases this with h7' | ⟨h1', h6'⟩
          · rw [h7'] at h; exact h7 h
          · exact h16 (0 - i) h1' h6' h
        · intro hi; exact ⟨1 - i, (hEq i hi).symm⟩
      exact no_clean_theta4 hG hMem hEq
    have h9 : A' 9 ∉ Set.range E' := by
      intro hm
      have hp := turn_prefix_A hG h0 h1 (d := 3) (by decide) (by decide)
        (by rwa [show (0 : Fin 12) - ((3 : ℕ) : Fin 12) = 9 by decide])
      let C1 := reparam A' 0 true
      let C2 := reparam E' 1 true
      have hEq : ∀ i : Fin 12, i.val ≤ 3 → C1 i = C2 i := by
        intro i hi; change A' (0 - i) = E' (1 - i)
        have := hp i.val hi; rw [fin12_cast_val] at this; exact this.symm
      have hMem : ∀ i : Fin 12, C1 i ∈ Set.range C2 ↔ i.val ≤ 3 := by
        intro i; rw [range_reparam]; change A' (0 - i) ∈ Set.range E' ↔ i.val ≤ 3
        constructor
        · intro h; by_contra hgt
          have : 0 - i = 8 ∨ 0 - i = 7 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 6) :=
            (by decide : ∀ i : Fin 12, ¬ i.val ≤ 3 →
              0 - i = 8 ∨ 0 - i = 7 ∨ (1 ≤ (0 - i).val ∧ (0 - i).val ≤ 6)) i hgt
          rcases this with h8' | h7' | ⟨h1', h6'⟩
          · rw [h8'] at h; exact h8 h
          · rw [h7'] at h; exact h7 h
          · exact h16 (0 - i) h1' h6' h
        · intro hi; exact ⟨1 - i, (hEq i hi).symm⟩
      exact hG.h3 ⟨C1, C2, hMem, hEq⟩
    exact ⟨h7, h8, h9⟩
  have hA16 : ∀ i : Fin 12, 1 ≤ i.val → i.val ≤ 6 → A i ∉ Set.range E := by
    intro i h1 h6
    by_cases h5 : i.val ≤ 5
    · exact hA15 i h1 h5
    · have : i = 6 := Fin.ext (by omega); subst this; exact hA6
  have hB16 : ∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 6 → B j ∉ Set.range E := by
    intro j h1 h6
    by_cases h5 : j.val ≤ 5
    · exact hB15 j h1 h5
    · have : j = 6 := Fin.ext (by omega); subst this; exact hB6
  obtain ⟨hA7, hA8, hA9⟩ := hno789 A E hE0 hE1 hA16
  have hB789 : B 7 ∉ Set.range E ∧ B 8 ∉ Set.range E ∧ B 9 ∉ Set.range E := by
    let E' := reparam E 2 true
    have h := hno789 B E' (by simpa [E', reparam] using hE2) (by simpa [E', reparam] using hB0)
      (fun j h1 h6 => by rw [range_reparam]; exact hB16 j h1 h6)
    rw [range_reparam] at h; exact h
  obtain ⟨hB7, hB8, hB9⟩ := hB789
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hm
    by_contra hne
    have : (1 ≤ i.val ∧ i.val ≤ 6) ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
      have := i.isLt; push Not at hne
      have h10 : i.val ≠ 10 := fun h => hne.1 (Fin.ext h)
      have h11 : i.val ≠ 11 := fun h => hne.2.1 (Fin.ext h)
      have h0 : i.val ≠ 0 := fun h => hne.2.2 (Fin.ext h)
      by_cases h6 : i.val ≤ 6
      · exact Or.inl ⟨by omega, h6⟩
      · have : i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
        rcases this with h | h | h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases this with ⟨h1, h6⟩ | rfl | rfl | rfl
    · exact hA16 i h1 h6 hm
    · exact hA7 hm
    · exact hA8 hm
    · exact hA9 hm
  · intro j hm
    by_contra hne
    have : (1 ≤ j.val ∧ j.val ≤ 6) ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
      have := j.isLt; push Not at hne
      have h10 : j.val ≠ 10 := fun h => hne.1 (Fin.ext h)
      have h11 : j.val ≠ 11 := fun h => hne.2.1 (Fin.ext h)
      have h0 : j.val ≠ 0 := fun h => hne.2.2 (Fin.ext h)
      by_cases h6 : j.val ≤ 6
      · exact Or.inl ⟨by omega, h6⟩
      · have : j.val = 7 ∨ j.val = 8 ∨ j.val = 9 := by omega
        rcases this with h | h | h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases this with ⟨h1, h6⟩ | rfl | rfl | rfl
    · exact hB16 j h1 h6 hm
    · exact hB7 hm
    · exact hB8 hm
    · exact hB9 hm
  · constructor
    · intro hm
      have h := turn_prefix_A hG hE0 hE1 (d := 2) (by decide) (by decide)
        (by rwa [show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide]) 2 (by decide)
      rwa [show (1 : Fin 12) - ((2 : ℕ) : Fin 12) = 11 by decide,
        show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide] at h
    · intro heq; exact ⟨11, heq⟩
  · constructor
    · intro hm
      have h := turn_prefix_B hG hB0 hE2 (d := 2) (by decide) (by decide)
        (by rwa [show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide]) 2 (by decide)
      rwa [show (1 : Fin 12) + ((2 : ℕ) : Fin 12) = 3 by decide,
        show (0 : Fin 12) - ((2 : ℕ) : Fin 12) = 10 by decide] at h
    · intro heq; exact ⟨3, heq⟩

end Stage1


section Stage2

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Bundled Stage 1 data for `E` at the `A 0` turn of `(A, B)`. -/
private structure TurnData (A B E : (cycleGraph 12).Copy G) : Prop where
  e0 : E 0 = A 11
  e1 : E 1 = A 0
  e2 : E 2 = B 11
  hitA : ∀ i : Fin 12, A i ∈ Set.range E → i = 10 ∨ i = 11 ∨ i = 0
  hitB : ∀ j : Fin 12, B j ∈ Set.range E → j = 10 ∨ j = 11 ∨ j = 0
  a10_iff : A 10 ∈ Set.range E ↔ E 11 = A 10
  b10_iff : B 10 ∈ Set.range E ↔ E 3 = B 10

private lemma mkTurnData (hG : GoodG G) {A B E : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (h0 : E 0 = A 11) (h1 : E 1 = A 0) (h2 : E 2 = B 11) :
    TurnData A B E := by
  obtain ⟨hA, hB, ha10, hb10⟩ := theta2_turn_structure hG hAB h0 h1 h2
  exact ⟨h0, h1, h2, hA, hB, ha10, hb10⟩

private lemma TurnData.symm {A B E : (cycleGraph 12).Copy G} (hAB : IsTheta2 A B)
    (hE : TurnData A B E) : TurnData B A (reparam E 2 true) where
  e0 := by simpa [reparam] using hE.e2
  e1 := by simpa [reparam] using hE.e1.trans (hAB.eq_le 0 (by decide))
  e2 := by simpa [reparam] using hE.e0
  hitA := fun j hj => by rw [range_reparam] at hj; exact hE.hitB j hj
  hitB := fun i hi => by rw [range_reparam] at hi; exact hE.hitA i hi
  a10_iff := by
    rw [range_reparam, hE.b10_iff]
    change E 3 = B 10 ↔ E (2 - 11) = B 10
    have : (2 : Fin 12) - 11 = 3 := by decide
    rw [this]
  b10_iff := by
    rw [range_reparam, hE.a10_iff]
    change E 11 = A 10 ↔ E (2 - 3) = A 10
    have : (2 : Fin 12) - 3 = 11 := by decide
    rw [this]

/-- Distance from index `1` on `Fin 12`. -/
private def distFrom1 (i : Fin 12) : ℕ := min (i - 1).val (1 - i).val

/-- Helper: combine a walk `pE` from `A 0` to `x` along `E` and `pF` from `A 2` to `x` along `F`
(disjoint except at `x`, and avoiding `A 1`) with `[A 2, A 1, A 0]` into a simple cycle of length
`pE.length + pF.length + 2`. -/
private lemma combine_EF_cycle (hG : GoodG G) {A : (cycleGraph 12).Copy G} {x : V}
    (pE : G.Walk (A 0) x) (hpE : pE.IsPath)
    (pF : G.Walk (A 2) x) (hpF : pF.IsPath)
    (h1E : A 1 ∉ pE.support) (h1F : A 1 ∉ pF.support)
    (hdisj : ∀ y ∈ pE.support, y ∈ pF.support → y = x)
    (hx_ne0 : x ≠ A 0) (hx_ne2 : x ≠ A 2) :
    ∃ c : (cycleGraph (pE.length + pF.length + 2)).Copy G,
      ∀ i : Fin (pE.length + pF.length + 2),
        c i = (pE.support ++ pF.support.reverse.tail ++ [A 1])[i.val]'(by
          simp only [List.length_append, List.length_tail, List.length_reverse,
            List.length_singleton, Walk.length_support]
          have := i.isLt; omega) := by
  let L : List V := pE.support ++ pF.support.reverse.tail ++ [A 1]
  have hpF_ne : pF.support ≠ [] := Walk.support_ne_nil pF
  have hpE_ne : pE.support ≠ [] := Walk.support_ne_nil pE
  have hL_len : L.length = pE.length + pF.length + 2 := by
    simp only [L, List.length_append, List.length_tail, List.length_reverse,
      List.length_singleton, Walk.length_support]
    omega
  have hpF_rev_head : pF.support.reverse.head (List.reverse_ne_nil_iff.mpr hpF_ne) = x := by
    rw [List.head_reverse]; exact Walk.getLast_support pF
  have hpF_rev_cons : x :: pF.support.reverse.tail = pF.support.reverse := by
    have h := List.cons_head_tail (List.reverse_ne_nil_iff.mpr hpF_ne)
    rwa [hpF_rev_head] at h
  have htail_sub : ∀ y ∈ pF.support.reverse.tail, y ∈ pF.support ∧ y ≠ x := by
    intro y hy
    have hnd : pF.support.reverse.Nodup := List.nodup_reverse.mpr hpF.support_nodup
    rw [← hpF_rev_cons, List.nodup_cons] at hnd
    have hmem : y ∈ pF.support.reverse := by rw [← hpF_rev_cons]; exact List.mem_cons_of_mem _ hy
    exact ⟨List.mem_reverse.mp hmem, fun h => hnd.1 (h ▸ hy)⟩
  have hL_nd : L.Nodup := by
    simp only [L]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hpE.support_nodup, ?_, ?_⟩, List.nodup_singleton (A 1), ?_⟩
    · have hnd := List.nodup_reverse.mpr hpF.support_nodup
      rw [← hpF_rev_cons, List.nodup_cons] at hnd
      exact hnd.2
    · intro y hy1 z hz2 rfl
      obtain ⟨hzF, hzx⟩ := htail_sub y hz2
      exact hzx (hdisj y hy1 hzF)
    · intro y hy1 z hz2 rfl
      rw [List.mem_singleton] at hz2; subst hz2
      rw [List.mem_append] at hy1
      rcases hy1 with h1 | h2
      · exact h1E h1
      · exact h1F (htail_sub _ h2).1
  have hpF_pos : 1 ≤ pF.length := by
    by_contra h0
    have h0' : pF.length = 0 := by omega
    exact hx_ne2 (Walk.eq_of_length_eq_zero h0').symm
  have hpE_pos : 1 ≤ pE.length := by
    by_contra h0
    have h0' : pE.length = 0 := by omega
    exact hx_ne0 (Walk.eq_of_length_eq_zero h0').symm
  have h3 : 3 ≤ L.length := by omega
  -- Walk along pF.reverse has support pF.support.reverse!
  have hpF_rev_sup : pF.reverse.support = pF.support.reverse := Walk.support_reverse pF
  have hrev_get : ∀ {L1 L2 : List V} (h : L1 = L2) (k : ℕ) (hk1 : k < L1.length) (hk2 : k < L2.length),
      L1[k]'hk1 = L2[k]'hk2 := by
    rintro L1 _ rfl k hk1 hk2; rfl
  have hL_adj : ∀ (i : ℕ) (hi : i < L.length),
      G.Adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hnE : pE.support.length = pE.length + 1 := Walk.length_support pE
    have hnF0 : pF.support.length = pF.length + 1 := Walk.length_support pF
    have hnF : pF.support.reverse.tail.length = pF.length := by
      simp [Walk.length_support]
    have hlen1 : (pE.support ++ pF.support.reverse.tail).length = pE.length + pF.length + 1 := by
      simp [hnE, hnF]; omega
    by_cases h1 : i + 1 < pE.support.length
    · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [L, hmod, List.getElem_append_left (by omega : i < (pE.support ++ pF.support.reverse.tail).length),
        List.getElem_append_left (by omega : i + 1 < (pE.support ++ pF.support.reverse.tail).length),
        List.getElem_append_left (by omega : i < pE.support.length),
        List.getElem_append_left h1]
      exact walk_adj_getElem_succ pE i h1
    · by_cases h2 : i < pE.support.length
      · -- i = pE.support.length - 1, so L[i] = x, L[i+1] = pF.reverse.support[1]
        have hmod : (i + 1) % L.length = pE.support.length := by
          have : i + 1 = pE.support.length := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hi_last : pE.support[i]'h2 = x := by
          have := Walk.getLast_support pE
          rw [List.getLast_eq_getElem] at this
          simpa [show i = pE.support.length - 1 by omega] using this
        have hstep := walk_adj_getElem_succ pF.reverse 0 (by rw [Walk.length_support, Walk.length_reverse]; omega)
        have h0F : pF.reverse.support[0]'(by rw [Walk.length_support, Walk.length_reverse]; omega) = x := by
          have := Walk.head_support pF.reverse; rwa [List.head_eq_getElem] at this
        have h1F' : pF.support.reverse.tail[0]'(by omega) =
            pF.reverse.support[1]'(by rw [Walk.length_support, Walk.length_reverse]; omega) := by
          rw [List.getElem_tail]
          exact hrev_get hpF_rev_sup.symm 1 (by simp [Walk.length_support]; omega)
            (by rw [Walk.length_support, Walk.length_reverse]; omega)
        simp only [L, hmod, List.getElem_append_left (by omega : i < (pE.support ++ pF.support.reverse.tail).length),
          List.getElem_append_left (by omega : pE.support.length < (pE.support ++ pF.support.reverse.tail).length),
          List.getElem_append_left h2, List.getElem_append_right (le_refl pE.support.length),
          Nat.sub_self, hi_last, h1F']
        rwa [h0F] at hstep
      · by_cases h3' : i + 1 < (pE.support ++ pF.support.reverse.tail).length
        · -- inside pF.support.reverse.tail
          have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          let j := i - pE.support.length
          have hstep := walk_adj_getElem_succ pF.reverse (j + 1) (by rw [Walk.length_support, Walk.length_reverse]; omega)
          have ha1 : pF.support.reverse.tail[j]'(by omega) =
              pF.reverse.support[j + 1]'(by rw [Walk.length_support, Walk.length_reverse]; omega) := by
            rw [List.getElem_tail]
            exact hrev_get hpF_rev_sup.symm (j + 1) (by simp [Walk.length_support]; omega)
              (by rw [Walk.length_support, Walk.length_reverse]; omega)
          have ha2 : pF.support.reverse.tail[i + 1 - pE.support.length]'(by omega) =
              pF.reverse.support[j + 2]'(by rw [hpF_rev_sup, List.length_reverse, Walk.length_support]; omega) := by
            rw [List.getElem_tail]
            have h1 := hrev_get hpF_rev_sup.symm (i + 1 - pE.support.length + 1)
              (by rw [List.length_reverse, Walk.length_support]; omega)
              (by rw [hpF_rev_sup, List.length_reverse, Walk.length_support]; omega)
            rw [h1]; congr 1; omega
          simp only [L, hmod, List.getElem_append_left (by omega : i < (pE.support ++ pF.support.reverse.tail).length),
            List.getElem_append_left h3',
            List.getElem_append_right (le_of_not_gt h2),
            List.getElem_append_right (by omega : pE.support.length ≤ i + 1)]
          rw [ha1, ha2]; exact hstep
        · by_cases h4' : i < (pE.support ++ pF.support.reverse.tail).length
          · -- last element of pF.support.reverse.tail = A 2, next is A 1
            have hmod : (i + 1) % L.length = (pE.support ++ pF.support.reverse.tail).length := by
              have : i + 1 = (pE.support ++ pF.support.reverse.tail).length := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hlastF : pF.support.reverse.tail[i - pE.support.length]'(by omega) = A 2 := by
              rw [List.getElem_tail]
              have h1 := hrev_get hpF_rev_sup.symm (i - pE.support.length + 1)
                (by rw [List.length_reverse, Walk.length_support]; omega)
                (by rw [hpF_rev_sup, List.length_reverse, Walk.length_support]; omega)
              rw [h1]
              have h2 := Walk.getLast_support pF.reverse
              rw [List.getLast_eq_getElem] at h2
              have hidx : i - pE.support.length + 1 = pF.reverse.support.length - 1 := by
                rw [hpF_rev_sup, List.length_reverse, Walk.length_support]; omega
              have hcongr : pF.reverse.support[i - pE.support.length + 1]'(by rw [hpF_rev_sup, List.length_reverse, Walk.length_support]; omega) =
                  pF.reverse.support[pF.reverse.support.length - 1]'(by rw [hpF_rev_sup, List.length_reverse, Walk.length_support]; omega) := by
                congr 1
              rw [hcongr]; exact h2
            simp only [L, hmod, List.getElem_append_left h4',
              List.getElem_append_right (le_of_not_gt h2),
              List.getElem_append_right (le_refl (pE.support ++ pF.support.reverse.tail).length),
              Nat.sub_self, List.getElem_singleton, hlastF]
            exact cycle12_adj_pred A 2
          · -- i = L.length - 1, L[i] = A 1, wraps to L[0] = A 0
            have hmod : (i + 1) % L.length = 0 := by
              have : i + 1 = L.length := by omega
              rw [this, Nat.mod_self]
            have h0E : pE.support[0]'(by omega) = A 0 := by
              have := Walk.head_support pE; rwa [List.head_eq_getElem] at this
            simp only [L, hmod, List.getElem_append_right (le_of_not_gt h4'),
              List.getElem_append_left (by omega : 0 < (pE.support ++ pF.support.reverse.tail).length),
              List.getElem_append_left (by omega : 0 < pE.support.length),
              List.getElem_singleton, h0E]
            exact cycle12_adj_pred A 1
  obtain ⟨c, hc⟩ := copy_of_list_V L h3 hL_nd hL_adj
  have hcast : ∀ (m : ℕ) (hm : L.length = m),
      ∃ c1 : (cycleGraph m).Copy G, ∀ i : Fin m, c1 i = L[i.val]'(hm.symm ▸ i.isLt) := by
    rintro _ rfl; exact ⟨c, hc⟩
  exact hcast _ hL_len

/-- Stage 2 main theorem: external arcs of `E` and `F` are completely disjoint (`E i ≠ F j`
for all `i, j : Fin 12`!). -/
private theorem EF_disjoint (hG : GoodG G) {A B E F : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE : TurnData A B E)
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F) :
    ∀ i j : Fin 12, E i ≠ F j := by
  -- Helper: E ∩ F ∩ (A ∪ B) = ∅
  have hEF_not_AB : ∀ i j : Fin 12, E i = F j →
      E i ∉ Set.range A ∧ E i ∉ Set.range B := by
    intro i j heq
    constructor
    · rintro ⟨a, ha⟩
      have haE := hE.hitA a ⟨i, ha.symm⟩
      have haF := hF.hitA (2 - a) ⟨j, by
        change F j = A (2 - (2 - a))
        simpa [sub_sub_cancel] using heq.symm.trans ha.symm⟩
      rcases haE with rfl | rfl | rfl <;> rcases haF with h | h | h <;> exact absurd h (by decide)
    · rintro ⟨b, hb⟩
      have hbE := hE.hitB b ⟨i, hb.symm⟩
      have hbF := hF.hitB (2 - b) ⟨j, by
        change F j = B (2 - (2 - b))
        simpa [sub_sub_cancel] using heq.symm.trans hb.symm⟩
      rcases hbE with rfl | rfl | rfl <;> rcases hbF with h | h | h <;> exact absurd h (by decide)
  -- Helper: A 1 ∉ range E and A 1 ∉ range F
  have hA1_E : A 1 ∉ Set.range E := fun hm => by
    rcases hE.hitA 1 hm with h | h | h <;> exact absurd h (by decide)
  have hA1_F : A 1 ∉ Set.range F := fun hm => by
    have hm' : (reparam A 2 true) 1 ∈ Set.range F := by simpa [reparam] using hm
    rcases hF.hitA 1 hm' with h | h | h <;> exact absurd h (by decide)
  have hF0 : F 0 = A 3 := by simpa [reparam] using hF.e0
  have hF1 : F 1 = A 2 := by simpa [reparam] using hF.e1
  have hF2 : F 2 = B 3 := by simpa [reparam] using hF.e2
  -- Proof by contradiction: assume S := {(i, j) | E i = F j} is nonempty
  by_contra hne
  push Not at hne
  let S : Finset (Fin 12 × Fin 12) := Finset.univ.filter (fun p => E p.1 = F p.2)
  have hSne : S.Nonempty := by
    obtain ⟨i, j, hij⟩ := hne
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  -- Every (i, j) ∈ S has d1 i + d2 j ≥ 10 and even!
  -- First pick (i₀, j₀) ∈ S minimizing distFrom1 p.1 + distFrom1 p.2
  obtain ⟨⟨i₀, j₀⟩, hp₀, hmin⟩ := Finset.exists_min_image S (fun p => distFrom1 p.1 + distFrom1 p.2) hSne
  have hE0F0 : E i₀ = F j₀ := (Finset.mem_filter.mp hp₀).2
  have hmin_le : ∀ i j : Fin 12, E i = F j → distFrom1 i₀ + distFrom1 j₀ ≤ distFrom1 i + distFrom1 j := by
    intro i j hij
    exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  -- Helper: for ANY minimizer (i, j) ∈ S with distFrom1 i + distFrom1 j = m_min, shortE and shortF are internally disjoint!
  have hshort_disj : ∀ (i j : Fin 12), E i = F j →
      distFrom1 i + distFrom1 j = distFrom1 i₀ + distFrom1 j₀ →
      ∃ (pE : G.Walk (A 0) (E i)) (pF : G.Walk (A 2) (E i)),
        pE.IsPath ∧ pF.IsPath ∧ pE.length = distFrom1 i ∧ pF.length = distFrom1 j ∧
        (∀ y ∈ pE.support, y ∈ Set.range E) ∧ (∀ y ∈ pF.support, y ∈ Set.range F) ∧
        (∀ y ∈ pE.support, y ∈ pF.support → y = E i) := by
    intro i j hij hmeq
    obtain ⟨pE0, hpE0, hlenE, _, hsupE⟩ := short_arc_walk E 1 i
    obtain ⟨pF0, hpF0, hlenF, _, hsupF⟩ := short_arc_walk F 1 j
    let pE : G.Walk (A 0) (E i) := pE0.copy hE.e1 rfl
    let pF : G.Walk (A 2) (E i) := pF0.copy hF1 hij.symm
    refine ⟨pE, pF, by simpa [pE] using hpE0, by simpa [pF] using hpF0,
      by simp [pE, hlenE, distFrom1], by simp [pF, hlenF, distFrom1],
      fun y hy => hsupE y (by simpa [pE] using hy),
      fun y hy => hsupF y (by simpa [pF] using hy), ?_⟩
    intro y hyE hyF
    by_contra hyne
    obtain ⟨i', hi'⟩ := hsupE y (by simpa [pE] using hyE)
    obtain ⟨j', hj'⟩ := hsupF y (by simpa [pF] using hyF)
    -- Since y ∈ pE0.support and y ≠ E i, dist along pE0 from E 1 to y is < pE0.length = distFrom1 i!
    have hltE : distFrom1 i' < distFrom1 i := by
      have hy0 : E i' ∈ pE0.support := hi' ▸ (by simpa [pE] using hyE)
      have hne_end : E i' ≠ E i := by rwa [hi']
      have hstrict : (pE0.takeUntil (E i') hy0).length < pE0.length := by
        let hdrop := pE0.dropUntil (E i') hy0
        have hsum : (pE0.takeUntil (E i') hy0).length + hdrop.length = pE0.length := by
          have := congrArg Walk.length (Walk.take_spec pE0 hy0)
          rwa [Walk.length_append] at this
        have hpos : 1 ≤ hdrop.length := by
          by_contra h0; exact hne_end (Walk.eq_of_length_eq_zero (p := hdrop) (by omega))
        omega
      obtain ⟨qE, hqE_path, hqE_len, hqE_le6, _⟩ := short_arc_walk E 1 i'
      have htk_path : (pE0.takeUntil (E i') hy0).IsPath := hpE0.takeUntil hy0
      have hle6' : min (i - 1).val (1 - i).val ≤ 6 :=
        (by decide : ∀ i : Fin 12, min (i - 1).val (1 - i).val ≤ 6) i
      have hqeq := hG.eq_of_isPath_add_le_11 qE (pE0.takeUntil (E i') hy0) hqE_path htk_path
        (by omega)
      have hlen_eq := congrArg Walk.length hqeq
      rw [hqE_len] at hlen_eq
      unfold distFrom1; omega
    have hltF : distFrom1 j' ≤ distFrom1 j := by
      have hy0 : F j' ∈ pF0.support := hj' ▸ (by simpa [pF] using hyF)
      have hne_endF : F j' ≠ F j := by rw [hj', ← hij]; exact hyne
      have hstrictF : (pF0.takeUntil (F j') hy0).length < pF0.length := by
        let hdrop := pF0.dropUntil (F j') hy0
        have hsum : (pF0.takeUntil (F j') hy0).length + hdrop.length = pF0.length := by
          have := congrArg Walk.length (Walk.take_spec pF0 hy0)
          rwa [Walk.length_append] at this
        have hpos : 1 ≤ hdrop.length := by
          by_contra h0; exact hne_endF (Walk.eq_of_length_eq_zero (p := hdrop) (by omega))
        omega
      obtain ⟨qF, hqF_path, hqF_len, hqF_le6, _⟩ := short_arc_walk F 1 j'
      have htk_path : (pF0.takeUntil (F j') hy0).IsPath := hpF0.takeUntil hy0
      have hle6' : min (j - 1).val (1 - j).val ≤ 6 :=
        (by decide : ∀ j : Fin 12, min (j - 1).val (1 - j).val ≤ 6) j
      have hqeq := hG.eq_of_isPath_add_le_11 qF (pF0.takeUntil (F j') hy0) hqF_path htk_path
        (by omega)
      have hlen_eq := congrArg Walk.length hqeq
      rw [hqF_len] at hlen_eq
      unfold distFrom1; omega
    have hmin' := hmin_le i' j' (hi'.trans hj'.symm)
    omega
  -- Prove distFrom1 i₀ + distFrom1 j₀ ≥ 10 and even!
  have hge10_even : 10 ≤ distFrom1 i₀ + distFrom1 j₀ ∧ (distFrom1 i₀ + distFrom1 j₀) % 2 = 0 := by
    obtain ⟨pE, pF, hpE, hpF, hlE, hlF, hsupE, hsupF, hdisj⟩ := hshort_disj i₀ j₀ hE0F0 rfl
    have hnotAB := hEF_not_AB i₀ j₀ hE0F0
    have hne0 : E i₀ ≠ A 0 := fun h => hnotAB.1 ⟨0, h.symm⟩
    have hne2 : E i₀ ≠ A 2 := fun h => hnotAB.1 ⟨2, h.symm⟩
    have hpE_pos : 1 ≤ pE.length := by
      by_contra h0; exact hne0 (Walk.eq_of_length_eq_zero (p := pE) (by omega)).symm
    obtain ⟨c, _⟩ := combine_EF_cycle hG pE hpE pF hpF
      (fun h => hA1_E (hsupE _ h)) (fun h => hA1_F (hsupF _ h)) hdisj hne0 hne2
    obtain ⟨v, q, hq, hqlen⟩ := copy_to_cycle_walk (n := pE.length + pF.length + 2) (by omega) c
    have h12 := hG.girth12 q hq
    have hev := hG.no_odd_cycle q
    omega
  have hle6 : ∀ x : Fin 12, distFrom1 x ≤ 6 := by decide
  have hall_ge10 : ∀ i j : Fin 12, E i = F j → 10 ≤ distFrom1 i + distFrom1 j := fun i j hij =>
    le_trans hge10_even.1 (hmin_le i j hij)
  -- Subcase A: there exists a (5, 5) intersection (i5, j5) ∈ S!
  by_cases h55 : ∃ i5 j5 : Fin 12, E i5 = F j5 ∧ distFrom1 i5 = 5 ∧ distFrom1 j5 = 5
  · -- Prove (5, 5) is impossible!
    -- Helper handling WLOG i5 = 8 (symmetric for i5 = 6 via swapAB!)
    have h55_case : ∀ (A' B' E' F' : (cycleGraph 12).Copy G),
        IsTheta2 A' B' → TurnData A' B' E' →
        TurnData (reparam A' 2 true) (reparam B' 2 true) F' →
        (∀ i j : Fin 12, E' i = F' j → 10 ≤ distFrom1 i + distFrom1 j) →
        ∀ j5 : Fin 12, E' 8 = F' j5 → distFrom1 j5 = 5 → False := by
      intro A' B' E' F' hAB' hE' hF' hge10' j5 h8j hd5
      have hF'0 : F' 0 = A' 3 := by simpa [reparam] using hF'.e0
      have hF'1 : F' 1 = A' 2 := by simpa [reparam] using hF'.e1
      have hF'2 : F' 2 = B' 3 := by simpa [reparam] using hF'.e2
      have hF'a4 : A' 4 ∈ Set.range F' ↔ F' 11 = A' 4 := by simpa [reparam] using hF'.a10_iff
      have hj5_cases : j5 = 6 ∨ j5 = 8 :=
        (by decide : ∀ j : Fin 12, distFrom1 j = 5 → j = 6 ∨ j = 8) j5 hd5
      -- Note E' 9, E' 10 ∉ range A' and E' 9, E' 10 ∉ range F' (since d1 9 = 4, d1 10 = 3, etc.)
      -- And F' 9, F' 10 (or F' 4, F' 5) disjoint from E' 8..11 except at E' 8 = F' j5!
      have hE_ne_F : ∀ (a b : Fin 12), distFrom1 a + distFrom1 b < 10 → E' a ≠ F' b := fun a b hlt heq => by
        have := hge10' a b heq; omega
      have hE_notA : ∀ a : Fin 12, a = 8 ∨ a = 9 ∨ a = 10 → E' a ∉ Set.range A' := by
        intro a ha ⟨k, hk⟩
        rcases hE'.hitA k ⟨a, hk.symm⟩ with rfl | rfl | rfl
        · have := hE'.a10_iff.mp ⟨a, hk.symm⟩
          have := E'.injective (hk.symm.trans this.symm)
          rcases ha with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := E'.injective (hk.symm.trans hE'.e0.symm)
          rcases ha with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := E'.injective (hk.symm.trans hE'.e1.symm)
          rcases ha with rfl | rfl | rfl <;> exact absurd this (by decide)
      rcases hj5_cases with rfl | rfl
      · -- j5 = 6: short arc of F' goes via F' 2 = B' 3, F' 3, F' 4, F' 5, F' 6 = E' 8!
        -- Build 12-cycle C := [A' 0, A' 1, A' 2, F' 2, F' 3, F' 4, F' 5, E' 8, E' 9, E' 10, E' 11, A' 11]
        let fC : Fin 12 → V := fun i =>
          match i.val with
          | 0 => A' 0 | 1 => A' 1 | 2 => A' 2
          | 3 => F' 2 | 4 => F' 3 | 5 => F' 4 | 6 => F' 5
          | 7 => E' 8 | 8 => E' 9 | 9 => E' 10 | 10 => E' 11
          | _ => A' 11
        have hF25_notA : ∀ b : Fin 12, b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 → F' b ∉ Set.range A' := by
          intro b hb ⟨k, hk⟩
          have hkF := hF'.hitA (2 - k) ⟨b, by simpa [reparam] using hk.symm⟩
          have hk' : k = 4 ∨ k = 3 ∨ k = 2 :=
            (by decide : ∀ k : Fin 12, 2 - k = 10 ∨ 2 - k = 11 ∨ 2 - k = 0 → k = 4 ∨ k = 3 ∨ k = 2) k hkF
          rcases hk' with rfl | rfl | rfl
          · have h11 := hF'a4.mp ⟨b, hk.symm⟩
            have := F'.injective (hk.symm.trans h11.symm)
            rcases hb with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
          · have := F'.injective (hk.symm.trans hF'0.symm)
            rcases hb with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
          · have := F'.injective (hk.symm.trans hF'1.symm)
            rcases hb with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
        have hE11_notA01211 : ∀ k : Fin 12, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 11 → E' 11 ≠ A' k := by
          intro k hk heq
          rcases hk with rfl | rfl | rfl | rfl
          · exact absurd (E'.injective (heq.trans hE'.e1.symm)) (by decide)
          · exact absurd (hE'.hitA 1 ⟨11, heq⟩) (by decide)
          · exact absurd (hE'.hitA 2 ⟨11, heq⟩) (by decide)
          · exact absurd (E'.injective (heq.trans hE'.e0.symm)) (by decide)
        have hfC_inj : Function.Injective fC := by
          intro a b hab
          by_contra hne
          have hblk : ∀ z : Fin 12,
              ((z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 11) ∧ fC z = A' z) ∨
              (∃ k : Fin 12, (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) ∧ z = k + 1 ∧ fC z = F' k) ∨
              (∃ k : Fin 12, (k = 8 ∨ k = 9 ∨ k = 10) ∧ z = k - 1 ∧ fC z = E' k) ∨
              (z = 10 ∧ fC z = E' 11) := by
            intro z; fin_cases z
            · exact Or.inl ⟨Or.inl rfl, rfl⟩
            · exact Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
            · exact Or.inr (Or.inl ⟨2, by decide, by decide, rfl⟩)
            · exact Or.inr (Or.inl ⟨3, by decide, by decide, rfl⟩)
            · exact Or.inr (Or.inl ⟨4, by decide, by decide, rfl⟩)
            · exact Or.inr (Or.inl ⟨5, by decide, by decide, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨8, by decide, by decide, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨9, by decide, by decide, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨10, by decide, by decide, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
          have hd_EF : ∀ k l : Fin 12, (k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) →
              (l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5) → distFrom1 k + distFrom1 l < 10 := by decide
          rcases hblk a with ⟨ha, hfa⟩ | ⟨ka, hka, hza, hfa⟩ | ⟨ka, hka, hza, hfa⟩ | ⟨rfl, hfa⟩ <;>
          rcases hblk b with ⟨hb, hfb⟩ | ⟨kb, hkb, hzb, hfb⟩ | ⟨kb, hkb, hzb, hfb⟩ | ⟨rfl, hfb⟩ <;>
            (try rw [hfa] at hab) <;> (try rw [hfb] at hab)
          · exact hne (A'.injective hab)
          · exact hF25_notA kb hkb ⟨a, hab⟩
          · exact hE_notA kb hkb ⟨a, hab⟩
          · exact hE11_notA01211 a ha hab.symm
          · exact hF25_notA ka hka ⟨b, hab.symm⟩
          · exact hne (by rw [hza, hzb, F'.injective hab])
          · exact hE_ne_F kb ka (hd_EF kb ka (by rcases hkb with rfl | rfl | rfl <;> decide) hka) hab.symm
          · exact hE_ne_F 11 ka (hd_EF 11 ka (by decide) hka) hab.symm
          · exact hE_notA ka hka ⟨b, hab.symm⟩
          · exact hE_ne_F ka kb (hd_EF ka kb (by rcases hka with rfl | rfl | rfl <;> decide) hkb) hab
          · exact hne (by rw [hza, hzb, E'.injective hab])
          · exact absurd (E'.injective hab) (by rcases hka with rfl | rfl | rfl <;> decide)
          · exact hE11_notA01211 b hb hab
          · exact hE_ne_F 11 kb (hd_EF 11 kb (by decide) hkb) hab
          · exact absurd (E'.injective hab) (by rcases hkb with rfl | rfl | rfl <;> decide)
          · exact hne rfl
        have hfC_adj : ∀ i : Fin 12, G.Adj (fC i) (fC ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩) := by
          intro i; fin_cases i
          · exact cycle12_adj_step A' 0
          · exact cycle12_adj_step A' 1
          · change G.Adj (A' 2) (F' 2); rw [← hF'1]; exact cycle12_adj_step F' 1
          · exact cycle12_adj_step F' 2
          · exact cycle12_adj_step F' 3
          · exact cycle12_adj_step F' 4
          · change G.Adj (F' 5) (E' 8); rw [h8j]; exact cycle12_adj_step F' 5
          · exact cycle12_adj_step E' 8
          · exact cycle12_adj_step E' 9
          · exact cycle12_adj_step E' 10
          · change G.Adj (E' 11) (A' 11); rw [← hE'.e0]; exact cycle12_adj_step E' 11
          · exact cycle12_adj_step A' 11
        let C : (cycleGraph 12).Copy G := cycleCopyOfFun (by decide : 3 ≤ 12) fC hfC_inj hfC_adj
        by_cases he11 : E' 11 = A' 10
        · -- C ∩ A' = {A' 10, A' 11, A' 0, A' 1, A' 2} (length 4 -> C_16)!
          let D1 := reparam C 10 false
          let D2 := reparam A' 10 false
          have hDeq : ∀ i : Fin 12, i.val ≤ 4 → D1 i = D2 i := by
            intro i hi; fin_cases i
            · simpa [D1, D2, reparam, C, cycleCopyOfFun, fC] using he11
            · rfl
            · rfl
            · rfl
            · rfl
            all_goals exact absurd hi (by decide)
          have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 4 := by
            intro i; rw [range_reparam]
            constructor
            · intro hm; by_contra hgt
              fin_cases i
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact hF25_notA 2 (by decide) hm
              · exact hF25_notA 3 (by decide) hm
              · exact hF25_notA 4 (by decide) hm
              · exact hF25_notA 5 (by decide) hm
              · exact hE_notA 8 (by decide) hm
              · exact hE_notA 9 (by decide) hm
              · exact hE_notA 10 (by decide) hm
            · intro hi; exact ⟨10 + i, (hDeq i hi).symm⟩
          exact no_clean_theta4 hG hDmem hDeq
        · -- C ∩ A' = {A' 11, A' 0, A' 1, A' 2} (CleanTheta 3)!
          have hE11_notA : E' 11 ∉ Set.range A' := by
            rintro ⟨k, hk⟩
            rcases hE'.hitA k ⟨11, hk.symm⟩ with rfl | rfl | rfl
            · exact he11 hk.symm
            · exact absurd (E'.injective (hk.symm.trans hE'.e0.symm)) (by decide)
            · exact absurd (E'.injective (hk.symm.trans hE'.e1.symm)) (by decide)
          let D1 := reparam C 11 false
          let D2 := reparam A' 11 false
          have hDeq : ∀ i : Fin 12, i.val ≤ 3 → D1 i = D2 i := by
            intro i hi; fin_cases i
            · rfl
            · rfl
            · rfl
            · rfl
            all_goals exact absurd hi (by decide)
          have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 3 := by
            intro i; rw [range_reparam]
            constructor
            · intro hm; by_contra hgt
              fin_cases i
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact hF25_notA 2 (by decide) hm
              · exact hF25_notA 3 (by decide) hm
              · exact hF25_notA 4 (by decide) hm
              · exact hF25_notA 5 (by decide) hm
              · exact hE_notA 8 (by decide) hm
              · exact hE_notA 9 (by decide) hm
              · exact hE_notA 10 (by decide) hm
              · exact hE11_notA hm
            · intro hi; exact ⟨11 + i, (hDeq i hi).symm⟩
          exact hG.h3 ⟨D1, D2, hDmem, hDeq⟩
      · -- j5 = 8: short arc of F' goes via F' 0 = A' 3, F' 11, F' 10, F' 9, F' 8 = E' 8!
        have hF910_notA : ∀ b : Fin 12, b = 9 ∨ b = 10 → F' b ∉ Set.range A' := by
          intro b hb ⟨k, hk⟩
          have hkF := hF'.hitA (2 - k) ⟨b, by simpa [reparam] using hk.symm⟩
          have hk' : k = 4 ∨ k = 3 ∨ k = 2 :=
            (by decide : ∀ k : Fin 12, 2 - k = 10 ∨ 2 - k = 11 ∨ 2 - k = 0 → k = 4 ∨ k = 3 ∨ k = 2) k hkF
          rcases hk' with rfl | rfl | rfl
          · have h11 := hF'a4.mp ⟨b, hk.symm⟩
            have := F'.injective (hk.symm.trans h11.symm)
            rcases hb with rfl | rfl <;> exact absurd this (by decide)
          · have := F'.injective (hk.symm.trans hF'0.symm)
            rcases hb with rfl | rfl <;> exact absurd this (by decide)
          · have := F'.injective (hk.symm.trans hF'1.symm)
            rcases hb with rfl | rfl <;> exact absurd this (by decide)
        have hF11_notA_excl : ∀ k : Fin 12, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 11 → F' 11 ≠ A' k := by
          intro k hk heq
          have hkF := hF'.hitA (2 - k) ⟨11, by simpa [reparam] using heq⟩
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · exact absurd hkF (by decide)
          · exact absurd hkF (by decide)
          · exact absurd (F'.injective (heq.trans hF'1.symm)) (by decide)
          · exact absurd (F'.injective (heq.trans hF'0.symm)) (by decide)
          · exact absurd hkF (by decide)
        have hE11_notA_excl : ∀ k : Fin 12, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 11 → E' 11 ≠ A' k := by
          intro k hk heq
          rcases hk with rfl | rfl | rfl | rfl | rfl
          · exact absurd (E'.injective (heq.trans hE'.e1.symm)) (by decide)
          · exact absurd (hE'.hitA 1 ⟨11, heq⟩) (by decide)
          · exact absurd (hE'.hitA 2 ⟨11, heq⟩) (by decide)
          · exact absurd (hE'.hitA 3 ⟨11, heq⟩) (by decide)
          · exact absurd (E'.injective (heq.trans hE'.e0.symm)) (by decide)
        let fC : Fin 12 → V := fun i =>
          match i.val with
          | 0 => A' 0 | 1 => A' 1 | 2 => A' 2 | 3 => A' 3
          | 4 => F' 11 | 5 => F' 10 | 6 => F' 9
          | 7 => E' 8 | 8 => E' 9 | 9 => E' 10 | 10 => E' 11
          | _ => A' 11
        have hfC_inj : Function.Injective fC := by
          intro a b hab
          by_contra hne
          have hblk : ∀ z : Fin 12,
              ((z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 11) ∧ fC z = A' z) ∨
              (z = 4 ∧ fC z = F' 11) ∨
              (∃ k : Fin 12, (k = 9 ∨ k = 10) ∧ z = 15 - k ∧ fC z = F' k) ∨
              (∃ k : Fin 12, (k = 8 ∨ k = 9 ∨ k = 10) ∧ z = k - 1 ∧ fC z = E' k) ∨
              (z = 10 ∧ fC z = E' 11) := by
            intro z; fin_cases z
            · exact Or.inl ⟨by decide, rfl⟩
            · exact Or.inl ⟨by decide, rfl⟩
            · exact Or.inl ⟨by decide, rfl⟩
            · exact Or.inl ⟨by decide, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨10, by decide, by decide, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨9, by decide, by decide, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8, by decide, by decide, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨9, by decide, by decide, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨10, by decide, by decide, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            · exact Or.inl ⟨by decide, rfl⟩
          have hd_EF : ∀ k l : Fin 12, (k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) →
              (l = 9 ∨ l = 10 ∨ l = 11) → distFrom1 k + distFrom1 l < 10 := by decide
          rcases hblk a with ⟨ha, hfa⟩ | ⟨rfl, hfa⟩ | ⟨ka, hka, hza, hfa⟩ | ⟨ka, hka, hza, hfa⟩ | ⟨rfl, hfa⟩ <;>
          rcases hblk b with ⟨hb, hfb⟩ | ⟨rfl, hfb⟩ | ⟨kb, hkb, hzb, hfb⟩ | ⟨kb, hkb, hzb, hfb⟩ | ⟨rfl, hfb⟩ <;>
            (try rw [hfa] at hab) <;> (try rw [hfb] at hab)
          · exact hne (A'.injective hab)
          · exact hF11_notA_excl a ha hab.symm
          · exact hF910_notA kb hkb ⟨a, hab⟩
          · exact hE_notA kb hkb ⟨a, hab⟩
          · exact hE11_notA_excl a ha hab.symm
          · exact hF11_notA_excl b hb hab
          · exact hne rfl
          · exact absurd (F'.injective hab) (by rcases hkb with rfl | rfl <;> decide)
          · exact hE_ne_F kb 11 (hd_EF kb 11 (by rcases hkb with rfl | rfl | rfl <;> decide) (by decide)) hab.symm
          · exact hE_ne_F 11 11 (hd_EF 11 11 (by decide) (by decide)) hab.symm
          · exact hF910_notA ka hka ⟨b, hab.symm⟩
          · exact absurd (F'.injective hab) (by rcases hka with rfl | rfl <;> decide)
          · exact hne (by rw [hza, hzb, F'.injective hab])
          · exact hE_ne_F kb ka (hd_EF kb ka (by rcases hkb with rfl | rfl | rfl <;> decide) (by rcases hka with rfl | rfl <;> decide)) hab.symm
          · exact hE_ne_F 11 ka (hd_EF 11 ka (by decide) (by rcases hka with rfl | rfl <;> decide)) hab.symm
          · exact hE_notA ka hka ⟨b, hab.symm⟩
          · exact hE_ne_F ka 11 (hd_EF ka 11 (by rcases hka with rfl | rfl | rfl <;> decide) (by decide)) hab
          · exact hE_ne_F ka kb (hd_EF ka kb (by rcases hka with rfl | rfl | rfl <;> decide) (by rcases hkb with rfl | rfl <;> decide)) hab
          · exact hne (by rw [hza, hzb, E'.injective hab])
          · exact absurd (E'.injective hab) (by rcases hka with rfl | rfl | rfl <;> decide)
          · exact hE11_notA_excl b hb hab
          · exact hE_ne_F 11 11 (hd_EF 11 11 (by decide) (by decide)) hab
          · exact hE_ne_F 11 kb (hd_EF 11 kb (by decide) (by rcases hkb with rfl | rfl <;> decide)) hab
          · exact absurd (E'.injective hab) (by rcases hkb with rfl | rfl | rfl <;> decide)
          · exact hne rfl
        have hfC_adj : ∀ i : Fin 12, G.Adj (fC i) (fC ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩) := by
          intro i; fin_cases i
          · exact cycle12_adj_step A' 0
          · exact cycle12_adj_step A' 1
          · exact cycle12_adj_step A' 2
          · change G.Adj (A' 3) (F' 11); rw [← hF'0]; exact cycle12_adj_pred F' 0
          · exact cycle12_adj_pred F' 11
          · exact cycle12_adj_pred F' 10
          · change G.Adj (F' 9) (E' 8); rw [h8j]; exact cycle12_adj_pred F' 9
          · exact cycle12_adj_step E' 8
          · exact cycle12_adj_step E' 9
          · exact cycle12_adj_step E' 10
          · change G.Adj (E' 11) (A' 11); rw [← hE'.e0]; exact cycle12_adj_step E' 11
          · exact cycle12_adj_step A' 11
        let C : (cycleGraph 12).Copy G := cycleCopyOfFun (by decide : 3 ≤ 12) fC hfC_inj hfC_adj
        by_cases he11 : E' 11 = A' 10 <;> by_cases hf11 : F' 11 = A' 4
        · -- Both E' 11 = A' 10 and F' 11 = A' 4: build C' := [A' 4..A' 10, E' 10, E' 9, E' 8, F' 9, F' 10]
          let fC' : Fin 12 → V := fun i =>
            match i.val with
            | 0 => A' 4 | 1 => A' 5 | 2 => A' 6 | 3 => A' 7 | 4 => A' 8 | 5 => A' 9 | 6 => A' 10
            | 7 => E' 10 | 8 => E' 9 | 9 => E' 8
            | 10 => F' 9 | _ => F' 10
          have hfC'_inj : Function.Injective fC' := by
            intro a b hab
            by_contra hne
            have hblk : ∀ z : Fin 12,
                (z.val ≤ 6 ∧ fC' z = A' (z + 4)) ∨
                (∃ k : Fin 12, (k = 8 ∨ k = 9 ∨ k = 10) ∧ z = 17 - k ∧ fC' z = E' k) ∨
                (∃ k : Fin 12, (k = 9 ∨ k = 10) ∧ z = k + 1 ∧ fC' z = F' k) := by
              intro z; fin_cases z
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inl ⟨by decide, rfl⟩
              · exact Or.inr (Or.inl ⟨10, by decide, by decide, rfl⟩)
              · exact Or.inr (Or.inl ⟨9, by decide, by decide, rfl⟩)
              · exact Or.inr (Or.inl ⟨8, by decide, by decide, rfl⟩)
              · exact Or.inr (Or.inr ⟨9, by decide, by decide, rfl⟩)
              · exact Or.inr (Or.inr ⟨10, by decide, by decide, rfl⟩)
            have hd_EF : ∀ k l : Fin 12, (k = 8 ∨ k = 9 ∨ k = 10) →
                (l = 9 ∨ l = 10) → distFrom1 k + distFrom1 l < 10 := by decide
            rcases hblk a with ⟨_, hfa⟩ | ⟨ka, hka, hza, hfa⟩ | ⟨ka, hka, hza, hfa⟩ <;>
            rcases hblk b with ⟨_, hfb⟩ | ⟨kb, hkb, hzb, hfb⟩ | ⟨kb, hkb, hzb, hfb⟩ <;>
              rw [hfa, hfb] at hab
            · exact hne (add_right_cancel (A'.injective hab))
            · exact hE_notA kb hkb ⟨_, hab⟩
            · exact hF910_notA kb hkb ⟨_, hab⟩
            · exact hE_notA ka hka ⟨_, hab.symm⟩
            · exact hne (by rw [hza, hzb, E'.injective hab])
            · exact hE_ne_F ka kb (hd_EF ka kb hka hkb) hab
            · exact hF910_notA ka hka ⟨_, hab.symm⟩
            · exact hE_ne_F kb ka (hd_EF kb ka hkb hka) hab.symm
            · exact hne (by rw [hza, hzb, F'.injective hab])
          have hfC'_adj : ∀ i : Fin 12, G.Adj (fC' i) (fC' ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩) := by
            intro i; fin_cases i
            · exact cycle12_adj_step A' 4
            · exact cycle12_adj_step A' 5
            · exact cycle12_adj_step A' 6
            · exact cycle12_adj_step A' 7
            · exact cycle12_adj_step A' 8
            · exact cycle12_adj_step A' 9
            · change G.Adj (A' 10) (E' 10); rw [← he11]; exact cycle12_adj_pred E' 11
            · exact cycle12_adj_pred E' 10
            · exact cycle12_adj_pred E' 9
            · change G.Adj (E' 8) (F' 9); rw [h8j]; exact cycle12_adj_step F' 8
            · exact cycle12_adj_step F' 9
            · change G.Adj (F' 10) (A' 4); rw [← hf11]; exact cycle12_adj_step F' 10
          let C' : (cycleGraph 12).Copy G := cycleCopyOfFun (by decide : 3 ≤ 12) fC' hfC'_inj hfC'_adj
          have hA49_notE : ∀ k : Fin 12, k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 →
              A' k ∉ Set.range E' := by
            intro k hk hm
            rcases hE'.hitA k hm with rfl | rfl | rfl <;>
              rcases hk with h | h | h | h | h | h <;> exact absurd h (by decide)
          have hF10_notE : F' 10 ∉ Set.range E' := fun ⟨a, ha⟩ =>
            hE_ne_F a 10 (by have := hle6 a; change distFrom1 a + 3 < 10; omega) ha
          by_cases hF9E : F' 9 ∈ Set.range E'
          · -- F' 9 = E' 7 (only index with distFrom1 ≥ 6)! Then C' ∩ E' has length 4 -> C_16!
            obtain ⟨a9, ha9⟩ := hF9E
            have ha9_7 : a9 = 7 := by
              have hge := hge10' a9 9 ha9
              exact (by decide : ∀ a : Fin 12, 10 ≤ distFrom1 a + distFrom1 9 → a = 7) a9 hge
            subst ha9_7
            let D1 := reparam C' 6 false
            let D2 := reparam E' 11 true
            have hDeq : ∀ i : Fin 12, i.val ≤ 4 → D1 i = D2 i := by
              intro i hi; fin_cases i
              · simpa [D1, D2, reparam, C', cycleCopyOfFun, fC'] using he11.symm
              · rfl
              · rfl
              · rfl
              · simpa [D1, D2, reparam, C', cycleCopyOfFun, fC'] using ha9.symm
              all_goals exact absurd hi (by decide)
            have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 4 := by
              intro i; rw [range_reparam]
              constructor
              · intro hm; by_contra hgt
                fin_cases i
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact hF10_notE hm
                · exact hA49_notE 4 (by decide) hm
                · exact hA49_notE 5 (by decide) hm
                · exact hA49_notE 6 (by decide) hm
                · exact hA49_notE 7 (by decide) hm
                · exact hA49_notE 8 (by decide) hm
                · exact hA49_notE 9 (by decide) hm
              · intro hi; exact ⟨11 - i, (hDeq i hi).symm⟩
            exact no_clean_theta4 hG hDmem hDeq
          · -- F' 9 ∉ E', so C' ∩ E' = {A' 10, E' 10, E' 9, E' 8} (CleanTheta 3)!
            let D1 := reparam C' 6 false
            let D2 := reparam E' 11 true
            have hDeq : ∀ i : Fin 12, i.val ≤ 3 → D1 i = D2 i := by
              intro i hi; fin_cases i
              · simpa [D1, D2, reparam, C', cycleCopyOfFun, fC'] using he11.symm
              · rfl
              · rfl
              · rfl
              all_goals exact absurd hi (by decide)
            have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 3 := by
              intro i; rw [range_reparam]
              constructor
              · intro hm; by_contra hgt
                fin_cases i
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact absurd (by decide) hgt
                · exact hF9E hm
                · exact hF10_notE hm
                · exact hA49_notE 4 (by decide) hm
                · exact hA49_notE 5 (by decide) hm
                · exact hA49_notE 6 (by decide) hm
                · exact hA49_notE 7 (by decide) hm
                · exact hA49_notE 8 (by decide) hm
                · exact hA49_notE 9 (by decide) hm
              · intro hi; exact ⟨11 - i, (hDeq i hi).symm⟩
            exact hG.h3 ⟨D1, D2, hDmem, hDeq⟩
        · -- E' 11 = A' 10, F' 11 ≠ A' 4: C ∩ A' = {A' 10..A' 3} (CleanTheta 5)!
          have hF11_notA : F' 11 ∉ Set.range A' := by
            rintro ⟨k, hk⟩
            have hkF := hF'.hitA (2 - k) ⟨11, by simpa [reparam] using hk.symm⟩
            have hk' : k = 4 ∨ k = 3 ∨ k = 2 :=
              (by decide : ∀ k : Fin 12, 2 - k = 10 ∨ 2 - k = 11 ∨ 2 - k = 0 → k = 4 ∨ k = 3 ∨ k = 2) k hkF
            rcases hk' with rfl | rfl | rfl
            · exact hf11 hk.symm
            · exact absurd (F'.injective (hk.symm.trans hF'0.symm)) (by decide)
            · exact absurd (F'.injective (hk.symm.trans hF'1.symm)) (by decide)
          let D1 := reparam C 10 false
          let D2 := reparam A' 10 false
          have hDeq : ∀ i : Fin 12, i.val ≤ 5 → D1 i = D2 i := by
            intro i hi; fin_cases i
            · simpa [D1, D2, reparam, C, cycleCopyOfFun, fC] using he11
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            all_goals exact absurd hi (by decide)
          have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 5 := by
            intro i; rw [range_reparam]
            constructor
            · intro hm; by_contra hgt
              fin_cases i
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact hF11_notA hm
              · exact hF910_notA 10 (by decide) hm
              · exact hF910_notA 9 (by decide) hm
              · exact hE_notA 8 (by decide) hm
              · exact hE_notA 9 (by decide) hm
              · exact hE_notA 10 (by decide) hm
            · intro hi; exact ⟨10 + i, (hDeq i hi).symm⟩
          exact hG.h5 ⟨D1, D2, hDmem, hDeq⟩
        · -- E' 11 ≠ A' 10, F' 11 = A' 4: C ∩ A' = {A' 11..A' 4} (CleanTheta 5)!
          have hE11_notA : E' 11 ∉ Set.range A' := by
            rintro ⟨k, hk⟩
            rcases hE'.hitA k ⟨11, hk.symm⟩ with rfl | rfl | rfl
            · exact he11 hk.symm
            · exact absurd (E'.injective (hk.symm.trans hE'.e0.symm)) (by decide)
            · exact absurd (E'.injective (hk.symm.trans hE'.e1.symm)) (by decide)
          let D1 := reparam C 11 false
          let D2 := reparam A' 11 false
          have hDeq : ∀ i : Fin 12, i.val ≤ 5 → D1 i = D2 i := by
            intro i hi; fin_cases i
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            · simpa [D1, D2, reparam, C, cycleCopyOfFun, fC] using hf11
            all_goals exact absurd hi (by decide)
          have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 5 := by
            intro i; rw [range_reparam]
            constructor
            · intro hm; by_contra hgt
              fin_cases i
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact hF910_notA 10 (by decide) hm
              · exact hF910_notA 9 (by decide) hm
              · exact hE_notA 8 (by decide) hm
              · exact hE_notA 9 (by decide) hm
              · exact hE_notA 10 (by decide) hm
              · exact hE11_notA hm
            · intro hi; exact ⟨11 + i, (hDeq i hi).symm⟩
          exact hG.h5 ⟨D1, D2, hDmem, hDeq⟩
        · -- Neither E' 11 = A' 10 nor F' 11 = A' 4: C ∩ A' = {A' 11, A' 0, A' 1, A' 2, A' 3} (length 4 -> C_16)!
          have hE11_notA : E' 11 ∉ Set.range A' := by
            rintro ⟨k, hk⟩
            rcases hE'.hitA k ⟨11, hk.symm⟩ with rfl | rfl | rfl
            · exact he11 hk.symm
            · exact absurd (E'.injective (hk.symm.trans hE'.e0.symm)) (by decide)
            · exact absurd (E'.injective (hk.symm.trans hE'.e1.symm)) (by decide)
          have hF11_notA : F' 11 ∉ Set.range A' := by
            rintro ⟨k, hk⟩
            have hkF := hF'.hitA (2 - k) ⟨11, by simpa [reparam] using hk.symm⟩
            have hk' : k = 4 ∨ k = 3 ∨ k = 2 :=
              (by decide : ∀ k : Fin 12, 2 - k = 10 ∨ 2 - k = 11 ∨ 2 - k = 0 → k = 4 ∨ k = 3 ∨ k = 2) k hkF
            rcases hk' with rfl | rfl | rfl
            · exact hf11 hk.symm
            · exact absurd (F'.injective (hk.symm.trans hF'0.symm)) (by decide)
            · exact absurd (F'.injective (hk.symm.trans hF'1.symm)) (by decide)
          let D1 := reparam C 11 false
          let D2 := reparam A' 11 false
          have hDeq : ∀ i : Fin 12, i.val ≤ 4 → D1 i = D2 i := by
            intro i hi; fin_cases i
            · rfl
            · rfl
            · rfl
            · rfl
            · rfl
            all_goals exact absurd hi (by decide)
          have hDmem : ∀ i : Fin 12, D1 i ∈ Set.range D2 ↔ i.val ≤ 4 := by
            intro i; rw [range_reparam]
            constructor
            · intro hm; by_contra hgt
              fin_cases i
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact absurd (by decide) hgt
              · exact hF11_notA hm
              · exact hF910_notA 10 (by decide) hm
              · exact hF910_notA 9 (by decide) hm
              · exact hE_notA 8 (by decide) hm
              · exact hE_notA 9 (by decide) hm
              · exact hE_notA 10 (by decide) hm
              · exact hE11_notA hm
            · intro hi; exact ⟨11 + i, (hDeq i hi).symm⟩
          exact no_clean_theta4 hG hDmem hDeq
    -- Apply h55_case directly or via swapAB!
    obtain ⟨i5, j5, hij5, hdi5, hdj5⟩ := h55
    have hi5_cases : i5 = 6 ∨ i5 = 8 :=
      (by decide : ∀ i : Fin 12, distFrom1 i = 5 → i = 6 ∨ i = 8) i5 hdi5
    rcases hi5_cases with rfl | rfl
    · -- i5 = 6: swap A ↔ B and flip E, F around index 2!
      have hEF' : (reparam E 2 true) 8 = (reparam F 2 true) (2 - j5) := by
        simpa [reparam, show (2 : Fin 12) - 8 = 6 by decide, sub_sub_cancel] using hij5
      have hge10' : ∀ a b : Fin 12, (reparam E 2 true) a = (reparam F 2 true) b →
          10 ≤ distFrom1 a + distFrom1 b := by
        intro a b hab
        have := hall_ge10 (2 - a) (2 - b) hab
        have hda : distFrom1 (2 - a) = distFrom1 a :=
          (by decide : ∀ x : Fin 12, distFrom1 (2 - x) = distFrom1 x) a
        have hdb : distFrom1 (2 - b) = distFrom1 b :=
          (by decide : ∀ x : Fin 12, distFrom1 (2 - x) = distFrom1 x) b
        omega
      have hdj5' : distFrom1 (2 - j5) = 5 :=
        (by decide : ∀ j : Fin 12, distFrom1 j = 5 → distFrom1 (2 - j) = 5) j5 hdj5
      exact h55_case B A (reparam E 2 true) (reparam F 2 true)
        hAB.symm (hE.symm hAB) (hF.symm hAB.flip) hge10' (2 - j5) hEF' hdj5'
    · exact h55_case A B E F hAB hE hF hall_ge10 j5 hij5 hdj5
  · -- Subcase B: NO (5, 5) intersection exists!
    -- Our minimizer (i₀, j₀) has (d1 i₀, d2 j₀) ∈ {(6, 6), (4, 6), (6, 4)}!
    have hcases : (i₀ = 7 ∧ j₀ = 7) ∨ (distFrom1 i₀ = 4 ∧ j₀ = 7) ∨ (i₀ = 7 ∧ distFrom1 j₀ = 4) := by
      have h1 := hge10_even.1
      have h2 := hge10_even.2
      have h55' : ¬ (distFrom1 i₀ = 5 ∧ distFrom1 j₀ = 5) := fun ⟨a, b⟩ => h55 ⟨i₀, j₀, hE0F0, a, b⟩
      exact (by decide : ∀ a b : Fin 12, 10 ≤ distFrom1 a + distFrom1 b →
        (distFrom1 a + distFrom1 b) % 2 = 0 → ¬ (distFrom1 a = 5 ∧ distFrom1 b = 5) →
        (a = 7 ∧ b = 7) ∨ (distFrom1 a = 4 ∧ b = 7) ∨ (a = 7 ∧ distFrom1 b = 4)) i₀ j₀ h1 h2 h55'
    -- Helper for (4, 6) -> C_16 (and symmetric for (6, 4)!)
    have h46_case : ∀ (A' B' E' F' : (cycleGraph 12).Copy G),
        IsTheta2 A' B' → TurnData A' B' E' →
        TurnData (reparam A' 2 true) (reparam B' 2 true) F' →
        (∀ a b : Fin 12, E' a = F' b → 10 ≤ distFrom1 a + distFrom1 b) →
        (∀ a b : Fin 12, E' a = F' b → ¬ (distFrom1 a = 5 ∧ distFrom1 b = 5)) →
        ∀ i4 : Fin 12, distFrom1 i4 = 4 → E' i4 = F' 7 → False := by
      intro A' B' E' F' hAB' hE' hF' hge10' hno55' i4 hdi4 hEq
      have hF'1 : F' 1 = A' 2 := by simpa [reparam] using hF'.e1
      have hA'1_E : A' 1 ∉ Set.range E' := fun hm => by
        rcases hE'.hitA 1 hm with h | h | h <;> exact absurd h (by decide)
      have hA'1_F : A' 1 ∉ Set.range F' := fun hm => by
        have hm' : (reparam A' 2 true) 1 ∈ Set.range F' := by simpa [reparam] using hm
        rcases hF'.hitA 1 hm' with h | h | h <;> exact absurd h (by decide)
      -- Long arc of E' (length 8) from E' 1 = A' 0 to E' i4, and short arc of F' (length 6) from F' 1 = A' 2 to F' 7 = E' i4!
      have hi4_cases : i4 = 5 ∨ i4 = 9 :=
        (by decide : ∀ i : Fin 12, distFrom1 i = 4 → i = 5 ∨ i = 9) i4 hdi4
      -- Define longE : Walk (A' 0) (E' i4) of length 8
      have hlongE : ∃ pE : G.Walk (A' 0) (E' i4), pE.IsPath ∧ pE.length = 8 ∧
          (∀ y ∈ pE.support, y ∈ Set.range E') := by
        rcases hi4_cases with rfl | rfl
        · -- 1 - 8 = 5 (mod 12), bwdArc E' 1 8!
          refine ⟨(bwdArc E' 1 8).copy hE'.e1 (by simp [show (1 : Fin 12) - (8 : ℕ) = 5 by decide]),
            by simpa using bwdArc_isPath E' 1 8 (by decide), by simp [bwdArc_length], ?_⟩
          intro y hy; rw [Walk.support_copy, bwdArc_support, List.mem_map] at hy
          rcases hy with ⟨t, _, rfl⟩; exact ⟨_, rfl⟩
        · -- 1 + 8 = 9 (mod 12), fwdArc E' 1 8!
          refine ⟨(fwdArc E' 1 8).copy hE'.e1 (by simp [show (1 : Fin 12) + (8 : ℕ) = 9 by decide]),
            by simpa using fwdArc_isPath E' 1 8 (by decide), by simp [fwdArc_length], ?_⟩
          intro y hy; rw [Walk.support_copy, fwdArc_support, List.mem_map] at hy
          rcases hy with ⟨t, _, rfl⟩; exact ⟨_, rfl⟩
      obtain ⟨pE, hpE, hlE, hsupE⟩ := hlongE
      let pF : G.Walk (A' 2) (E' i4) :=
        (fwdArc F' 1 6).copy hF'1 (by rw [hEq]; rfl)
      have hpF : pF.IsPath := by simpa [pF] using fwdArc_isPath F' 1 6 (by decide)
      have hlF : pF.length = 6 := by simp [pF, fwdArc_length]
      have hsupF : ∀ y ∈ pF.support, y ∈ Set.range F' := by
        intro y hy; rw [Walk.support_copy, fwdArc_support, List.mem_map] at hy
        rcases hy with ⟨t, _, rfl⟩; exact ⟨_, rfl⟩
      have hdisj : ∀ y ∈ pE.support, y ∈ pF.support → y = E' i4 := by
        intro y hyE hyF
        by_contra hyne
        obtain ⟨a, ha⟩ := hsupE y hyE
        rw [Walk.support_copy, fwdArc_support, List.mem_map] at hyF
        obtain ⟨t, ht, hty⟩ := hyF
        rw [List.mem_range] at ht
        -- t ≤ 6; if t = 6 then y = F' 7 = E' i4, contradiction! So t ≤ 5!
        have ht5 : t ≤ 5 := by
          by_contra h6
          have ht6 : t = 6 := by omega
          subst ht6
          apply hyne
          rw [← hty, hEq]; rfl
        let b : Fin 12 := 1 + (t : Fin 12)
        have hdb : distFrom1 b = t := by
          have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hab : E' a = F' b := ha.trans hty.symm
        have hge := hge10' a b hab
        have hno := hno55' a b hab
        -- Since t ≤ 5 and distFrom1 a ≤ 6 and distFrom1 a + t ≥ 10 and ¬(5, 5), MUST have a = 7 and t = 4!
        have ha7_t4 : a = 7 ∧ t = 4 := by
          have hda6 := hle6 a
          have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · exact ⟨(by decide : ∀ a : Fin 12, 10 ≤ distFrom1 a + distFrom1 5 → a = 7) a hge, rfl⟩
          · -- t = 5 -> distFrom1 a ∈ {5, 6}; if 5 -> contradicts hno55'; if 6 -> odd cycle!
            have ha_cases : distFrom1 a = 5 ∨ distFrom1 a = 6 := by omega
            rcases ha_cases with h5 | h6
            · exact absurd ⟨h5, by rw [hdb]⟩ hno
            · -- E' 7 = F' 6, while E' i4 = F' 7: dist_E'(i4, 7) = 2, dist_F'(6, 7) = 1 -> 3-cycle!
              have ha7 : a = 7 := (by decide : ∀ a : Fin 12, distFrom1 a = 6 → a = 7) a h6
              subst ha7
              obtain ⟨qE, hqE, hqElen, _, _⟩ := short_arc_walk E' i4 7
              have hqE2 : qE.length = 2 := by rw [hqElen]; rcases hi4_cases with rfl | rfl <;> decide
              have hadj : G.Adj (E' i4) (E' 7) := by
                rw [hEq, hab]; exact cycle12_adj_pred F' 7
              let e1 : G.Walk (E' i4) (E' 7) := Walk.cons hadj Walk.nil
              have he1_path : e1.IsPath := by
                rw [Walk.cons_isPath_iff]
                exact ⟨Walk.IsPath.nil, by simpa using G.ne_of_adj hadj⟩
              have heq2 := hG.eq_of_isPath_add_le_11 e1 qE he1_path hqE (by simp [e1, hqE2])
              have := congrArg Walk.length heq2
              simp [e1, hqE2] at this
        rcases ha7_t4 with ⟨rfl, rfl⟩
        -- Now E' 7 = F' 5 AND E' i4 = F' 7!
        -- Path of length 2 along F' from F' 5 to F' 7 is F' 5 - F' 6 - F' 7;
        -- Path of length 2 along E' from E' 7 to E' i4 has midpoint mE (E' 6 or E' 8, distFrom1 = 5)!
        -- By eq_of_isPath_add_le_11 (2 + 2 = 4 ≤ 11), F' 6 = mE -> (5, 5) pair, contradiction!
        have hb5 : b = 5 := by decide
        rw [hb5] at hab
        let qF : G.Walk (E' 7) (E' i4) :=
          (fwdArc F' 5 2).copy hab.symm (by rw [hEq]; rfl)
        have hqF_path : qF.IsPath := by simpa [qF] using fwdArc_isPath F' 5 2 (by decide)
        rcases hi4_cases with rfl | rfl
        · let qE : G.Walk (E' 7) (E' 5) :=
            (bwdArc E' 7 2).copy rfl rfl
          have hqE_eq := hG.eq_of_isPath_add_le_11 qF qE hqF_path
            (by simpa [qE] using bwdArc_isPath E' 7 2 (by decide))
            (by simp [qF, qE, fwdArc_length, bwdArc_length])
          have hmid := congrArg (fun w => w.support[1]?) hqE_eq
          simp [qF, qE, fwdArc_support, bwdArc_support] at hmid
          exact hno55' 6 6 hmid.symm ⟨by decide, by decide⟩
        · let qE : G.Walk (E' 7) (E' 9) :=
            (fwdArc E' 7 2).copy rfl rfl
          have hqE_eq := hG.eq_of_isPath_add_le_11 qF qE hqF_path
            (by simpa [qE] using fwdArc_isPath E' 7 2 (by decide))
            (by simp [qF, qE, fwdArc_length])
          have hmid := congrArg (fun w => w.support[1]?) hqE_eq
          simp [qF, qE, fwdArc_support] at hmid
          exact hno55' 8 6 hmid.symm ⟨by decide, by decide⟩
      have hx_ne0 : E' i4 ≠ A' 0 := fun h => by
        have := E'.injective (h.trans hE'.e1.symm); rcases hi4_cases with rfl | rfl <;> exact absurd this (by decide)
      have hx_ne2 : E' i4 ≠ A' 2 := fun h => by
        have := F'.injective (hEq.symm.trans (h.trans hF'1.symm)); exact absurd this (by decide)
      obtain ⟨c, _⟩ := combine_EF_cycle hG pE hpE pF hpF
        (fun h => hA'1_E (hsupE _ h)) (fun h => hA'1_F (hsupF _ h)) hdisj hx_ne0 hx_ne2
      exact hG.no_cycle_copy (by omega) (Or.inr (Or.inr (by omega))) c
    rcases hcases with ⟨rfl, rfl⟩ | ⟨h4, rfl⟩ | ⟨rfl, h4⟩
    · -- (6, 6): E 7 = F 7 has degree 3, so {E 6, E 8} meets {F 6, F 8} -> (5, 5) pair!
      have hneE : E 6 ≠ E 8 := fun h => absurd (E.injective h) (by decide)
      have hneF : F 6 ≠ F 8 := fun h => absurd (F.injective h) (by decide)
      by_cases h66 : E 6 = F 6
      · exact h55 ⟨6, 6, h66, by decide, by decide⟩
      · by_cases h68 : E 6 = F 8
        · exact h55 ⟨6, 8, h68, by decide, by decide⟩
        · by_cases h86 : E 8 = F 6
          · exact h55 ⟨8, 6, h86, by decide, by decide⟩
          · by_cases h88 : E 8 = F 8
            · exact h55 ⟨8, 8, h88, by decide, by decide⟩
            · exact hG.no_four_distinct_nbrs
                (cycle12_adj_pred E 7) (cycle12_adj_step E 7)
                (hE0F0 ▸ cycle12_adj_pred F 7) (hE0F0 ▸ cycle12_adj_step F 7)
                hneE h66 h68 h86 h88 hneF
    · exact h46_case A B E F hAB hE hF hall_ge10
        (fun a b hab h5 => h55 ⟨a, b, hab, h5.1, h5.2⟩) i₀ h4 hE0F0
    · -- (6, 4): flip 0 ↔ 2 (swapping E ↔ F)!
      have hflipA : reparam (reparam A 2 true) 2 true = A := by
        ext i; simp [reparam]
      have hflipB : reparam (reparam B 2 true) 2 true = B := by
        ext i; simp [reparam]
      exact h46_case (reparam A 2 true) (reparam B 2 true) F E hAB.flip hF
        (by rwa [hflipA, hflipB])
        (fun a b hab => by have := hall_ge10 b a hab.symm; omega)
        (fun a b hab h5 => h55 ⟨b, a, hab.symm, h5.2, h5.1⟩) j₀ h4 hE0F0.symm

end Stage2


section Stage3

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Easy Formula 2: when `E 3 ≠ B 10` and `F 3 ≠ B 4`, a single 32-cycle works for ALL 4 choices of `(E 11 = A 10, F 11 = A 4)`. -/
private lemma easy_formula2 {A B E F : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE : TurnData A B E)
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F)
    (hEF : ∀ i j : Fin 12, E i ≠ F j)
    (hEb : E 3 ≠ B 10) (hFb : F 3 ≠ B 4) : cycleGraph 32 ⊑ G := by
  have hF0 : F 0 = A 3 := by simpa [reparam] using hF.e0
  have hF1 : F 1 = A 2 := by simpa [reparam] using hF.e1
  have hF2 : F 2 = B 3 := by simpa [reparam] using hF.e2
  have hE3_10_notAB : ∀ i : Fin 12, 3 ≤ i.val → i.val ≤ 10 →
      E i ∉ Set.range A ∧ E i ∉ Set.range B := by
    intro i hi3 hi10
    constructor
    · rintro ⟨a, ha⟩
      rcases hE.hitA a ⟨i, ha.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (ha.symm.trans (hE.a10_iff.mp ⟨i, ha.symm⟩).symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e0.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      rcases hE.hitB b ⟨i, hb.symm⟩ with rfl | rfl | rfl
      · exact hEb (hE.b10_iff.mp ⟨i, hb.symm⟩)
      · exact absurd (E.injective (hb.symm.trans hE.e2.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans (hE.e1.trans (hAB.eq_le 0 (by decide))).symm)) (by omega)
  have hF3_10_notAB : ∀ j : Fin 12, 3 ≤ j.val → j.val ≤ 10 →
      F j ∉ Set.range A ∧ F j ∉ Set.range B := by
    intro j hj3 hj10
    constructor
    · rintro ⟨a, ha⟩
      have haF := hF.hitA (2 - a) ⟨j, by simpa [reparam] using ha.symm⟩
      have ha' : a = 4 ∨ a = 3 ∨ a = 2 :=
        (by decide : ∀ a : Fin 12, 2 - a = 10 ∨ 2 - a = 11 ∨ 2 - a = 0 → a = 4 ∨ a = 3 ∨ a = 2) a haF
      rcases ha' with rfl | rfl | rfl
      · have h11 : F 11 = A 4 := by simpa [reparam] using hF.a10_iff.mp ⟨j, by simpa [reparam] using ha.symm⟩
        exact absurd (F.injective (ha.symm.trans h11.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF0.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      have hbF := hF.hitB (2 - b) ⟨j, by simpa [reparam] using hb.symm⟩
      have hb' : b = 4 ∨ b = 3 ∨ b = 2 :=
        (by decide : ∀ b : Fin 12, 2 - b = 10 ∨ 2 - b = 11 ∨ 2 - b = 0 → b = 4 ∨ b = 3 ∨ b = 2) b hbF
      rcases hb' with rfl | rfl | rfl
      · exact hFb (by simpa [reparam] using hF.b10_iff.mp ⟨j, by simpa [reparam] using hb.symm⟩)
      · exact absurd (F.injective (hb.symm.trans hF2.symm)) (by omega)
      · have hF1B : F 1 = B 2 := hF1.trans (hAB.eq_le 2 (by decide))
        exact absurd (F.injective (hb.symm.trans hF1B.symm)) (by omega)
  have hE11_notB : E 11 ∉ Set.range B := by
    rintro ⟨b, hb⟩
    rcases hE.hitB b ⟨11, hb.symm⟩ with rfl | rfl | rfl
    · exact hEb (hE.b10_iff.mp ⟨11, hb.symm⟩)
    · exact absurd (E.injective (hb.symm.trans hE.e2.symm)) (by decide)
    · exact absurd (E.injective (hb.symm.trans (hE.e1.trans (hAB.eq_le 0 (by decide))).symm)) (by decide)
  have hF11_notB : F 11 ∉ Set.range B := by
    rintro ⟨b, hb⟩
    have hbF := hF.hitB (2 - b) ⟨11, by simpa [reparam] using hb.symm⟩
    have hb' : b = 4 ∨ b = 3 ∨ b = 2 :=
      (by decide : ∀ b : Fin 12, 2 - b = 10 ∨ 2 - b = 11 ∨ 2 - b = 0 → b = 4 ∨ b = 3 ∨ b = 2) b hbF
    rcases hb' with rfl | rfl | rfl
    · exact hFb (by simpa [reparam] using hF.b10_iff.mp ⟨11, by simpa [reparam] using hb.symm⟩)
    · exact absurd (F.injective (hb.symm.trans hF2.symm)) (by decide)
    · have hF1B : F 1 = B 2 := hF1.trans (hAB.eq_le 2 (by decide))
      exact absurd (F.injective (hb.symm.trans hF1B.symm)) (by decide)
  -- 32-cycle: [A 0, A 1, A 2, A 3, F 11, F 10, ..., F 3, B 3, B 4, ..., B 11, E 3, E 4, ..., E 11, A 11]
  let f : Fin 32 → V := fun i =>
    if i.val ≤ 3 then A (i.val : Fin 12)
    else if i.val ≤ 12 then F ((15 - i.val : ℕ) : Fin 12)
    else if i.val ≤ 21 then B ((i.val - 10 : ℕ) : Fin 12)
    else if i.val ≤ 30 then E ((i.val - 19 : ℕ) : Fin 12)
    else A 11
  have hE11_notA_excl : ∀ a : Fin 12, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 11 → E 11 ≠ A a := by
    intro a ha heq
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact absurd (E.injective (heq.trans hE.e1.symm)) (by decide)
    · exact absurd (hE.hitA 1 ⟨11, heq⟩) (by decide)
    · exact absurd (hE.hitA 2 ⟨11, heq⟩) (by decide)
    · exact absurd (hE.hitA 3 ⟨11, heq⟩) (by decide)
    · exact absurd (E.injective (heq.trans hE.e0.symm)) (by decide)
  have hF11_notA_excl : ∀ a : Fin 12, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 11 → F 11 ≠ A a := by
    intro a ha heq
    have haF := hF.hitA (2 - a) ⟨11, by simpa [reparam] using heq⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact absurd haF (by decide)
    · exact absurd haF (by decide)
    · exact absurd (F.injective (heq.trans hF1.symm)) (by decide)
    · exact absurd (F.injective (heq.trans hF0.symm)) (by decide)
    · exact absurd haF (by decide)
  have hB3_11_notA : ∀ b : Fin 12, 3 ≤ b.val → B b ∉ Set.range A := fun b hb hm => by
    have := (hAB.symm.mem_iff b).mp hm; omega
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    -- Split x, y into the 5 blocks: {0..3}, {4..12}, {13..21}, {22..30}, {31}
    have hblk : ∀ z : Fin 32,
        (z.val ≤ 3 ∧ f z = A (z.val : Fin 12)) ∨
        (z.val = 4 ∧ f z = F 11) ∨
        (5 ≤ z.val ∧ z.val ≤ 12 ∧ f z = F ((15 - z.val : ℕ) : Fin 12)) ∨
        (13 ≤ z.val ∧ z.val ≤ 21 ∧ f z = B ((z.val - 10 : ℕ) : Fin 12)) ∨
        (22 ≤ z.val ∧ z.val ≤ 29 ∧ f z = E ((z.val - 19 : ℕ) : Fin 12)) ∨
        (z.val = 30 ∧ f z = E 11) ∨
        (z.val = 31 ∧ f z = A 11) := by
      intro z
      by_cases h1 : z.val ≤ 3
      · exact Or.inl ⟨h1, by simp [f, h1]⟩
      · by_cases h2 : z.val = 4
        · exact Or.inr (Or.inl ⟨h2, by simp [f, h2]⟩)
        · by_cases h3 : z.val ≤ 12
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, by simp [f, h1, h3]⟩))
          · by_cases h4 : z.val ≤ 21
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4, by simp [f, h1, h3, h4]⟩)))
            · by_cases h5 : z.val ≤ 29
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h5, by simp [f, h1, h3, h4, show z.val ≤ 30 by omega]⟩))))
              · by_cases h6 : z.val = 30
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by simp [f, h6]⟩)))))
                · have h7 : z.val = 31 := by omega
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7, by simp [f, h7]⟩)))))
    have hA_excl : ∀ z : Fin 32, z.val ≤ 3 →
        (z.val : Fin 12) = 0 ∨ (z.val : Fin 12) = 1 ∨ (z.val : Fin 12) = 2 ∨ (z.val : Fin 12) = 3 := by
      intro z hz
      have : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    rcases hblk x with ⟨hx, hfx⟩ | ⟨hx, hfx⟩ | ⟨hx1, hx2, hfx⟩ | ⟨hx1, hx2, hfx⟩ | ⟨hx1, hx2, hfx⟩ | ⟨hx, hfx⟩ | ⟨hx, hfx⟩ <;>
    rcases hblk y with ⟨hy, hfy⟩ | ⟨hy, hfy⟩ | ⟨hy1, hy2, hfy⟩ | ⟨hy1, hy2, hfy⟩ | ⟨hy1, hy2, hfy⟩ | ⟨hy, hfy⟩ | ⟨hy, hfy⟩ <;>
      rw [hfx, hfy] at hxy
    -- Block (A0..3) vs all 7
    · have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val < 12), Nat.mod_eq_of_lt (by omega : y.val < 12)] at this
      exact hne (Fin.ext this)
    · exact hF11_notA_excl _ (by rcases hA_excl x hx with h | h | h | h <;> simp [h]) hxy.symm
    · exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy⟩
    · exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · exact hE11_notA_excl _ (by rcases hA_excl x hx with h | h | h | h <;> simp [h]) hxy.symm
    · have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val < 12)] at this; omega
    -- Block (F 11) vs all 7
    · exact hF11_notA_excl _ (by rcases hA_excl y hy with h | h | h | h <;> simp [h]) hxy
    · exact hne (Fin.ext (by omega))
    · have := congrArg Fin.val (F.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 15 - y.val < 12)] at this; omega
    · exact hF11_notB ⟨_, hxy.symm⟩
    · exact hEF _ _ hxy.symm
    · exact hEF _ _ hxy.symm
    · exact hF11_notA_excl 11 (by decide) hxy
    -- Block (F 3..10) vs all 7
    · exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    · have := congrArg Fin.val (F.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 15 - x.val < 12)] at this; omega
    · have := congrArg Fin.val (F.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 15 - x.val < 12),
        Nat.mod_eq_of_lt (by omega : 15 - y.val < 12)] at this
      exact hne (Fin.ext (by omega))
    · exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
    · exact hEF _ _ hxy.symm
    · exact hEF _ _ hxy.symm
    · exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    -- Block (B 3..11) vs all 7
    · exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy.symm⟩
    · exact hF11_notB ⟨_, hxy⟩
    · exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
    · have := congrArg Fin.val (B.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 10 < 12),
        Nat.mod_eq_of_lt (by omega : y.val - 10 < 12)] at this
      exact hne (Fin.ext (by omega))
    · exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
    · exact hE11_notB ⟨_, hxy⟩
    · exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy.symm⟩
    -- Block (E 3..10) vs all 7
    · exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    · exact hEF _ _ hxy
    · exact hEF _ _ hxy
    · exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
    · have := congrArg Fin.val (E.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 19 < 12),
        Nat.mod_eq_of_lt (by omega : y.val - 19 < 12)] at this
      exact hne (Fin.ext (by omega))
    · have := congrArg Fin.val (E.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 19 < 12)] at this; omega
    · exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    -- Block (E 11) vs all 7
    · exact hE11_notA_excl _ (by rcases hA_excl y hy with h | h | h | h <;> simp [h]) hxy
    · exact hEF _ _ hxy
    · exact hEF _ _ hxy
    · exact hE11_notB ⟨_, hxy.symm⟩
    · have := congrArg Fin.val (E.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : y.val - 19 < 12)] at this; omega
    · exact hne (Fin.ext (by omega))
    · exact hE11_notA_excl 11 (by decide) hxy
    -- Block (A 11) vs all 7
    · have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : y.val < 12)] at this; omega
    · exact hF11_notA_excl 11 (by decide) hxy.symm
    · exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy⟩
    · exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · exact hE11_notA_excl 11 (by decide) hxy.symm
    · exact hne (Fin.ext (by omega))
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f ⟨(i.val + 1) % 32, Nat.mod_lt _ (by omega)⟩) := by
    intro i; fin_cases i
    · exact cycle12_adj_step A 0
    · exact cycle12_adj_step A 1
    · exact cycle12_adj_step A 2
    · change G.Adj (A 3) (F 11); rw [← hF0]; exact cycle12_adj_pred F 0
    · exact cycle12_adj_pred F 11
    · exact cycle12_adj_pred F 10
    · exact cycle12_adj_pred F 9
    · exact cycle12_adj_pred F 8
    · exact cycle12_adj_pred F 7
    · exact cycle12_adj_pred F 6
    · exact cycle12_adj_pred F 5
    · exact cycle12_adj_pred F 4
    · change G.Adj (F 3) (B 3); rw [← hF2]; exact cycle12_adj_pred F 3
    · exact cycle12_adj_step B 3
    · exact cycle12_adj_step B 4
    · exact cycle12_adj_step B 5
    · exact cycle12_adj_step B 6
    · exact cycle12_adj_step B 7
    · exact cycle12_adj_step B 8
    · exact cycle12_adj_step B 9
    · exact cycle12_adj_step B 10
    · change G.Adj (B 11) (E 3); rw [← hE.e2]; exact cycle12_adj_step E 2
    · exact cycle12_adj_step E 3
    · exact cycle12_adj_step E 4
    · exact cycle12_adj_step E 5
    · exact cycle12_adj_step E 6
    · exact cycle12_adj_step E 7
    · exact cycle12_adj_step E 8
    · exact cycle12_adj_step E 9
    · exact cycle12_adj_step E 10
    · change G.Adj (E 11) (A 11); rw [← hE.e0]; exact cycle12_adj_step E 11
    · exact cycle12_adj_step A 11
  exact ⟨cycleCopyOfFun (by decide : 3 ≤ 32) f hinj hadj⟩

/-- Easy Formula 1 for `(T, T, F, F)` and `(T, F, F, T)` (unified via a single 4-block disjointness helper). -/
private lemma easy_TTFF {A B E F : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE : TurnData A B E)
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F)
    (hEF : ∀ i j : Fin 12, E i ≠ F j)
    (hEa : E 11 = A 10) (hEb : E 3 = B 10) (hFa : F 11 ≠ A 4) (hFb : F 3 ≠ B 4) :
    cycleGraph 32 ⊑ G := by
  have hF0 : F 0 = A 3 := by simpa [reparam] using hF.e0
  have hF1 : F 1 = A 2 := by simpa [reparam] using hF.e1
  have hF2 : F 2 = B 3 := by simpa [reparam] using hF.e2
  have hE4_10_notAB : ∀ i : Fin 12, 4 ≤ i.val → i.val ≤ 10 →
      E i ∉ Set.range A ∧ E i ∉ Set.range B := by
    intro i hi4 hi10
    constructor
    · rintro ⟨a, ha⟩
      rcases hE.hitA a ⟨i, ha.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (ha.symm.trans hEa.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e0.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      rcases hE.hitB b ⟨i, hb.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (hb.symm.trans hEb.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans hE.e2.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans (hE.e1.trans (hAB.eq_le 0 (by decide))).symm)) (by omega)
  have hF3_11_notAB : ∀ j : Fin 12, 3 ≤ j.val → j.val ≤ 11 →
      F j ∉ Set.range A ∧ F j ∉ Set.range B := by
    intro j hj3 hj11
    constructor
    · rintro ⟨a, ha⟩
      have haF := hF.hitA (2 - a) ⟨j, by simpa [reparam] using ha.symm⟩
      have ha' : a = 4 ∨ a = 3 ∨ a = 2 :=
        (by decide : ∀ a : Fin 12, 2 - a = 10 ∨ 2 - a = 11 ∨ 2 - a = 0 → a = 4 ∨ a = 3 ∨ a = 2) a haF
      rcases ha' with rfl | rfl | rfl
      · exact hFa (by simpa [reparam] using hF.a10_iff.mp ⟨j, by simpa [reparam] using ha.symm⟩)
      · exact absurd (F.injective (ha.symm.trans hF0.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      have hbF := hF.hitB (2 - b) ⟨j, by simpa [reparam] using hb.symm⟩
      have hb' : b = 4 ∨ b = 3 ∨ b = 2 :=
        (by decide : ∀ b : Fin 12, 2 - b = 10 ∨ 2 - b = 11 ∨ 2 - b = 0 → b = 4 ∨ b = 3 ∨ b = 2) b hbF
      rcases hb' with rfl | rfl | rfl
      · exact hFb (by simpa [reparam] using hF.b10_iff.mp ⟨j, by simpa [reparam] using hb.symm⟩)
      · exact absurd (F.injective (hb.symm.trans hF2.symm)) (by omega)
      · have hF1B : F 1 = B 2 := hF1.trans (hAB.eq_le 2 (by decide))
        exact absurd (F.injective (hb.symm.trans hF1B.symm)) (by omega)
  have hB3_11_notA : ∀ b : Fin 12, 3 ≤ b.val → B b ∉ Set.range A := fun b hb hm => by
    have := (hAB.symm.mem_iff b).mp hm; omega
  -- [A 3..A 10 (0..7), E 10..E 4 (8..14), B 10..B 3 (15..22), F 3..F 11 (23..31)]
  let f : Fin 32 → V := fun i =>
    if i.val ≤ 7 then A ((i.val + 3 : ℕ) : Fin 12)
    else if i.val ≤ 14 then E ((18 - i.val : ℕ) : Fin 12)
    else if i.val ≤ 22 then B ((25 - i.val : ℕ) : Fin 12)
    else F ((i.val - 20 : ℕ) : Fin 12)
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    by_cases hx1 : x.val ≤ 7 <;> by_cases hy1 : y.val ≤ 7
    · simp only [f, hx1, hy1, ite_true] at hxy
      have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val + 3 < 12),
        Nat.mod_eq_of_lt (by omega : y.val + 3 < 12)] at this
      exact hne (Fin.ext (by omega))
    · by_cases hy2 : y.val ≤ 14
      · simp only [f, hx1, hy1, hy2, ite_true, ite_false] at hxy
        exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
      · by_cases hy3 : y.val ≤ 22
        · simp only [f, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy⟩
        · simp only [f, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF3_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · by_cases hx2 : x.val ≤ 14
      · simp only [f, hx1, hx2, hy1, ite_true, ite_false] at hxy
        exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
      · by_cases hx3 : x.val ≤ 22
        · simp only [f, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy.symm⟩
        · simp only [f, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact (hF3_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    · by_cases hx2 : x.val ≤ 14 <;> by_cases hy2 : y.val ≤ 14
      · simp only [f, hx1, hx2, hy1, hy2, ite_true, ite_false] at hxy
        have := congrArg Fin.val (E.injective hxy)
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 18 - x.val < 12),
          Nat.mod_eq_of_lt (by omega : 18 - y.val < 12)] at this
        exact hne (Fin.ext (by omega))
      · by_cases hy3 : y.val ≤ 22
        · simp only [f, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
        · simp only [f, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hEF _ _ hxy
      · by_cases hx3 : x.val ≤ 22
        · simp only [f, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
        · simp only [f, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact hEF _ _ hxy.symm
      · by_cases hx3 : x.val ≤ 22 <;> by_cases hy3 : y.val ≤ 22
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          have := congrArg Fin.val (B.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 25 - x.val < 12),
            Nat.mod_eq_of_lt (by omega : 25 - y.val < 12)] at this
          exact hne (Fin.ext (by omega))
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF3_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF3_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_false] at hxy
          have := congrArg Fin.val (F.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 20 < 12),
            Nat.mod_eq_of_lt (by omega : y.val - 20 < 12)] at this
          exact hne (Fin.ext (by omega))
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f ⟨(i.val + 1) % 32, Nat.mod_lt _ (by omega)⟩) := by
    intro i; fin_cases i
    · exact cycle12_adj_step A 3
    · exact cycle12_adj_step A 4
    · exact cycle12_adj_step A 5
    · exact cycle12_adj_step A 6
    · exact cycle12_adj_step A 7
    · exact cycle12_adj_step A 8
    · exact cycle12_adj_step A 9
    · change G.Adj (A 10) (E 10); rw [← hEa]; exact cycle12_adj_pred E 11
    · exact cycle12_adj_pred E 10
    · exact cycle12_adj_pred E 9
    · exact cycle12_adj_pred E 8
    · exact cycle12_adj_pred E 7
    · exact cycle12_adj_pred E 6
    · exact cycle12_adj_pred E 5
    · change G.Adj (E 4) (B 10); rw [← hEb]; exact cycle12_adj_pred E 4
    · exact cycle12_adj_pred B 10
    · exact cycle12_adj_pred B 9
    · exact cycle12_adj_pred B 8
    · exact cycle12_adj_pred B 7
    · exact cycle12_adj_pred B 6
    · exact cycle12_adj_pred B 5
    · exact cycle12_adj_pred B 4
    · change G.Adj (B 3) (F 3); rw [← hF2]; exact cycle12_adj_step F 2
    · exact cycle12_adj_step F 3
    · exact cycle12_adj_step F 4
    · exact cycle12_adj_step F 5
    · exact cycle12_adj_step F 6
    · exact cycle12_adj_step F 7
    · exact cycle12_adj_step F 8
    · exact cycle12_adj_step F 9
    · exact cycle12_adj_step F 10
    · change G.Adj (F 11) (A 3); rw [← hF0]; exact cycle12_adj_step F 11
  exact ⟨cycleCopyOfFun (by decide : 3 ≤ 32) f hinj hadj⟩

private lemma easy_TFFT {A B E F : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE : TurnData A B E)
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F)
    (hEF : ∀ i j : Fin 12, E i ≠ F j)
    (hEa : E 11 = A 10) (hEb : E 3 ≠ B 10) (hFa : F 11 ≠ A 4) (hFb : F 3 = B 4) :
    cycleGraph 32 ⊑ G := by
  have hF0 : F 0 = A 3 := by simpa [reparam] using hF.e0
  have hF1 : F 1 = A 2 := by simpa [reparam] using hF.e1
  have hF2 : F 2 = B 3 := by simpa [reparam] using hF.e2
  have hE3_10_notAB : ∀ i : Fin 12, 3 ≤ i.val → i.val ≤ 10 →
      E i ∉ Set.range A ∧ E i ∉ Set.range B := by
    intro i hi3 hi10
    constructor
    · rintro ⟨a, ha⟩
      rcases hE.hitA a ⟨i, ha.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (ha.symm.trans hEa.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e0.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      rcases hE.hitB b ⟨i, hb.symm⟩ with rfl | rfl | rfl
      · exact hEb (hE.b10_iff.mp ⟨i, hb.symm⟩)
      · exact absurd (E.injective (hb.symm.trans hE.e2.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans (hE.e1.trans (hAB.eq_le 0 (by decide))).symm)) (by omega)
  have hF4_11_notAB : ∀ j : Fin 12, 4 ≤ j.val → j.val ≤ 11 →
      F j ∉ Set.range A ∧ F j ∉ Set.range B := by
    intro j hj4 hj11
    constructor
    · rintro ⟨a, ha⟩
      have haF := hF.hitA (2 - a) ⟨j, by simpa [reparam] using ha.symm⟩
      have ha' : a = 4 ∨ a = 3 ∨ a = 2 :=
        (by decide : ∀ a : Fin 12, 2 - a = 10 ∨ 2 - a = 11 ∨ 2 - a = 0 → a = 4 ∨ a = 3 ∨ a = 2) a haF
      rcases ha' with rfl | rfl | rfl
      · exact hFa (by simpa [reparam] using hF.a10_iff.mp ⟨j, by simpa [reparam] using ha.symm⟩)
      · exact absurd (F.injective (ha.symm.trans hF0.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      have hbF := hF.hitB (2 - b) ⟨j, by simpa [reparam] using hb.symm⟩
      have hb' : b = 4 ∨ b = 3 ∨ b = 2 :=
        (by decide : ∀ b : Fin 12, 2 - b = 10 ∨ 2 - b = 11 ∨ 2 - b = 0 → b = 4 ∨ b = 3 ∨ b = 2) b hbF
      rcases hb' with rfl | rfl | rfl
      · exact absurd (F.injective (hb.symm.trans hFb.symm)) (by omega)
      · exact absurd (F.injective (hb.symm.trans hF2.symm)) (by omega)
      · have hF1B : F 1 = B 2 := hF1.trans (hAB.eq_le 2 (by decide))
        exact absurd (F.injective (hb.symm.trans hF1B.symm)) (by omega)
  have hB4_11_notA : ∀ b : Fin 12, 4 ≤ b.val → B b ∉ Set.range A := fun b hb hm => by
    have := (hAB.symm.mem_iff b).mp hm; omega
  -- [A 3..A 10 (0..7), E 10..E 3 (8..15), B 11..B 4 (16..23), F 4..F 11 (24..31)]
  let f : Fin 32 → V := fun i =>
    if i.val ≤ 7 then A ((i.val + 3 : ℕ) : Fin 12)
    else if i.val ≤ 15 then E ((18 - i.val : ℕ) : Fin 12)
    else if i.val ≤ 23 then B ((27 - i.val : ℕ) : Fin 12)
    else F ((i.val - 20 : ℕ) : Fin 12)
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    by_cases hx1 : x.val ≤ 7 <;> by_cases hy1 : y.val ≤ 7
    · simp only [f, hx1, hy1, ite_true] at hxy
      have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val + 3 < 12),
        Nat.mod_eq_of_lt (by omega : y.val + 3 < 12)] at this
      exact hne (Fin.ext (by omega))
    · by_cases hy2 : y.val ≤ 15
      · simp only [f, hx1, hy1, hy2, ite_true, ite_false] at hxy
        exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
      · by_cases hy3 : y.val ≤ 23
        · simp only [f, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hB4_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy⟩
        · simp only [f, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF4_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · by_cases hx2 : x.val ≤ 15
      · simp only [f, hx1, hx2, hy1, ite_true, ite_false] at hxy
        exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
      · by_cases hx3 : x.val ≤ 23
        · simp only [f, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact hB4_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy.symm⟩
        · simp only [f, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact (hF4_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    · by_cases hx2 : x.val ≤ 15 <;> by_cases hy2 : y.val ≤ 15
      · simp only [f, hx1, hx2, hy1, hy2, ite_true, ite_false] at hxy
        have := congrArg Fin.val (E.injective hxy)
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 18 - x.val < 12),
          Nat.mod_eq_of_lt (by omega : 18 - y.val < 12)] at this
        exact hne (Fin.ext (by omega))
      · by_cases hy3 : y.val ≤ 23
        · simp only [f, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
        · simp only [f, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hEF _ _ hxy
      · by_cases hx3 : x.val ≤ 23
        · simp only [f, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact (hE3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
        · simp only [f, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact hEF _ _ hxy.symm
      · by_cases hx3 : x.val ≤ 23 <;> by_cases hy3 : y.val ≤ 23
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          have := congrArg Fin.val (B.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 27 - x.val < 12),
            Nat.mod_eq_of_lt (by omega : 27 - y.val < 12)] at this
          exact hne (Fin.ext (by omega))
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF4_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF4_11_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
        · simp only [f, hx1, hx2, hx3, hy1, hy2, hy3, ite_false] at hxy
          have := congrArg Fin.val (F.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 20 < 12),
            Nat.mod_eq_of_lt (by omega : y.val - 20 < 12)] at this
          exact hne (Fin.ext (by omega))
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f ⟨(i.val + 1) % 32, Nat.mod_lt _ (by omega)⟩) := by
    intro i; fin_cases i
    · exact cycle12_adj_step A 3
    · exact cycle12_adj_step A 4
    · exact cycle12_adj_step A 5
    · exact cycle12_adj_step A 6
    · exact cycle12_adj_step A 7
    · exact cycle12_adj_step A 8
    · exact cycle12_adj_step A 9
    · change G.Adj (A 10) (E 10); rw [← hEa]; exact cycle12_adj_pred E 11
    · exact cycle12_adj_pred E 10
    · exact cycle12_adj_pred E 9
    · exact cycle12_adj_pred E 8
    · exact cycle12_adj_pred E 7
    · exact cycle12_adj_pred E 6
    · exact cycle12_adj_pred E 5
    · exact cycle12_adj_pred E 4
    · change G.Adj (E 3) (B 11); rw [← hE.e2]; exact cycle12_adj_pred E 3
    · exact cycle12_adj_pred B 11
    · exact cycle12_adj_pred B 10
    · exact cycle12_adj_pred B 9
    · exact cycle12_adj_pred B 8
    · exact cycle12_adj_pred B 7
    · exact cycle12_adj_pred B 6
    · exact cycle12_adj_pred B 5
    · change G.Adj (B 4) (F 4); rw [← hFb]; exact cycle12_adj_step F 3
    · exact cycle12_adj_step F 4
    · exact cycle12_adj_step F 5
    · exact cycle12_adj_step F 6
    · exact cycle12_adj_step F 7
    · exact cycle12_adj_step F 8
    · exact cycle12_adj_step F 9
    · exact cycle12_adj_step F 10
    · change G.Adj (F 11) (A 3); rw [← hF0]; exact cycle12_adj_step F 11
  exact ⟨cycleCopyOfFun (by decide : 3 ≤ 32) f hinj hadj⟩

end Stage3

section Stage4

private def spec_M_2221 : ModelSpec where
  N := 36
  edges := [(0, 1), (0, 11), (0, 20), (1, 2), (2, 3), (2, 12), (3, 4), (4, 5), (4, 35), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (10, 27), (12, 13), (12, 28), (13, 14), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (19, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (26, 27), (28, 29), (29, 30), (30, 31), (31, 32), (32, 33), (33, 34), (34, 35)]
  par := [false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]
  base0 := 5
  base1 := 4
  base2 := 35
  prevExt := 34
  nextA := 6
  forbidden := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 28, 29, 30, 31, 32, 33]
  targets := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  shortBase := [
    (0, 13, [5, 4, 3, 2, 12, 13]),
    (0, 14, [5, 4, 3, 2, 12, 13, 14]),
    (0, 15, [5, 4, 3, 2, 12, 13, 14, 15]),
    (0, 16, [5, 4, 3, 2, 12, 13, 14, 15, 16]),
    (0, 17, [5, 4, 3, 2, 1, 0, 20, 19, 18, 17]),
    (0, 18, [5, 4, 3, 2, 1, 0, 20, 19, 18]),
    (0, 19, [5, 4, 3, 2, 1, 0, 20, 19]),
    (0, 20, [5, 4, 3, 2, 1, 0, 20]),
    (0, 21, [5, 4, 3, 2, 1, 0, 20, 19, 21]),
    (0, 22, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (0, 23, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (0, 24, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (0, 25, [5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (0, 26, [5, 6, 7, 8, 9, 10, 27, 26]),
    (0, 27, [5, 6, 7, 8, 9, 10, 27]),
    (1, 13, [4, 3, 2, 12, 13]),
    (1, 14, [4, 3, 2, 12, 13, 14]),
    (1, 15, [4, 3, 2, 12, 13, 14, 15]),
    (1, 16, [4, 3, 2, 12, 13, 14, 15, 16]),
    (1, 17, [4, 3, 2, 1, 0, 20, 19, 18, 17]),
    (1, 18, [4, 3, 2, 1, 0, 20, 19, 18]),
    (1, 19, [4, 3, 2, 1, 0, 20, 19]),
    (1, 20, [4, 3, 2, 1, 0, 20]),
    (1, 21, [4, 3, 2, 1, 0, 20, 19, 21]),
    (1, 22, [4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (1, 23, [4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (1, 24, [4, 3, 2, 1, 0, 11, 10, 27, 26, 25, 24]),
    (1, 25, [4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (1, 26, [4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (1, 27, [4, 3, 2, 1, 0, 11, 10, 27]),
    (2, 13, [35, 4, 3, 2, 12, 13]),
    (2, 14, [35, 4, 3, 2, 12, 13, 14]),
    (2, 15, [35, 4, 3, 2, 12, 13, 14, 15]),
    (2, 16, [35, 4, 3, 2, 12, 13, 14, 15, 16]),
    (2, 17, [35, 4, 3, 2, 1, 0, 20, 19, 18, 17]),
    (2, 18, [35, 4, 3, 2, 1, 0, 20, 19, 18]),
    (2, 19, [35, 4, 3, 2, 1, 0, 20, 19]),
    (2, 20, [35, 4, 3, 2, 1, 0, 20]),
    (2, 21, [35, 4, 3, 2, 1, 0, 20, 19, 21]),
    (2, 22, [35, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (2, 23, [35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (2, 24, [35, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25, 24]),
    (2, 25, [35, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (2, 26, [35, 4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (2, 27, [35, 4, 3, 2, 1, 0, 11, 10, 27])
  ]
  fwd0 := [
    (15, 7, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15]),
    (16, 6, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16]),
    (16, 8, [35, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16]),
    (17, 5, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17]),
    (17, 7, [35, 34, 33, 32, 31, 30, 29, 28, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17]),
    (17, 9, [35, 4, 3, 2, 12, 13, 14, 15, 16, 17]),
    (18, 6, [35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18]),
    (18, 8, [35, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18]),
    (19, 7, [35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19]),
    (21, 6, [35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21]),
    (21, 8, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 27, 26, 25, 24, 23, 22, 21]),
    (22, 5, [35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 9, [35, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (23, 4, [35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 6, [35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 8, [35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (23, 10, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 27, 26, 25, 24, 23]),
    (24, 3, [35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (24, 7, [35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 9, [35, 34, 33, 32, 31, 30, 29, 28, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (25, 4, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (25, 6, [35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25]),
    (25, 8, [35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (26, 5, [35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25, 26]),
    (26, 7, [35, 34, 33, 32, 31, 30, 29, 28, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24, 25, 26]),
    (27, 6, [35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27])
  ]
  fwd1 := [
    (15, 7, [34, 35, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16, 15]),
    (16, 8, [34, 35, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16]),
    (17, 5, [34, 35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (17, 7, [34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17]),
    (17, 9, [34, 35, 4, 3, 2, 12, 13, 14, 15, 16, 17]),
    (18, 6, [34, 35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18]),
    (18, 8, [34, 35, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18]),
    (19, 7, [34, 35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19]),
    (21, 6, [34, 35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21]),
    (22, 5, [34, 35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 9, [34, 35, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (23, 4, [34, 35, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 6, [34, 35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 8, [34, 35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (24, 5, [34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 7, [34, 35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (25, 4, [34, 33, 32, 31, 30, 29, 28, 12, 2, 1, 0, 11, 10, 27, 26, 25]),
    (25, 6, [34, 35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25]),
    (25, 8, [34, 35, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (26, 5, [34, 35, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25, 26]),
    (26, 7, [34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26]),
    (27, 6, [34, 33, 32, 31, 30, 29, 28, 12, 2, 1, 0, 11, 10, 27])
  ]
  bwd0 := [
    (15, 7, [5, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16, 15]),
    (16, 6, [5, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16]),
    (16, 8, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17, 16]),
    (17, 5, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17]),
    (17, 7, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (18, 6, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18]),
    (19, 7, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19]),
    (21, 6, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21]),
    (21, 8, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21]),
    (22, 5, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (22, 7, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 9, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]),
    (23, 6, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 8, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 10, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]),
    (24, 5, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 7, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24]),
    (24, 9, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (25, 4, [5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (25, 6, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (25, 8, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25]),
    (26, 5, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26])
  ]
  bwd1 := [
    (15, 7, [6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15]),
    (16, 6, [6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17, 16]),
    (16, 8, [6, 7, 8, 9, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16]),
    (17, 5, [6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (17, 9, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17]),
    (18, 6, [6, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18]),
    (18, 8, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18]),
    (19, 7, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19]),
    (21, 6, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21]),
    (21, 8, [6, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21]),
    (22, 5, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 7, [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]),
    (22, 9, [6, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]),
    (23, 4, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 6, [6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 8, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25, 24, 23]),
    (23, 10, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (24, 3, [6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 5, [6, 5, 4, 35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 27, 26, 25, 24]),
    (24, 7, [6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (24, 9, [6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (25, 4, [6, 5, 4, 35, 34, 33, 32, 31, 30, 29, 28, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 27, 26, 25]),
    (25, 6, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (25, 8, [6, 7, 8, 9, 10, 27, 26, 25]),
    (26, 5, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (26, 7, [6, 7, 8, 9, 10, 27, 26]),
    (27, 6, [6, 7, 8, 9, 10, 27])
  ]
  nohit00 := some [0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 5, 4, 3, 2, 1]
  nohit01 := some [0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 6, 7, 8, 9, 10, 11]
  nohit10 := some [0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 5, 6, 7, 8, 9, 10, 11]
  nohit11 := some [0, 20, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 8, 7, 6, 42, 41, 40, 39, 38, 37, 36, 34, 33, 32, 31, 30, 29, 28, 12, 2, 1]
  pairs00 := [
    (22, 7, 17, 9, PairCert.short [22, 21, 19, 18, 17]),
    (22, 7, 18, 8, PairCert.short [22, 21, 19, 18]),
    (24, 5, 17, 9, PairCert.short [24, 23, 22, 21, 19, 18, 17]),
    (24, 5, 18, 8, PairCert.short [24, 23, 22, 21, 19, 18]),
    (24, 5, 26, 7, PairCert.c32 [0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 24, 25, 26, 38, 39, 40, 41, 5, 4, 3, 2, 1]),
    (24, 5, 27, 6, PairCert.short [24, 25, 26, 27])
  ]
  pairs01 := [
    (24, 5, 17, 7, PairCert.short [24, 23, 22, 21, 19, 18, 17])
  ]
  pairs10 := [
    (16, 6, 17, 9, PairCert.short [16, 17]),
    (16, 6, 18, 8, PairCert.theta5 [18, 19, 20, 0, 1, 2, 12, 13, 14, 15, 16, 17] [18, 19, 20, 0, 1, 2, 3, 4, 5, 40, 39, 38]),
    (16, 6, 26, 7, PairCert.short [16, 17, 18, 19, 20, 0, 11, 10, 27, 26]),
    (21, 8, 17, 9, PairCert.short [21, 19, 18, 17]),
    (22, 7, 17, 9, PairCert.short [22, 21, 19, 18, 17]),
    (22, 7, 18, 8, PairCert.short [22, 21, 19, 18])
  ]
  pairs11 := [
    (16, 6, 17, 7, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 8, 7, 6, 40, 39, 38, 17, 16, 37, 36, 34, 33, 32, 31, 30, 29, 28, 12, 2, 1])
  ]

private def spec_M_2222 : ModelSpec where
  N := 35
  edges := [(0, 1), (0, 11), (0, 20), (1, 2), (2, 3), (2, 12), (3, 4), (4, 5), (4, 34), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (10, 27), (12, 13), (13, 14), (13, 28), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (19, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (26, 27), (28, 29), (29, 30), (30, 31), (31, 32), (32, 33), (33, 34)]
  par := [false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true]
  base0 := 9
  base1 := 10
  base2 := 27
  prevExt := 26
  nextA := 8
  forbidden := [0, 1, 2, 3, 4, 5, 6, 7, 11, 19, 20, 21, 22, 23, 24, 25]
  targets := [12, 13, 14, 15, 16, 17, 18, 28, 29, 30, 31, 32, 33, 34]
  shortBase := [
    (0, 12, [9, 10, 11, 0, 1, 2, 12]),
    (0, 13, [9, 10, 11, 0, 1, 2, 12, 13]),
    (0, 14, [9, 10, 11, 0, 1, 2, 12, 13, 14]),
    (0, 15, [9, 10, 11, 0, 1, 2, 12, 13, 14, 15]),
    (0, 16, [9, 10, 11, 0, 20, 19, 18, 17, 16]),
    (0, 17, [9, 10, 11, 0, 20, 19, 18, 17]),
    (0, 18, [9, 10, 11, 0, 20, 19, 18]),
    (0, 28, [9, 10, 11, 0, 1, 2, 12, 13, 28]),
    (0, 29, [9, 10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (0, 30, [9, 8, 7, 6, 5, 4, 34, 33, 32, 31, 30]),
    (0, 31, [9, 8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (0, 32, [9, 8, 7, 6, 5, 4, 34, 33, 32]),
    (0, 33, [9, 8, 7, 6, 5, 4, 34, 33]),
    (0, 34, [9, 8, 7, 6, 5, 4, 34]),
    (1, 12, [10, 11, 0, 1, 2, 12]),
    (1, 13, [10, 11, 0, 1, 2, 12, 13]),
    (1, 14, [10, 11, 0, 1, 2, 12, 13, 14]),
    (1, 15, [10, 11, 0, 1, 2, 12, 13, 14, 15]),
    (1, 16, [10, 11, 0, 20, 19, 18, 17, 16]),
    (1, 17, [10, 11, 0, 20, 19, 18, 17]),
    (1, 18, [10, 11, 0, 20, 19, 18]),
    (1, 28, [10, 11, 0, 1, 2, 12, 13, 28]),
    (1, 29, [10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (1, 30, [10, 11, 0, 1, 2, 12, 13, 28, 29, 30]),
    (1, 31, [10, 9, 8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (1, 32, [10, 9, 8, 7, 6, 5, 4, 34, 33, 32]),
    (1, 33, [10, 9, 8, 7, 6, 5, 4, 34, 33]),
    (1, 34, [10, 9, 8, 7, 6, 5, 4, 34]),
    (2, 12, [27, 10, 11, 0, 1, 2, 12]),
    (2, 13, [27, 10, 11, 0, 1, 2, 12, 13]),
    (2, 14, [27, 10, 11, 0, 1, 2, 12, 13, 14]),
    (2, 15, [27, 10, 11, 0, 1, 2, 12, 13, 14, 15]),
    (2, 16, [27, 10, 11, 0, 20, 19, 18, 17, 16]),
    (2, 17, [27, 10, 11, 0, 20, 19, 18, 17]),
    (2, 18, [27, 10, 11, 0, 20, 19, 18]),
    (2, 28, [27, 10, 11, 0, 1, 2, 12, 13, 28]),
    (2, 29, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (2, 30, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30]),
    (2, 31, [27, 10, 9, 8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (2, 32, [27, 10, 9, 8, 7, 6, 5, 4, 34, 33, 32]),
    (2, 33, [27, 10, 9, 8, 7, 6, 5, 4, 34, 33]),
    (2, 34, [27, 10, 9, 8, 7, 6, 5, 4, 34])
  ]
  fwd0 := [
    (13, 7, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13]),
    (14, 6, [27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 14]),
    (14, 8, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14]),
    (15, 5, [27, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14, 15]),
    (15, 7, [27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15]),
    (15, 9, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15]),
    (16, 6, [27, 26, 25, 24, 23, 22, 21, 19, 20, 0, 11, 10, 9, 8, 7, 6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16]),
    (16, 8, [27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16]),
    (17, 7, [27, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16, 17]),
    (28, 6, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28]),
    (29, 5, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29]),
    (29, 9, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (30, 4, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29, 30]),
    (30, 6, [27, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32, 31, 30]),
    (30, 8, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30]),
    (30, 10, [27, 26, 25, 24, 23, 22, 21, 19, 20, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 28, 29, 30]),
    (31, 3, [27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29, 30, 31]),
    (31, 5, [27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 14, 13, 12, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (31, 7, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31]),
    (31, 9, [27, 26, 25, 24, 23, 22, 21, 19, 20, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 28, 29, 30, 31]),
    (32, 6, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31, 32]),
    (32, 8, [27, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32]),
    (33, 5, [27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31, 32, 33]),
    (33, 7, [27, 26, 25, 24, 23, 22, 21, 19, 20, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 28, 29, 30, 31, 32, 33]),
    (34, 6, [27, 26, 25, 24, 23, 22, 21, 19, 20, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 28, 29, 30, 31, 32, 33, 34])
  ]
  fwd1 := [
    (13, 7, [26, 27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13]),
    (14, 6, [26, 27, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14]),
    (14, 8, [26, 27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14]),
    (15, 5, [26, 27, 10, 9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14, 15]),
    (15, 9, [26, 27, 10, 11, 0, 20, 19, 18, 17, 16, 15]),
    (16, 8, [26, 27, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16]),
    (17, 7, [26, 27, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16, 17]),
    (28, 6, [26, 27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28]),
    (29, 5, [26, 27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29]),
    (29, 9, [26, 27, 10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (30, 4, [26, 27, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29, 30]),
    (30, 6, [26, 27, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32, 31, 30]),
    (30, 8, [26, 27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30]),
    (31, 7, [26, 27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31]),
    (32, 4, [26, 25, 24, 23, 22, 21, 19, 20, 0, 1, 2, 3, 4, 34, 33, 32]),
    (32, 6, [26, 27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31, 32]),
    (32, 8, [26, 27, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32]),
    (33, 5, [26, 27, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31, 32, 33]),
    (34, 6, [26, 25, 24, 23, 22, 21, 19, 20, 0, 1, 2, 3, 4, 34])
  ]
  bwd0 := [
    (13, 7, [9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13]),
    (14, 6, [9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14]),
    (15, 5, [9, 10, 11, 0, 20, 19, 18, 17, 16, 15]),
    (15, 7, [9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 14, 15]),
    (15, 9, [9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15]),
    (16, 6, [9, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16]),
    (16, 8, [9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16]),
    (17, 7, [9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17]),
    (28, 6, [9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 28]),
    (28, 8, [9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28]),
    (29, 5, [9, 10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (29, 7, [9, 8, 7, 6, 5, 4, 34, 33, 32, 31, 30, 29]),
    (29, 9, [9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29]),
    (30, 4, [9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 14, 13, 12, 2, 3, 4, 34, 33, 32, 31, 30]),
    (30, 6, [9, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30]),
    (30, 8, [9, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32, 31, 30]),
    (30, 10, [9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29, 30]),
    (31, 3, [9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 14, 13, 12, 2, 3, 4, 34, 33, 32, 31]),
    (31, 5, [9, 8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (31, 7, [9, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31]),
    (31, 9, [9, 8, 7, 6, 5, 4, 3, 2, 12, 13, 28, 29, 30, 31]),
    (32, 4, [9, 8, 7, 6, 5, 4, 34, 33, 32]),
    (32, 6, [9, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32]),
    (32, 8, [9, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31, 32]),
    (33, 5, [9, 10, 11, 0, 1, 2, 3, 4, 34, 33])
  ]
  bwd1 := [
    (13, 7, [8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13]),
    (14, 6, [8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14]),
    (14, 8, [8, 7, 6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14]),
    (15, 5, [8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15]),
    (15, 9, [8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15]),
    (16, 6, [8, 9, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16]),
    (16, 8, [8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16]),
    (17, 7, [8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17]),
    (28, 6, [8, 7, 6, 5, 4, 34, 33, 32, 31, 30, 29, 28]),
    (28, 8, [8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28]),
    (29, 5, [8, 9, 10, 11, 0, 1, 2, 12, 13, 28, 29]),
    (29, 9, [8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29]),
    (30, 4, [8, 7, 6, 5, 4, 34, 33, 32, 31, 30]),
    (30, 6, [8, 9, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30]),
    (30, 8, [8, 9, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32, 31, 30]),
    (30, 10, [8, 7, 6, 5, 4, 34, 33, 32, 31, 30]),
    (31, 3, [8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (31, 7, [8, 9, 10, 11, 0, 1, 2, 12, 13, 28, 29, 30, 31]),
    (31, 9, [8, 7, 6, 5, 4, 34, 33, 32, 31]),
    (32, 6, [8, 9, 10, 11, 0, 1, 2, 3, 4, 34, 33, 32]),
    (32, 8, [8, 7, 6, 5, 4, 34, 33, 32]),
    (33, 5, [8, 9, 10, 11, 0, 1, 2, 3, 4, 34, 33]),
    (33, 7, [8, 7, 6, 5, 4, 34, 33]),
    (34, 6, [8, 7, 6, 5, 4, 34])
  ]
  nohit00 := some [2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 35, 36, 37, 38, 39, 40, 41, 42, 43, 9, 8, 7, 6, 5, 4, 3]
  nohit01 := some [0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29, 30, 31, 32, 33, 34, 4, 5, 6, 7, 8, 42, 41, 40, 39, 38, 37, 36, 35, 27, 10, 11]
  nohit10 := none
  nohit11 := some [0, 20, 19, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39, 40, 41, 8, 7, 6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1]
  pairs00 := [
    (29, 7, 14, 8, PairCert.short [29, 28, 13, 14]),
    (32, 4, 14, 8, PairCert.short [32, 31, 30, 29, 28, 13, 14]),
    (32, 4, 33, 7, PairCert.short [32, 33]),
    (32, 4, 34, 6, PairCert.c32 [2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 35, 32, 33, 34, 36, 37, 38, 39, 40, 9, 8, 7, 6, 5, 4, 3])
  ]
  pairs01 := [
    (32, 4, 15, 7, PairCert.short [32, 31, 30, 29, 28, 13, 14, 15]),
    (32, 4, 29, 7, PairCert.c32 [0, 11, 10, 9, 8, 38, 37, 36, 29, 28, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 35, 32, 33, 34, 4, 3, 2, 1]),
    (32, 4, 31, 5, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 25, 26, 27, 35, 32, 33, 34, 4, 5, 6, 7, 8, 40, 39, 38, 37, 36, 31, 30, 29, 28, 13, 12, 2, 1])
  ]
  pairs10 := [
    (15, 7, 14, 8, PairCert.theta5 [0, 1, 2, 12, 13, 14, 38, 39, 40, 9, 10, 11] [0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 20]),
    (16, 6, 14, 8, PairCert.theta3 [16, 17, 18, 19, 20, 0, 1, 2, 12, 13, 14, 15] [16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 35, 36]),
    (16, 6, 33, 7, PairCert.short [16, 15, 14, 13, 12, 2, 3, 4, 34, 33]),
    (29, 7, 14, 8, PairCert.short [29, 28, 13, 14]),
    (31, 5, 14, 8, PairCert.short [31, 30, 29, 28, 13, 14]),
    (31, 5, 33, 7, PairCert.theta5 [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3] [4, 5, 6, 7, 8, 9, 39, 38, 37, 36, 33, 34]),
    (31, 5, 34, 6, PairCert.short [31, 32, 33, 34]),
    (33, 7, 14, 8, PairCert.short [33, 32, 31, 30, 29, 28, 13, 14])
  ]
  pairs11 := [
    (16, 6, 15, 7, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 25, 26, 35, 36, 16, 15, 37, 38, 39, 8, 7, 6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1]),
    (16, 6, 29, 7, PairCert.short [16, 15, 14, 13, 28, 29]),
    (31, 5, 15, 7, PairCert.short [31, 30, 29, 28, 13, 14, 15]),
    (31, 5, 29, 7, PairCert.c32 [0, 11, 10, 9, 8, 38, 37, 36, 29, 28, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 35, 31, 32, 33, 34, 4, 3, 2, 1])
  ]

private def spec_M_2222_K1 : ModelSpec where
  N := 43
  edges := [(0, 1), (0, 11), (0, 20), (1, 2), (2, 3), (2, 12), (3, 4), (4, 5), (4, 34), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (9, 42), (10, 11), (10, 27), (12, 13), (13, 14), (13, 28), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (19, 20), (19, 21), (21, 22), (22, 23), (23, 24), (24, 25), (25, 26), (26, 27), (26, 35), (28, 29), (29, 30), (30, 31), (31, 32), (32, 33), (33, 34), (35, 36), (36, 37), (37, 38), (38, 39), (39, 40), (40, 41), (41, 42)]
  par := [false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false]
  base0 := 5
  base1 := 4
  base2 := 34
  prevExt := 33
  nextA := 6
  forbidden := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 28, 29, 30, 31, 32]
  targets := [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 35, 36, 37, 38, 39, 40, 41, 42]
  shortBase := [
    (0, 14, [5, 4, 3, 2, 12, 13, 14]),
    (0, 15, [5, 4, 3, 2, 12, 13, 14, 15]),
    (0, 16, [5, 4, 3, 2, 12, 13, 14, 15, 16]),
    (0, 17, [5, 4, 3, 2, 1, 0, 20, 19, 18, 17]),
    (0, 18, [5, 4, 3, 2, 1, 0, 20, 19, 18]),
    (0, 19, [5, 4, 3, 2, 1, 0, 20, 19]),
    (0, 20, [5, 4, 3, 2, 1, 0, 20]),
    (0, 21, [5, 4, 3, 2, 1, 0, 20, 19, 21]),
    (0, 22, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (0, 23, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (0, 24, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (0, 25, [5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (0, 26, [5, 6, 7, 8, 9, 10, 27, 26]),
    (0, 27, [5, 6, 7, 8, 9, 10, 27]),
    (0, 35, [5, 6, 7, 8, 9, 10, 27, 26, 35]),
    (0, 36, [5, 6, 7, 8, 9, 10, 27, 26, 35, 36]),
    (0, 37, [5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37]),
    (0, 38, [5, 6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (0, 39, [5, 6, 7, 8, 9, 42, 41, 40, 39]),
    (0, 40, [5, 6, 7, 8, 9, 42, 41, 40]),
    (0, 41, [5, 6, 7, 8, 9, 42, 41]),
    (0, 42, [5, 6, 7, 8, 9, 42]),
    (1, 14, [4, 3, 2, 12, 13, 14]),
    (1, 15, [4, 3, 2, 12, 13, 14, 15]),
    (1, 16, [4, 3, 2, 12, 13, 14, 15, 16]),
    (1, 17, [4, 3, 2, 1, 0, 20, 19, 18, 17]),
    (1, 18, [4, 3, 2, 1, 0, 20, 19, 18]),
    (1, 19, [4, 3, 2, 1, 0, 20, 19]),
    (1, 20, [4, 3, 2, 1, 0, 20]),
    (1, 21, [4, 3, 2, 1, 0, 20, 19, 21]),
    (1, 22, [4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (1, 23, [4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (1, 24, [4, 3, 2, 1, 0, 11, 10, 27, 26, 25, 24]),
    (1, 25, [4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (1, 26, [4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (1, 27, [4, 3, 2, 1, 0, 11, 10, 27]),
    (1, 35, [4, 3, 2, 1, 0, 11, 10, 27, 26, 35]),
    (1, 36, [4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36]),
    (1, 37, [4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36, 37]),
    (1, 38, [4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (1, 39, [4, 5, 6, 7, 8, 9, 42, 41, 40, 39]),
    (1, 40, [4, 5, 6, 7, 8, 9, 42, 41, 40]),
    (1, 41, [4, 5, 6, 7, 8, 9, 42, 41]),
    (1, 42, [4, 5, 6, 7, 8, 9, 42]),
    (2, 14, [34, 4, 3, 2, 12, 13, 14]),
    (2, 15, [34, 4, 3, 2, 12, 13, 14, 15]),
    (2, 16, [34, 4, 3, 2, 12, 13, 14, 15, 16]),
    (2, 17, [34, 4, 3, 2, 1, 0, 20, 19, 18, 17]),
    (2, 18, [34, 4, 3, 2, 1, 0, 20, 19, 18]),
    (2, 19, [34, 4, 3, 2, 1, 0, 20, 19]),
    (2, 20, [34, 4, 3, 2, 1, 0, 20]),
    (2, 21, [34, 4, 3, 2, 1, 0, 20, 19, 21]),
    (2, 22, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (2, 23, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (2, 24, [34, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25, 24]),
    (2, 25, [34, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (2, 26, [34, 4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (2, 27, [34, 4, 3, 2, 1, 0, 11, 10, 27]),
    (2, 35, [34, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35]),
    (2, 36, [34, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36]),
    (2, 37, [34, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36, 37]),
    (2, 38, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (2, 39, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39]),
    (2, 40, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40]),
    (2, 41, [34, 4, 5, 6, 7, 8, 9, 42, 41]),
    (2, 42, [34, 4, 5, 6, 7, 8, 9, 42])
  ]
  fwd0 := [
    (15, 7, [34, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16, 15]),
    (16, 6, [34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16]),
    (16, 8, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16]),
    (17, 5, [34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (17, 7, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17]),
    (17, 9, [34, 4, 3, 2, 12, 13, 14, 15, 16, 17]),
    (18, 6, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18]),
    (18, 8, [34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18]),
    (19, 7, [34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19]),
    (21, 6, [34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21]),
    (22, 5, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 7, [34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 25, 24, 23, 22]),
    (22, 9, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (23, 4, [34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 6, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 8, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (23, 10, [34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (24, 3, [34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (24, 5, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 25, 24]),
    (24, 7, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 9, [34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (25, 6, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25]),
    (25, 8, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (26, 5, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25, 26]),
    (26, 7, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26]),
    (27, 6, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27]),
    (35, 4, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35]),
    (35, 6, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35]),
    (35, 8, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35]),
    (36, 3, [34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25, 26, 35, 36]),
    (36, 5, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36]),
    (36, 7, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36]),
    (36, 9, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36]),
    (37, 4, [34, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37]),
    (37, 6, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37]),
    (37, 8, [34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 42, 41, 40, 39, 38, 37]),
    (37, 10, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37]),
    (38, 3, [34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38]),
    (38, 5, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38]),
    (38, 7, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (38, 9, [34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 42, 41, 40, 39, 38]),
    (39, 4, [34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38, 39]),
    (39, 6, [34, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39]),
    (39, 8, [34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39]),
    (40, 7, [34, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40])
  ]
  fwd1 := [
    (15, 7, [33, 34, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16, 15]),
    (16, 8, [33, 34, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16]),
    (17, 5, [33, 34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (17, 7, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16, 17]),
    (17, 9, [33, 34, 4, 3, 2, 12, 13, 14, 15, 16, 17]),
    (18, 6, [33, 34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18]),
    (18, 8, [33, 34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18]),
    (19, 7, [33, 34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19]),
    (21, 6, [33, 34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21]),
    (21, 8, [33, 32, 31, 30, 29, 28, 13, 12, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 25, 24, 23, 22, 21]),
    (22, 5, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 7, [33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 25, 24, 23, 22]),
    (22, 9, [33, 34, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (23, 4, [33, 34, 4, 5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 6, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 8, [33, 34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23]),
    (23, 10, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27, 10, 11, 0, 20, 19, 21, 22, 23]),
    (24, 7, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 9, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (25, 4, [33, 32, 31, 30, 29, 28, 13, 12, 2, 1, 0, 11, 10, 27, 26, 25]),
    (25, 6, [33, 34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25]),
    (25, 8, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (26, 5, [33, 34, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25, 26]),
    (27, 6, [33, 32, 31, 30, 29, 28, 13, 12, 2, 1, 0, 11, 10, 27]),
    (35, 4, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35]),
    (35, 6, [33, 34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35]),
    (35, 8, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35]),
    (36, 5, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36]),
    (36, 7, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36]),
    (37, 4, [33, 34, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37]),
    (37, 6, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37]),
    (37, 8, [33, 34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 42, 41, 40, 39, 38, 37]),
    (38, 5, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38]),
    (38, 7, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (38, 9, [33, 34, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 42, 41, 40, 39, 38]),
    (39, 4, [33, 34, 4, 5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38, 39]),
    (39, 6, [33, 34, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39]),
    (39, 8, [33, 34, 4, 5, 6, 7, 8, 9, 42, 41, 40, 39]),
    (40, 7, [33, 34, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40])
  ]
  bwd0 := [
    (15, 7, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15]),
    (16, 6, [5, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16]),
    (16, 8, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17, 16]),
    (17, 5, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17]),
    (17, 7, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (17, 9, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17]),
    (18, 6, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 18]),
    (19, 7, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19]),
    (21, 6, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21]),
    (21, 8, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21]),
    (22, 5, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22]),
    (22, 7, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 9, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]),
    (23, 4, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 27, 26, 25, 24, 23]),
    (23, 6, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 8, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 10, [5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]),
    (24, 3, [5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (24, 5, [5, 6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 7, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24]),
    (24, 9, [5, 6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (25, 4, [5, 6, 7, 8, 9, 10, 27, 26, 25]),
    (25, 6, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (25, 8, [5, 4, 3, 2, 1, 0, 20, 19, 21, 22, 23, 24, 25]),
    (26, 5, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (27, 6, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27]),
    (35, 4, [5, 6, 7, 8, 9, 10, 27, 26, 35]),
    (35, 6, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35]),
    (35, 8, [5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35]),
    (36, 3, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 35, 36]),
    (36, 5, [5, 6, 7, 8, 9, 10, 27, 26, 35, 36]),
    (36, 7, [5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36]),
    (37, 4, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 35, 36, 37]),
    (37, 6, [5, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37]),
    (37, 8, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36, 37]),
    (37, 10, [5, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37]),
    (38, 5, [5, 6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (38, 7, [5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38]),
    (38, 9, [5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36, 37, 38]),
    (39, 4, [5, 6, 7, 8, 9, 42, 41, 40, 39]),
    (39, 6, [5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39]),
    (39, 8, [5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38, 39]),
    (40, 7, [5, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41, 40]),
    (41, 6, [5, 4, 3, 2, 1, 0, 11, 10, 9, 42, 41])
  ]
  bwd1 := [
    (15, 7, [6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17, 16, 15]),
    (16, 6, [6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17, 16]),
    (16, 8, [6, 7, 8, 9, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16]),
    (17, 5, [6, 7, 8, 9, 10, 11, 0, 20, 19, 18, 17]),
    (17, 7, [6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 25, 24, 23, 22, 21, 19, 20, 0, 1, 2, 12, 13, 14, 15, 16, 17]),
    (17, 9, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17]),
    (18, 6, [6, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18]),
    (18, 8, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19, 18]),
    (19, 7, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21, 19]),
    (21, 6, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22, 21]),
    (21, 8, [6, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21]),
    (22, 5, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23, 22]),
    (22, 7, [6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 27, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]),
    (22, 9, [6, 5, 4, 3, 2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]),
    (23, 4, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (23, 6, [6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23]),
    (23, 8, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25, 24, 23]),
    (23, 10, [6, 7, 8, 9, 10, 27, 26, 25, 24, 23]),
    (24, 3, [6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (24, 7, [6, 7, 8, 9, 10, 11, 0, 20, 19, 21, 22, 23, 24]),
    (24, 9, [6, 7, 8, 9, 10, 27, 26, 25, 24]),
    (25, 6, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 25]),
    (25, 8, [6, 7, 8, 9, 10, 27, 26, 25]),
    (26, 5, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26]),
    (26, 7, [6, 7, 8, 9, 10, 27, 26]),
    (27, 6, [6, 7, 8, 9, 10, 27]),
    (35, 4, [6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37, 36, 35]),
    (35, 6, [6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35]),
    (35, 8, [6, 7, 8, 9, 10, 27, 26, 35]),
    (36, 3, [6, 7, 8, 9, 10, 27, 26, 35, 36]),
    (36, 5, [6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36]),
    (36, 7, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36]),
    (36, 9, [6, 7, 8, 9, 10, 27, 26, 35, 36]),
    (37, 4, [6, 7, 8, 9, 42, 41, 40, 39, 38, 37]),
    (37, 6, [6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39, 38, 37]),
    (37, 8, [6, 5, 4, 3, 2, 1, 0, 11, 10, 27, 26, 35, 36, 37]),
    (37, 10, [6, 7, 8, 9, 42, 41, 40, 39, 38, 37]),
    (38, 3, [6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (38, 5, [6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38]),
    (38, 9, [6, 7, 8, 9, 42, 41, 40, 39, 38]),
    (39, 4, [6, 5, 4, 34, 33, 32, 31, 30, 29, 28, 13, 14, 15, 16, 17, 18, 19, 20, 0, 11, 10, 9, 42, 41, 40, 39]),
    (39, 6, [6, 7, 8, 9, 10, 27, 26, 35, 36, 37, 38, 39]),
    (39, 8, [6, 7, 8, 9, 42, 41, 40, 39]),
    (40, 7, [6, 7, 8, 9, 42, 41, 40]),
    (41, 6, [6, 7, 8, 9, 42, 41])
  ]
  nohit00 := some [0, 20, 19, 18, 17, 16, 15, 14, 13, 28, 29, 30, 31, 32, 33, 34, 43, 44, 45, 46, 47, 48, 49, 50, 51, 5, 6, 7, 8, 9, 10, 11]
  nohit01 := some [2, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 8, 7, 6, 50, 49, 48, 47, 46, 45, 44, 43, 34, 4, 3]
  nohit10 := some [0, 11, 10, 27, 26, 35, 36, 37, 38, 39, 40, 41, 42, 9, 8, 7, 6, 5, 50, 49, 48, 47, 46, 45, 44, 43, 33, 34, 4, 3, 2, 1]
  nohit11 := some [0, 20, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 8, 7, 6, 49, 48, 47, 46, 45, 44, 43, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1]
  pairs00 := [
    (21, 8, 36, 9, PairCert.short [21, 22, 23, 24, 25, 26, 35, 36]),
    (25, 4, 18, 8, PairCert.short [25, 24, 23, 22, 21, 19, 18]),
    (25, 4, 26, 7, PairCert.short [25, 26]),
    (25, 4, 36, 9, PairCert.short [25, 26, 35, 36]),
    (25, 4, 40, 5, PairCert.short [25, 26, 27, 10, 9, 42, 41, 40]),
    (40, 5, 18, 8, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39, 40, 44, 43, 34, 4, 5, 47, 46, 45, 18, 17, 16, 15, 14, 13, 12, 2, 1]),
    (40, 5, 26, 7, PairCert.short [40, 39, 38, 37, 36, 35, 26]),
    (40, 5, 36, 9, PairCert.badCycle [4, 34, 43, 44, 40, 41, 42, 9, 10, 27, 26, 35, 36, 45, 46, 5]),
    (41, 6, 18, 8, PairCert.short [41, 42, 9, 10, 11, 0, 20, 19, 18]),
    (41, 6, 26, 7, PairCert.short [41, 42, 9, 10, 27, 26]),
    (41, 6, 36, 9, PairCert.short [41, 40, 39, 38, 37, 36])
  ]
  pairs01 := [
    (25, 4, 24, 5, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 44, 45, 46, 47, 48, 6, 7, 8, 9, 42, 41, 40, 39, 38, 37, 36, 35, 26, 25, 43, 34, 4, 3, 2, 1]),
    (25, 4, 38, 7, PairCert.short [25, 26, 35, 36, 37, 38]),
    (25, 4, 40, 5, PairCert.short [25, 26, 27, 10, 9, 42, 41, 40]),
    (40, 5, 38, 7, PairCert.c32 [0, 11, 10, 27, 26, 35, 36, 37, 38, 45, 46, 47, 6, 7, 8, 9, 42, 41, 40, 44, 43, 34, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1]),
    (41, 6, 38, 7, PairCert.short [41, 40, 39, 38])
  ]
  pairs10 := [
    (16, 6, 18, 8, PairCert.c32 [0, 11, 10, 27, 26, 35, 36, 37, 38, 39, 40, 41, 42, 9, 8, 7, 6, 5, 47, 46, 45, 18, 17, 16, 44, 43, 33, 34, 4, 3, 2, 1]),
    (16, 6, 26, 7, PairCert.short [16, 17, 18, 19, 20, 0, 11, 10, 27, 26]),
    (16, 6, 36, 9, PairCert.c32 [0, 20, 19, 18, 17, 16, 44, 43, 33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 46, 45, 36, 37, 38, 39, 40, 41, 42, 9, 10, 11]),
    (24, 5, 18, 8, PairCert.short [24, 23, 22, 21, 19, 18]),
    (24, 5, 26, 7, PairCert.theta3 [9, 10, 27, 26, 44, 45, 46, 47, 5, 6, 7, 8] [9, 10, 27, 26, 35, 36, 37, 38, 39, 40, 41, 42]),
    (24, 5, 36, 9, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 43, 33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 45, 44, 36, 37, 38, 39, 40, 41, 42, 9, 10, 11]),
    (26, 7, 18, 8, PairCert.short [26, 25, 24, 23, 22, 21, 19, 18]),
    (26, 7, 36, 9, PairCert.theta5 [5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 27, 26, 35, 36, 46, 47]),
    (40, 5, 18, 8, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39, 40, 43, 33, 34, 4, 5, 46, 45, 44, 18, 17, 16, 15, 14, 13, 12, 2, 1]),
    (40, 5, 26, 7, PairCert.short [40, 39, 38, 37, 36, 35, 26]),
    (40, 5, 36, 9, PairCert.badCycle [4, 34, 33, 43, 40, 41, 42, 9, 10, 27, 26, 35, 36, 44, 45, 5]),
    (41, 6, 18, 8, PairCert.short [41, 42, 9, 10, 11, 0, 20, 19, 18]),
    (41, 6, 26, 7, PairCert.short [41, 42, 9, 10, 27, 26]),
    (41, 6, 36, 9, PairCert.short [41, 40, 39, 38, 37, 36])
  ]
  pairs11 := [
    (16, 6, 38, 7, PairCert.c32 [0, 20, 19, 18, 17, 16, 44, 43, 33, 32, 31, 30, 29, 28, 13, 12, 2, 3, 4, 5, 6, 47, 46, 45, 38, 39, 40, 41, 42, 9, 10, 11]),
    (24, 5, 38, 7, PairCert.short [24, 25, 26, 35, 36, 37, 38]),
    (40, 5, 38, 7, PairCert.c32 [0, 20, 19, 21, 22, 23, 24, 25, 26, 27, 10, 9, 8, 7, 6, 46, 45, 44, 38, 39, 40, 43, 33, 32, 31, 30, 29, 28, 13, 12, 2, 1]),
    (41, 6, 38, 7, PairCert.short [41, 40, 39, 38])
  ]


private theorem hM_2221 : verifyModel spec_M_2221 = true := by decide
private theorem hM_2222 : verifyModel spec_M_2222 = true := by decide
private theorem hM_2222_K1 : verifyModel spec_M_2222_K1 = true := by decide

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Clean `Theta(2)` on `(A, E)` when `E 11 = A 10` (`A' 0 = A 10, A' 1 = A 11, A' 2 = A 0`). -/
private lemma isTheta2_AE {A B E : (cycleGraph 12).Copy G}
    (hE : TurnData A B E) (hEa : E 11 = A 10) :
    IsTheta2 (reparam A 10 false) (reparam E 11 false) where
  mem_iff := by
    intro i; rw [range_reparam]
    change A (10 + i) ∈ Set.range E ↔ i.val ≤ 2
    constructor
    · intro hm
      exact (by decide : ∀ i : Fin 12, 10 + i = 10 ∨ 10 + i = 11 ∨ 10 + i = 0 → i.val ≤ 2)
        i (hE.hitA (10 + i) hm)
    · intro hi
      have : i = 0 ∨ i = 1 ∨ i = 2 :=
        (by decide : ∀ i : Fin 12, i.val ≤ 2 → i = 0 ∨ i = 1 ∨ i = 2) i hi
      rcases this with rfl | rfl | rfl
      · exact ⟨11, by simpa using hEa⟩
      · exact ⟨0, by simpa using hE.e0⟩
      · exact ⟨1, by simpa using hE.e1⟩
  eq_le := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 :=
      (by decide : ∀ i : Fin 12, i.val ≤ 2 → i = 0 ∨ i = 1 ∨ i = 2) i hi
    rcases this with rfl | rfl | rfl
    · simpa [reparam] using hEa.symm
    · simpa [reparam] using hE.e0.symm
    · simpa [reparam] using hE.e1.symm

/-- Clean `Theta(2)` on `(A, F)` when `F 11 = A 4` (`A' 0 = A 4, A' 1 = A 3, A' 2 = A 2`). -/
private lemma isTheta2_AF {A B F : (cycleGraph 12).Copy G}
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F) (hFa : F 11 = A 4) :
    IsTheta2 (reparam A 4 true) (reparam F 11 false) := by
  have h1 := isTheta2_AE hF (by simpa [reparam] using hFa)
  have heqA : reparam (reparam A 2 true) 10 false = reparam A 4 true := by
    ext i; change A (2 - (10 + i)) = A (4 - i); congr 1
    exact (by decide : ∀ i : Fin 12, (2 : Fin 12) - (10 + i) = 4 - i) i
  rwa [heqA] at h1

/-- Case `(2, 2, 2, 1)`: `E 11 = A 10, E 3 = B 10, F 11 = A 4, F 3 ≠ B 4`. -/
private lemma case_2221 (hG : GoodG G) {A B E F : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE : TurnData A B E)
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F)
    (hEF : ∀ i j : Fin 12, E i ≠ F j)
    (hEa : E 11 = A 10) (hEb : E 3 = B 10) (hFa : F 11 = A 4) (hFb : F 3 ≠ B 4) :
    cycleGraph 32 ⊑ G := by
  have hF0 : F 0 = A 3 := by simpa [reparam] using hF.e0
  have hF1 : F 1 = A 2 := by simpa [reparam] using hF.e1
  have hF2 : F 2 = B 3 := by simpa [reparam] using hF.e2
  -- Build injective embedding φ : Fin 36 → V matching spec_M_2221
  let φ : Fin 36 → V := fun i =>
    if i.val ≤ 11 then A (i.val : Fin 12)
    else if i.val ≤ 20 then B ((i.val - 9 : ℕ) : Fin 12)
    else if i.val ≤ 27 then E ((i.val - 17 : ℕ) : Fin 12)
    else F ((i.val - 25 : ℕ) : Fin 12)
  have hE4_10_notAB : ∀ i : Fin 12, 4 ≤ i.val → i.val ≤ 10 →
      E i ∉ Set.range A ∧ E i ∉ Set.range B := by
    intro i hi4 hi10
    constructor
    · rintro ⟨a, ha⟩
      rcases hE.hitA a ⟨i, ha.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (ha.symm.trans hEa.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e0.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      rcases hE.hitB b ⟨i, hb.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (hb.symm.trans hEb.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans hE.e2.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans (hE.e1.trans (hAB.eq_le 0 (by decide))).symm)) (by omega)
  have hF3_10_notAB : ∀ j : Fin 12, 3 ≤ j.val → j.val ≤ 10 →
      F j ∉ Set.range A ∧ F j ∉ Set.range B := by
    intro j hj3 hj10
    constructor
    · rintro ⟨a, ha⟩
      have haF := hF.hitA (2 - a) ⟨j, by simpa [reparam] using ha.symm⟩
      have ha' : a = 4 ∨ a = 3 ∨ a = 2 :=
        (by decide : ∀ a : Fin 12, 2 - a = 10 ∨ 2 - a = 11 ∨ 2 - a = 0 → a = 4 ∨ a = 3 ∨ a = 2) a haF
      rcases ha' with rfl | rfl | rfl
      · exact absurd (F.injective (ha.symm.trans hFa.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF0.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      have hbF := hF.hitB (2 - b) ⟨j, by simpa [reparam] using hb.symm⟩
      have hb' : b = 4 ∨ b = 3 ∨ b = 2 :=
        (by decide : ∀ b : Fin 12, 2 - b = 10 ∨ 2 - b = 11 ∨ 2 - b = 0 → b = 4 ∨ b = 3 ∨ b = 2) b hbF
      rcases hb' with rfl | rfl | rfl
      · exact hFb (by simpa [reparam] using hF.b10_iff.mp ⟨j, by simpa [reparam] using hb.symm⟩)
      · exact absurd (F.injective (hb.symm.trans hF2.symm)) (by omega)
      · have hF1B : F 1 = B 2 := hF1.trans (hAB.eq_le 2 (by decide))
        exact absurd (F.injective (hb.symm.trans hF1B.symm)) (by omega)
  have hB3_11_notA : ∀ b : Fin 12, 3 ≤ b.val → B b ∉ Set.range A := fun b hb hm => by
    have := (hAB.symm.mem_iff b).mp hm; omega
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    by_cases hx1 : x.val ≤ 11 <;> by_cases hy1 : y.val ≤ 11
    · simp only [φ, hx1, hy1, ite_true] at hxy
      have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val < 12),
        Nat.mod_eq_of_lt (by omega : y.val < 12)] at this
      exact hne (Fin.ext this)
    · by_cases hy2 : y.val ≤ 20
      · simp only [φ, hx1, hy1, hy2, ite_true, ite_false] at hxy
        exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy⟩
      · by_cases hy3 : y.val ≤ 27
        · simp only [φ, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
        · simp only [φ, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · by_cases hx2 : x.val ≤ 20
      · simp only [φ, hx1, hx2, hy1, ite_true, ite_false] at hxy
        exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy.symm⟩
      · by_cases hx3 : x.val ≤ 27
        · simp only [φ, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
        · simp only [φ, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    · by_cases hx2 : x.val ≤ 20 <;> by_cases hy2 : y.val ≤ 20
      · simp only [φ, hx1, hx2, hy1, hy2, ite_true, ite_false] at hxy
        have := congrArg Fin.val (B.injective hxy)
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 9 < 12),
          Nat.mod_eq_of_lt (by omega : y.val - 9 < 12)] at this
        exact hne (Fin.ext (by omega))
      · by_cases hy3 : y.val ≤ 27
        · simp only [φ, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
        · simp only [φ, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
      · by_cases hx3 : x.val ≤ 27
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact (hF3_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
      · by_cases hx3 : x.val ≤ 27 <;> by_cases hy3 : y.val ≤ 27
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          have := congrArg Fin.val (E.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 17 < 12),
            Nat.mod_eq_of_lt (by omega : y.val - 17 < 12)] at this
          exact hne (Fin.ext (by omega))
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hEF _ _ hxy
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hEF _ _ hxy.symm
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_false] at hxy
          have := congrArg Fin.val (F.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 25 < 12),
            Nat.mod_eq_of_lt (by omega : y.val - 25 < 12)] at this
          exact hne (Fin.ext (by omega))
  have hφ_adj : ∀ e ∈ spec_M_2221.edges,
      ∀ (hu : e.1 < spec_M_2221.N) (hv : e.2 < spec_M_2221.N),
      G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩) := by
    intro e he hu hv
    simp only [spec_M_2221, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [φ]
    · exact cycle12_adj_step A 0
    · exact cycle12_adj_pred A 0
    · change G.Adj (A 0) (B 11); rw [hAB.eq_le 0 (by decide)]; exact cycle12_adj_pred B 0
    · exact cycle12_adj_step A 1
    · exact cycle12_adj_step A 2
    · change G.Adj (A 2) (B 3); rw [hAB.eq_le 2 (by decide)]; exact cycle12_adj_step B 2
    · exact cycle12_adj_step A 3
    · exact cycle12_adj_step A 4
    · change G.Adj (A 4) (F 10); rw [← hFa]; exact cycle12_adj_pred F 11
    · exact cycle12_adj_step A 5
    · exact cycle12_adj_step A 6
    · exact cycle12_adj_step A 7
    · exact cycle12_adj_step A 8
    · exact cycle12_adj_step A 9
    · exact cycle12_adj_step A 10
    · change G.Adj (A 10) (E 10); rw [← hEa]; exact cycle12_adj_pred E 11
    · exact cycle12_adj_step B 3
    · change G.Adj (B 3) (F 3); rw [← hF2]; exact cycle12_adj_step F 2
    · exact cycle12_adj_step B 4
    · exact cycle12_adj_step B 5
    · exact cycle12_adj_step B 6
    · exact cycle12_adj_step B 7
    · exact cycle12_adj_step B 8
    · exact cycle12_adj_step B 9
    · exact cycle12_adj_step B 10
    · change G.Adj (B 10) (E 4); rw [← hEb]; exact cycle12_adj_step E 3
    · exact cycle12_adj_step E 4
    · exact cycle12_adj_step E 5
    · exact cycle12_adj_step E 6
    · exact cycle12_adj_step E 7
    · exact cycle12_adj_step E 8
    · exact cycle12_adj_step E 9
    · exact cycle12_adj_step F 3
    · exact cycle12_adj_step F 4
    · exact cycle12_adj_step F 5
    · exact cycle12_adj_step F 6
    · exact cycle12_adj_step F 7
    · exact cycle12_adj_step F 8
    · exact cycle12_adj_step F 9
  -- Get K2 through (A 5, A 4, F 10)
  have h54 : G.Adj (A 5) (A 4) := cycle12_adj_pred A 5
  have h4F10 : G.Adj (A 4) (F 10) := by rw [← hFa]; exact cycle12_adj_pred F 11
  have h5_ne_F10 : A 5 ≠ F 10 := fun h => (hF3_10_notAB 10 (by decide) (by decide)).1 ⟨5, h⟩
  obtain ⟨K2, hK2_0, hK2_1, hK2_2⟩ := hG.hturn (A 5) (A 4) (F 10) h54 h4F10 h5_ne_F10
  have hAF_th : IsTheta2 (reparam A 4 true) (reparam F 11 false) := isTheta2_AF hF hFa
  have hK2_td := mkTurnData hG hAF_th (by simpa [reparam] using hK2_0)
    (by simpa [reparam] using hK2_1) (by simpa [reparam] using hK2_2)
  exact resolve_model_extension hG spec_M_2221 hM_2221 φ hφ_inj hφ_adj K2
    (fun _ => hK2_0) (fun _ => hK2_1) (fun _ => hK2_2)
    (by
      intro z hz hzlt hm
      simp only [spec_M_2221, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hK2_td.hitA 4 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 3 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 2 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 1 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 9 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 8 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 7 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 6 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitA 5 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 3 (by simpa [reparam, φ, hF2] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 4 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 5 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 6 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 7 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 8 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK2_td.hitB 9 (by simpa [reparam, φ] using hm)) (by decide))
    (by decide)
    (fun _ hm => by simpa [spec_M_2221, reparam, φ] using hK2_td.b10_iff.mp (by simpa [spec_M_2221, reparam, φ] using hm))
    (fun _ hm => by simpa [spec_M_2221, reparam, φ] using hK2_td.a10_iff.mp (by simpa [spec_M_2221, reparam, φ] using hm))
    (fun up un hnh _ _ _ => by cases up <;> cases un <;> simp [getNohit, spec_M_2221] at hnh)

/-- Case `(2, 2, 2, 2)`: `E 11 = A 10, E 3 = B 10, F 11 = A 4, F 3 = B 4`. -/
private lemma case_2222 (hG : GoodG G) {A B E F : (cycleGraph 12).Copy G}
    (hAB : IsTheta2 A B) (hE : TurnData A B E)
    (hF : TurnData (reparam A 2 true) (reparam B 2 true) F)
    (hEF : ∀ i j : Fin 12, E i ≠ F j)
    (hEa : E 11 = A 10) (hEb : E 3 = B 10) (hFa : F 11 = A 4) (hFb : F 3 = B 4) :
    cycleGraph 32 ⊑ G := by
  have hF0 : F 0 = A 3 := by simpa [reparam] using hF.e0
  have hF1 : F 1 = A 2 := by simpa [reparam] using hF.e1
  have hF2 : F 2 = B 3 := by simpa [reparam] using hF.e2
  -- Build injective embedding φ : Fin 35 → V matching spec_M_2222
  let φ : Fin 35 → V := fun i =>
    if i.val ≤ 11 then A (i.val : Fin 12)
    else if i.val ≤ 20 then B ((i.val - 9 : ℕ) : Fin 12)
    else if i.val ≤ 27 then E ((i.val - 17 : ℕ) : Fin 12)
    else F ((i.val - 24 : ℕ) : Fin 12)
  have hE4_10_notAB : ∀ i : Fin 12, 4 ≤ i.val → i.val ≤ 10 →
      E i ∉ Set.range A ∧ E i ∉ Set.range B := by
    intro i hi4 hi10
    constructor
    · rintro ⟨a, ha⟩
      rcases hE.hitA a ⟨i, ha.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (ha.symm.trans hEa.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e0.symm)) (by omega)
      · exact absurd (E.injective (ha.symm.trans hE.e1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      rcases hE.hitB b ⟨i, hb.symm⟩ with rfl | rfl | rfl
      · exact absurd (E.injective (hb.symm.trans hEb.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans hE.e2.symm)) (by omega)
      · exact absurd (E.injective (hb.symm.trans (hE.e1.trans (hAB.eq_le 0 (by decide))).symm)) (by omega)
  have hF4_10_notAB : ∀ j : Fin 12, 4 ≤ j.val → j.val ≤ 10 →
      F j ∉ Set.range A ∧ F j ∉ Set.range B := by
    intro j hj4 hj10
    constructor
    · rintro ⟨a, ha⟩
      have haF := hF.hitA (2 - a) ⟨j, by simpa [reparam] using ha.symm⟩
      have ha' : a = 4 ∨ a = 3 ∨ a = 2 :=
        (by decide : ∀ a : Fin 12, 2 - a = 10 ∨ 2 - a = 11 ∨ 2 - a = 0 → a = 4 ∨ a = 3 ∨ a = 2) a haF
      rcases ha' with rfl | rfl | rfl
      · exact absurd (F.injective (ha.symm.trans hFa.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF0.symm)) (by omega)
      · exact absurd (F.injective (ha.symm.trans hF1.symm)) (by omega)
    · rintro ⟨b, hb⟩
      have hbF := hF.hitB (2 - b) ⟨j, by simpa [reparam] using hb.symm⟩
      have hb' : b = 4 ∨ b = 3 ∨ b = 2 :=
        (by decide : ∀ b : Fin 12, 2 - b = 10 ∨ 2 - b = 11 ∨ 2 - b = 0 → b = 4 ∨ b = 3 ∨ b = 2) b hbF
      rcases hb' with rfl | rfl | rfl
      · exact absurd (F.injective (hb.symm.trans hFb.symm)) (by omega)
      · exact absurd (F.injective (hb.symm.trans hF2.symm)) (by omega)
      · have hF1B : F 1 = B 2 := hF1.trans (hAB.eq_le 2 (by decide))
        exact absurd (F.injective (hb.symm.trans hF1B.symm)) (by omega)
  have hB3_11_notA : ∀ b : Fin 12, 3 ≤ b.val → B b ∉ Set.range A := fun b hb hm => by
    have := (hAB.symm.mem_iff b).mp hm; omega
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    by_cases hx1 : x.val ≤ 11 <;> by_cases hy1 : y.val ≤ 11
    · simp only [φ, hx1, hy1, ite_true] at hxy
      have := congrArg Fin.val (A.injective hxy)
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val < 12),
        Nat.mod_eq_of_lt (by omega : y.val < 12)] at this
      exact hne (Fin.ext this)
    · by_cases hy2 : y.val ≤ 20
      · simp only [φ, hx1, hy1, hy2, ite_true, ite_false] at hxy
        exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy⟩
      · by_cases hy3 : y.val ≤ 27
        · simp only [φ, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
        · simp only [φ, hx1, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy⟩
    · by_cases hx2 : x.val ≤ 20
      · simp only [φ, hx1, hx2, hy1, ite_true, ite_false] at hxy
        exact hB3_11_notA _ (by simp [Fin.val_natCast]; omega) ⟨_, hxy.symm⟩
      · by_cases hx3 : x.val ≤ 27
        · simp only [φ, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
        · simp only [φ, hx1, hx2, hx3, hy1, ite_true, ite_false] at hxy
          exact (hF4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).1 ⟨_, hxy.symm⟩
    · by_cases hx2 : x.val ≤ 20 <;> by_cases hy2 : y.val ≤ 20
      · simp only [φ, hx1, hx2, hy1, hy2, ite_true, ite_false] at hxy
        have := congrArg Fin.val (B.injective hxy)
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 9 < 12),
          Nat.mod_eq_of_lt (by omega : y.val - 9 < 12)] at this
        exact hne (Fin.ext (by omega))
      · by_cases hy3 : y.val ≤ 27
        · simp only [φ, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
        · simp only [φ, hx1, hx2, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact (hF4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy⟩
      · by_cases hx3 : x.val ≤ 27
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact (hE4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, ite_true, ite_false] at hxy
          exact (hF4_10_notAB _ (by simp [Fin.val_natCast]; omega) (by simp [Fin.val_natCast]; omega)).2 ⟨_, hxy.symm⟩
      · by_cases hx3 : x.val ≤ 27 <;> by_cases hy3 : y.val ≤ 27
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          have := congrArg Fin.val (E.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 17 < 12),
            Nat.mod_eq_of_lt (by omega : y.val - 17 < 12)] at this
          exact hne (Fin.ext (by omega))
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hEF _ _ hxy
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_true, ite_false] at hxy
          exact hEF _ _ hxy.symm
        · simp only [φ, hx1, hx2, hx3, hy1, hy2, hy3, ite_false] at hxy
          have := congrArg Fin.val (F.injective hxy)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : x.val - 24 < 12),
            Nat.mod_eq_of_lt (by omega : y.val - 24 < 12)] at this
          exact hne (Fin.ext (by omega))
  have hφ_adj : ∀ e ∈ spec_M_2222.edges,
      ∀ (hu : e.1 < spec_M_2222.N) (hv : e.2 < spec_M_2222.N),
      G.Adj (φ ⟨e.1, hu⟩) (φ ⟨e.2, hv⟩) := by
    intro e he hu hv
    simp only [spec_M_2222, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [φ]
    · exact cycle12_adj_step A 0
    · exact cycle12_adj_pred A 0
    · change G.Adj (A 0) (B 11); rw [hAB.eq_le 0 (by decide)]; exact cycle12_adj_pred B 0
    · exact cycle12_adj_step A 1
    · exact cycle12_adj_step A 2
    · change G.Adj (A 2) (B 3); rw [hAB.eq_le 2 (by decide)]; exact cycle12_adj_step B 2
    · exact cycle12_adj_step A 3
    · exact cycle12_adj_step A 4
    · change G.Adj (A 4) (F 10); rw [← hFa]; exact cycle12_adj_pred F 11
    · exact cycle12_adj_step A 5
    · exact cycle12_adj_step A 6
    · exact cycle12_adj_step A 7
    · exact cycle12_adj_step A 8
    · exact cycle12_adj_step A 9
    · exact cycle12_adj_step A 10
    · change G.Adj (A 10) (E 10); rw [← hEa]; exact cycle12_adj_pred E 11
    · exact cycle12_adj_step B 3
    · exact cycle12_adj_step B 4
    · change G.Adj (B 4) (F 4); rw [← hFb]; exact cycle12_adj_step F 3
    · exact cycle12_adj_step B 5
    · exact cycle12_adj_step B 6
    · exact cycle12_adj_step B 7
    · exact cycle12_adj_step B 8
    · exact cycle12_adj_step B 9
    · exact cycle12_adj_step B 10
    · change G.Adj (B 10) (E 4); rw [← hEb]; exact cycle12_adj_step E 3
    · exact cycle12_adj_step E 4
    · exact cycle12_adj_step E 5
    · exact cycle12_adj_step E 6
    · exact cycle12_adj_step E 7
    · exact cycle12_adj_step E 8
    · exact cycle12_adj_step E 9
    · exact cycle12_adj_step F 4
    · exact cycle12_adj_step F 5
    · exact cycle12_adj_step F 6
    · exact cycle12_adj_step F 7
    · exact cycle12_adj_step F 8
    · exact cycle12_adj_step F 9
  -- Get K1 through (A 9, A 10, E 10)
  have h910 : G.Adj (A 9) (A 10) := cycle12_adj_step A 9
  have h10E10 : G.Adj (A 10) (E 10) := by rw [← hEa]; exact cycle12_adj_pred E 11
  have h9_ne_E10 : A 9 ≠ E 10 := fun h => (hE4_10_notAB 10 (by decide) (by decide)).1 ⟨9, h⟩
  obtain ⟨K1, hK1_0, hK1_1, hK1_2⟩ := hG.hturn (A 9) (A 10) (E 10) h910 h10E10 h9_ne_E10
  have hAE_th : IsTheta2 (reparam A 10 false) (reparam E 11 false) := isTheta2_AE hE hEa
  have hK1_td := mkTurnData hG hAE_th (by simpa [reparam] using hK1_0)
    (by simpa [reparam] using hK1_1) (by simpa [reparam] using hK1_2)
  exact resolve_model_extension hG spec_M_2222 hM_2222 φ hφ_inj hφ_adj K1
    (fun _ => hK1_0) (fun _ => hK1_1) (fun _ => hK1_2)
    (by
      intro z hz hzlt hm
      simp only [spec_M_2222, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hK1_td.hitA 2 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 3 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 4 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 5 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 6 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 7 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 8 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 9 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitA 1 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 4 (by simpa [reparam, φ, hEb] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 3 (by simpa [reparam, φ, hE.e2] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 5 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 6 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 7 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 8 (by simpa [reparam, φ] using hm)) (by decide)
      · exact absurd (hK1_td.hitB 9 (by simpa [reparam, φ] using hm)) (by decide))
    (by decide)
    (fun _ hm => by simpa [spec_M_2222, reparam, φ] using hK1_td.b10_iff.mp (by simpa [spec_M_2222, reparam, φ] using hm))
    (fun _ hm => by simpa [spec_M_2222, reparam, φ] using hK1_td.a10_iff.mp (by simpa [spec_M_2222, reparam, φ] using hm))
    (fun up un hnh hup _ hdisj => by
      have hup_un : up = true ∧ un = false := by
        cases up <;> cases un <;> simp [getNohit, spec_M_2222] at hnh ⊢
      rcases hup_un with ⟨rfl, rfl⟩
      simp only [ite_true, ite_false] at hdisj
      have hK1_3 : K1 3 = φ ⟨26, by decide⟩ := by
        have hm := hup.mp rfl (by decide)
        simpa [spec_M_2222, reparam, φ] using hK1_td.b10_iff.mp (by simpa [spec_M_2222, reparam, φ] using hm)
      -- Extend φ : Fin 35 → V with the 8 fresh vertices K1 4..K1 11 to get ψ : Fin 43 → V for spec_M_2222_K1!
      have h_elt2 : ∀ e ∈ spec_M_2222.edges, e.1 < 35 ∧ e.2 < 35 := by decide
      obtain ⟨ψ, hψ_inj, hψ_adj0, hψ_old, _⟩ :=
        extend_one_arc hφ_inj h_elt2 hφ_adj K1 (uF := 26) (uB := 9) (offF := 3) (endB := 12)
          (by decide) (by decide) (by decide) (by decide) hK1_3
          (by simpa [φ] using hK1_0) hdisj
      -- Note spec_M_2222_K1.edges is a subset (in fact permutation/equal up to swap) of addArcEdges spec_M_2222.edges 35 26 9 9!
      have hedges3_sub : ∀ e ∈ spec_M_2222_K1.edges,
          hasEdge (addArcEdges spec_M_2222.edges 35 26 9 9) e.1 e.2 = true := by decide
      have hψ_adj : ∀ e ∈ spec_M_2222_K1.edges,
          ∀ (hu : e.1 < spec_M_2222_K1.N) (hv : e.2 < spec_M_2222_K1.N),
          G.Adj (ψ ⟨e.1, hu⟩) (ψ ⟨e.2, hv⟩) := fun e he hu hv =>
        adj_of_hasEdge hψ_adj0 hu hv (hedges3_sub e he)
      -- Now get K2 through (A 5, A 4, F 10) = (ψ 5, ψ 4, ψ 34) and apply resolve_model_extension to spec_M_2222_K1!
      have h54 : G.Adj (A 5) (A 4) := cycle12_adj_pred A 5
      have h4F10 : G.Adj (A 4) (F 10) := by rw [← hFa]; exact cycle12_adj_pred F 11
      have h5_ne_F10 : A 5 ≠ F 10 := fun h => (hF4_10_notAB 10 (by decide) (by decide)).1 ⟨5, h⟩
      obtain ⟨K2, hK2_0, hK2_1, hK2_2⟩ := hG.hturn (A 5) (A 4) (F 10) h54 h4F10 h5_ne_F10
      have hAF_th : IsTheta2 (reparam A 4 true) (reparam F 11 false) := isTheta2_AF hF hFa
      have hK2_td := mkTurnData hG hAF_th (by simpa [reparam] using hK2_0)
        (by simpa [reparam] using hK2_1) (by simpa [reparam] using hK2_2)
      have hψ_old' : ∀ (i : ℕ) (hi : i < 35) (hN : i < spec_M_2222_K1.N),
          ψ (⟨i, hN⟩ : Fin spec_M_2222_K1.N) = φ ⟨i, hi⟩ := fun i hi _ => hψ_old i hi
      exact resolve_model_extension hG spec_M_2222_K1 hM_2222_K1 ψ hψ_inj hψ_adj K2
        (fun hN => by change K2 0 = ψ (⟨5, hN⟩ : Fin spec_M_2222_K1.N); rw [hψ_old' 5 (by decide) hN]; exact hK2_0)
        (fun hN => by change K2 1 = ψ (⟨4, hN⟩ : Fin spec_M_2222_K1.N); rw [hψ_old' 4 (by decide) hN]; exact hK2_1)
        (fun hN => by change K2 2 = ψ (⟨34, hN⟩ : Fin spec_M_2222_K1.N); rw [hψ_old' 34 (by decide) hN]; exact hK2_2)
        (by
          intro z hz hzlt hm
          have hrew : ∀ (h35 : z < 35), φ ⟨z, h35⟩ ∈ Set.range K2 :=
            fun h35 => (hψ_old' z h35 hzlt) ▸ hm
          simp only [spec_M_2222_K1, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (hK2_td.hitA 4 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 3 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 2 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 1 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 9 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 8 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 7 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 6 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitA 5 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 3 (by simpa [reparam, φ, hF2] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 4 (by simpa [reparam, φ, hFb] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 5 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 6 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 7 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 8 (by simpa [reparam, φ] using hrew (by decide))) (by decide)
          · exact absurd (hK2_td.hitB 9 (by simpa [reparam, φ] using hrew (by decide))) (by decide))
        (by decide)
        (fun hN hm => by
          change ψ (⟨33, hN⟩ : Fin spec_M_2222_K1.N) ∈ Set.range K2 at hm
          change K2 3 = ψ (⟨33, hN⟩ : Fin spec_M_2222_K1.N)
          rw [hψ_old' 33 (by decide) hN] at hm ⊢
          simpa [reparam, φ] using hK2_td.b10_iff.mp (by simpa [reparam, φ] using hm))
        (fun hN hm => by
          change ψ (⟨6, hN⟩ : Fin spec_M_2222_K1.N) ∈ Set.range K2 at hm
          change K2 11 = ψ (⟨6, hN⟩ : Fin spec_M_2222_K1.N)
          rw [hψ_old' 6 (by decide) hN] at hm ⊢
          simpa [reparam, φ] using hK2_td.a10_iff.mp (by simpa [reparam, φ] using hm))
        (fun up' un' hnh' _ _ _ => by cases up' <;> cases un' <;> simp [getNohit, spec_M_2222_K1] at hnh'))

/-- Master assembly over all 16 `(E 11 = A 10, E 3 = B 10, F 11 = A 4, F 3 = B 4)` cases! -/
private theorem main_H2 (hG : GoodG G) {A B : (cycleGraph 12).Copy G} (hAB : IsTheta2 A B) :
    cycleGraph 32 ⊑ G := by
  -- Extract E through (A 11, A 0, B 11) and F through (A 3, A 2, B 3)
  have hA11_0 : G.Adj (A 11) (A 0) := cycle12_adj_step A 11
  have h0_B11 : G.Adj (A 0) (B 11) := by rw [hAB.eq_le 0 (by decide)]; exact cycle12_adj_pred B 0
  have hA11_ne_B11 : A 11 ≠ B 11 := fun h => absurd ((hAB.mem_iff 11).mp ⟨11, h.symm⟩) (by decide)
  obtain ⟨E, hE0, hE1, hE2⟩ := hG.hturn (A 11) (A 0) (B 11) hA11_0 h0_B11 hA11_ne_B11
  have hE : TurnData A B E := mkTurnData hG hAB hE0 hE1 hE2
  have hA3_2 : G.Adj (A 3) (A 2) := cycle12_adj_pred A 3
  have h2_B3 : G.Adj (A 2) (B 3) := by rw [hAB.eq_le 2 (by decide)]; exact cycle12_adj_step B 2
  have hA3_ne_B3 : A 3 ≠ B 3 := fun h => absurd ((hAB.mem_iff 3).mp ⟨3, h.symm⟩) (by decide)
  obtain ⟨F, hF0, hF1, hF2⟩ := hG.hturn (A 3) (A 2) (B 3) hA3_2 h2_B3 hA3_ne_B3
  have hF : TurnData (reparam A 2 true) (reparam B 2 true) F :=
    mkTurnData hG hAB.flip (by simpa [reparam] using hF0)
      (by simpa [reparam] using hF1) (by simpa [reparam] using hF2)
  have hEF : ∀ i j : Fin 12, E i ≠ F j := EF_disjoint hG hAB hE hF
  -- Symmetry helpers
  have hswapEF : ∀ i j : Fin 12, (reparam E 2 true) i ≠ (reparam F 2 true) j := fun i j h => hEF _ _ h
  have hflipEF : ∀ i j : Fin 12, F i ≠ E j := fun i j h => hEF _ _ h.symm
  have hflipA : reparam (reparam A 2 true) 2 true = A := by ext i; simp [reparam]
  have hflipB : reparam (reparam B 2 true) 2 true = B := by ext i; simp [reparam]
  -- Split all 16 combinations of (E 11 = A 10, E 3 = B 10, F 11 = A 4, F 3 = B 4)
  by_cases hEa : E 11 = A 10 <;> by_cases hEb : E 3 = B 10 <;>
  by_cases hFa : F 11 = A 4 <;> by_cases hFb : F 3 = B 4
  · -- (T, T, T, T) -> case_2222
    exact case_2222 hG hAB hE hF hEF hEa hEb hFa hFb
  · -- (T, T, T, F) -> case_2221
    exact case_2221 hG hAB hE hF hEF hEa hEb hFa hFb
  · -- (T, T, F, T) -> swapAB -> case_2221
    exact case_2221 hG hAB.symm (hE.symm hAB) (hF.symm hAB.flip) hswapEF
      (by simpa [reparam] using hEb) (by simpa [reparam] using hEa)
      (by simpa [reparam] using hFb) (by simpa [reparam] using hFa)
  · -- (T, T, F, F) -> easy_TTFF
    exact easy_TTFF hAB hE hF hEF hEa hEb hFa hFb
  · -- (T, F, T, T) -> flip02 -> case_2221
    exact case_2221 hG hAB.flip hF (by rwa [hflipA, hflipB]) hflipEF
      (by simpa [reparam] using hFa) (by simpa [reparam] using hFb)
      (by simpa [reparam] using hEa) (by simpa [reparam] using hEb)
  · -- (T, F, T, F) -> easy_formula2
    exact easy_formula2 hAB hE hF hEF hEb hFb
  · -- (T, F, F, T) -> easy_TFFT
    exact easy_TFFT hAB hE hF hEF hEa hEb hFa hFb
  · -- (T, F, F, F) -> easy_formula2
    exact easy_formula2 hAB hE hF hEF hEb hFb
  · -- (F, T, T, T) -> flip02 + swapAB -> case_2221
    have hE' : TurnData (reparam B 2 true) (reparam A 2 true) (reparam F 2 true) := hF.symm hAB.flip
    have hF' : TurnData (reparam (reparam B 2 true) 2 true) (reparam (reparam A 2 true) 2 true) (reparam E 2 true) := by
      rw [hflipA, hflipB]; exact hE.symm hAB
    exact case_2221 hG hAB.flip.symm hE' hF' (fun i j h => hEF _ _ h.symm)
      (by simpa [reparam] using hFb) (by simpa [reparam] using hFa)
      (by simpa [reparam] using hEb) (by simpa [reparam] using hEa)
  · -- (F, T, T, F) -> swapAB -> easy_TFFT
    exact easy_TFFT hAB.symm (hE.symm hAB) (hF.symm hAB.flip) hswapEF
      (by simpa [reparam] using hEb) (by simpa [reparam] using hEa)
      (by simpa [reparam] using hFb) (by simpa [reparam] using hFa)
  · -- (F, T, F, T) -> swapAB -> easy_formula2
    exact easy_formula2 hAB.symm (hE.symm hAB) (hF.symm hAB.flip) hswapEF
      (by simpa [reparam] using hEa) (by simpa [reparam] using hFa)
  · -- (F, T, F, F) -> swapAB -> easy_formula2
    exact easy_formula2 hAB.symm (hE.symm hAB) (hF.symm hAB.flip) hswapEF
      (by simpa [reparam] using hEa) (by simpa [reparam] using hFa)
  · -- (F, F, T, T) -> flip02 -> easy_TTFF
    exact easy_TTFF hAB.flip hF (by rwa [hflipA, hflipB]) hflipEF
      (by simpa [reparam] using hFa) (by simpa [reparam] using hFb)
      (by simpa [reparam] using hEa) (by simpa [reparam] using hEb)
  · -- (F, F, T, F) -> easy_formula2
    exact easy_formula2 hAB hE hF hEF hEb hFb
  · -- (F, F, F, T) -> swapAB -> easy_formula2
    exact easy_formula2 hAB.symm (hE.symm hAB) (hF.symm hAB.flip) hswapEF
      (by simpa [reparam] using hEa) (by simpa [reparam] using hFa)
  · -- (F, F, F, F) -> easy_formula2
    exact easy_formula2 hAB hE hF hEF hEb hFb

end Stage4

end Erdos64H2Proof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro V G _ _ hdeg hbip h4 h6 h8 h10 h16 hturn htheta2 h3 h5
  have hG : Erdos64H2Proof.GoodG G := ⟨hdeg, hbip, h4, h6, h8, h10, h16, hturn, h3, h5⟩
  obtain ⟨A, B, hmem, heq⟩ := htheta2
  exact Erdos64H2Proof.main_H2 hG ⟨hmem, heq⟩
