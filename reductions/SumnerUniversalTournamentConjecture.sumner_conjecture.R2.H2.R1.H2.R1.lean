import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1
import Mathlib

-- Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H2.R1.H2.R1 of step SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H2.R1.H2

/-!
# Transitive tournaments in Sumner step `R2.H2.R1.H2`

The step covers oriented trees on `n` vertices that are neither stars nor oriented paths. A
transitive tournament on `2n - 2 ≥ n` vertices is a linear order, and an oriented tree is acyclic,
so a topological ordering of the tree embeds it along that order
(`transitive_tournament_embeds`, adapted from the merged reduction
`reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H2.R1.lean`, @danwahl). That case is proved here.
The remaining non-transitive tournaments are split as in that reduction:
* `H1`: reducible tournaments (a nontrivial set `S` with every arc between `S` and its
  complement directed out of `S`);
* `H2`: strongly connected tournaments.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1_H2_R1

open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture
open scoped Classical

-- Adapted from reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H2.R1.lean (@danwahl)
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
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)) →
      (¬ ∃ e : W ≃ Fin n, ∀ u v, D.Adj u v →
        (e v).val = (e u).val + 1 ∨ (e u).val = (e v).val + 1) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (¬ ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z) →
        (∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) →
        Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)) →
      (¬ ∃ e : W ≃ Fin n, ∀ u v, D.Adj u v →
        (e v).val = (e u).val + 1 ∨ (e u).val = (e v).val + 1) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (¬ ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z) →
        (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ w ∈ Sᶜ, G.Adj w u) →
        Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n hn W _ _ D _ hW hD hstar hpath V _ _ G _ hV hG
  by_cases htr : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z
  · exact transitive_tournament_embeds hn D hW hD G hV hG htr
  · by_cases hcut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w
    · exact h1 n hn D hW hD hstar hpath G hV hG htr hcut
    · refine h2 n hn D hW hD hstar hpath G hV hG htr (fun S hS hSc => ?_)
      by_contra hno
      push Not at hno
      apply hcut
      refine ⟨S, hS, hSc, fun u hu w hw => ?_⟩
      have hne : u ≠ w := fun h => (Finset.mem_compl.mp hw) (h ▸ hu)
      exact (hG.2 u w hne).mpr (hno u hu w hw)

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1_H2_R1
