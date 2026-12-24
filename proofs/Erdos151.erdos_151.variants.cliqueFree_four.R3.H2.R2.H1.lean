import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2
import Mathlib

/-! The separator inequality follows by applying triangle-free Ramsey padding
with one additional vertex in either of the two banks. -/

open Finset SimpleGraph Erdos151
open scoped Classical

namespace OMA.Erdos151Separator

private def guaranteed (n : ℕ) : Set ℕ :=
  {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

private lemma guaranteed_bdd (n : ℕ) : BddAbove (guaranteed n) := by
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by decide))
  simpa [hs.card_eq] using card_le_univ s

private lemma guaranteed_H (n : ℕ) : H n ∈ guaranteed n := by
  have h₀ : 0 ∈ guaranteed n :=
    fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  exact Nat.sSup_mem ⟨0, h₀⟩ (guaranteed_bdd n)

private lemma indep_comap {V W : Type*} (G : SimpleGraph W) (e : V ↪ W)
    {k : ℕ} {s : Finset V} (hs : (G.comap e).IsNIndepSet k s) :
    G.IsNIndepSet k (s.map e) := by
  refine ⟨?_, by simpa using hs.card_eq⟩
  intro x hx y hy hne
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact hs.isIndepSet hu hv (fun h => hne (congrArg e h))

private lemma H_monotone : Monotone H := by
  intro m n hmn
  apply le_csSup (guaranteed_bdd n)
  intro G hG
  let e := Fin.castLEEmb hmn
  obtain ⟨s, hs⟩ := guaranteed_H m (G.comap e)
    (hG.comap (SimpleGraph.Embedding.comap e G).isContained)
  exact ⟨s.map e, indep_comap G e hs⟩

private lemma extremal (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ s : Finset (Fin n), G.IsIndepSet s → s.card ≤ H n := by
  have h : H n + 1 ∉ guaranteed n := by
    intro hk
    have : H n + 1 ≤ H n := le_csSup (guaranteed_bdd n) hk
    omega
  change ¬ (∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    ∃ s, G.IsNIndepSet (H n + 1) s) at h
  push Not at h
  obtain ⟨G, hG, hsmall⟩ := h
  refine ⟨G, hG, fun s hs => ?_⟩
  by_contra! hlarge
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show H n + 1 ≤ s.card by omega)
  exact hsmall t ⟨fun _ hx _ hy => hs (hts hx) (hts hy), ht⟩

private lemma indep_embedding {n c : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3)
    (hc : c ≤ H n) : ∃ e : Fin c ↪ Fin n, ∀ i j, ¬ G.Adj (e i) (e j) := by
  obtain ⟨s, hs⟩ := guaranteed_H n G hG
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (hc.trans_eq hs.card_eq.symm)
  let f : Fin c ≃ t := (Finset.equivFinOfCardEq ht).symm
  refine ⟨f.toEmbedding.trans (Function.Embedding.subtype _), fun i j h => ?_⟩
  exact hs.isIndepSet (hts (f i).property) (hts (f j).property) h.ne h

/-- The padding construction of Xu, Xie and Radziszowski, also used in
`Erdos151.erdos_151.R1.H1.R1`. Match two independent sets across the banks.
Each new vertex represents a matched pair and can move to a vacant endpoint. -/
private lemma H_padding (a b c : ℕ) (ha : c ≤ H a) (hb : c ≤ H b) :
    H (a + b + c) ≤ H a + H b := by
  obtain ⟨A, hA, maxA⟩ := extremal a
  obtain ⟨B, hB, maxB⟩ := extremal b
  obtain ⟨u, hu⟩ := indep_embedding A hA ha
  obtain ⟨v, hv⟩ := indep_embedding B hB hb
  let V := (Fin a ⊕ Fin b) ⊕ Fin c
  let matched (x : Fin a) (y : Fin b) : Prop := ∃ i, u i = x ∧ v i = y
  let adj : V → V → Prop
    | .inl (.inl x), .inl (.inl y) => A.Adj x y
    | .inl (.inr x), .inl (.inr y) => B.Adj x y
    | .inl (.inl x), .inl (.inr y) | .inl (.inr y), .inl (.inl x) => matched x y
    | .inr i, .inl (.inl x) | .inl (.inl x), .inr i => A.Adj (u i) x
    | .inr i, .inl (.inr y) | .inl (.inr y), .inr i => B.Adj (v i) y
    | .inr _, .inr _ => False
  let G : SimpleGraph V :=
    { Adj := adj
      symm := ⟨by
        rintro ((x | x) | x) ((y | y) | y) h
        all_goals first | exact h | exact h.symm⟩
      loopless := ⟨by
        rintro ((x | x) | x) h
        · exact A.irrefl h
        · exact B.irrefl h
        · exact h⟩ }
  have hG : G.CliqueFree 3 := by
    have triA {x y z} (xy : A.Adj x y) (xz : A.Adj x z) (yz : A.Adj y z) : False :=
      hA _ (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
    have triB {x y z} (xy : B.Adj x y) (xz : B.Adj x z) (yz : B.Adj y z) : False :=
      hB _ (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
    have uniqueA := u.injective
    have uniqueB := v.injective
    intro T hT
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hT
    rcases x with ((x | x) | x) <;> rcases y with ((y | y) | y) <;>
      rcases z with ((z | z) | z) <;> dsimp only [G, adj, matched] at xy xz yz
    all_goals grind only [SimpleGraph.adj_symm, SimpleGraph.irrefl]
  let e : Fin (a + b + c) ↪ V :=
    (Fintype.equivFinOfCardEq (show Fintype.card V = a + b + c by simp [V])).symm.toEmbedding
  obtain ⟨s, hs⟩ := guaranteed_H (a + b + c) (G.comap e)
    (hG.comap (SimpleGraph.Embedding.comap e G).isContained)
  let S := s.map e
  have hS : G.IsNIndepSet (H (a + b + c)) S := indep_comap G e hs
  let move : V → Fin a ⊕ Fin b
    | .inl x => x
    | .inr i => if Sum.inl (Sum.inl (u i)) ∈ S then .inr (v i) else .inl (u i)
  have vacant (i : Fin c) (hi : Sum.inl (Sum.inl (u i)) ∈ S) :
      Sum.inl (Sum.inr (v i)) ∉ S := by
    intro hj
    have hne : (Sum.inl (Sum.inl (u i)) : (Fin a ⊕ Fin b) ⊕ Fin c) ≠
        Sum.inl (Sum.inr (v i)) := by simp
    exact hS.isIndepSet hi hj hne
      (show matched (u i) (v i) from ⟨i, rfl, rfl⟩)
  have move_vacant (i : Fin c) : Sum.inl (move (.inr i)) ∉ S := by
    dsimp only [move]
    split
    · exact vacant i (by assumption)
    · assumption
  have move_inj : Set.InjOn move (S : Set V) := by
    rintro (x | i) hx (y | j) hy hxy
    · exact congrArg Sum.inl hxy
    · exact (move_vacant j (by rw [← hxy]; exact hx)).elim
    · exact (move_vacant i (by rw [hxy]; exact hy)).elim
    · dsimp only [move] at hxy
      split at hxy <;> split at hxy
      · exact congrArg Sum.inr (v.injective (Sum.inr.inj hxy))
      · cases hxy
      · cases hxy
      · exact congrArg Sum.inr (u.injective (Sum.inl.inj hxy))
  have move_adj (x y : V) (h : (A ⊕g B).Adj (move x) (move y)) : G.Adj x y := by
    rcases x with ((x | x) | x) <;> rcases y with ((y | y) | y) <;>
      dsimp only [move] at h
    all_goals try split at h
    all_goals try split at h
    all_goals first
      | exact h
      | exact A.adj_symm h
      | exact B.adj_symm h
      | simp [hu, hv] at h
  let T := S.image move
  have hT : (A ⊕g B).IsIndepSet (T : Set (Fin a ⊕ Fin b)) := by
    intro x hx y hy hne hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact hS.isIndepSet hi hj (fun h => hne (congrArg move h)) (move_adj _ _ hxy)
  have left : A.IsIndepSet T.toLeft := by
    intro x hx y hy hne hxy
    exact hT (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun h => hne (Sum.inl.inj h)) hxy
  have right : B.IsIndepSet T.toRight := by
    intro x hx y hy hne hxy
    exact hT (mem_toRight.mp hx) (mem_toRight.mp hy) (fun h => hne (Sum.inr.inj h)) hxy
  calc
    H (a + b + c) = S.card := hS.card_eq.symm
    _ = T.card := (card_image_of_injOn move_inj).symm
    _ = T.toLeft.card + T.toRight.card := card_toLeft_add_card_toRight.symm
    _ ≤ H a + H b := Nat.add_le_add (maxA _ left) (maxB _ right)

end OMA.Erdos151Separator

open OMA.Erdos151Separator in
theorem OMA.solution :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2.H1 := by
  intro p q n _ _ _ hstrict hshift
  let c := min (H p) (H q)
  have hp : c ≤ H p := min_le_left _ _
  have hq : c ≤ H q := min_le_right _ _
  have hbase : p + q + c < n :=
    lt_of_not_ge fun h => hstrict.not_ge ((H_monotone h).trans (H_padding p q c hp hq))
  have hs := hshift (by omega)
  by_contra! hcut
  have hl := (H_monotone (show n ≤ (p + 1) + q + c by omega)).trans
    (H_padding (p + 1) q c (hp.trans (H_monotone (by omega))) hq)
  have hr := (H_monotone (show n ≤ p + (q + 1) + c by omega)).trans
    (H_padding p (q + 1) c hp (hq.trans (H_monotone (by omega))))
  omega
