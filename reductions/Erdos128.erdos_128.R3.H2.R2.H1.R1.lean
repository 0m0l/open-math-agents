import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2

-- Reduction Erdos128.erdos_128.R3.H2.R2.H1.R1 of step Erdos128.erdos_128.R3.H2.R2.H1
-- Credit: @theopavlove

/-!
# Independent-seed inequalities for the sparse-half problem

Greedy rounding with an independent seed. Give A weight one and W weight
one half. The potential is four times the weighted ordered edge count.
Rounding two free vertices in opposite directions has mean potential drop
two if adjacent, zero otherwise. Take an edge whenever possible. Thus the
only possible loss from the full |W| bonus is an independent set inside W.

In particular A empty and W universal eliminates the sparse range without
any counting of subsets. Nonempty seeds also rule out every independent
half and impose constraints on arbitrary free sets of complementary size.
Separate the remaining cases by whether some degree reaches n/3.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H2_R2_H1_R1

open Classical Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (¬ G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ A W : Finset V, Disjoint A W → G.IsIndepSet (A : Set V) →
      2 * A.card + W.card = Fintype.card V →
      ∃ U : Finset V, U ⊆ W ∧ G.IsIndepSet (U : Set V) ∧
        4 * Fintype.card V ^ 2 + 25 * W.card <
          25 * (4 * (∑ a ∈ A, (W.filter (G.Adj a)).card) +
            (∑ w ∈ W, (W.filter (G.Adj w)).card) + U.card)) →
    (∀ v, 3 * (univ.filter (G.Adj v)).card < Fintype.card V) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (¬ G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∀ A W : Finset V, Disjoint A W → G.IsIndepSet (A : Set V) →
      2 * A.card + W.card = Fintype.card V →
      ∃ U : Finset V, U ⊆ W ∧ G.IsIndepSet (U : Set V) ∧
        4 * Fintype.card V ^ 2 + 25 * W.card <
          25 * (4 * (∑ a ∈ A, (W.filter (G.Adj a)).card) +
            (∑ w ∈ W, (W.filter (G.Adj w)).card) + U.card)) →
    (∃ v, Fintype.card V ≤ 3 * (univ.filter (G.Adj v)).card) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ Fintype.card V ^ 2

variable {V : Type} (G : SimpleGraph V)

lemma right_insert (A B : Finset V) (x : V) (hx : x ∉ B) :
    (∑ u ∈ A, ((insert x B).filter (G.Adj u)).card) =
      (∑ u ∈ A, (B.filter (G.Adj u)).card) + (A.filter (G.Adj x)).card := by
  have h (u : V) : ((insert x B).filter (G.Adj u)).card =
      (B.filter (G.Adj u)).card + (if G.Adj x u then 1 else 0) := by
    by_cases e : G.Adj u x
    · simp [filter_insert, e, e.symm, hx]
    · have e' : ¬ G.Adj x u := fun h => e h.symm
      simp [filter_insert, e, e']
  simp only [h, sum_add_distrib, sum_boole, Nat.cast_id]

lemma both_insert (A : Finset V) (x : V) (hx : x ∉ A) :
    (∑ u ∈ insert x A, ((insert x A).filter (G.Adj u)).card) =
      (∑ u ∈ A, (A.filter (G.Adj u)).card) + 2 * (A.filter (G.Adj x)).card := by
  rw [sum_insert hx, right_insert G A A x hx]
  simp only [filter_insert, G.loopless.irrefl, if_false]
  omega

set_option maxHeartbeats 800000 in
lemma round_seed (k : ℕ) (A W : Finset V) (hk : W.card ≤ k)
    (hd : Disjoint A W) (he : 2 ∣ W.card) :
    ∃ S U : Finset V, 2 * S.card = 2 * A.card + W.card ∧
      U ⊆ W ∧ G.IsIndepSet (U : Set V) ∧
      4 * (∑ u ∈ S, (S.filter (G.Adj u)).card) + W.card ≤
        4 * (∑ u ∈ A, (A.filter (G.Adj u)).card) +
        4 * (∑ u ∈ A, (W.filter (G.Adj u)).card) +
        (∑ u ∈ W, (W.filter (G.Adj u)).card) + U.card := by
  induction k generalizing A W with
  | zero =>
    have hw := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst W
    refine ⟨A, ∅, by simp, by simp, ?_, by simp⟩
    simp [SimpleGraph.isIndepSet_iff]
  | succ k ih =>
    by_cases hz : W = ∅
    · subst W
      refine ⟨A, ∅, by simp, by simp, ?_, by simp⟩
      simp [SimpleGraph.isIndepSet_iff]
    have hp : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧
        (G.Adj x y ∨ G.IsIndepSet (W : Set V)) := by
      by_cases hi : G.IsIndepSet (W : Set V)
      · have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
        obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < W.card by omega)
        exact ⟨x,hx,y,hy,hne,Or.inr hi⟩
      · rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hi
        push Not at hi
        obtain ⟨x,hx,y,hy,hne,hxy⟩ := hi
        exact ⟨x,hx,y,hy,hne,Or.inl hxy⟩
    obtain ⟨x,hx,y,hy,hne,hpair⟩ := hp
    let R := (W.erase x).erase y
    have xr : x ∉ R := by simp [R]
    have yr : y ∉ R := by simp [R]
    have xyr : x ∉ insert y R := by simp [hne, xr]
    have hW : W = insert x (insert y R) := by
      unfold R
      rw [insert_erase (mem_erase.mpr ⟨hne.symm,hy⟩), insert_erase hx]
    have hc : W.card = R.card + 1 + 1 := by
      rw [hW, card_insert_of_notMem xyr, card_insert_of_notMem yr]
    have xa : x ∉ A := fun h => disjoint_left.mp hd h hx
    have ya : y ∉ A := fun h => disjoint_left.mp hd h hy
    have rs : R ⊆ W := (erase_subset _ _).trans (erase_subset _ _)
    have dr : Disjoint A R := hd.mono_right rs
    have ex := ih (insert x A) R (by omega) (disjoint_insert_left.mpr ⟨xr,dr⟩) (by omega)
    have ey := ih (insert y A) R (by omega) (disjoint_insert_left.mpr ⟨yr,dr⟩) (by omega)
    obtain ⟨S,U,cs,hu,iu,bs⟩ := ex
    obtain ⟨T,L,ct,hl,il,bt⟩ := ey
    rw [card_insert_of_notMem xa] at cs
    rw [card_insert_of_notMem ya] at ct
    rw [both_insert G A x xa, sum_insert xa] at bs
    rw [both_insert G A y ya, sum_insert ya] at bt
    have hw₁ := right_insert G A (insert y R) x xyr
    rw [right_insert G A R y yr, ← hW] at hw₁
    have hw₂ := both_insert G (insert y R) x xyr
    rw [both_insert G R y yr, ← hW] at hw₂
    rcases hpair with e | hi
    · have ef : ((insert y R).filter (G.Adj x)).card = (R.filter (G.Adj x)).card + 1 := by
        simp [filter_insert, e, yr]
      by_cases h : 4 * (∑ u ∈ S, (S.filter (G.Adj u)).card) + L.card ≤
          4 * (∑ u ∈ T, (T.filter (G.Adj u)).card) + U.card
      · exact ⟨S,U,by omega,hu.trans rs,iu,by omega⟩
      · exact ⟨T,L,by omega,hl.trans rs,il,by omega⟩
    · have ef : (R.filter (G.Adj x)).card ≤ ((insert y R).filter (G.Adj x)).card :=
        card_le_card (filter_subset_filter _ (subset_insert _ _))
      have := card_le_card hu
      have hL := card_le_card hl
      by_cases h : (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ ∑ u ∈ T, (T.filter (G.Adj u)).card
      · exact ⟨S,W,by omega,Subset.rfl,hi,by omega⟩
      · exact ⟨T,W,by omega,Subset.rfl,hi,by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H2_R2.H1 := by
  intro h₁ h₂ V _ G ht h4 hn hi hp hm
  by_contra bad
  have residual : (∀ A W : Finset V, Disjoint A W → G.IsIndepSet (A : Set V) →
      2 * A.card + W.card = Fintype.card V →
      ∃ U : Finset V, U ⊆ W ∧ G.IsIndepSet (U : Set V) ∧
        4 * Fintype.card V ^ 2 + 25 * W.card <
          25 * (4 * (∑ a ∈ A, (W.filter (G.Adj a)).card) +
            (∑ w ∈ W, (W.filter (G.Adj w)).card) + U.card)) := by
    intro A W hd ha hc
    have he : 2 ∣ W.card := by omega
    obtain ⟨S,U,cs,hu,iu,bs⟩ := round_seed G W.card A W le_rfl hd he
    have hzero : (∑ u ∈ A, (A.filter (G.Adj u)).card) = 0 := by
      apply sum_eq_zero
      intro u hu
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      exact ha hu hv e.ne e
    have lower : Fintype.card V ^ 2 < 25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) := by
      exact lt_of_not_ge fun h => bad ⟨S,by omega,h⟩
    exact ⟨U,hu,iu,by omega⟩
  by_cases high : ∃ v, Fintype.card V ≤ 3 * (univ.filter (G.Adj v)).card
  · exact bad (h₂ V G ht h4 hn hi hp hm residual high)
  · exact bad (h₁ V G ht h4 hn hi hp hm residual (fun v => lt_of_not_ge fun h => high ⟨v,h⟩))

end OMA.R_Erdos128_erdos_128_R3_H2_R2_H1_R1
