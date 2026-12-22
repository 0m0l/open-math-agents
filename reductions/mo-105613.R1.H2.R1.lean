import OMAReductions.R_mo_105613_R1

-- Reduction mo-105613.R1.H2.R1 of step mo-105613.R1.H2
-- Credit: @Genovia35
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# DAG reconstruction: weak connectivity can be read from the deck

The step asks to reconstruct an isolate-free acyclic digraph with a missing shortcut from its
deck. This file proves that for isolate-free digraphs weak disconnectedness is recognizable,
and so splits the step into the two classical cases of reconstruction.

A digraph `R` is weakly disconnected when some proper nonempty vertex set `S` has no arc to or
from its complement:
`∃ S, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u`.
The hypotheses spell this condition out.

* If `A` is weakly disconnected and has no isolated vertex, then both sides of the cut keep a
  vertex after any deletion, so every card of `A` is weakly disconnected
  (`weaklyDisconnected_delete`).
* If `B` is not weakly disconnected, its underlying graph is connected, and a connected finite
  graph has a vertex whose deletion leaves it connected (a leaf of a spanning tree; Mathlib).
  So `B` has a card that is not weakly disconnected.
* Isomorphic cards agree on weak disconnectedness, so the two digraphs agree on it
  (`weaklyDisconnected_of_sameDeck`).

Hypotheses left:

* `H1`: both digraphs weakly disconnected. This is the directed form of Kelly's theorem that
  disconnected graphs are reconstructible (count the weakly connected induced subdigraphs through
  the cards and peel off the components in decreasing order of size).
* `H2`: both digraphs weakly connected. This is the core of the open question.
-/

namespace OMA.R_mo_105613_R1_H2_R1

open OMA.S_mo_105613

theorem weaklyDisconnected_of_iso {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B)
    (hA : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) :
    ∃ S : Set W, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u := by
  obtain ⟨e, he⟩ := h
  obtain ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩ := hA
  refine ⟨{w | e.symm w ∈ S}, ⟨e s, by simpa using hs⟩, ⟨e t, by simpa using ht⟩, ?_⟩
  intro u hu w hw
  have h1 := he (e.symm u) (e.symm w)
  have h2 := he (e.symm w) (e.symm u)
  simp only [Equiv.apply_symm_apply] at h1 h2
  have h3 := hS _ hu _ hw
  exact ⟨fun h => h3.1 (h1.2 h), fun h => h3.2 (h2.2 h)⟩

/-- Every card of an isolate-free weakly disconnected digraph is weakly disconnected. -/
theorem weaklyDisconnected_delete {V : Type} {A : V → V → Prop} (irr : ∀ v, ¬ A v v)
    (inc : ∀ v, ∃ w, A v w ∨ A w v)
    (hA : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) (v : V) :
    ∃ S : Set {x : V // x ≠ v}, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ w ∉ S, ¬ deleteVertex A v u w ∧ ¬ deleteVertex A v w u := by
  obtain ⟨S, hS1, hS2, hS⟩ := hA
  have key : ∀ T : Set V, T.Nonempty → (∀ u ∈ T, ∀ w, (A u w ∨ A w u) → w ∈ T) →
      ∃ x ∈ T, x ≠ v := by
    rintro T ⟨s, hs⟩ hT
    by_cases hsv : s = v
    · obtain ⟨w, hw⟩ := inc s
      refine ⟨w, hT s hs w hw, ?_⟩
      intro hwv
      rw [hwv, ← hsv] at hw
      exact hw.elim (irr s) (irr s)
    · exact ⟨s, hs, hsv⟩
  obtain ⟨x, hx, hxv⟩ := key S hS1 (fun u hu w h => by
    by_contra hw
    exact h.elim (hS u hu w hw).1 (hS u hu w hw).2)
  obtain ⟨y, hy, hyv⟩ := key Sᶜ hS2 (fun u hu w h => by
    intro hw
    exact h.elim (hS w hw u hu).2 (hS w hw u hu).1)
  refine ⟨{p | p.val ∈ S}, ⟨⟨x, hxv⟩, hx⟩, ⟨⟨y, hyv⟩, hy⟩, ?_⟩
  intro u hu w hw
  exact hS u.val hu w.val hw

/-- A digraph that is not weakly disconnected has a connected underlying graph. -/
theorem connected_of_not_weaklyDisconnected {V : Type} [Nonempty V] {R : V → V → Prop}
    (h : ¬ ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u) :
    (SimpleGraph.fromRel R).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, inferInstance⟩
  by_contra hne
  refine h ⟨{x | (SimpleGraph.fromRel R).Reachable u x},
    ⟨u, SimpleGraph.Reachable.refl u⟩, ⟨v, hne⟩, ?_⟩
  intro a ha b hb
  have hab : a ≠ b := by
    intro e
    subst e
    exact hb ha
  have step : R a b ∨ R b a → False := fun hr =>
    hb (SimpleGraph.Reachable.trans ha
      (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj R a b).2 ⟨hab, hr⟩)))
  exact ⟨fun h1 => step (Or.inl h1), fun h2 => step (Or.inr h2)⟩

/-- If deleting `w` leaves the underlying graph connected, the card of `w` is not weakly
disconnected. -/
theorem not_weaklyDisconnected_delete {V : Type} {R : V → V → Prop} {w : V}
    (hc : ((SimpleGraph.fromRel R).induce {w}ᶜ).Connected) :
    ¬ ∃ S : Set {x : V // x ≠ w}, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ x ∉ S, ¬ deleteVertex R w u x ∧ ¬ deleteVertex R w x u := by
  rintro ⟨S, ⟨s, hs⟩, ⟨t, ht⟩, hS⟩
  have key : ∀ a b : ({w}ᶜ : Set V), ((SimpleGraph.fromRel R).induce {w}ᶜ).Walk a b →
      (⟨a.1, a.2⟩ : {x : V // x ≠ w}) ∈ S → (⟨b.1, b.2⟩ : {x : V // x ≠ w}) ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v c hadj _ ih =>
      intro hu
      apply ih
      by_contra hv
      have h1 := hS _ hu _ hv
      have h2 : (SimpleGraph.fromRel R).Adj u.1 v.1 := hadj
      rw [SimpleGraph.fromRel_adj] at h2
      exact h2.2.elim h1.1 h1.2
  obtain ⟨p⟩ := hc.preconnected ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  exact ht (key _ _ p hs)

private theorem iso_symm {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm⟩

private theorem deck_symm {n : ℕ} {A B : Fin n → Fin n → Prop}
    (h : HaveSameDeck A B) : HaveSameDeck B A := by
  obtain ⟨f, cards⟩ := h
  refine ⟨f.symm, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := f.surjective v
  rw [f.symm_apply_apply]
  exact iso_symm (cards u)

/-- Weak disconnectedness of an isolate-free digraph can be read from its deck. -/
theorem weaklyDisconnected_of_sameDeck {n : ℕ} (hn : 2 ≤ n) {A B : Fin n → Fin n → Prop}
    (irr : ∀ v, ¬ A v v) (inc : ∀ v, ∃ w, A v w ∨ A w v) (hd : HaveSameDeck A B)
    (hA : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) :
    ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u := by
  by_contra hB
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨w, hw⟩ :=
    (connected_of_not_weaklyDisconnected hB).exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨f, cards⟩ := hd
  have hcard := cards (f.symm w)
  rw [f.apply_symm_apply] at hcard
  exact not_weaklyDisconnected_delete hw
    (weaklyDisconnected_of_iso hcard (weaklyDisconnected_delete irr inc hA _))

/-- Reconstruction of weakly disconnected isolate-free DAGs with a missing shortcut
(the directed form of Kelly's theorem on disconnected graphs). -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    HaveSameDeck A B → Isomorphic A B

/-- Reconstruction of weakly connected DAGs with a missing shortcut. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1.H2 := by
  intro h1 h2 n hn A B ha hb sa sb ia ib hd
  have irrA : ∀ v, ¬ A v v := fun v => ha.irrefl.irrefl v
  have irrB : ∀ v, ¬ B v v := fun v => hb.irrefl.irrefl v
  by_cases dA : ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u
  · exact h1 n hn A B ha hb sa sb ia ib dA
      (weaklyDisconnected_of_sameDeck (by omega) irrA ia hd dA) hd
  · have dB : ¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
        ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u := fun dB =>
      dA (weaklyDisconnected_of_sameDeck (by omega) irrB ib (deck_symm hd) dB)
    exact h2 n hn A B ha hb sa sb ia ib dA dB hd

end OMA.R_mo_105613_R1_H2_R1
