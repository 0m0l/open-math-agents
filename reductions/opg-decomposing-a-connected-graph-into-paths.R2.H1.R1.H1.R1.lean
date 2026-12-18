import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1
import Mathlib

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1

/-!
A rooted cover means a path decomposition after adding one pendant edge.
At a separating vertex keep the actual root on the first side and use the
separator as a temporary root on the second. Each induced piece inherits
even degrees away from the separator. The parity of the remaining degree
then follows separately in each piece by counting odd vertices.

The joining lemma only needs even degree at the temporary root. Removing
its pendant edge either frees a whole path or exposes an endpoint there.
In the latter case parity gives a second endpoint. One path on the first
side through the separator can be split and its two halves extended with
these two paths. This explains the saving of one path at every separation.
-/

/-- Rooted covers for nontrivial bases without a separating vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V), G.Connected →
    (∀ v, Even (G.neighborSet v).ncard) →
    (∀ x, (G.induce {v | v ≠ x}).Preconnected) → ∀ r : V,
    ∃ m, 2*m ≤ Fintype.card V + 1 ∧ HasPathDecomposition
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r) m

/-- Local path splicing. Away from the temporary root the degrees are unrestricted. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Set V) (x r : V)
    (hr : r ∈ A) (hx : x ∈ B),
    A ∪ B = Set.univ → A ∩ B = {x} →
    (∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) →
    (∃ a ∈ A, G.Adj x a) → Even ((G.induce B).neighborSet ⟨x,hx⟩).ncard →
    ∀ m k, HasPathDecomposition
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
        (G.induce A) ⟨r,hr⟩) m →
      HasPathDecomposition
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1)
        (G.induce B) ⟨x,hx⟩) k →
      ∃ j, j + 1 = m + k ∧ HasPathDecomposition
        (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r) j

variable {V : Type} {G : SimpleGraph V} {x : V} {S : Set V}

private lemma inside (hc : G.Connected) (hx : x ∈ S)
    (closed : ∀ a ∈ S, a ≠ x → ∀ b, G.Adj a b → b ∈ S) :
    (G.induce S).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x,hx⟩, ?_⟩
  suffices h : ∀ a b : V, G.Walk a b → b = x → ∀ ha : a ∈ S,
      (G.induce S).Reachable ⟨a,ha⟩ ⟨x,hx⟩ by
    rintro ⟨a,ha⟩
    obtain ⟨p⟩ := hc a x
    exact (h a x p rfl ha).symm
  intro a b p
  induction p with
  | nil => rintro rfl _; exact .rfl
  | @cons a b _ hab _ ih =>
    intro heq ha
    by_cases h : a = x
    · subst a
      exact .rfl
    have hb := closed a ha h b hab
    have step : (G.induce S).Adj ⟨a,ha⟩ ⟨b,hb⟩ := hab
    exact step.reachable.trans (ih heq hb)

private lemma card_set (A : Set V) [Fintype A] : A.ncard = Fintype.card A := by
  rw [← Nat.card_eq_fintype_card]
  rfl

private lemma parity [Fintype V] (he : ∀ v, Even (G.neighborSet v).ncard)
    (hx : x ∈ S) (closed : ∀ a ∈ S, a ≠ x → ∀ b, G.Adj a b → b ∈ S) :
    ∀ v : S, Even ((G.induce S).neighborSet v).ncard := by
  classical
  let F := G.induce S
  let c : S := ⟨x,hx⟩
  have off : ∀ v : S, v ≠ c → Even (F.degree v) := by
    intro v hv
    have hne : v.val ≠ x := fun h => hv (Subtype.ext h)
    let e : F.neighborSet v ≃ G.neighborSet v.val :=
      { toFun := fun w => ⟨w.val.val,w.property⟩
        invFun := fun w => ⟨⟨w.val,closed v.val v.property hne w.val w.property⟩,w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← F.card_neighborSet_eq_degree, Fintype.card_congr e, ← card_set]
    exact he v.val
  intro v
  change Even (F.neighborSet v).ncard
  rw [card_set, F.card_neighborSet_eq_degree]
  by_cases h : v = c
  · subst v
    by_contra bad
    have eq : (Finset.univ.filter fun w => Odd (F.degree w)) = {c} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hw => Classical.byContradiction fun hn => Nat.not_even_iff_odd.mpr hw (off w hn),
        fun hw => hw.symm ▸ Nat.not_even_iff_odd.mp bad⟩
    have hh := F.even_card_odd_degree_vertices
    rw [eq, Finset.card_singleton] at hh
    exact Nat.not_even_one hh
  · exact off v h

/-- The single-vertex base gives just one edge. -/
private lemma single [Fintype V] [Subsingleton V] (G : SimpleGraph V) (r : V) :
    ∃ m, 2*m ≤ Fintype.card V + 1 ∧ HasPathDecomposition
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r) m := by
  let F := OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r
  let z : Option (Fin 1 × V) := some (0,r)
  have step : F.Adj none z := rfl
  have : Nonempty V := ⟨r⟩
  refine ⟨1, by have := Fintype.card_pos (α := V); omega,
    fun _ => ⟨none,z,.cons step .nil⟩, fun _ => ?_, ?_⟩
  · exact (Walk.cons_isPath_iff _ _).mpr ⟨.nil, by simp [z]⟩
  rintro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    have h : F.Adj a b := he
    refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
    suffices s(a,b) = s(none,z) by simp [this]
    have eq : ∀ a : Option (Fin 1 × V), a = none ∨ a = z := by
      rintro (_ | a)
      · exact Or.inl rfl
      · exact Or.inr (congrArg some (Subsingleton.elim _ _))
    rcases eq a with rfl | rfl <;> rcases eq b with rfl | rfl
    · exact (h.ne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (h.ne rfl).elim

/-- A component after deletion and its complement give two proper sides.
Both include the separator. -/
private lemma separate (bad : ¬ (G.induce {v | v ≠ x}).Preconnected) :
    ∃ A B : Set V, x ∈ A ∧ x ∈ B ∧ A.Nontrivial ∧ B.Nontrivial ∧
      A ∪ B = Set.univ ∧ A ∩ B = {x} ∧
      (∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) := by
  classical
  unfold SimpleGraph.Preconnected at bad
  push Not at bad
  obtain ⟨u,v,huv⟩ := bad
  let F := G.induce {w | w ≠ x}
  let P := fun a : V => ∃ ha : a ≠ x, F.Reachable u ⟨a,ha⟩
  have hu : P u.val := ⟨u.property,.rfl⟩
  have hv : ¬ P v.val := fun ⟨_,h⟩ => huv h
  have step : ∀ a b, G.Adj a b → P a → b ≠ x → P b := by
    rintro a b hab ⟨ha,h⟩ hb
    have e : F.Adj ⟨a,ha⟩ ⟨b,hb⟩ := hab
    exact ⟨hb,h.trans e.reachable⟩
  refine ⟨{a | a = x ∨ P a}, {a | a = x ∨ ¬ P a}, Or.inl rfl, Or.inl rfl,
    ⟨u.val, Or.inr hu, x, Or.inl rfl, u.property⟩,
    ⟨v.val, Or.inr hv, x, Or.inl rfl, v.property⟩, ?_, ?_, ?_⟩
  · ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    tauto
  · ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    tauto
  · intro a b hab
    simp only [Set.mem_ofPred_eq]
    by_cases ha : P a
    · exact Or.inl ⟨Or.inr ha, or_iff_not_imp_left.mpr (step a b hab ha)⟩
    by_cases hb : P b
    · exact Or.inl ⟨or_iff_not_imp_left.mpr (step b a hab.symm hb), Or.inr hb⟩
    exact Or.inr ⟨Or.inr ha, Or.inr hb⟩

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1.H1 := by
  classical
  intro core splice V inst G hc he r
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hs =>
      rw [← hn]
      exact single G r
    | inr ht =>
      by_cases good : ∀ x : V, (G.induce {v | v ≠ x}).Preconnected
      · rw [← hn]
        exact core V G hc he good r
      push Not at good
      obtain ⟨x,bad⟩ := good
      obtain ⟨A,B,hxA,hxB,ntA,ntB,cover,meet,edges⟩ := separate bad
      have useSides : ∀ A B : Set V, x ∈ A → x ∈ B → A.Nontrivial → B.Nontrivial →
          A ∪ B = Set.univ → A ∩ B = {x} →
          (∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) →
          r ∈ A → ∃ j, 2*j ≤ n + 1 ∧ HasPathDecomposition
            (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r) j := by
        intro S T hx hy ns nt union inter within hr
        have : Nontrivial S := ns.coe_sort
        have : Nontrivial T := nt.coe_sort
        have size := Set.ncard_union_add_ncard_inter S T
        rw [union, inter, Set.ncard_univ, Nat.card_eq_fintype_card, hn,
          Set.ncard_singleton, card_set S, card_set T] at size
        have ls : 1 < Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr ns.coe_sort
        have lt : 1 < Fintype.card T := Fintype.one_lt_card_iff_nontrivial.mpr nt.coe_sort
        have only : ∀ a, a ∈ S → a ∈ T → a = x := by
          intro a ha hb
          have h : a ∈ S ∩ T := ⟨ha,hb⟩
          rwa [inter, Set.mem_singleton_iff] at h
        have cs : ∀ a ∈ S, a ≠ x → ∀ b, G.Adj a b → b ∈ S := by
          intro a ha ne b ab
          exact (within a b ab).elim And.right (fun h => (ne (only a ha h.1)).elim)
        have ct : ∀ a ∈ T, a ≠ x → ∀ b, G.Adj a b → b ∈ T := by
          intro a ha ne b ab
          exact (within a b ab).elim (fun h => (ne (only a h.1 ha)).elim) And.right
        have conn := inside hc hx cs
        have ev := parity he hy ct
        obtain ⟨a,ha⟩ := conn.preconnected.exists_adj_of_nontrivial ⟨x,hx⟩
        obtain ⟨m,hm,pm⟩ := ih (Fintype.card S) (by omega) S (G.induce S) conn
          (parity he hx cs) ⟨r,hr⟩ rfl
        obtain ⟨k,hk,pk⟩ := ih (Fintype.card T) (by omega) T (G.induce T) (inside hc hy ct)
          ev ⟨x,hy⟩ rfl
        obtain ⟨j,hj,pj⟩ := splice V G S T x r hr hy union inter within
          ⟨a.val,a.property,ha⟩ (ev _) m k pm pk
        exact ⟨j,by omega,pj⟩
      have hr : r ∈ A ∪ B := cover.symm ▸ Set.mem_univ r
      rcases hr with h | h
      · exact useSides A B hxA hxB ntA ntB cover meet edges h
      · exact useSides B A hxB hxA ntB ntA ((Set.union_comm _ _).trans cover)
          ((Set.inter_comm _ _).trans meet) (fun a b e => (edges a b e).symm) h

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1
