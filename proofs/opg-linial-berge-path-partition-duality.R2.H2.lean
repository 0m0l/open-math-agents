import OMAReductions.R_opg_linial_berge_path_partition_duality_R2
import Mathlib

open Finset

/-- `C D W T`: the vertex set `W` splits into directed paths of `D` whose set of first vertices is `T`. -/
inductive C {V : Type} [DecidableEq V] (D : Digraph V) : Finset V → Finset V → Prop
  | n : C D ∅ ∅
  | s {W T a} : C D W T → a ∉ W → C D (insert a W) (insert a T)
  | c {W T a b} : C D W T → a ∉ W → b ∈ T → D.Adj a b → C D (insert a W) (insert a (T.erase b))

theorem sub {V : Type} [DecidableEq V] {D : Digraph V} {W T} (h : C D W T) : T ⊆ W := by
  induction h <;> grind

theorem inv {V : Type} [DecidableEq V] {D : Digraph V} {W T} (h : C D W T) {a} (ha : a ∈ T) : C D (W.erase a) (T.erase a) ∨ ∃ v ∉ T, D.Adj a v ∧ C D (W.erase a) (insert v (T.erase a)) := by
  induction h with
  | n => simp at ha
  | @s W T b h k ih =>
    have := sub h
    by_cases e : a = b
    · subst e
      rw [erase_insert k, erase_insert fun g => k (this g)]
      exact .inl h
    · rw [erase_insert_of_ne (Ne.symm e), erase_insert_of_ne (Ne.symm e)]
      obtain h | ⟨v, hv, av, h⟩ := ih (by grind)
      · exact .inl (h.s (by grind))
      · have := sub h (mem_insert_self _ _)
        exact .inr ⟨v, by grind, av, insert_comm v b _ ▸ h.s (by grind)⟩
  | @c W T b d h k i j ih =>
    have := sub h
    by_cases e : a = b
    · subst e
      rw [erase_insert k, erase_insert (by grind)]
      exact .inr ⟨d, by grind, j, (insert_erase i).symm ▸ h⟩
    · rw [erase_insert_of_ne (Ne.symm e), erase_insert_of_ne (Ne.symm e)]
      obtain h | ⟨v, hv, av, h⟩ := ih (by grind)
      · exact .inl (erase_right_comm (s := T) ▸ h.c (by grind) (by grind) j)
      · have := sub h (mem_insert_self _ _)
        exact .inr ⟨v, by grind, av, (by grind : insert b ((insert v (T.erase a)).erase d) = insert v (insert b ((T.erase d).erase a))) ▸ h.c (by grind) (by grind) j⟩

theorem M {V : Type} [DecidableEq V] {D : Digraph V} (l : ∀ v, ¬ D.Adj v v) {W T} (h : C D W T) : ∃ U ⊆ T, C D W U ∧ ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ #U ≤ #S := by
  induction hn : #W + #T using Nat.strong_induction_on generalizing W T with | _ n ih =>
  by_cases hi : ∀ u ∈ T, ∀ v ∈ T, ¬ D.Adj u v
  · exact ⟨T, by simp, h, T, hi, le_rfl⟩
  push_neg at hi
  obtain ⟨a, ha, b, hb, hab⟩ := hi
  have := sub h ha
  have e : insert a (W.erase a) = W := insert_erase this
  have ab : a ≠ b := by grind
  have R {U} (h : C D W U) (s : U ⊆ T.erase b) : ∃ U ⊆ T, C D W U ∧ ∃ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ #U ≤ #S := by
    have := card_le_card s
    have := card_erase_lt_of_mem hb
    obtain ⟨U, hU, H⟩ := ih _ (by omega) h rfl
    exact ⟨U, hU.trans (s.trans (erase_subset _ _)), H⟩
  obtain h | ⟨v, hv, av, h⟩ := inv h ha
  · exact R (e ▸ h.c (a := a) (b := b) (by simp) (by grind) hab) (by clear ih R; grind)
  · obtain ⟨U, hU, h, S, hS, hc⟩ := ih _ (by grind) h rfl
    clear ih
    by_cases hv : v ∈ U
    · exact ⟨_, by clear R; grind, e ▸ h.c (a := a) (b := v) (by simp) hv av, S, hS, by clear R; grind⟩
    by_cases hv : b ∈ U
    · exact ⟨_, by clear R; grind, e ▸ h.c (a := a) (b := b) (by simp) hv hab, S, hS, by clear R; grind⟩
    exact R (e ▸ h.s (a := a) (by simp)) (by clear R; grind)

theorem G {V : Type} [DecidableEq V] {D : Digraph V} {W T} (h : C D W T) : ∃ g : V → List V, (∀ x ∈ T, (x :: g x).IsChain D.Adj) ∧ (∀ x ∈ T, (x :: g x).Nodup) ∧ (∀ x ∈ T, ∀ v ∈ x :: g x, v ∈ W) ∧ (∀ v ∈ W, ∃ x ∈ T, v ∈ x :: g x) ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ v ∈ x :: g x, v ∈ y :: g y → x = y := by
  induction h with
  | n => simp
  | @s W T a h k ih =>
    obtain ⟨g, c, n, m, e, u⟩ := ih
    have := sub h
    refine ⟨fun x => if x = a then [] else g x, ?_, ?_, ?_, ?_, ?_⟩
    · clear n m e u; grind
    · clear c m e u; grind
    · clear c n e u; grind
    · intro v hv
      obtain rfl | hv := mem_insert.1 hv
      · exact ⟨v, by simp⟩
      · obtain ⟨x, _⟩ := e v hv
        exact ⟨x, by grind⟩
    · clear c n e; grind
  | @c W T a b h k i j ih =>
    obtain ⟨g, c, n, m, e, u⟩ := ih
    have := sub h
    refine ⟨fun x => if x = a then b :: g b else g x, ?_, ?_, ?_, ?_, ?_⟩
    · clear n m e u; grind [List.isChain_cons_cons]
    · clear c e u; grind
    · clear c n e u; grind
    · intro v hv
      obtain rfl | hv := mem_insert.1 hv
      · exact ⟨v, by simp⟩
      · obtain ⟨x, _⟩ := e v hv
        exact ⟨if x = b then a else x, by grind⟩
    · clear c n e; grind

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R2.H2 := by
  classical
  intro V _ D l k hk
  subst hk
  have t : C D univ univ := by
    induction (univ : Finset V) using Finset.induction with
    | empty => exact .n
    | insert a s h ih => exact ih.s h
  obtain ⟨T, -, h, S, hS, hc⟩ := M l t
  obtain ⟨g, c, n, -, he, u⟩ := G h
  let e := T.equivFin.symm
  refine ⟨#T, fun j => (g (e j)).length, fun j => ((e j : V) :: g (e j)).get, fun j => ⟨(n _ (e j).2).injective_get, fun i => (c _ (e j).2).getElem i (by simp)⟩, Function.Bijective.existsUnique ⟨?_, ?_⟩, S, 0, fun u hu v hv h => (hS u hu v hv h).elim, by simpa⟩
  · rintro ⟨j, i⟩ ⟨j', i'⟩ h
    dsimp only at h
    obtain rfl := e.injective (Subtype.ext (u _ (e j).2 _ (e j').2 (((e j : V) :: g (e j)).get i) (List.get_mem _ _) (by rw [h]; apply List.get_mem)))
    rw [(n _ (e j).2).injective_get h]
  · intro v
    obtain ⟨x, hx, hv⟩ := he v (mem_univ v)
    obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
    obtain rfl : (e j : V) = x := by rw [hj]
    obtain ⟨i, hi⟩ := List.get_of_mem hv
    exact ⟨⟨j, i⟩, hi⟩
