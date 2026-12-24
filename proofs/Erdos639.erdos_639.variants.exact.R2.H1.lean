import OMAReductions.R_Erdos639_erdos_639_variants_exact_R2
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

-- Step Erdos639.erdos_639.variants.exact.R2.H1: hypothesis H1 of reduction Erdos639.erdos_639.variants.exact.R2
-- Credit: @MuggleWu
-- H1 := ∀ n : ℕ, n ≤ 5 → IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard) (n.choose 2)

open Finset SimpleGraph
open scoped Sym2

namespace OMA

private def ClearEdge {V : Type} (C : Sym2 V → Fin 2) (a b : V) : Prop :=
  a ≠ b ∧ ¬ ∃ t, t ≠ a ∧ t ≠ b ∧ C s(a, t) = C s(a, b) ∧ C s(b, t) = C s(a, b)

private lemma clear_symm {V : Type} {C : Sym2 V → Fin 2} {a b : V}
    (h : ClearEdge C a b) : ClearEdge C b a := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨t, htb, hta, hbt, hat⟩
  have hswap : C s(b, a) = C s(a, b) := congrArg C Sym2.eq_swap
  exact h.2 ⟨t, hta, htb, hat.trans hswap, hbt.trans hswap⟩

private def uncoveredGraph {V : Type} (C : Sym2 V → Fin 2) : SimpleGraph V where
  Adj := ClearEdge C
  symm.symm _ _ := clear_symm
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable instance {V : Type} (C : Sym2 V → Fin 2) :
    DecidableRel (uncoveredGraph C).Adj := Classical.decRel _

private theorem clearEdge_iff_mem {n : ℕ} {C : Sym2 (Fin n) → Fin 2} {a b : Fin n} :
    ClearEdge C a b ↔ s(a, b) ∈ Erdos639.uncoveredEdges C := by
  change ClearEdge C a b ↔ ¬s(a, b).IsDiag ∧ ∀ x y, s(a, b) = s(x, y) →
    ¬ ∃ t, t ≠ x ∧ t ≠ y ∧ C s(x, t) = C s(a, b) ∧ C s(y, t) = C s(a, b)
  rw [Sym2.mk_isDiag_iff]
  constructor
  · intro h
    refine ⟨h.1, fun x y hxy => ?_⟩
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.2
    · exact fun ⟨t, htb, hta, hbt, hat⟩ => h.2 ⟨t, hta, htb, hat, hbt⟩
  · exact fun h => ⟨h.1, h.2 a b rfl⟩

private lemma uncovered_ncard {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    (Erdos639.uncoveredEdges C).ncard = (uncoveredGraph C).edgeFinset.card := by
  have h : Erdos639.uncoveredEdges C = (uncoveredGraph C).edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => exact clearEdge_iff_mem.symm
  rw [h, ← coe_edgeFinset, Set.ncard_coe_finset]

private lemma clear_pull {V W : Type} {C : Sym2 V → Fin 2} (f : W ↪ V) {a b : W}
    (h : ClearEdge C (f a) (f b)) : ClearEdge (C ∘ Sym2.map f) a b := by
  refine ⟨fun hab => h.1 (congrArg f hab), ?_⟩
  rintro ⟨t, hta, htb, hat, hbt⟩
  exact h.2 ⟨f t, fun ht => hta (f.injective ht), fun ht => htb (f.injective ht), hat, hbt⟩

private def cycleFiveColor (e : Sym2 (Fin 5)) : Fin 2 :=
  if e ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)} : Finset _) then 0 else 1

private instance {V : Type} [Fintype V] [DecidableEq V] (C : Sym2 V → Fin 2) (a b : V) :
    Decidable (ClearEdge C a b) := inferInstanceAs (Decidable (_ ∧ ¬ ∃ _t : V, _))

private lemma cycleFive_clear (a b : Fin 5) (h : a ≠ b) : ClearEdge cycleFiveColor a b :=
  (by decide : ∀ a b : Fin 5, a ≠ b → ClearEdge cycleFiveColor a b) a b h

private theorem small_attained (n : ℕ) (hn : n ≤ 5) :
    ∃ C : Sym2 (Fin n) → Fin 2, (Erdos639.uncoveredEdges C).ncard = n.choose 2 := by
  classical
  let f : Fin n ↪ Fin 5 := Fin.castLEEmb hn
  let C := cycleFiveColor ∘ Sym2.map f
  refine ⟨C, ?_⟩
  rw [uncovered_ncard]
  have h : uncoveredGraph C = ⊤ := by
    ext a b
    change ClearEdge C a b ↔ a ≠ b
    exact ⟨fun h => h.1, fun hn => clear_pull f (cycleFive_clear _ _ (f.injective.ne hn))⟩
  have he : (uncoveredGraph C).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset :=
    edgeFinset_inj.mpr h
  rw [he, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

end OMA

theorem OMA.solution : OMA.R_Erdos639_erdos_639_variants_exact_R2.H1 := by
  classical
  intro n hn
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := OMA.small_attained n hn
    exact ⟨C, hC⟩
  · rintro _ ⟨D, rfl⟩
    change (Erdos639.uncoveredEdges D).ncard ≤ n.choose 2
    rw [OMA.uncovered_ncard]
    simpa only [Fintype.card_fin] using
      (card_edgeFinset_le_card_choose_two (G := OMA.uncoveredGraph D))
