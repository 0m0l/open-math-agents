import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
Out-star on Option (Fin (m+1)) (centre none) vs. the rotational regular tournament on ZMod (2m+1),
u -> v iff 1 <= (v-u).val <= m. Antisymmetry via ZMod.neg_val. An embedding f would give an injection
x |-> (f x - f none).val from Option (Fin (m+1)) into Fin (m+1), impossible by cardinality.
Reused from the incumbent: the overall strategy (out-star vs. rotational regular tournament, n = m+2
substitution, Option (Fin (m+1)) with starGraph none, isTree_starGraph, the counting/injection
argument via Fintype.card_le_of_injective and the offset of f x from f none).
-/

open Digraph SimpleGraph SumnerUniversalTournamentConjecture

theorem OMA.solution : type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨Option (Fin (m + 1)), inferInstance, inferInstance, ⟨fun u v => u = none ∧ v ≠ none⟩, inferInstance, by simp,
    ⟨starGraph none, isTree_starGraph _, by simp [IsOrientation, starGraph_adj]; grind⟩,
    ZMod (2 * m + 1), inferInstance, inferInstance, ⟨fun u v => 0 < (v - u).val ∧ (v - u).val ≤ m⟩,
    inferInstance, by simp; omega, ⟨by simp, fun u v h => by
      have := sub_ne_zero.2 h.symm
      dsimp only; rw [← neg_sub v, ZMod.neg_val, if_neg this]
      have := ZMod.val_pos.2 this; have := (v - u).val_lt; omega⟩, ?_⟩
  rintro ⟨f, hf⟩
  have := Fintype.card_le_of_injective (fun x => (⟨(f x - f none).val, Nat.lt_succ_of_le (by
    cases x; simp; exact (f.map_adj' ⟨rfl, by simp⟩).2)⟩ : Fin (m + 1)))
    fun x y h => hf (sub_left_inj.1 (ZMod.val_injective _ (Fin.mk.inj h)))
  simp at this
