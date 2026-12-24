import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Eight-color method from the retained proof; @kyka776 also used eight colors.
-- See also pending #268098 for a different shortening of the retained proof.
/-!
This keeps the main proof's packing idea and the lower witness from @Genbox (#396).
Use interval subtypes instead of reindexing the triples: the inclusion now reduces
definitionally, so no subtraction bounds, coordinate reconstruction, or rewriting
of either endpoint are needed.

The independent-set cover has four colors when the median is at most two:
two ones give color zero; a unique one gives its position (one-based);
otherwise take the position above two (the middle position for 222).
Use complementary colors after reversing the alphabet for larger medians.
The low-first octal digits below encode this symmetric cover lexicographically.
-/

open Arxiv.«1609.08688» List

def OMA.color (a : Fin 3 → ℕ) : Fin 8 :=
  Fin.ofNat 8 (0xffffb6f8bf90f6d96494b950f539936d3490f48988248000 >>>
    (48 * a 0 + 12 * a 1 + 3 * a 2 - 63))

def OMA.val (a : Fin 3 → Set.Icc (1 : ℕ) 4) (i : Fin 3) : ℕ := a i

lemma OMA.sep : ∀ a b, lt₂ (val a) (val b) → color (val a) ≠ color (val b) := by
  unfold lt₂
  decide +kernel

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_four := by
  refine IsGreatest.csSup_eq ⟨⟨[![1,1,1], ![1,2,2], ![2,1,3], ![2,2,4],
    ![3,3,1], ![3,4,2], ![4,3,3], ![4,4,4]], by simp [Set.range_subset_iff, Fin.forall_fin_succ],
    by unfold IsIncreasing₂ lt₂; decide, rfl⟩, ?_⟩
  rintro _ ⟨s, r, h, rfl⟩
  let box a (ha : a ∈ s) (i) : Set.Icc (1 : ℕ) 4 := ⟨a i, r a ha ⟨i, rfl⟩⟩
  have d : (s.map color).Nodup := pairwise_map.2 <|
    Pairwise.imp_of_mem (fun ha hb => sep (box _ ha) (box _ hb)) h
  simpa using d.length_le_card
