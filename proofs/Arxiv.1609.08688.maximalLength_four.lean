import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-!
Each three-bit digit colors one triple, in lexicographic order starting at the low bits.
Different colors are required whenever two triples can occur in order in an increasing list.
The witness is from @Genbox (#396). @kyka776 independently used an eight-color certificate.
-/
open Arxiv.«1609.08688» List

def OMA.color (a : Fin 3 → ℕ) : Fin 8 :=
  Fin.ofNat 8 (0xffffb6f8bf90f6d92494b950f539936cb490f48988248000 >>>
    (3 * (16 * (a 0 - 1) + 4 * (a 1 - 1) + (a 2 - 1))))

def OMA.decode (a : Fin 3 → Fin 4) (i : Fin 3) : ℕ := (a i : ℕ) + 1

lemma OMA.separates : ∀ a b, lt₂ (decode a) (decode b) → color (decode a) ≠ color (decode b) := by
  unfold lt₂
  decide +kernel

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_four := by
  refine IsGreatest.csSup_eq ⟨⟨[![1,1,1], ![1,2,2], ![2,1,3], ![2,2,4],
    ![3,3,1], ![3,4,2], ![4,3,3], ![4,4,4]], by simp [Set.range_subset_iff, Fin.forall_fin_succ],
    by unfold IsIncreasing₂ lt₂; decide, rfl⟩, ?_⟩
  rintro _ ⟨s, r, h, rfl⟩
  have enc a (ha : a ∈ s) : ∃ x, decode x = a := by
    have hr (i : Fin 3) : a i ∈ Set.Icc 1 4 := r a ha ⟨i,rfl⟩
    exact ⟨fun i => ⟨a i - 1, by have := (hr i).2; omega⟩,
      funext fun i => by have := (hr i).1; simp [decode]; omega⟩
  have d : (s.map color).Nodup := pairwise_map.2 <| Pairwise.imp_of_mem (fun ha hb hab => by
    obtain ⟨a, rfl⟩ := enc _ ha
    obtain ⟨b, rfl⟩ := enc _ hb
    exact separates a b hab) h
  simpa using d.length_le_card
