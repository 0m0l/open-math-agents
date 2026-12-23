import OMAStatements.S_mo_438224
import Mathlib
open OMA.S_mo_438224

theorem OMA.solution : type_of% @OMA.S_mo_438224.main := by
  classical
  intro W P R V m n Φ
  have h1 A : IsALM R V n Φ A ↔ ∀ i x, A i x ∉ ⋃ q, mismatch R V (Φ i) x q := by simp [IsALM, mismatch]
  have h2 : (¬ ∃ A, IsALM R V n Φ A) ↔ ∃ i x, (⋃ q, mismatch R V (Φ i) x q) = Set.univ := by
    refine ⟨fun h => ?_, fun ⟨i, x, h⟩ ⟨A, hA⟩ => (h1 A).1 hA i x (h ▸ trivial)⟩
    by_contra! hn
    choose A hA using fun i x => (Set.ne_univ_iff_exists_notMem _).1 (hn i x)
    exact h ⟨A, (h1 A).2 hA⟩
  refine ⟨h1, h2, h2.trans (exists_congr fun i => exists_congr fun x => ⟨fun h => ?_, fun ⟨s, _, h⟩ => Set.eq_univ_of_univ_subset (h ▸ Set.iUnion₂_subset_iUnion _ _)⟩)⟩
  choose f hf using fun w => Set.mem_iUnion.1 (h ▸ Set.mem_univ w)
  exact ⟨Finset.univ.image f, Finset.card_image_le, Set.eq_univ_of_forall fun w => by simpa using ⟨w, hf w⟩⟩
