import OMAStatements.S_mo_249660
import Mathlib
namespace Local
open Finset OMA.S_mo_249660
lemma criterion {n m} (E : Edges n m) (f : Label n m) (k : Fin (m+1)) :
    alpha E f k ↔ Function.Injective f ∧ separated E f k ∧ univ.image (diff E f) = Icc 1 m := by
  have bounds (hs : separated E f k) : univ.image (diff E f) ⊆ Icc 1 m := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    have h := hs i
    have ha := (f (E i).1).isLt
    have hb := (f (E i).2).isLt
    change min (f (E i).1) (f (E i).2) ≤ k ∧ k < max (f (E i).1) (f (E i).2) at h
    have hn : (f (E i).1).val ≠ (f (E i).2).val := by
      intro he
      have he' : f (E i).1 = f (E i).2 := Fin.ext he
      simp only [he', min_self, max_self] at h
      exact (not_lt_of_ge h.1) h.2
    simp only [mem_Icc, diff, Nat.dist_eq]
    simp only [Nat.dist] at *
    omega
  unfold alpha
  constructor
  · rintro ⟨hf, hs, hd⟩
    refine ⟨hf, hs, eq_of_subset_of_card_le (bounds hs) ?_⟩
    rw [card_image_of_injective _ hd]
    simp
  · rintro ⟨hf, hs, hd⟩
    refine ⟨hf, hs, ?_⟩
    have hc : (univ.image (diff E f)).card = (univ : Finset (Fin m)).card := by rw [hd]; simp
    have hi := (card_image_iff.mp hc)
    intro a b hab
    exact hi (mem_univ a) (mem_univ b) hab
lemma search_iff {A : Type} [Fintype A] (q : A → Bool) : search q = true ↔ ∃ a, q a = true := by
  simp [search, Finset.nonempty_def]
end Local

theorem OMA.solution : type_of% @OMA.S_mo_249660.main := by
  classical
  refine ⟨Local.criterion, ?_⟩
  intro n m inst E D
  simp only [OMA.S_mo_249660.test, Local.search_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨f, k, ⟨⟨hf, hs⟩, hd⟩, p, hp, hD⟩
    let e : Equiv.Perm (OMA.S_mo_249660.Host m) := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp)
    refine ⟨f, k, e, (Local.criterion E f k).mpr ⟨hf, hs, hd⟩, ?_⟩
    intro B
    rw [← hD]
    simp [e]
  · rintro ⟨f, k, p, ha, hD⟩
    obtain ⟨hf, hs, hd⟩ := (Local.criterion E f k).mp ha
    refine ⟨f, k, ⟨⟨hf, hs⟩, hd⟩, p, p.injective, ?_⟩
    ext B
    simpa using (hD B).symm
