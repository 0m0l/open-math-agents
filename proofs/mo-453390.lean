import OMAStatements.S_mo_453390
import Mathlib

open OMA.S_mo_453390

theorem OMA.solution : type_of% @OMA.S_mo_453390.main := by
  intro M _ N f hs
  have heq (x y : M) : (project x : Point N) = project y ↔ x = y ∨ (x ∈ N ∧ y ∈ N) := ⟨Quotient.exact, (Quotient.sound ·)⟩
  have hz (x : M) : (project x : Point N) = project 0 ↔ x ∈ N := by
    rw [heq]; exact ⟨fun h => h.elim (· ▸ N.zero_mem) And.left, fun h => .inr ⟨h, N.zero_mem⟩⟩
  refine ⟨fun n => Quotient.lift (fun x => project (n + x)) fun a b h => (heq _ _).2 (Or.imp (congrArg _)
    (fun ⟨ha, hb⟩ => ⟨N.add_mem n.2 ha, N.add_mem n.2 hb⟩) h), fun _ _ => rfl,
    fun q => Quotient.inductionOn q fun x => congrArg project (zero_add x),
    fun n m q => Quotient.inductionOn q fun x => congrArg project (add_assoc _ _ x),
    fun n => (hz ((n : M) + 0)).2 (by simp), hz, fun x y hx => by rw [heq]; exact ⟨fun h => h.resolve_right (hx ·.1), .inl⟩,
    fun q => Quotient.inductionOn q fun x => ?_, ⟨fun h => top_unique fun x _ => (hz x).1 (h.elim _ _), ?_⟩,
    fun A g hg => ⟨Quotient.lift g fun a b h => Or.elim h (congrArg g) fun ⟨ha, hb⟩ => (hg a ha).trans (hg b hb).symm,
      fun _ => rfl, fun h hh => funext fun q => Quotient.inductionOn q hh⟩⟩
  · rintro rfl
    exact ⟨fun a b => Quotient.inductionOn₂ a b fun x y => (heq x y).2 (.inr ⟨trivial, trivial⟩)⟩
  · obtain ⟨k, l, h⟩ := hs x
    exact ⟨k, (hz (k • (f : M) + x)).2 (by rw [add_comm, h]; exact N.nsmul_mem f.2 l)⟩
