import OMAStatements.S_mo_194133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194133.main := by
  intro X Z
  have Ytr : ∀ (S T : Set X) (P : Set (Set X)), OMA.S_mo_194133.trace (T ∩ S) P =
      {A | ∃ B ∈ OMA.S_mo_194133.trace S P, A = T ∩ B} \ {∅} := by
    intro S T P
    ext A
    simp only [OMA.S_mo_194133.trace, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨R, hR, rfl⟩, hne⟩
      refine ⟨⟨S ∩ R, ⟨⟨R, hR, rfl⟩, ?_⟩, by rw [Set.inter_assoc]⟩, hne⟩
      intro h; apply hne; rw [Set.inter_assoc, h, Set.inter_empty]
    · rintro ⟨⟨B, ⟨⟨R, hR, rfl⟩, _⟩, rfl⟩, hne⟩
      exact ⟨⟨R, hR, by rw [Set.inter_assoc]⟩, hne⟩
  have Ymt : ∀ (S : Set X) (P P' : Set (Set X)),
      OMA.S_mo_194133.trace S (OMA.S_mo_194133.meet P P') =
      {A | ∃ B ∈ OMA.S_mo_194133.trace S P, ∃ C ∈ OMA.S_mo_194133.trace S P', A = B ∩ C} \ {∅} := by
    intro S P P'
    ext A
    simp only [OMA.S_mo_194133.trace, OMA.S_mo_194133.meet, Set.mem_diff, Set.mem_setOf_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨M, ⟨⟨R, hR, R', hR', rfl⟩, _⟩, rfl⟩, hne⟩
      refine ⟨⟨S ∩ R, ⟨⟨R, hR, rfl⟩, ?_⟩, S ∩ R', ⟨⟨R', hR', rfl⟩, ?_⟩, ?_⟩, hne⟩
      · intro h; apply hne; ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        have : x ∈ S ∩ R := ⟨hx.1, hx.2.1⟩
        rw [h] at this; exact this
      · intro h; apply hne; ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        have : x ∈ S ∩ R' := ⟨hx.1, hx.2.2⟩
        rw [h] at this; exact this
      · ext x; simp only [Set.mem_inter_iff]; tauto
    · rintro ⟨⟨B, ⟨⟨R, hR, rfl⟩, _⟩, C, ⟨⟨R', hR', rfl⟩, _⟩, rfl⟩, hne⟩
      refine ⟨⟨R ∩ R', ⟨⟨R, hR, R', hR', rfl⟩, ?_⟩, ?_⟩, hne⟩
      · intro h; apply hne; ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        have : x ∈ R ∩ R' := ⟨hx.1.2, hx.2.2⟩
        rw [h] at this; exact this
      · ext x; simp only [Set.mem_inter_iff]; tauto
  have Ytr2 : ∀ (S T : Set X) (P Q : Set (Set X)),
      OMA.S_mo_194133.trace S P = OMA.S_mo_194133.trace S Q →
      OMA.S_mo_194133.trace (T ∩ S) P = OMA.S_mo_194133.trace (T ∩ S) Q := by
    intro S T P Q h; rw [Ytr, Ytr, h]
  refine ⟨fun P _ => ⟨Set.univ, Filter.univ_mem, rfl⟩,
    fun P Q _ _ ⟨S, hS, h⟩ => ⟨S, hS, h.symm⟩, ?_, ?_⟩
  · rintro P Q R _ _ _ ⟨S1, hS1, h1⟩ ⟨S2, hS2, h2⟩
    refine ⟨S1 ∩ S2, Filter.inter_mem hS1 hS2, ?_⟩
    have a := Ytr2 S1 S2 P Q h1
    have b := Ytr2 S2 S1 Q R h2
    rw [Set.inter_comm S2 S1] at a
    exact a.trans b
  · rintro P Q P' Q' _ _ _ _ ⟨S1, hS1, h1⟩ ⟨S2, hS2, h2⟩
    refine ⟨S1 ∩ S2, Filter.inter_mem hS1 hS2, ?_⟩
    have a := Ytr2 S1 S2 P Q h1
    rw [Set.inter_comm S2 S1] at a
    have b := Ytr2 S2 S1 P' Q' h2
    rw [Ymt, Ymt, a, b]
