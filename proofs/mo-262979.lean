import OMAStatements.S_mo_262979
import Mathlib

namespace OMA.MO262979

open OMA.S_mo_262979

open OMA.S_mo_262979

theorem main' : 
    ∀ (G L P Q G' L' P' : Type)
    [AddCommGroup G] [AddCommGroup L] [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup G'] [AddCommGroup L'] [AddCommGroup P']
    (r : G →+ L) (d : L →+ P) (e : P →+ Q)
    (r' : G' →+ L') (d' : L' →+ P')
    (D : G →+ G') (D₀ : L →+ L') (D₁ : P →+ P'),
    (∀ l, d l = 0 ↔ ∃ s, r s = l) →
    (∀ p, e p = 0 ↔ ∃ l, d l = p) →
    (∀ m, d' m = 0 ↔ ∃ a, r' a = m) →
    Function.Injective r' →
    (∀ s, D₀ (r s) = r' (D s)) →
    (∀ l, D₁ (d l) = d' (D₀ l)) →
    (∀ a l, D₀ l = r' a →
      e (d l) = 0 ∧ D₁ (d l) = 0 ∧
      (∀ m, D₀ m = r' a → ∃ b, D₀ b = 0 ∧ d b = d l - d m) ∧
      ((∃ b, D₀ b = 0 ∧ d b = d l) ↔ ∃ s, D s = a)) ∧
    (∀ p, e p = 0 → D₁ p = 0 → ∃ a l, D₀ l = r' a ∧ d l = p)
    := by
  intro G L P Q G' L' P' _ _ _ _ _ _ _ r d e r' d' D D₀ D₁ h1 h2 h3 hinj c1 c2
  refine ⟨?_, ?_⟩
  · intro a l hl
    refine ⟨(h2 _).mpr ⟨l, rfl⟩, ?_, ?_, ?_⟩
    · rw [c2, hl]
      exact (h3 _).mpr ⟨a, rfl⟩
    · intro m hm
      refine ⟨l - m, ?_, map_sub d l m⟩
      rw [map_sub, hl, hm, sub_self]
    · constructor
      · rintro ⟨b, hb0, hbd⟩
        have hk : d (l - b) = 0 := by
          rw [map_sub, hbd, sub_self]
        obtain ⟨s, hs⟩ := (h1 _).mp hk
        refine ⟨s, hinj ?_⟩
        rw [← c1, hs, map_sub, hl, hb0, sub_zero]
      · rintro ⟨s, hs⟩
        refine ⟨l - r s, ?_, ?_⟩
        · rw [map_sub, c1, hs, hl, sub_self]
        · rw [map_sub, (h1 (r s)).mpr ⟨s, rfl⟩, sub_zero]
  · intro p hp hDp
    obtain ⟨l, hl⟩ := (h2 p).mp hp
    rw [← hl, c2] at hDp
    obtain ⟨a, ha⟩ := (h3 _).mp hDp
    exact ⟨a, l, ha.symm, hl⟩

end OMA.MO262979

theorem OMA.solution : type_of% @OMA.S_mo_262979.main := by
  exact OMA.MO262979.main'
