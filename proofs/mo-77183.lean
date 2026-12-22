import OMAStatements.S_mo_77183
import Mathlib
-- Credit: @pankajarm

namespace X214E

abbrev VV (V : Type) (E : Finset (V × V)) (depth : V → ℕ) : Type :=
  V ⊕ (Σ e : E, Fin (depth e.1.2 - depth e.1.1 - 1))

def EE {V : Type} (E : Finset (V × V)) (depth : V → ℕ) :
    VV V E depth → VV V E depth → Prop
  | Sum.inl u, Sum.inl v => (u, v) ∈ E ∧ depth v = depth u + 1
  | Sum.inl u, Sum.inr ⟨e, j⟩ => u = e.1.1 ∧ j.val = 0
  | Sum.inr ⟨e, j⟩, Sum.inr ⟨e', j'⟩ => e = e' ∧ j'.val = j.val + 1
  | Sum.inr ⟨e, j⟩, Sum.inl v => v = e.1.2 ∧ j.val + 2 = depth e.1.2 - depth e.1.1

def dd {V : Type} (E : Finset (V × V)) (depth : V → ℕ) : VV V E depth → ℕ
  | Sum.inl u => depth u
  | Sum.inr ⟨e, j⟩ => depth e.1.1 + j.val + 1

def vv {V : Type} (E : Finset (V × V)) (depth : V → ℕ) (val : V → Bool) : VV V E depth → Bool
  | Sum.inl u => val u
  | Sum.inr ⟨e, _⟩ => val e.1.1

end X214E

open X214E

theorem OMA.solution : type_of% @OMA.S_mo_77183.main := by
  intro V _ _ E depth D val hE hD
  refine ⟨VV V E depth, inferInstance, EE E depth, dd E depth, vv E depth val, Sum.inl,
    Sum.inl_injective, fun v => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (u | ⟨e, j⟩)
    · exact hD u
    · have h1 := hE e.1 e.2
      have h2 := hD e.1.2
      have := j.isLt
      simp only [dd]
      omega
  · rintro (u | ⟨e, j⟩) (v | ⟨e', j'⟩) h
    · exact h.2
    · obtain ⟨h1, h2⟩ := h
      simp only [dd]; rw [h2, h1]
    · obtain ⟨h1, h2⟩ := h
      have := hE e.1 e.2
      simp only [dd]; subst h1
      omega
    · obtain ⟨h1, h2⟩ := h
      subst h1
      simp only [dd]; omega
  · intro e he
    have h1 := hE e he
    by_cases hd : depth e.2 = depth e.1 + 1
    · exact ⟨Sum.inl e.1, ⟨he, hd⟩, rfl⟩
    · refine ⟨Sum.inr ⟨⟨e, he⟩, ⟨depth e.2 - depth e.1 - 2, by simp; omega⟩⟩, ⟨rfl, ?_⟩, rfl⟩
      simp only
      omega
  · rintro (u | ⟨e, j⟩) hb
    · exact absurd rfl (hb u)
    · refine ⟨?_, ?_⟩
      · by_cases hj : j.val = 0
        · exact ⟨Sum.inl e.1.1, rfl, hj⟩
        · exact ⟨Sum.inr ⟨e, ⟨j.val - 1, by omega⟩⟩, rfl, by simp only; omega⟩
      · rintro (u | ⟨e', j'⟩) h
        · obtain ⟨h1, _⟩ := h
          simp only [vv]; rw [h1]
        · obtain ⟨h1, _⟩ := h
          subst h1; rfl
  · rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have : ∑ e : E, (depth e.1.2 - depth e.1.1 - 1) ≤ ∑ _e : E, D :=
      Finset.sum_le_sum (fun e _ => by have := hD e.1.2; omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at this
    omega
