import OMAStatements.S_mo_180697
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo_180697_aux (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) (A : Finset (ZMod p))
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a - b)) : A.card ^ 2 ≤ p := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h4
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare hchar
  have hinj : Set.InjOn (fun q : ZMod p × ZMod p => q.1 + g * q.2) (A ×ˢ A : Finset _) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hab'
    simp only at heq
    have key : a - a' = g * (b' - b) := by linear_combination heq
    by_cases hbb : b = b'
    · subst hbb
      have : a = a' := by
        have : a - a' = 0 := by rw [key]; ring
        exact sub_eq_zero.mp this
      rw [this]
    · exfalso
      obtain ⟨t, ht⟩ := hA b' hab'.2 b hab.2 (Ne.symm hbb)
      have ht0 : t ≠ 0 := by
        rintro rfl
        apply hbb
        have : b' - b = 0 := by rw [ht]; ring
        exact (sub_eq_zero.mp this).symm
      by_cases haa : a = a'
      · subst haa
        have : g * (b' - b) = 0 := by rw [← key]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact hg ⟨0, by rw [h]; ring⟩
        · exact hbb (sub_eq_zero.mp h).symm
      · obtain ⟨s, hs⟩ := hA a hab.1 a' hab'.1 haa
        apply hg
        refine ⟨s / t, ?_⟩
        rw [ht] at key
        field_simp
        rw [sq, sq, ← hs, key]
  have := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ, Finset.card_product, ZMod.card] at this
  simpa [sq] using this

theorem OMA.solution : type_of% @OMA.S_mo_180697.main := by
  intro p hp h4 A hA
  exact OMA.mo_180697_aux p hp h4 A hA
