import OMAStatements.S_mo_347262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  have hinj : Function.Injective
      (fun i : ℕ => ((i, M - i, 1) : OMA.S_mo_347262.Triple)) := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact h.1
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩
    simp only [OMA.S_mo_347262.generators, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hbal, hne, hat⟩
      simp only [OMA.S_mo_347262.Balanced] at hbal
      rcases c with _ | _ | c'
      · have ha : a = 0 := by simp at hbal; omega
        have hb : b = 0 := by simp at hbal; omega
        subst ha hb
        exact absurd rfl hne
      · have h1 : a + b = M := by simpa using hbal
        refine ⟨a, by omega, ?_⟩
        simp only [Prod.mk.injEq, and_true, true_and]
        omega
      · have hk : M * (c' + 1 + 1) = M * c' + 2 * M := by ring
        have hk1 : M * (c' + 1) = M * c' + M := by ring
        have h := hat (min a M, M - min a M, 1) (a - min a M, b - (M - min a M), c' + 1)
          (by simp only [OMA.S_mo_347262.Balanced]; omega)
          (by simp only [OMA.S_mo_347262.Balanced]; omega)
          (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
        rcases h with h | h
        · simp [Prod.ext_iff] at h
        · simp [Prod.ext_iff] at h
    · rintro ⟨i, hi, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨by simp only [OMA.S_mo_347262.Balanced]; omega, by simp [Prod.ext_iff], ?_⟩
      rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
      simp only [OMA.S_mo_347262.Balanced] at hu hv
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
      have : u3 = 0 ∨ v3 = 0 := by omega
      rcases this with rfl | rfl
      · left
        simp at hu ⊢
        omega
      · right
        simp at hv ⊢
        omega
  · rw [OMA.S_mo_347262.generators, Finset.card_image_of_injective _ hinj, Finset.card_range]
