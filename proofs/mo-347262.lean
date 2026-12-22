import OMAStatements.S_mo_347262
import Mathlib

open OMA.S_mo_347262 in
theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := x
    simp only [OMA.S_mo_347262.generators, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hbal, hne, hat⟩
      simp only [OMA.S_mo_347262.Balanced] at hbal
      rcases Nat.lt_or_ge c 2 with hc | hc
      · interval_cases c
        · exfalso; apply hne
          have : a = 0 := by omega
          have : b = 0 := by omega
          subst_vars; rfl
        · have hb : b = M - a := by simp at hbal; omega
          refine ⟨a, by simp at hbal; omega, ?_⟩
          rw [hb]
      · exfalso
        set a' := min a M with ha'
        have h := hat (a', M - a', 1) (a - a', b - (M - a'), c - 1)
          (by simp only [OMA.S_mo_347262.Balanced]; omega)
          (by simp only [OMA.S_mo_347262.Balanced]
              have : M * (c - 1) = M * c - M := by rw [Nat.mul_sub, mul_one]
              have : M ≤ M * c := Nat.le_mul_of_pos_right M (by omega)
              omega)
          (by simp only [Prod.mk_add_mk, Prod.mk.injEq]
              have : M ≤ M * c := Nat.le_mul_of_pos_right M (by omega)
              omega)
        rcases h with h | h
        · simp [Prod.ext_iff] at h
        · simp only [Prod.ext_iff] at h
          simp at h
          omega
    · rintro ⟨i, hi, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨by simp only [OMA.S_mo_347262.Balanced]; omega, by simp [Prod.ext_iff], ?_⟩
      rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
      simp only [OMA.S_mo_347262.Balanced] at hu hv
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
      obtain ⟨h1, h2, h3⟩ := huv
      rcases Nat.eq_zero_or_pos u3 with hu3 | hu3
      · left
        subst hu3
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> omega
      · right
        have hv3 : v3 = 0 := by omega
        subst hv3
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> omega
  · rw [OMA.S_mo_347262.generators, Finset.card_image_of_injective _ (fun i j h => by
      simp only [Prod.mk.injEq] at h; exact h.1), Finset.card_range]
