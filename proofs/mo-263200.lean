import OMAStatements.S_mo_263200
import Mathlib

open Finset OMA.S_mo_263200 in
theorem OMA.solution : type_of% @OMA.S_mo_263200.main := by
  intro g
  obtain ⟨χ, hχ⟩ : ∃ χ : ZMod 2 → ℤ, χ = fun z => if z = 0 then 1 else -1 := ⟨_, rfl⟩
  have hχadd : ∀ x y : ZMod 2, χ (x + y) = χ x * χ y := by
    intro x y
    subst hχ
    fin_cases x <;> fin_cases y <;> rfl
  have hχsum : ∀ (s : Finset (Fin g)) (f : Fin g → ZMod 2),
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => subst hχ; rfl
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, hχadd, ih]
  have h4 : ∑ p : ZMod 2 × ZMod 2, χ (p.1 * p.2) = 2 := by
    rw [Fintype.sum_prod_type]
    subst hχ
    rfl
  have hS : ∑ c : Characteristic g, χ (parity c) = 2 ^ g := by
    simp only [parity, hχsum]
    calc ∑ c : Characteristic g, ∏ i, χ (c.1 i * c.2 i)
        = ∑ h : Fin g → ZMod 2 × ZMod 2, ∏ i, χ ((h i).1 * (h i).2) :=
          (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ (fun _ => rfl)).symm
      _ = ∏ _i : Fin g, ∑ p : ZMod 2 × ZMod 2, χ (p.1 * p.2) := by
          rw [Fintype.prod_sum]
      _ = 2 ^ g := by rw [h4]; simp
  have hz : ∀ z : ZMod 2, ¬ z = 0 ↔ z = 1 := by
    intro z
    have h01 : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 with rfl | rfl <;> simp
  have hfilt : (univ.filter fun c : Characteristic g => ¬ parity c = 0) =
      univ.filter fun c : Characteristic g => parity c = 1 := by
    ext c
    simp [hz]
  set E := (univ.filter fun c : Characteristic g => parity c = 0).card with hE
  set O := (univ.filter fun c : Characteristic g => parity c = 1).card with hO
  have hEO : (E : ℤ) - O = 2 ^ g := by
    rw [← hS, hχ]
    rw [Finset.sum_ite, hfilt]
    simp [hE, hO]
    ring
  have hsum : E + O = 2 ^ g * 2 ^ g := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Characteristic g)))
      (fun c => parity c = 0)
    rw [hfilt] at this
    rw [hE, hO, this, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hEn : 2 * E = (2 ^ g + 1) * 2 ^ g := by
    have : (2 * E : ℤ) = (2 ^ g + 1) * 2 ^ g := by
      have h2 : ((E + O : ℕ) : ℤ) = 2 ^ g * 2 ^ g := by rw [hsum]; push_cast; ring
      push_cast at h2
      linear_combination h2 + hEO
    exact_mod_cast this
  have hOn : 2 * O = 2 ^ g * (2 ^ g - 1) := by
    have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have : (2 * O : ℤ) = 2 ^ g * (2 ^ g - 1) := by
      have h2 : ((E + O : ℕ) : ℤ) = 2 ^ g * 2 ^ g := by rw [hsum]; push_cast; ring
      push_cast at h2
      linear_combination h2 - hEO
    have hc : ((2 ^ g * (2 ^ g - 1) : ℕ) : ℤ) = 2 ^ g * (2 ^ g - 1) := by
      push_cast [Nat.cast_sub hp]
      ring
    rw [← hc] at this
    exact_mod_cast this
  constructor
  · apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_option, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  · apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, Nat.choose_two_right]
    omega
