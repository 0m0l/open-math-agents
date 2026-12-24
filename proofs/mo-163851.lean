import OMAStatements.S_mo_163851
import Mathlib

open Finset Function Set Fin Fintype Matrix Polynomial
theorem OMA.aux163851_bneg {m : ℕ} (z : Fin m → ℂ) (k : Fin m) :
    OMA.S_mo_163851.b z k = (-1) ^ (m - 1) * ∏ j ∈ univ.erase k, (z k - z j) := by
  unfold OMA.S_mo_163851.b
  have e : ∀ j, z j - z k = -(z k - z j) := fun j => (neg_sub _ _).symm
  simp_rw [e]
  rw [prod_neg, card_erase_of_mem (mem_univ k), card_univ,
    Fintype.card_fin]

theorem OMA.aux163851_ne {m : ℕ} (z : Fin m → ℂ) (hz : Injective z) (k : Fin m) :
    OMA.S_mo_163851.b z k ≠ 0 := by
  unfold OMA.S_mo_163851.b
  rw [prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun h => (ne_of_mem_erase hj) (hz h))

theorem OMA.aux163851_lag {m : ℕ} (z : Fin m → ℂ) (hz : Injective z)
    (P : Polynomial ℂ) (hP : P.degree < m) (hc : P.coeff (m - 1) = 0) :
    ∑ k, P.eval (z k) / OMA.S_mo_163851.b z k = 0 := by
  have hcard : (univ : Finset (Fin m)).card = m := by simp
  have h := Lagrange.coeff_eq_sum (s := univ) (v := z) (hz.injOn) (P := P)
    (by rw [hcard]; exact hP)
  rw [hcard, hc] at h
  simp_rw [OMA.aux163851_bneg]
  have e : ∀ k, P.eval (z k) / ((-1) ^ (m - 1) * ∏ j ∈ univ.erase k, (z k - z j)) =
      ((-1 : ℂ) ^ (m - 1))⁻¹ * (P.eval (z k) / ∏ j ∈ univ.erase k, (z k - z j)) := by
    intro k
    ring
  simp_rw [e]
  rw [← mul_sum, ← h, mul_zero]

theorem OMA.aux163851_A (m : ℕ) (hm : 2 ≤ m) (z : Fin m → ℂ) (hz : Injective z) :
    (∀ k, OMA.S_mo_163851.b z k ≠ 0) ∧ ∑ k, (OMA.S_mo_163851.b z k)⁻¹ = 0 := by
  refine ⟨OMA.aux163851_ne z hz, ?_⟩
  have h := OMA.aux163851_lag z hz 1 (by
    rw [degree_one]; exact_mod_cast (by omega : 0 < m))
    (by rw [coeff_one]; simp; omega)
  simpa using h

theorem OMA.aux163851_B (m : ℕ) (hm : 2 ≤ m) :
    range (OMA.S_mo_163851.b (m := m)) ⊆ OMA.S_mo_163851.Allowed m := by
  rintro β ⟨z, rfl⟩
  by_cases hz : Injective z
  · left
    exact OMA.aux163851_A m hm z hz
  · right
    simp only [Injective, not_forall] at hz
    obtain ⟨p, q, hpq, hne⟩ := hz
    refine ⟨p, q, hne, ?_, ?_⟩
    · unfold OMA.S_mo_163851.b
      apply prod_eq_zero (i := q)
      · exact mem_erase.mpr ⟨fun h => hne h.symm, mem_univ _⟩
      · rw [hpq, sub_self]
    · unfold OMA.S_mo_163851.b
      apply prod_eq_zero (i := p)
      · exact mem_erase.mpr ⟨hne, mem_univ _⟩
      · rw [hpq, sub_self]

theorem OMA.aux163851_b3 (z : Fin 3 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * (z 2 - z 0) ∧
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * (z 2 - z 1) ∧
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  unfold OMA.S_mo_163851.b
  rw [show univ.erase (0 : Fin 3) = {1, 2} by decide,
    show univ.erase (1 : Fin 3) = {0, 2} by decide,
    show univ.erase (2 : Fin 3) = {0, 1} by decide]
  simp

theorem OMA.aux163851_b4 (z : Fin 4 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0)) ∧
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1)) ∧
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2)) ∧
    OMA.S_mo_163851.b z 3 = (z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3)) := by
  unfold OMA.S_mo_163851.b
  rw [show univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
    show univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
    show univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
    show univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  simp

theorem OMA.aux163851_C : range (OMA.S_mo_163851.b (m := 3)) = OMA.S_mo_163851.Allowed 3 := by
  apply le_antisymm (OMA.aux163851_B 3 (by norm_num))
  rintro β (⟨hnz, hsum⟩ | ⟨p, q, hpq, hp, hq⟩)
  · rw [sum_univ_three] at hsum
    have h0 := hnz 0
    have h1 := hnz 1
    have h2 := hnz 2
    have hs : β 1 * β 2 + β 0 * β 2 + β 0 * β 1 = 0 := by
      field_simp at hsum
      linear_combination hsum
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (β 1 + β 2)
    have hww : w * w * β 0 = -(β 1 * β 2) := by
      rw [← hw]; linear_combination hs
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hww
      have : β 1 * β 2 = 0 := by linear_combination hww
      rcases mul_eq_zero.mp this with h' | h'
      · exact h1 h'
      · exact h2 h'
    refine ⟨![0, β 1 / w, -β 2 / w], ?_⟩
    obtain ⟨e0, e1, e2⟩ := OMA.aux163851_b3 ![0, β 1 / w, -β 2 / w]
    funext k
    fin_cases k
    · simp only [e0, cons_val_zero, cons_val_one, cons_val_two,
        head_cons, Matrix.tail_cons, zero_eta, isValue]
      field_simp
      linear_combination -hww
    · simp only [e1, cons_val_zero, cons_val_one, cons_val_two,
        head_cons, Matrix.tail_cons, mk_one, isValue]
      field_simp
      linear_combination (β 1) * hw
    · simp only [e2, cons_val_zero, cons_val_one, cons_val_two,
        head_cons, Matrix.tail_cons, reduceFinMk, isValue]
      field_simp
      linear_combination (β 2) * hw
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (β 0 + β 1 + β 2)
    refine ⟨fun k => if k = p ∨ k = q then 0 else t, ?_⟩
    obtain ⟨e0, e1, e2⟩ := OMA.aux163851_b3 (fun k => if k = p ∨ k = q then 0 else t)
    funext k
    fin_cases p <;> fin_cases q <;> fin_cases k <;> simp_all

theorem OMA.aux163851_D (z : Fin 4 → ℂ) (c : ℂ) (hz : Injective z)
    (hb : OMA.S_mo_163851.b z 0 = c ∧ OMA.S_mo_163851.b z 1 = -c ∧
      OMA.S_mo_163851.b z 2 = c ∧ OMA.S_mo_163851.b z 3 = -c) : False := by
  obtain ⟨b0, b1, b2, b3⟩ := hb
  have hc : c ≠ 0 := by
    rw [← b0]; exact OMA.aux163851_ne z hz 0
  have l1 := OMA.aux163851_lag z hz X (by
    rw [degree_X]; exact_mod_cast (by norm_num : 1 < 4))
    (by rw [coeff_X]; norm_num)
  have l2 := OMA.aux163851_lag z hz (X ^ 2) (by
    rw [degree_X_pow]; exact_mod_cast (by norm_num : 2 < 4))
    (by rw [coeff_X_pow]; norm_num)
  simp only [sum_univ_four, eval_X, eval_pow, b0, b1, b2, b3] at l1 l2
  have E1 : z 0 - z 1 + z 2 - z 3 = 0 := by
    field_simp at l1
    linear_combination l1
  have E2 : z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2 = 0 := by
    field_simp at l2
    linear_combination l2
  have key : (z 0 - z 1) * (z 0 - z 3) = 0 := by
    linear_combination (1 / 2 : ℂ) * E2 - (1 / 2 : ℂ) * (z 2 + z 1 + z 3 - z 0) * E1
  rcases mul_eq_zero.mp key with h | h
  · exact absurd (hz (sub_eq_zero.mp h)) (by decide)
  · exact absurd (hz (sub_eq_zero.mp h)) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  refine ⟨OMA.aux163851_A, OMA.aux163851_B, OMA.aux163851_C, ?_, ?_⟩
  · rintro ⟨z, c, hz, h⟩
    have hb : ∀ k, OMA.S_mo_163851.b z k ≠ 0 := OMA.aux163851_ne z hz
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have hb0 := hb 0
    have hb1 := hb 1
    have hb2 := hb 2
    have hb3 := hb 3
    simp only [cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, head_cons, Matrix.tail_cons, isValue] at h0 h1 h2 h3
    apply OMA.aux163851_D z c hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp at h0; linear_combination h0
    · field_simp at h1; linear_combination -h1
    · field_simp at h2; linear_combination h2
    · field_simp at h3; linear_combination -h3
  · rintro ⟨z, hz⟩
    by_cases hinj : Injective z
    · apply OMA.aux163851_D z 1 hinj
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [congrFun hz] <;> simp
    · simp only [Injective, not_forall] at hinj
      obtain ⟨p, q, hpq, hne⟩ := hinj
      have h0 : OMA.S_mo_163851.b z p = 0 := by
        unfold OMA.S_mo_163851.b
        apply prod_eq_zero (i := q)
        · exact mem_erase.mpr ⟨fun h => hne h.symm, mem_univ _⟩
        · rw [hpq, sub_self]
      rw [hz] at h0
      fin_cases p <;> simp at h0
