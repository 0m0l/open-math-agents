import OMAStatements.S_mo_285860
import Mathlib

open OMA.S_mo_285860

namespace Sol285860

theorem gl_apply (n : ℕ) (k : Type) [Field k] (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    glSplitCasimir n k T p = T (p.2, p.1) := by
  obtain ⟨i, j⟩ := p
  show ∑ a : Fin n, ∑ b : Fin n, ∑ a' : Fin n, ∑ b' : Fin n,
      (if i = a ∧ a' = b then (1 : k) else 0) * (if j = b ∧ b' = a then (1 : k) else 0) * T (a', b')
        = T (j, i)
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · rw [Fintype.sum_eq_single j]
      · rw [Fintype.sum_eq_single i]
        · simp
        · intro b hb
          simp [hb, hb.symm]
      · intro a ha
        simp [ha, ha.symm]
    · intro b hb
      simp [hb, hb.symm]
  · intro a ha
    simp [ha, ha.symm]

theorem sl_eq (n : ℕ) (k : Type) [Field k] :
    slSplitCasimir n k = fun T p => T (p.2, p.1) - (n : k)⁻¹ * T p := by
  funext T p
  show glSplitCasimir n k T p - (n : k)⁻¹ * T p = T (p.2, p.1) - (n : k)⁻¹ * T p
  rw [gl_apply]

theorem yang_eq (n : ℕ) (k : Type) [Field k] (u : k) :
    yangR n k u = fun T p => T p + u⁻¹ * T (p.2, p.1) := by
  funext T p
  show T p + u⁻¹ * ((glSplitCasimir n k T p - (n : k)⁻¹ * T p) + (n : k)⁻¹ * T p)
    = T p + u⁻¹ * T (p.2, p.1)
  rw [gl_apply]
  ring

theorem yangPoly_eq (n : ℕ) (k : Type) [Field k] (u : k) :
    yangRPoly n k u = fun T p => u * T p + T (p.2, p.1) := by
  funext T p
  show (u + (n : k)⁻¹) * T p + (glSplitCasimir n k T p - (n : k)⁻¹ * T p)
    = u * T p + T (p.2, p.1)
  rw [gl_apply]
  ring

theorem classical_eq (n : ℕ) (k : Type) [Field k] (u : k) :
    classicalR n k u = fun T p => u⁻¹ * (T (p.2, p.1) - (n : k)⁻¹ * T p) := by
  funext T p
  show u⁻¹ * (glSplitCasimir n k T p - (n : k)⁻¹ * T p)
    = u⁻¹ * (T (p.2, p.1) - (n : k)⁻¹ * T p)
  rw [gl_apply]

theorem diag_apply (n : ℕ) (k : Type) [Field k] (X : Fin n → Fin n → k)
    (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X T p = ∑ a : Fin n, X p.1 a * T (a, p.2) + ∑ b : Fin n, X p.2 b * T (p.1, b) := by
  show (∑ a : Fin n, ∑ b : Fin n, X p.1 a * (if p.2 = b then (1 : k) else 0) * T (a, b)) +
      (∑ a : Fin n, ∑ b : Fin n, (if p.1 = a then (1 : k) else 0) * X p.2 b * T (a, b))
      = ∑ a : Fin n, X p.1 a * T (a, p.2) + ∑ b : Fin n, X p.2 b * T (p.1, b)
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_eq_single p.2]
    · simp
    · intro b hb
      simp [hb, hb.symm]
  · rw [Fintype.sum_eq_single p.1]
    · simp
    · intro a ha
      simp [ha, ha.symm]

theorem diag_swap (n : ℕ) (k : Type) [Field k] (X : Fin n → Fin n → k)
    (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X (fun q => T (q.2, q.1)) p = diagAct X T (p.2, p.1) := by
  rw [diag_apply, diag_apply]
  exact add_comm _ _

theorem diag_add (n : ℕ) (k : Type) [Field k] (X : Fin n → Fin n → k)
    (A B : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X (fun q => A q + B q) p = diagAct X A p + diagAct X B p := by
  rw [diag_apply, diag_apply, diag_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem diag_sub (n : ℕ) (k : Type) [Field k] (X : Fin n → Fin n → k)
    (A B : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X (fun q => A q - B q) p = diagAct X A p - diagAct X B p := by
  rw [diag_apply, diag_apply, diag_apply]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem diag_smul (n : ℕ) (k : Type) [Field k] (X : Fin n → Fin n → k) (c : k)
    (A : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X (fun q => c * A q) p = c * diagAct X A p := by
  rw [diag_apply, diag_apply, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun a _ => by first | ring | (simp only []; ring))

theorem quad_sum (n : ℕ) (k : Type) [Field k] (i j : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
      (if i = a ∧ l = b then (1 : k) else 0) * (if l = b ∧ j = a then (1 : k) else 0))
      = (n : k) * (if i = j then 1 else 0) := by
  have h1 : ∀ a b : Fin n, (∑ l : Fin n,
      (if i = a ∧ l = b then (1 : k) else 0) * (if l = b ∧ j = a then (1 : k) else 0))
      = if i = a ∧ j = a then 1 else 0 := by
    intro a b
    rw [Fintype.sum_eq_single b]
    · by_cases hia : i = a <;> by_cases hja : j = a <;> simp [hia, hja]
    · intro l hl
      simp [hl]
  simp only [h1]
  rw [Fintype.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro a ha
    simp [ha, ha.symm]

end Sol285860

open Sol285860

theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  refine ⟨?_, ?_⟩
  · intro n k _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext T p
      exact gl_apply n k T p
    · funext T p
      show glSplitCasimir n k T p - (n : k)⁻¹ * T p = T (p.2, p.1) - (n : k)⁻¹ * T p
      rw [gl_apply]
    · intro hn i j
      show (∑ a : Fin n, ∑ b : Fin n, ∑ l : Fin n,
        (if i = a ∧ l = b then (1 : k) else 0) * (if l = b ∧ j = a then (1 : k) else 0))
        - (n : k)⁻¹ * (if i = j then 1 else 0)
        = ((n : k) * (n : k) - 1) * (n : k)⁻¹ * (if i = j then 1 else 0)
      rw [quad_sum]
      have h3 : (n : k) * (n : k)⁻¹ = 1 := mul_inv_cancel₀ hn
      linear_combination (-((n : k) * (if i = j then (1 : k) else 0))) * h3
    · intro X T p
      simp only [op2Comm, sl_eq]
      first
        | (rw [diag_sub, diag_smul, diag_swap]; ring)
        | (simp only [diag_sub, diag_smul, diag_swap]; ring)
        | simp [diag_sub, diag_smul, diag_swap]
    · intro u X T p
      simp only [op2Comm, yang_eq]
      first
        | (rw [diag_add, diag_smul, diag_swap]; ring)
        | (simp only [diag_add, diag_smul, diag_swap]; ring)
        | simp [diag_add, diag_smul, diag_swap]
    · intro u
      exact ⟨(yang_eq n k u).trans rfl, (yangPoly_eq n k u).trans rfl⟩
    · intro u v T p
      obtain ⟨a, b, c⟩ := p
      simp only [yangPoly_eq, embed12, embed13, embed23]
      ring
    · intro u v hu hv huv T p
      obtain ⟨a, b, c⟩ := p
      have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
      simp only [yang_eq, embed12, embed13, embed23]
      field_simp
      ring
    · intro u T p
      obtain ⟨a, b⟩ := p
      simp only [yang_eq, inv_neg]
      ring
    · intro T p
      obtain ⟨a, b, c⟩ := p
      constructor <;>
        (simp only [sl_eq, op3Comm, op3Add, embed12, embed13, embed23]; ring)
    · intro u v hu hv huv T p
      obtain ⟨a, b, c⟩ := p
      have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
      simp only [classical_eq, op3Comm, embed12, embed13, embed23]
      generalize (n : k)⁻¹ = d
      field_simp
      ring
  · intro k _ h2
    refine ⟨?_, ?_⟩
    · rw [sl_eq]
      funext T p
      obtain ⟨a, b⟩ := p
      fin_cases a <;> fin_cases b <;>
        simp [sl2ChevalleySplitCasimir, op2Add, op2Smul, tensorAct, sl2E, sl2F, sl2H, matUnit,
          Fin.sum_univ_two] <;>
        (try field_simp) <;> (try ring)
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2ChevalleyQuadCasimir, matMul, sl2E, sl2F, sl2H, matUnit, matId,
          Fin.sum_univ_two] <;>
        (try field_simp) <;> (try ring)
