import OMAStatements.S_arxiv_2408_06233
import Mathlib

open OMA.S_arxiv_2408_06233
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06233.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ m hm
    unfold beilinsonRank kRank
    by_cases hodd : m % 2 = 1
    · set j : ℕ := (m + 1) / 2
      rw [Finset.sum_eq_single j]
      · have hj1 : 2 * (j : ℤ) - (m : ℤ) = 1 := by omega
        have hj2 : (2 : ℤ) ≤ (j : ℤ) := by omega
        simp only [hj1, hj2, and_self, ↓reduceIte]
        by_cases h4 : m % 4 = 1
        · have hjodd : ¬ (j : ℤ) % 2 = 0 := by omega
          simp [h4, hjodd]
        · have h43 : m % 4 = 3 := by omega
          have hjeven : (j : ℤ) % 2 = 0 := by omega
          simp [h43, hjeven]
      · intro i _ hne
        have h1 : 2 * (i : ℤ) - (m : ℤ) ≠ 1 := by omega
        simp [h1]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · have h41 : m % 4 ≠ 1 := by omega
      have h43 : m % 4 ≠ 3 := by omega
      rw [if_neg h41, if_neg h43]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : 2 * (i : ℤ) - (m : ℤ) ≠ 1 := by omega
      simp [h1]
  · intro K _ _
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    convert h using 2 <;> exact Fintype.card_congr (Equiv.refl _)
  · intro K _ _
    let h : ℕ := Fintype.card (ClassGroup (NumberField.RingOfIntegers K))
    have hh_pos : 0 < h := Fintype.card_pos
    have hh_ne : (h : ℚ) ≠ 0 := by exact_mod_cast hh_pos.ne'
    have hkill : ∀ g : Additive (ClassGroup (NumberField.RingOfIntegers K)), h • g = 0 := by
      intro g
      change (Multiplicative.ofAdd g) ^ h = 1
      change g.toMul ^ Fintype.card (ClassGroup (NumberField.RingOfIntegers K)) = 1
      exact pow_card_eq_one
    have hzero : ∀ x : ℚ ⊗[ℤ] Additive (ClassGroup (NumberField.RingOfIntegers K)), x = 0 := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul q g =>
        calc q ⊗ₜ[ℤ] g
            = (q * (h : ℚ)⁻¹ * (h : ℚ)) ⊗ₜ[ℤ] g := by
                congr 1; field_simp [hh_ne]
          _ = ((h : ℤ) • (q * (h : ℚ)⁻¹)) ⊗ₜ[ℤ] g := by
                congr 1; simp [zsmul_eq_mul, mul_comm]
          _ = (q * (h : ℚ)⁻¹) ⊗ₜ[ℤ] ((h : ℤ) • g) := TensorProduct.smul_tmul _ _ _
          _ = (q * (h : ℚ)⁻¹) ⊗ₜ[ℤ] (h • g) := by simp [natCast_zsmul]
          _ = (q * (h : ℚ)⁻¹) ⊗ₜ[ℤ] 0 := by rw [hkill g]
          _ = 0 := TensorProduct.tmul_zero _ _
      | add x y ihx ihy => rw [ihx, ihy, add_zero]
    exact ⟨fun a b => by rw [hzero a, hzero b]⟩
  · intro kO kK rF _ _ _ _ _ _ f d ι hvan hex1 hex2
    have hinj : ∀ n : ℕ, 1 ≤ n → Function.Injective (f n) := by
      intro n hn
      rw [injective_iff_map_eq_zero]
      intro x hx
      rcases (hex1 n x).mp hx with ⟨y, rfl⟩
      haveI := hvan n hn
      rw [Subsingleton.elim y 0, map_zero]
    refine ⟨hinj 1 (le_refl 1), fun n hn => ⟨hinj n (by omega), fun z => ?_⟩⟩
    haveI := hvan (n - 1) (by omega)
    have hz : d n z = 0 := Subsingleton.elim _ _
    exact (hex2 n (by omega) z).mp hz
