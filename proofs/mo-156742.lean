import OMAStatements.S_mo_156742
import Mathlib

-- Credit: @pankajarm

namespace OMA.X156
open Polynomial

noncomputable def S3 : Subalgebra (ZMod 3) (Polynomial (ZMod 3)) where
  carrier := {q | q.coeff 1 = 0 ∧ q.coeff 2 = 0 ∧ q.coeff 5 = 0}
  mul_mem' := by
    rintro a b ⟨a1, a2, a5⟩ ⟨b1, b2, b5⟩
    simp only [Set.mem_setOf_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp [a1, a2, a5, b1, b2, b5]
  add_mem' := by
    rintro a b ⟨a1, a2, a5⟩ ⟨b1, b2, b5⟩
    simp [a1, a2, a5, b1, b2, b5]
  algebraMap_mem' := by
    intro r
    simp

noncomputable abbrev A3 : Subalgebra (ZMod 3) (Polynomial (ZMod 3)) :=
  Algebra.adjoin (ZMod 3) {X ^ 3, X ^ 4}

theorem A3_le : A3 ≤ S3 := by
  rw [Algebra.adjoin_le_iff]
  intro q hq
  rcases hq with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X_pow]

noncomputable def t : A3 := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩
noncomputable def s : A3 := ⟨X ^ 4, Algebra.subset_adjoin (by simp)⟩

theorem rel : s ^ 3 = t ^ 4 := by
  apply Subtype.ext
  simp [s, t, ← pow_mul]

theorem answer : type_of% @OMA.S_mo_156742.main := by
  refine ⟨3, Nat.prime_three, A3, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact Algebra.FiniteType.adjoin_of_finite (by simp)
  refine ⟨t ^ 5, ?_, ?_⟩
  · have h3 : (t ^ 3) • KaehlerDifferential.D (ZMod 3) A3 t = 0 := by
      have e1 := (KaehlerDifferential.D (ZMod 3) A3).leibniz_pow t 4
      have e2 := (KaehlerDifferential.D (ZMod 3) A3).leibniz_pow s 3
      rw [rel] at e2
      rw [e2] at e1
      have h30 : (3 : ℕ) • (s ^ 2 • KaehlerDifferential.D (ZMod 3) A3 s) = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
        have : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [this, zero_smul]
      have h4 : (4 : ℕ) • (t ^ 3 • KaehlerDifferential.D (ZMod 3) A3 t)
          = t ^ 3 • KaehlerDifferential.D (ZMod 3) A3 t := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3)]
        have : ((4 : ℕ) : ZMod 3) = 1 := by decide
        rw [this, one_smul]
      simp only [Nat.add_one_sub_one] at e1 h4 h30
      rw [← h4, ← e1]
      simpa using h30
    rw [(KaehlerDifferential.D (ZMod 3) A3).leibniz_pow t 5]
    simp only [Nat.add_one_sub_one]
    have : t ^ 4 = t * t ^ 3 := by ring
    rw [this, mul_smul, h3]
    erw [smul_zero]
  · intro g hg
    have hS : (g : Polynomial (ZMod 3)) ∈ S3 := A3_le g.2
    have h1 : (g : Polynomial (ZMod 3)) ^ 3 = X ^ 15 := by
      have := congrArg Subtype.val hg
      simpa [t, ← pow_mul] using this
    rw [← ZMod.expand_card] at h1
    have h2 := congrArg (fun q => Polynomial.coeff q 15) h1
    simp only [coeff_expand (by norm_num : 0 < 3), coeff_X_pow] at h2
    norm_num at h2
    exact absurd hS.2.2 (by rw [h2]; norm_num)

end OMA.X156

theorem OMA.solution : type_of% @OMA.S_mo_156742.main := OMA.X156.answer
