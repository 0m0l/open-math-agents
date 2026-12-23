import OMAStatements.S_mo_455401
import Mathlib

namespace OMA455401

open LaurentPolynomial

noncomputable abbrev S : Subalgebra ℂ ℂ[T;T⁻¹] := Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])}

theorem s_mem : (T 1 + T (-1) : ℂ[T;T⁻¹]) ∈ S := Algebra.subset_adjoin rfl

theorem sym_nat : ∀ n : ℕ, (T n + T (-n) : ℂ[T;T⁻¹]) ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      simp only [Nat.cast_zero, neg_zero, T_zero]
      exact S.add_mem S.one_mem S.one_mem
    | 1, _ => simpa using s_mem
    | k + 2, ih =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have key : (T ((k + 2 : ℕ) : ℤ) + T (-((k + 2 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) =
          (T ((k + 1 : ℕ) : ℤ) + T (-((k + 1 : ℕ) : ℤ))) * (T 1 + T (-1)) -
            (T (k : ℤ) + T (-(k : ℤ))) := by
        simp only [add_mul, mul_add, ← T_add]
        push_cast
        ring_nf
      rw [key]
      exact S.sub_mem (S.mul_mem h1 s_mem) h0

theorem sym_int (n : ℤ) : (T n + T (-n) : ℂ[T;T⁻¹]) ∈ S := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]; exact sym_nat _
  · rw [h, neg_neg, add_comm]; exact sym_nat _

theorem plus_inv (f : ℂ[T;T⁻¹]) : f + invert f ∈ S := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have : p + q + invert (p + q) = (p + invert p) + (q + invert q) := by
      rw [map_add]; ring
    rw [this]
    exact S.add_mem hp hq
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, ← mul_add]
    exact S.mul_mem (S.algebraMap_mem a) (sym_int n)

end OMA455401

open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_455401.main := by
  ext f
  constructor
  · intro hf
    have h := OMA455401.plus_inv f
    rw [show invert f = f from hf] at h
    have : f = (1 / 2 : ℂ) • (f + f) := by
      rw [← two_smul ℂ f, smul_smul]; norm_num
    show f ∈ OMA455401.S
    rw [this]
    exact OMA455401.S.smul_mem h _
  · intro hf
    have hle : OMA455401.S ≤ AlgHom.equalizer (invert : ℂ[T;T⁻¹] ≃ₐ[ℂ] ℂ[T;T⁻¹]).toAlgHom
        (AlgHom.id ℂ ℂ[T;T⁻¹]) := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show invert _ = _
      simp only [map_add, invert_T, neg_neg, AlgHom.id_apply]
      ring
    exact hle hf
