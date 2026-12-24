import OMAStatements.S_mo_14489
import Mathlib

namespace OMA.W2319

open OMA.S_mo_14489 in
theorem ymem (k : Type) [Field k] (m e : ℕ) (he : m ≤ e) (i : Fin 2) :
    (MvPolynomial.X i : Plane k) ^ e ∈ jetIdeal k m := by
  unfold jetIdeal
  apply Ideal.pow_le_pow_right he
  apply Ideal.pow_mem_pow
  apply Ideal.subset_span
  fin_cases i <;> simp

open OMA.S_mo_14489 in
theorem jet_eq (k : Type) [Field k] (m : ℕ) (a b : Plane k) (h : b ∈ jetIdeal k m) :
    jet k m (Ideal.span {a + b}) = jet k m (Ideal.span {a}) := by
  unfold jet
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr h, add_zero]

open OMA.S_mo_14489 in
theorem aux : type_of% @OMA.S_mo_14489.main := by
  refine ⟨fun k _ => ⟨?_, ?_⟩, ?_⟩
  · intro m
    refine ⟨m, fun n hn => jet_eq k m _ _ (ymem k m _ (by omega) 1)⟩
  · intro m
    refine ⟨m + 1, fun n hn => jet_eq k m _ _ (ymem k m _ (by omega) 1)⟩
  · intro k _ I J hIJ M _ _ L m
    obtain ⟨N, hN⟩ := hIJ m
    refine ⟨N, fun n hn => ?_⟩
    have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk (jetIdeal k m))) (hN n hn)
    unfold jet at h1
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h1
    unfold restrictRelations
    rw [sup_assoc, sup_assoc, ← Submodule.sup_smul, ← Submodule.sup_smul, h1]

end OMA.W2319

theorem OMA.solution : type_of% @OMA.S_mo_14489.main := OMA.W2319.aux
