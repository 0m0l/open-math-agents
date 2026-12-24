import OMAStatements.S_mo_75518
import Mathlib
namespace OMA_H_O
open OMA.S_mo_75518
theorem key {K G V : Type} [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hc : (Fintype.card G : K) ≠ 0) (r : G →* Module.End K V)
    (T : Module.End K V) (ht : ∀ x ∈ fixed r, T x ∈ fixed r) :
    LinearMap.trace K _ (T.restrict ht) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, LinearMap.trace K V (T * r g) := by
  let P : Module.End K V := (Fintype.card G : K)⁻¹ • ∑ g : G, r g
  have hPa : ∀ x, P x = (Fintype.card G : K)⁻¹ • ∑ g : G, r g x := by
    intro x
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
  have hP : ∀ x, P x ∈ fixed r := by
    intro x g
    rw [hPa, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro h
    rw [Equiv.coe_mulLeft, map_mul]
    rfl
  have hfix : ∀ x ∈ fixed r, P x = x := by
    intro x hx
    have h2 : ∑ g : G, r g x = ∑ g : G, x := Finset.sum_congr rfl (fun g _ => hx g)
    rw [hPa, h2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  let P' : V →ₗ[K] fixed r := P.codRestrict (fixed r) hP
  have h1 : T.restrict ht = P' ∘ₗ (T ∘ₗ (fixed r).subtype) := by
    ext x
    exact (hfix _ (ht x x.2)).symm
  have h3 : (T ∘ₗ (fixed r).subtype) ∘ₗ P' = T * P := by
    ext x
    rfl
  rw [h1, LinearMap.trace_comp_comm', h3]
  simp only [P, mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_75518.main := by
  intro K G E O _ _ _ _ _ _ _ _ _ hc r s T U ht hu
  rw [OMA_H_O.key hc r T ht, OMA_H_O.key hc s U hu, Finset.sum_sub_distrib, mul_sub]
