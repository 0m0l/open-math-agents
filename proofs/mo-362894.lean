import OMAStatements.S_mo_362894
import Mathlib

namespace OMA_H_S
open Polynomial OMA.S_mo_362894

noncomputable def M (f : ℂ[X]) : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ f

lemma M_mem (f : ℂ[X]) : M f ∈ Dop := by
  have hx : xOp ∈ Dop := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h : aeval xOp f = M f := by
    have h1 : xOp = Algebra.lmul ℂ ℂ[X] X := rfl
    rw [h1, aeval_algHom_apply, aeval_X_left_apply]
    rfl
  rw [← h]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton ℂ xOp)

lemma key (P : Module.End ℂ ℂ[X]) (hP : P ∈ Dop) :
    ∀ g, ∃ R ∈ Dop, P * M g = M (P g) + R * dOp := by
  unfold Dop at hP
  induction hP using Algebra.adjoin_induction with
  | mem a ha =>
    intro g
    rcases ha with rfl | ha
    · refine ⟨0, zero_mem _, LinearMap.ext fun h => ?_⟩
      simp [M, xOp, mul_assoc]
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      refine ⟨M g, M_mem g, LinearMap.ext fun h => ?_⟩
      simp [M, dOp, derivative_mul]
  | algebraMap r =>
    intro g
    refine ⟨0, zero_mem _, LinearMap.ext fun h => ?_⟩
    simp [M, Module.algebraMap_end_apply]
  | add a b _ _ iha ihb =>
    intro g
    obtain ⟨R, hR, e⟩ := iha g
    obtain ⟨S, hS, e'⟩ := ihb g
    refine ⟨R + S, add_mem hR hS, ?_⟩
    have : M ((a + b) g) = M (a g) + M (b g) := by
      refine LinearMap.ext fun h => ?_
      simp [M, add_mul]
    rw [add_mul, e, e', this, add_mul]
    abel
  | mul a b ha _ iha ihb =>
    intro g
    obtain ⟨S, hS, e'⟩ := ihb g
    obtain ⟨R, hR, e⟩ := iha (b g)
    refine ⟨R + a * S, add_mem hR (mul_mem ha hS), ?_⟩
    rw [mul_assoc, e', mul_add, e, Module.End.mul_apply, add_mul, mul_assoc, add_assoc]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_362894.main := by
  open Polynomial OMA.S_mo_362894 OMA_H_S in
  refine ⟨fun f => ⟨M f, M_mem f, by simp [M]⟩, fun P hP => ⟨fun h => ?_, ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨R, hR, e⟩ := OMA_H_S.key P hP 1
    have h1 : OMA_H_S.M 1 = 1 := by
      refine LinearMap.ext fun h => ?_
      simp [OMA_H_S.M]
    have h0 : OMA_H_S.M 0 = 0 := by
      refine LinearMap.ext fun h => ?_
      simp [OMA_H_S.M]
    rw [h1, mul_one, h, h0, zero_add] at e
    exact ⟨R, hR, e⟩
  · rintro ⟨Q, _, rfl⟩
    simp [OMA.S_mo_362894.dOp]
  · refine LinearMap.ext fun f => ?_
    rw [LinearMap.zero_apply]
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, add_zero]
    | monomial n a =>
      have : OMA.S_mo_362894.dOp (Polynomial.monomial (n+1) (a / (n+1))) = Polynomial.monomial n a := by
        have hn : (n:ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
        simp [OMA.S_mo_362894.dOp, Polynomial.derivative_monomial, div_mul_cancel₀ _ hn]
      rw [← this, ← Module.End.mul_apply, hQ, LinearMap.zero_apply]
