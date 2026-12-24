import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Trace comparison on the subgroup cut out by square classes

For two-dimensional representations the identity
tr(A) tr(B) = tr(AB) + det(B) tr(AB⁻¹) converts products indexed by
square relations into ordinary traces on the square-class subgroup.
-/

open Matrix
open scoped MatrixGroups
namespace SquareRelations

lemma pair {K : Type} [CommRing K] (A B : GL (Fin 2) K) :
    A.val.trace * B.val.trace =
      (A * B).val.trace + B.val.det * (A * B⁻¹).val.trace := by
  have adj : B.val.adjugate = B.val.det • (B⁻¹).val := by
    calc
      _ = B.val.adjugate * (B.val * (B⁻¹).val) := by rw [show B.val * (B⁻¹).val = 1 from B.val_inv, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, ← smul_eq_mul (B.val.det) ((A.val * (B⁻¹).val).trace),
      ← Matrix.trace_smul, ← mul_smul_comm, ← adj]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.adjugate_fin_two]
  simp
  ring

lemma compare {G K R I : Type} [Group G] [CommRing K] [CommMonoid R]
    (ρ τ : G →* GL (Fin 2) K) (q : G →* R) (g : I → G)
    (hd : ∀ i, (ρ (g i)).val.det = (τ (g i)).val.det)
    (ht : ∀ x, IsSquare (q x) → (ρ x).val.trace = (τ x).val.trace)
    (l : List I) (hl : IsSquare (l.map (fun i => q (g i))).prod) :
    (l.map (fun i => (ρ (g i)).val.trace)).prod =
      (l.map (fun i => (τ (g i)).val.trace)).prod := by
  let tag := fun i => q (g i)
  let a := fun i => (ρ (g i)).val.trace
  let b := fun i => (τ (g i)).val.trace
  have aux (s : List I) (x : G) (h : IsSquare (q x * (s.map tag).prod)) :
      (ρ x).val.trace * (s.map a).prod = (τ x).val.trace * (s.map b).prod := by
    induction s generalizing x with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one] at h ⊢
      exact ht x h
    | cons i s ih =>
      simp only [List.map_cons, List.prod_cons, tag] at h
      have h₁ : IsSquare (q (x * g i) * (s.map tag).prod) := by
        rw [map_mul, mul_assoc]
        exact h
      have h₂ : IsSquare (q (x * (g i)⁻¹) * (s.map tag).prod) := by
        have hs : IsSquare (q ((g i)⁻¹) * q ((g i)⁻¹)) := ⟨_,rfl⟩
        have he : (q ((g i)⁻¹) * q ((g i)⁻¹)) * (q (x * g i) * (s.map tag).prod) =
            q (x * (g i)⁻¹) * (s.map tag).prod := by
          rw [map_mul, map_mul, show
            (q ((g i)⁻¹) * q ((g i)⁻¹)) * (q x * q (g i) * (s.map tag).prod) =
            q x * q ((g i)⁻¹) * (s.map tag).prod * (q ((g i)⁻¹) * q (g i)) by ac_rfl,
            ← map_mul q ((g i)⁻¹) (g i), inv_mul_cancel, map_one, mul_one]
        exact he ▸ hs.mul h₁
      have u := ih (x * g i) h₁
      have v := ih (x * (g i)⁻¹) h₂
      simp only [map_mul, map_inv] at u v
      simp only [List.map_cons, List.prod_cons]
      change (ρ x).val.trace * ((ρ (g i)).val.trace * _) =
        (τ x).val.trace * ((τ (g i)).val.trace * _)
      rw [← mul_assoc, ← mul_assoc, pair, pair, add_mul, add_mul, u, hd,
        mul_assoc, mul_assoc, v]
  have all (s : List I) (hs : IsSquare (s.map tag).prod) :
      (s.map a).prod = (s.map b).prod := by
    cases s with
    | nil => rfl
    | cons i t =>
      simp only [List.map_cons, List.prod_cons] at hs ⊢
      exact aux t (g i) hs
  exact all l hl

end SquareRelations

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro G I hG ℓ m ρ τ q g hd ht l hl
  exact SquareRelations.compare ρ τ q g hd ht l hl
