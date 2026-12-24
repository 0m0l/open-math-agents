import OMAStatements.S_mo_98104
import Mathlib

namespace OMA_Helpers

theorem key {S : Type} [Ring S] (p n t s : S) (pp : p * p = p) (np : n * p = p * n)
    (tp : t * p = p * t) (tn : t * n = n * t) (sp : s * p = p * s) (sn : s * n = n * s)
    (ts : t * s = 1) :
    1 + (p + n) * (t - 1) =
      (1 - p + p * t) * (((1 - (1 - p) * n) + (1 - p) * n * t) * ((1 + p * n) - p * n * s)) := by
  have pp' : ∀ x, p * (p * x) = p * x := fun x => by rw [← mul_assoc, pp]
  have np' : ∀ x, n * (p * x) = p * (n * x) := fun x => by rw [← mul_assoc, np, mul_assoc]
  have tp' : ∀ x, t * (p * x) = p * (t * x) := fun x => by rw [← mul_assoc, tp, mul_assoc]
  have tn' : ∀ x, t * (n * x) = n * (t * x) := fun x => by rw [← mul_assoc, tn, mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul,
    pp, pp', np, np', tp, tp', tn, tn', sp, sn, ts]
  abel

theorem unit {S : Type} [Ring S] (p t s : S) (pp : p * p = p)
    (tp : t * p = p * t) (sp : s * p = p * s) (ts : t * s = 1) (st : s * t = 1) :
    IsUnit (1 - p + p * t) := by
  have pp' : ∀ x, p * (p * x) = p * x := fun x => by rw [← mul_assoc, pp]
  have tp' : ∀ x, t * (p * x) = p * (t * x) := fun x => by rw [← mul_assoc, tp, mul_assoc]
  have sp' : ∀ x, s * (p * x) = p * (s * x) := fun x => by rw [← mul_assoc, sp, mul_assoc]
  refine ⟨⟨1 - p + p * t, 1 - p + p * s, ?_, ?_⟩, rfl⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul,
      pp, pp', tp, tp', sp, sp', ts, st]
    abel

theorem shuffle {S : Type} [Ring S] (a x y z w : S) (h : x * z = z * x) :
    a * ((y * z) * (x * w)) = a * (y * x) * z * w := by
  have h' : x * (z * w) = z * (x * w) := by rw [← mul_assoc, h, mul_assoc]
  simp only [mul_assoc, h']

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_98104.main := by
  intro R S _ _ f t P N hP hPN hN ht
  have hQN : Commute (1 - P) N := (Commute.one_left N).sub_left hPN
  have n1 : IsNilpotent (P * N) := hPN.isNilpotent_mul_left hN
  have n2 : IsNilpotent ((1 - P) * N) := hQN.isNilpotent_mul_left hN
  obtain ⟨u₁, h₁⟩ := n1.isUnit_one_add
  obtain ⟨u₂, h₂⟩ := n2.isUnit_one_sub
  have c1 : Commute (u₁ : R) (P * N) := by
    rw [h₁]; exact (Commute.one_left _).add_left (Commute.refl _)
  have c2 : Commute (u₂ : R) ((1 - P) * N) := by
    rw [h₂]; exact (Commute.one_left _).sub_left (Commute.refl _)
  have hs : ∀ r : R, Commute ((t⁻¹ : Sˣ) : S) (f r) := fun r => (ht r).units_inv_left
  have pp : f P * f P = f P := by rw [← map_mul, hP]
  have np : f N * f P = f P * f N := by rw [← map_mul, ← map_mul, hPN.eq]
  have c12 : Commute (u₁ : R) (u₂ : R) := by
    have a : Commute (P * N) ((1 - P) * N) := by
      have b : Commute P (1 - P) := (Commute.one_right P).sub_right (Commute.refl P)
      exact (b.mul_right hPN).mul_left (hQN.symm.mul_right (Commute.refl N))
    rw [h₁, h₂]
    exact (Commute.one_left _).add_left ((Commute.one_right _).sub_right a)
  refine ⟨u₁, u₂, h₁, h₂, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact c2.units_inv_left.isNilpotent_mul_left n2
  · rw [mul_assoc]
    exact (c1.units_inv_left.isNilpotent_mul_left n1).neg
  · exact OMA_Helpers.unit (f P) t ((t⁻¹ : Sˣ) : S) pp (ht P) (hs P) (by simp) (by simp)
  · have e2 : f (u₂ : R) * (1 + f (((u₂⁻¹ : Rˣ) : R) * (1 - P) * N) * (t : S)) =
        (1 - (1 - f P) * f N) + (1 - f P) * f N * t := by
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_assoc _ (1 - P) N,
        Units.mul_inv_cancel_left, h₂]
      simp
    have e1 : f (u₁ : R) * (1 - f (((u₁⁻¹ : Rˣ) : R) * P * N) * ((t⁻¹ : Sˣ) : S)) =
        (1 + f P * f N) - f P * f N * ((t⁻¹ : Sˣ) : S) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_assoc _ P N,
        Units.mul_inv_cancel_left, h₁]
      simp
    have c : Commute (f (u₁ : R)) (1 + f (((u₂⁻¹ : Rˣ) : R) * (1 - P) * N) * (t : S)) := by
      have d : Commute (u₁ : R) ((1 - P) * N) := by
        have : (1 - P) * N = 1 - (u₂ : R) := by rw [h₂]; abel
        rw [this]
        exact (Commute.one_right _).sub_right c12
      refine (Commute.one_right _).add_right (Commute.mul_right ?_ (ht _).symm)
      rw [mul_assoc]
      exact (c12.units_inv_right.mul_right d).map f
    rw [map_add, OMA_Helpers.key (f P) (f N) t ((t⁻¹ : Sˣ) : S) pp np (ht P) (ht N) (hs P) (hs N)
      (by simp), ← e1, ← e2, c12.eq, map_mul f (u₂ : R) (u₁ : R)]
    exact OMA_Helpers.shuffle _ _ _ _ _ c.eq
