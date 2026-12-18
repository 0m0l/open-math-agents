import OMAStatements.S_mo_22949
import Mathlib

namespace OMA.MO22949

open OMA.S_mo_22949

open OMA.S_mo_22949

theorem main' : 
    ∀ (k : Type) [Field k],
      (∀ (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k),
          X ∈ sl2 k → Ad g X ∈ sl2 k ∧ (Ad g X).det = X.det) ∧
      (∀ (g h : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k), Ad (g * h) X = Ad g (Ad h X)) ∧
      (∀ (g : GL (Fin 2) k) (c : k) (X Y : Matrix (Fin 2) (Fin 2) k),
          Ad g (c • X + Y) = c • Ad g X + Ad g Y) ∧
      (∀ g : GL (Fin 2) k,
          (∀ X ∈ sl2 k, Ad g X = X) ↔ g ∈ Subgroup.center (GL (Fin 2) k))
    := by
  intro k _
  have tr : ∀ X : Matrix (Fin 2) (Fin 2) k, X ∈ OMA.S_mo_22949.sl2 k ↔ X.trace = 0 := fun X => by
    unfold OMA.S_mo_22949.sl2
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply]
  refine ⟨fun g X hX => ⟨?_, ?_⟩, fun g h X => ?_, fun g c X Y => ?_,
    fun g => ⟨fun hg => ?_, fun hg X _ => ?_⟩⟩
  · rw [tr] at hX ⊢
    unfold OMA.S_mo_22949.Ad
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, hX]
  · unfold OMA.S_mo_22949.Ad
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one, one_mul]
  · unfold OMA.S_mo_22949.Ad
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
  · unfold OMA.S_mo_22949.Ad
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have comm : ∀ X : Matrix (Fin 2) (Fin 2) k, X.trace = 0 →
        (g : Matrix (Fin 2) (Fin 2) k) * X = X * (g : Matrix (Fin 2) (Fin 2) k) := by
      intro X hX
      have h1 := hg X ((tr X).mpr hX)
      unfold OMA.S_mo_22949.Ad at h1
      calc (g : Matrix (Fin 2) (Fin 2) k) * X
          = (g : Matrix (Fin 2) (Fin 2) k) * X *
              (((g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
                (g : Matrix (Fin 2) (Fin 2) k)) := by rw [Units.inv_mul, Matrix.mul_one]
        _ = X * (g : Matrix (Fin 2) (Fin 2) k) := by rw [← Matrix.mul_assoc, h1]
    obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := (g : Matrix (Fin 2) (Fin 2) k)) (fun i j hij =>
        (comm (Matrix.single i j (1 : k)) (Matrix.trace_single_eq_of_ne i j (1 : k) hij)).symm)
    rw [Subgroup.mem_center_iff]
    intro h
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← hr]
    exact ((Matrix.scalar_commute r (fun r' => Commute.all r r')
      (h : Matrix (Fin 2) (Fin 2) k)).eq).symm
  · have cm : Pairwise fun i j : Fin 2 =>
        Commute (Matrix.single i j (1 : k)) (g : Matrix (Fin 2) (Fin 2) k) := by
      intro i j hij
      have u := congrArg Units.val (Subgroup.mem_center_iff.mp hg
        ⟨Matrix.transvection i j (1 : k), Matrix.transvection i j (-1 : k),
          by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
            Matrix.transvection_zero],
          by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
            Matrix.transvection_zero]⟩)
      rw [Units.val_mul, Units.val_mul] at u
      change (1 + Matrix.single i j (1 : k)) * (g : Matrix (Fin 2) (Fin 2) k) =
        (g : Matrix (Fin 2) (Fin 2) k) * (1 + Matrix.single i j (1 : k)) at u
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj] at u
      exact u
    obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_single cm
    unfold OMA.S_mo_22949.Ad
    rw [← hr, (Matrix.scalar_commute r (fun r' => Commute.all r r') X).eq, Matrix.mul_assoc, hr,
      Units.mul_inv, Matrix.mul_one]

end OMA.MO22949

theorem OMA.solution : type_of% @OMA.S_mo_22949.main := by
  exact OMA.MO22949.main'
