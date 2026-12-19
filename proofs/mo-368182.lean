import OMAStatements.S_mo_368182
import Mathlib

theorem OMA.S_mo_368182_term {R : Type} [CommSemiring R] {d : ℕ} (o : Option (Fin d))
    (u v : Fin d → R) :
    Option.elim o 1 (fun k => u k * v k) =
      (∏ k, u k ^ (if o = some k then 1 else 0)) * ∏ k, v k ^ (if o = some k then 1 else 0) := by
  cases o with
  | none => simp
  | some k0 => simp [pow_ite]

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  classical
  set G : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ) → R := fun e =>
    (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk) with hG
  have hA : (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ c : Fin m × Fin n → Option (Fin d), G (OMA.S_mo_368182.degrees c) := by
    have h1 : (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
        ∏ p : Fin m × Fin n, ∑ o : Option (Fin d), Option.elim o 1 (fun k => x p.1 k * y p.2 k) := by
      rw [Fintype.prod_prod_type]
      simp [Fintype.sum_option]
    rw [h1, Fintype.prod_sum]
    refine Fintype.sum_congr _ _ (fun c => ?_)
    rw [Finset.prod_congr rfl (fun p _ => OMA.S_mo_368182_term (c p) (x p.1) (y p.2)),
      Finset.prod_mul_distrib]
    simp only [hG, OMA.S_mo_368182.degrees]
    congr 1
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      dsimp only
      rw [Finset.prod_pow_eq_pow_sum, Finset.card_filter]
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      dsimp only
      rw [Finset.prod_pow_eq_pow_sum, Finset.card_filter]
  rw [hA, Finset.sum_comp]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [hG, nsmul_eq_mul, mul_assoc]
