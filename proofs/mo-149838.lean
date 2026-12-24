import OMAStatements.S_mo_149838
import Mathlib

-- The gradient of Σ X_i^5 + 5 Π X_i vanishes only at 0: x_i^5 = -P for P = Π x_i, so
-- P^5 = Π x_i^5 = (-P)^5 = -P^5, P = 0, and then every x_i = 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149838.main) := by
  rintro ⟨x, hx0, -, hd⟩
  set P := ∏ i, x i with hP
  have h5 : ∀ i, x i ^ 5 = -P := by
    intro i
    have hm : x i * ∏ j ∈ Finset.univ.erase i, x j = P :=
      Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
    linear_combination (x i / 5) * hd i - hm
  have hP5 : P ^ 5 = (-P) ^ 5 := by
    calc P ^ 5 = ∏ i, x i ^ 5 := by rw [hP, Finset.prod_pow]
      _ = ∏ _i : Fin 5, (-P) := Finset.prod_congr rfl fun i _ => h5 i
      _ = (-P) ^ 5 := by simp
  have hP0 : P = 0 := by
    have : P ^ 5 = 0 := by linear_combination hP5 / 2
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  apply hx0
  funext i
  have : x i ^ 5 = 0 := by rw [h5 i, hP0, neg_zero]
  exact pow_eq_zero_iff (by norm_num) |>.mp this
