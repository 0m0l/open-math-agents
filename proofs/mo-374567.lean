import OMAStatements.S_mo_374567
open OMA.S_mo_374567 CliffordAlgebra
theorem OMA.solution : type_of% @OMA.S_mo_374567.main := by
  have W {d n : ℕ} (v : Fin (n + 1) → Coordinates d) : cliffWord d v = ι (cliffForm d) (v 0) * cliffWord d (fun i => v i.succ) := by
    simp [cliffWord, List.ofFn_succ]
  have S (d : ℕ) (v : Coordinates d) (x : CliffordAlgebra (cliffForm d)) : scalarPart d (ι (cliffForm d) v * x) = -scalarPart d (contractLeft (euclidDot d v) x) := by
    simp [scalarPart, changeForm_ι_mul, exteriorAugment, changeForm_contractLeft]
  have C (d : ℕ) (D : Module.Dual ℝ (Coordinates d)) (n : ℕ) (v : Fin (n + 1) → Coordinates d) : contractLeft D (cliffWord d v) = ∑ j : Fin (n + 1), ((-1 : ℝ) ^ j.val * D (v j)) • cliffWord d (fun i => v (j.succAbove i)) := by
    induction n with
    | zero => rw [W, contractLeft_ι_mul]; simp [cliffWord]
    | succ n ih =>
      rw [Fin.sum_univ_succ, W, contractLeft_ι_mul, ih, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      · simp
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [W (fun i => v (j.succ.succAbove i)), mul_smul_comm, ← neg_smul, Fin.val_succ, pow_succ]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      congr 1; ring
  intro d k v
  induction k using Nat.twoStepInduction with
  | zero => simp [cliffWord, scalarPart, signedPfaffian]
  | one => simp only [W, S, signedPfaffian]; simp [cliffWord]
  | more n ih _ =>
    rw [W, S, C, map_sum, ← Finset.sum_neg_distrib, signedPfaffian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (skewGram d v).submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove) = skewGram d (fun i => v (j.succAbove i).succ) by ext; simp [skewGram, Fin.succAbove_lt_succAbove_iff], ← ih]
    simp [skewGram, show (0 : Fin (n + 2)) < j.succ from Nat.succ_pos _]
