import OMAStatements.S_mo_90473

namespace OMA.P90473

open OMA.S_mo_90473

private theorem phase_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a+b).val = (-1 : ℝ)^a.val * (-1 : ℝ)^b.val := by
  rw [ZMod.val_add, ← pow_add]
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  interval_cases a.val <;> interval_cases b.val <;> norm_num

private noncomputable def phase {n : ℕ} (y : Fin n → ZMod 2) :
    AddChar (Fin n → ZMod 2) ℝ where
  toFun x := (-1 : ℝ) ^ (ip x y).val
  map_zero_eq_one' := by simp [ip]
  map_add_eq_mul' x z := by simp [ip, add_mul, Finset.sum_add_distrib, phase_add]

private theorem orth {n : ℕ} (y z : Fin n → ZMod 2) :
    ∑ x, phase y x * phase z x = if y = z then (2 : ℝ)^n else 0 := by
  classical
  split_ifs with h
  · subst z
    change ∑ x, (-1 : ℝ)^(ip x y).val * (-1 : ℝ)^(ip x y).val = _
    simp [← pow_add, ← two_mul, pow_mul]
  · change ∑ x, (phase y * phase z) x = 0
    apply AddChar.sum_eq_zero_of_ne_one
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    intro eq
    have e := DFunLike.congr_fun eq (Pi.single i 1)
    have he : (-1 : ℝ)^(y i).val * (-1 : ℝ)^(z i).val = 1 := by
      simpa [AddChar.mul_apply, phase, ip, Pi.single_apply, ite_mul] using e
    have impossible (a b : ZMod 2) (hab : a ≠ b) :
        (-1 : ℝ)^a.val * (-1 : ℝ)^b.val ≠ 1 := by
      have cases₂ : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;>
        norm_num [show (1 : ZMod 2).val = 1 by rfl] at *
    exact impossible _ _ hi he

theorem OMA_solution_bound {n : ℕ} (A B : Finset (Fin n → ZMod 2)) :
    (∑ x ∈ A, ∑ y ∈ B, phase y x)^2 ≤ (A.card : ℝ) * B.card * 2^n := by
  classical
  calc
    _ ≤ (A.card : ℝ) * ∑ x ∈ A, (∑ y ∈ B, phase y x)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℝ) * ∑ x, (∑ y ∈ B, phase y x)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun _ _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := B), orth]
      simp [mul_assoc]

end OMA.P90473

open OMA.P90473 in
theorem OMA.solution : type_of% @OMA.S_mo_90473.main := by
  intro n ε he A B h
  have hm := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2^n/ε^2) h
  rw [div_le_iff₀ (sq_pos_of_pos he)] at h
  unfold OMA.S_mo_90473.bias
  rw [div_le_iff₀ hm]
  have hsq := OMA_solution_bound A B
  change (∑ x ∈ A, ∑ y ∈ B, (-1 : ℝ) ^ (OMA.S_mo_90473.ip x y).val)^2 ≤ _ at hsq
  nlinarith [mul_le_mul_of_nonneg_left h hm.le, mul_pos he hm]
