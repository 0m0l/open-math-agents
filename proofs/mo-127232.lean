import OMAStatements.S_mo_127232

-- Credit: @pankajarm

open OMA.S_mo_127232

namespace OMA.P_mo_127232

def pairing {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

theorem commutator_formula {n : ℕ} (a b : Heis n) :
    a * b * a⁻¹ * b⁻¹ =
      ⟨0, 0, ∑ i : Fin n, (a.x i * b.y i - a.y i * b.x i)⟩ := by
  let d : ℝ := ∑ i : Fin n, (a.x i * b.y i - a.y i * b.x i)
  let k : Heis n := ⟨0, 0, d⟩
  change a * b * a⁻¹ * b⁻¹ = k
  have hd : d = pairing a.x b.y - pairing b.x a.y := by
    unfold d pairing
    rw [Finset.sum_sub_distrib]
    simp only [mul_comm (a.y _) (b.x _)]
  have h : a * b = k * (b * a) := by
    change Heis.mk (a.x + b.x) (a.y + b.y) (a.z + b.z + pairing a.x b.y) =
      Heis.mk (0 + (b.x + a.x)) (0 + (b.y + a.y))
        (d + (b.z + a.z + pairing b.x a.y) + pairing 0 (b.y + a.y))
    have hz : pairing (0 : Fin n → ℝ) (b.y + a.y) = 0 := by simp [pairing]
    rw [zero_add, zero_add, hz, add_zero, hd]
    congr 1
    · exact add_comm _ _
    · exact add_comm _ _
    · ring
  rw [h, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right]

theorem central_of_zero {n : ℕ} (a b : Heis n) (hx : a.x = 0) (hy : a.y = 0) :
    a * b = b * a := by
  change Heis.mk (a.x + b.x) (a.y + b.y) (a.z + b.z + pairing a.x b.y) =
    Heis.mk (b.x + a.x) (b.y + a.y) (b.z + a.z + pairing b.x a.y)
  simp [hx, hy, pairing, add_comm]

theorem zero_of_central {n : ℕ} (a : Heis n) (h : ∀ b : Heis n, a * b = b * a) :
    a.x = 0 ∧ a.y = 0 := by
  have hp (b : Heis n) : pairing a.x b.y = pairing b.x a.y := by
    have hz := congrArg Heis.z (h b)
    change a.z + b.z + pairing a.x b.y = b.z + a.z + pairing b.x a.y at hz
    rw [add_comm b.z a.z] at hz
    exact add_left_cancel hz
  constructor
  · funext i
    let p : Fin n → ℝ := fun j => if j = i then 1 else 0
    simpa [pairing, p, mul_ite] using hp ⟨0, p, 0⟩
  · funext i
    let p : Fin n → ℝ := fun j => if j = i then 1 else 0
    simpa [pairing, p, ite_mul] using (hp ⟨p, 0, 0⟩).symm

end OMA.P_mo_127232

open OMA.P_mo_127232

theorem OMA.solution : type_of% @OMA.S_mo_127232.main := by
  intro n
  refine ⟨commutator_formula, ?_, ?_⟩
  · intro a
    exact ⟨zero_of_central a, fun ⟨hx, hy⟩ b => central_of_zero a b hx hy⟩
  · intro a b c
    rw [commutator_formula]
    exact central_of_zero _ c rfl rfl
