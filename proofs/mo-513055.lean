import OMAStatements.S_mo_513055
import Mathlib.Algebra.Ring.Units

theorem OMA.solution : type_of% @OMA.S_mo_513055.main := by
  intro A _ u a ε hε2 huε huinvε haε
  let v : A := (u⁻¹ : Aˣ).val
  have huv : (u : A) * v = 1 := Units.mul_inv u
  have hvu : v * (u : A) = 1 := Units.inv_mul u
  have h1 : ((u : A) + a * ε) * (v - v * a * v * ε) = 1 := by
    rw [add_mul, mul_sub, mul_sub, huv]
    have ht1 : (u : A) * (v * a * v * ε) = a * v * ε := by
      calc (u : A) * (v * a * v * ε) = ((u : A) * v) * a * v * ε := by simp only [mul_assoc]
        _ = 1 * a * v * ε := by rw [huv]
        _ = a * v * ε := by rw [one_mul]
    have ht2 : a * ε * v = a * v * ε := by
      calc a * ε * v = a * (ε * v) := by rw [mul_assoc]
        _ = a * (v * ε) := by rw [← huinvε]
        _ = a * v * ε := by rw [mul_assoc]
    have ht3 : a * ε * (v * a * v * ε) = 0 := by
      calc a * ε * (v * a * v * ε) = a * (ε * v) * a * v * ε := by simp only [mul_assoc]
        _ = a * (v * ε) * a * v * ε := by rw [← huinvε]
        _ = a * v * (ε * a) * v * ε := by simp only [mul_assoc]
        _ = a * v * (a * ε) * v * ε := by rw [← haε]
        _ = a * v * a * (ε * v) * ε := by simp only [mul_assoc]
        _ = a * v * a * (v * ε) * ε := by rw [← huinvε]
        _ = a * v * a * v * (ε * ε) := by simp only [mul_assoc]
        _ = a * v * a * v * 0 := by rw [hε2]
        _ = 0 := mul_zero _
    rw [ht1, ht2, ht3, sub_zero, sub_add_cancel]
  have h2 : (v - v * a * v * ε) * ((u : A) + a * ε) = 1 := by
    rw [sub_mul, mul_add, mul_add, hvu]
    have ht1 : v * a * v * ε * (u : A) = v * a * ε := by
      calc v * a * v * ε * (u : A) = v * a * v * (ε * (u : A)) := by rw [mul_assoc]
        _ = v * a * v * ((u : A) * ε) := by rw [← huε]
        _ = v * a * (v * (u : A)) * ε := by simp only [mul_assoc]
        _ = v * a * 1 * ε := by rw [hvu]
        _ = v * a * ε := by rw [mul_one]
    have ht2 : v * a * v * ε * (a * ε) = 0 := by
      calc v * a * v * ε * (a * ε) = v * a * v * (ε * a) * ε := by simp only [mul_assoc]
        _ = v * a * v * (a * ε) * ε := by rw [← haε]
        _ = v * a * v * a * (ε * ε) := by simp only [mul_assoc]
        _ = v * a * v * a * 0 := by rw [hε2]
        _ = 0 := mul_zero _
    have ht3 : v * (a * ε) = v * a * ε := (mul_assoc v a ε).symm
    rw [ht1, ht2, ht3, add_zero, add_sub_cancel_right]
  have h3 : (1 + a * ε) * (1 - a * ε) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one]
    have ht : a * ε * (a * ε) = 0 := by
      calc a * ε * (a * ε) = a * (ε * a) * ε := by simp only [mul_assoc]
        _ = a * (a * ε) * ε := by rw [← haε]
        _ = a * a * (ε * ε) := by simp only [mul_assoc]
        _ = a * a * 0 := by rw [hε2]
        _ = 0 := mul_zero _
    rw [ht, sub_zero, one_mul, sub_add_cancel]
  have h4 : (1 - a * ε) * (1 + a * ε) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one]
    have ht : a * ε * (a * ε) = 0 := by
      calc a * ε * (a * ε) = a * (ε * a) * ε := by simp only [mul_assoc]
        _ = a * (a * ε) * ε := by rw [← haε]
        _ = a * a * (ε * ε) := by simp only [mul_assoc]
        _ = a * a * 0 := by rw [hε2]
        _ = 0 := mul_zero _
    rw [ht, add_zero, one_mul, add_sub_cancel_right]
  refine ⟨⟨h1, h2, ⟨⟨(u : A) + a * ε, v - v * a * v * ε, h1, h2⟩, rfl⟩⟩,
    ⟨h3, h4, ⟨⟨1 + a * ε, 1 - a * ε, h3, h4⟩, rfl⟩⟩⟩
