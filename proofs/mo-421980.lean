import OMAStatements.S_mo_421980

open OMA.S_mo_421980

theorem OMA.solution : type_of% @OMA.S_mo_421980.main := by
  intro R _ _
  have flipMul (p q : R) (hp : IsProj p) (hq : IsProj q) :
      p * q = p ↔ q * p = p := by
    constructor <;> intro h <;>
      simpa only [star_mul, hp.2, hq.2] using congrArg star h
  refine ⟨flipMul, fun p hp => hp.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq hpq hqp
    exact ((flipMul p q hp hq).mp hpq).symm.trans hqp
  · intro p q r hpq hqr
    unfold projLe at *
    calc
      p * r = (p * q) * r := by rw [hpq]
      _ = p := by rw [mul_assoc, hqr, hpq]
  · simp [IsProj, projLe]
  · intro p hp
    refine ⟨⟨?_, ?_⟩, sub_sub_cancel 1 p⟩
    · rw [mul_sub, mul_one, sub_mul, one_mul, hp.1, sub_self, sub_zero]
    · rw [star_sub, star_one, hp.2]
  · intro p q hp hq hpq
    have h := (flipMul p q hp hq).mp hpq
    unfold projLe
    rw [mul_sub, mul_one, sub_mul, one_mul, h, sub_self, sub_zero]
  · intro p q hp hq hpq
    have hqp : q * p = 0 := by
      simpa only [star_mul, hp.2, hq.2, star_zero] using congrArg star hpq
    refine ⟨hqp, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [add_mul, mul_add, hp.1, hq.1, hpq, hqp, add_zero, zero_add]
    · rw [star_add, hp.2, hq.2]
    · exact show p * (p + q) = p by rw [mul_add, hp.1, hpq, add_zero]
    · exact show q * (p + q) = q by rw [mul_add, hqp, hq.1, zero_add]
    · intro r _ hpr hqr
      unfold projLe at hpr hqr ⊢
      rw [add_mul, hpr, hqr]
