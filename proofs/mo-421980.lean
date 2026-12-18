import OMAStatements.S_mo_421980

open OMA.S_mo_421980

theorem OMA.solution : type_of% @OMA.S_mo_421980.main := by
  intro R _ _
  have hcomm : ∀ p q : R, IsProj p → IsProj q → (p * q = p ↔ q * p = p) := by
    intro p q ⟨_, hsp⟩ ⟨_, hsq⟩
    constructor
    · intro h
      have hs := congrArg star h
      rwa [star_mul, hsp, hsq] at hs
    · intro h
      have hs := congrArg star h
      rwa [star_mul, hsp, hsq] at hs
  refine ⟨hcomm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ⟨hpp, _⟩
    exact hpp
  · intro p q hp hq hpq hqp
    have hqp' : q * p = p := (hcomm p q hp hq).mp hpq
    exact hqp'.symm.trans hqp
  · intro p q r hpq hqr
    change p * r = p
    calc
      p * r = (p * q) * r := by rw [hpq]
      _ = p * (q * r) := mul_assoc p q r
      _ = p * q := by rw [hqr]
      _ = p := hpq
  · refine ⟨⟨mul_zero 0, star_zero R⟩, ⟨mul_one 1, star_one R⟩, fun p _ => ⟨zero_mul p, mul_one p⟩⟩
  · intro p ⟨hpp, hsp⟩
    refine ⟨⟨?_, ?_⟩, sub_sub_cancel 1 p⟩
    · rw [mul_sub, mul_one, sub_mul, one_mul, hpp, sub_self, sub_zero]
    · rw [star_sub, star_one, hsp]
  · intro p q hp hq hpq
    change (1 - q) * (1 - p) = 1 - q
    have hqp : q * p = p := (hcomm p q hp hq).mp hpq
    rw [mul_sub, mul_one, sub_mul, one_mul, hqp, sub_self, sub_zero]
  · intro p q ⟨hpp, hsp⟩ ⟨hqq, hsq⟩ hpq
    have hqp : q * p = 0 := by
      have hs := congrArg star hpq
      rwa [star_mul, hsp, hsq, star_zero] at hs
    refine ⟨hqp, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · calc
        (p + q) * (p + q) = p * p + p * q + (q * p + q * q) := by
          rw [add_mul, mul_add, mul_add]
        _ = p + q := by rw [hpp, hpq, hqp, hqq, add_zero, zero_add]
    · rw [star_add, hsp, hsq]
    · change p * (p + q) = p
      rw [mul_add, hpp, hpq, add_zero]
    · change q * (p + q) = q
      rw [mul_add, hqp, hqq, zero_add]
    · intro r _ hpr hqr
      change (p + q) * r = p + q
      rw [add_mul, hpr, hqr]
