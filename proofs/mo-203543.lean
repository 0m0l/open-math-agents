import OMAStatements.S_mo_203543

open OMA.S_mo_203543

theorem OMA.solution : type_of% @OMA.S_mo_203543.main := by
  constructor
  · intro A _ _ u v hsu hsv hu hv
    refine ⟨?_, ?_, by rw [star_mul, hsu, hsv], ?_⟩
    · rw [mul_assoc, ← mul_assoc v, hv, one_mul, hu]
    · rw [mul_assoc, ← mul_assoc u, hu, one_mul, hv]
    · have hcomm : u * (u * v) = (v * u) * u := by
        rw [← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
      have hpow (n : ℕ) : u * (u * v) ^ n = (v * u) ^ n * u := by
        induction n with
        | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
        | succ n ih =>
          rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
      intro n
      rw [hpow n, mul_assoc, hu, mul_one]
  · intro A B _ _ I
    constructor
    · intro g h hgh
      exact Ideal.Quotient.ringHom_ext (congrArg Subtype.val hgh)
    · intro f
      refine ⟨Ideal.Quotient.lift I f.val f.property, Subtype.ext ?_⟩
      apply RingHom.ext
      intro x
      exact Ideal.Quotient.lift_mk I f.val f.property
