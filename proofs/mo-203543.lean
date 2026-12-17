import OMAStatements.S_mo_203543

theorem OMA.solution : type_of% @OMA.S_mo_203543.main := by
  constructor
  · intro A _ _ u v hsu hsv hu hv
    have huv : (u * v) * (v * u) = 1 := by
      calc
        (u * v) * (v * u) = u * (v * v) * u := by simp only [mul_assoc]
        _ = u * 1 * u := by rw [hv]
        _ = 1 := by rw [mul_one, hu]
    have hvu : (v * u) * (u * v) = 1 := by
      calc
        (v * u) * (u * v) = v * (u * u) * v := by simp only [mul_assoc]
        _ = v * 1 * v := by rw [hu]
        _ = 1 := by rw [mul_one, hv]
    have hstar : star (u * v) = v * u := by
      rw [star_mul, hsu, hsv]
    refine ⟨huv, hvu, hstar, ?_⟩
    intro n
    induction n with
    | zero => simpa [pow_zero] using hu
    | succ n ih =>
      calc
        u * (u * v) ^ (n + 1) * u
            = u * ((u * v) ^ n * (u * v)) * u := by rw [pow_succ]
        _ = (u * (u * v) ^ n * u) * (u * (u * v) * u) := by
            simp only [mul_assoc]
            rw [← mul_assoc u u (v * u), hu, one_mul]
        _ = (v * u) ^ n * (v * u) := by
            rw [ih]
            congr 1
            calc
              u * (u * v) * u = (u * u) * (v * u) := by simp only [mul_assoc]
              _ = v * u := by rw [hu, one_mul]
        _ = (v * u) ^ (n + 1) := (pow_succ _ _).symm
  · intro A B _ _ I
    constructor
    · intro g₁ g₂ heq
      have hcomp : g₁.comp (Ideal.Quotient.mk I) = g₂.comp (Ideal.Quotient.mk I) :=
        congrArg Subtype.val heq
      ext x
      exact RingHom.congr_fun hcomp x
    · rintro ⟨f, hf⟩
      refine ⟨Ideal.Quotient.lift I f hf, Subtype.ext ?_⟩
      ext a
      exact Ideal.Quotient.lift_mk I f hf
