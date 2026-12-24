import OMAStatements.S_mo_359530

/-!
Source: https://mathoverflow.net/questions/359530
Credit: @Kay0k1

Generator-level Hopf identities for a skew primitive simple root E and group-like K. In commuting tensor legs the coproduct preserves the Cartan weight relation, its two triple expansions coincide, and both antipode cancellations hold. Not a full twisted Drinfeld presentation or a proof of the Serre relations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359530.main := by
  intro R _ k l m e f g q he hf hle hkl hkq hkf hkm hmk
  refine ⟨?_,by noncomm_ring,by noncomm_ring,by rw [← mul_assoc, hmk, one_mul],?_⟩
  · have h₁ : k*l*e = q*e*(k*l) := by
      rw [mul_assoc, hle, ← mul_assoc, he, mul_assoc (q*e)]
    have h₂ : k*l*(k*f) = q*(k*f)*(k*l) := by
      calc
        _ = k*(l*k)*f := by simp only [mul_assoc]
        _ = k*(k*(l*f)) := by rw [← hkl]; simp only [mul_assoc]
        _ = k*(k*(q*(f*l))) := by rw [hf, mul_assoc q]
        _ = k*(q*(k*(f*l))) := by rw [← mul_assoc k q, hkq, mul_assoc q]
        _ = q*(k*(k*(f*l))) := by rw [← mul_assoc k q, hkq, mul_assoc q]
        _ = q*(k*f)*(k*l) := by
          conv_lhs => rw [← mul_assoc k f l, hkf]
          simp only [mul_assoc]
    rw [mul_add, h₁, h₂, mul_add q, add_mul]
  · rw [neg_mul, mul_neg, ← mul_assoc, hkm, one_mul, add_neg_cancel]
