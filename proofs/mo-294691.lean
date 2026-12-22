import OMAStatements.S_mo_294691

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294691.main) := by
  intro h
  obtain ⟨p, hp, L, _, _, _, ⟨f⟩⟩ := h (algebraicClosure ℚ ℂ).toSubfield
    ((Algebraic.countable ℚ ℂ).mono fun x (hx : IsIntegral ℚ x) => hx.isAlgebraic).to_subtype
  obtain ⟨q, hdq, hq⟩ := Nat.exists_infinite_primes (Module.finrank ℚ_[p] L + 1)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hq.pos
  have hK : z ∈ (algebraicClosure ℚ ℂ).toSubfield :=
    IsIntegral.of_pow hq.pos (by rw [hz, ← map_natCast (algebraMap ℚ ℂ)]; exact isIntegral_algebraMap)
  have hα : f ⟨z, hK⟩ ^ q = p := by
    rw [← map_pow, show (⟨z, hK⟩ : (algebraicClosure ℚ ℂ).toSubfield) ^ q = p from
      Subtype.ext (by simp [hz]), map_natCast]
  have hirr : Irreducible (X ^ q - C (p : ℚ_[p])) := X_pow_sub_C_irreducible_of_prime hq fun b hb => by
    have := congrArg Padic.valuation hb
    rw [Padic.valuation_pow, Padic.valuation_p] at this
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) this)
  have := minpoly.natDegree_le (A := ℚ_[p]) (f ⟨z, hK⟩)
  rw [← minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (monic_X_pow_sub_C _ hq.ne_zero),
    natDegree_X_pow_sub_C] at this
  omega
