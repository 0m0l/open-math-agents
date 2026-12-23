import OMAStatements.S_oeis_a198512

/-!
# OEIS A198512, conditional on de Polignac: every positive integer occurs infinitely often

Original proof credit @timlantin. Shorter version: the same argument, with the map
p -> count(p (p + 2m)) + 1 shown injective via `Nat.count_injective` and monotonicity of p (p + 2m).
-/

open OMA.S_oeis_a198512 in
theorem OMA.solution : type_of% @OMA.S_oeis_a198512.main := by
  classical
  intro hD m hm
  have key {p} (hp : p.Prime) (hq : (p + 2 * m).Prime) :
      IsOddSqfreeSemiprime (p * (p + 2 * m)) ∧ halfDiff (p * (p + 2 * m)) = m := by
    have := hp.two_le
    have h3 : 3 ≤ p := by
      by_contra
      have := hq.eq_one_or_self_of_dvd 2 (by omega)
      omega
    have hr := Nat.minFac_prime (n := p * (p + 2 * m)) (by nlinarith)
    have hN : (p * (p + 2 * m)).minFac = p := by
      have := hr.two_le
      have := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p (p + 2 * m))
      rcases hr.dvd_mul.1 (Nat.minFac_dvd _) with h | h <;>
        [have := hp.eq_one_or_self_of_dvd _ h; have := hq.eq_one_or_self_of_dvd _ h] <;> omega
    refine ⟨⟨p, _, hp, hq, h3, by omega, rfl⟩, ?_⟩
    rw [halfDiff, hN, Nat.mul_div_cancel_left _ hp.pos]
    omega
  refine ((hD m hm).image (f := fun p => Nat.count IsOddSqfreeSemiprime (p * (p + 2 * m)) + 1)
    fun p h q h' e => ?_).mono ?_
  · have := Nat.count_injective (key h.1 h.2.1).1 (key h'.1 h'.2.1).1 (by simpa using e)
    exact Nat.le_antisymm (by nlinarith) (by nlinarith)
  rintro _ ⟨p, ⟨hp, hq, _⟩, rfl⟩
  exact ⟨by simp, by simp [a, Nat.nth_count (key hp hq).1, (key hp hq).2]⟩
