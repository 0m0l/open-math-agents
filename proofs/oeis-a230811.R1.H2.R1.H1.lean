import OMAReductions.R_oeis_a230811_R1_H2_R1

open OMA.S_oeis_a230811

private theorem signs {n : ℕ} (s : IsSPSP2 n) :
    ∃ d : ℕ, d ∣ n-1 ∧ Odd d ∧ ((2 : ZMod n)^d = 1 ∨ ∃ r : ℕ, (2 : ZMod n)^(2^r*d) = -1) := by
  obtain ⟨lo,_,_,test⟩ := s
  let e := (n-1).factorization 2
  let d := (n-1)/2^e
  have odd : Odd d := Nat.odd_iff.mpr (by
    have nd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n-1 ≠ 0)
    omega)
  refine ⟨d,Nat.ordCompl_dvd (n-1) 2,odd,?_⟩
  rcases test with first | ⟨r,_,second⟩
  · have one : (2 : ZMod n)^d = 1 := by
      have hh : 2^d ≡ 1 [MOD n] := first.trans (Nat.mod_eq_of_lt lo).symm
      simpa using (ZMod.natCast_eq_natCast_iff _ _ n).mpr hh
    exact Or.inl one
  · have neg : (2 : ZMod n)^(2^r*d) = -1 := by
      have hh : 2^(2^r*d) ≡ n-1 [MOD n] :=
        second.trans (Nat.mod_eq_of_lt (by omega : n-1 < n)).symm
      simpa [Nat.cast_sub (le_of_lt lo)] using (ZMod.natCast_eq_natCast_iff _ _ n).mpr hh
    exact Or.inr ⟨r,neg⟩

theorem OMA.solution : OMA.R_oeis_a230811_R1_H2_R1.H1 := by
  intro n pass
  rcases pass with pr|s
  · constructor
    · intro h
      rw [← (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp h]
      exact ⟨1,by decide,by decide,by decide⟩
    · intro h
      rw [← (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp h]
      exact ⟨1,by decide,by decide,by decide⟩
  obtain ⟨d,dvd,od,sign⟩ := signs s
  constructor
  · intro dv
    have neg : (2 : ZMod n)^d = -1 := by
      rcases sign with one | ⟨r,h⟩
      · have bad : (2 : ZMod 3)^d = 1 := by
          simpa only [map_pow, map_ofNat, map_one] using congrArg (ZMod.castHom dv (ZMod 3)) one
        rw [show (2 : ZMod 3) = -1 by decide, od.neg_one_pow] at bad
        exact absurd bad (by decide)
      cases r with
      | zero => simpa using h
      | succ r =>
        have bad : (2 : ZMod 3)^(2^(r+1)*d) = -1 := by
          simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (ZMod.castHom dv (ZMod 3)) h
        rw [pow_succ', mul_assoc, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow] at bad
        exact absurd bad (by decide)
    exact ⟨d,dvd,od,by rw [od.neg_pow, neg, neg_neg]⟩
  · intro dv
    have no : (2 : ZMod 5)^d ≠ 1 ∧ (2 : ZMod 5)^d ≠ -1 := by
      have hh : ((2 : ZMod 5)^d)^2 = -1 := by
        rw [← pow_mul, mul_comm, pow_mul, show (2 : ZMod 5)^2 = -1 by decide, od.neg_one_pow]
      constructor <;> intro eq <;> rw [eq] at hh <;> exact absurd hh (by decide)
    rcases sign with one|⟨r,h⟩
    · exact (no.1 (by simpa only [map_pow, map_ofNat, map_one] using congrArg (ZMod.castHom dv (ZMod 5)) one)).elim
    have bad : (2 : ZMod 5)^(2^r*d) = -1 := by
      simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (ZMod.castHom dv (ZMod 5)) h
    rcases r with _|_|r
    · exact (no.2 (by simpa using bad)).elim
    ·
      refine ⟨d,dvd,od,?_⟩
      rw [pow_one, pow_mul, show (2 : ZMod n)^2 = 4 by ring] at h
      rw [od.neg_pow, h, neg_neg]
    ·
      rw [pow_add (2 : ℕ) r 2, mul_comm (2^r), mul_assoc, pow_mul,
        show (2 : ZMod 5)^(2^2 : ℕ) = 1 by decide, one_pow] at bad
      exact absurd bad (by decide)
