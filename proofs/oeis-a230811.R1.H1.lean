import OMAReductions.R_oeis_a230811_R1

/- A divisor 3 forces the negative sign already at the odd exponent,
so -2 is a square. A divisor 7 forces the positive sign, so 2 is a
square. The Jacobi symbols detect the resulting restrictions modulo 8. -/

open OMA.S_oeis_a230811

private theorem orders {n m : ℕ} (h : (2 : ZMod n)^m = 1) :
    (3 ∣ n → 2 ∣ m) ∧ (5 ∣ n → 4 ∣ m) ∧ (7 ∣ n → 3 ∣ m) ∧
    (9 ∣ n → 6 ∣ m) ∧ (25 ∣ n → 20 ∣ m) := by
  have aux {a b : ℕ} (ord : orderOf (2 : ZMod a) = b) (dv : a ∣ n) : b ∣ m := by
    rw [← ord]
    apply orderOf_dvd_of_pow_eq_one
    simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (ZMod.castHom dv (ZMod a)) h
  refine ⟨aux ?_, aux ?_, aux ?_, aux ?_, aux ?_⟩
  all_goals
    rw [orderOf_eq_iff (by decide)]
    decide +kernel

private theorem square {n m : ℕ} {a : ZMod n} (h : a^m = 1) (odd : Odd m) :
    IsSquare a := by
  obtain ⟨k,rfl⟩ := odd
  refine ⟨a^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1) = 2*k+1+1 by omega, pow_succ, h, one_mul]

private theorem branches {n : ℕ} (s : IsSPSP2 n) :
    (2 : ZMod n)^(n-1) = 1 ∧
    ∃ d : ℕ, Odd d ∧ ((2 : ZMod n)^d = 1 ∨ ∃ r : ℕ, (2 : ZMod n)^(2^r*d) = -1) := by
  obtain ⟨lo,_,_,test⟩ := s
  let e := (n-1).factorization 2
  let d := (n-1)/2^e
  have eq : 2^e * d = n-1 := Nat.ordProj_mul_ordCompl_eq_self (n-1) 2
  have odd : Odd d := Nat.odd_iff.mpr (by
    have nd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n-1 ≠ 0)
    omega)
  rcases test with first | ⟨r,lt,second⟩
  · have one : (2 : ZMod n)^d = 1 := by
      have hh : 2^d ≡ 1 [MOD n] := first.trans (Nat.mod_eq_of_lt lo).symm
      simpa using (ZMod.natCast_eq_natCast_iff _ _ n).mpr hh
    refine ⟨?_,d,odd,Or.inl one⟩
    rw [← eq, mul_comm, pow_mul, one, one_pow]
  · have neg : (2 : ZMod n)^(2^r*d) = -1 := by
      have hh : 2^(2^r*d) ≡ n-1 [MOD n] :=
        second.trans (Nat.mod_eq_of_lt (by omega : n-1 < n)).symm
      simpa [Nat.cast_sub (le_of_lt lo)] using (ZMod.natCast_eq_natCast_iff _ _ n).mpr hh
    refine ⟨?_,d,odd,Or.inr ⟨r,neg⟩⟩
    have dv : (2^r*d)*2 ∣ n-1 := by
      rw [← eq, mul_right_comm, ← pow_succ]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 lt) d
    obtain ⟨u,hu⟩ := dv
    rw [hu, pow_mul, pow_mul, neg, neg_one_sq, one_pow]

theorem OMA.solution : OMA.R_oeis_a230811_R1.H1 := by
  intro n pass
  rcases pass with pr | s
  · refine ⟨?_,?_,?_⟩
    · intro h
      rw [← (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp h]
      decide
    · intro h
      rw [← (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp h]
      decide
    · intro h
      rw [← (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp h]
      decide
  have large := s.1
  have odd := s.2.2.1
  have rem := Nat.odd_iff.mp odd
  obtain ⟨fermat,d,od,sign⟩ := branches s
  have md := Nat.odd_iff.mp od
  obtain ⟨_,five,seven,nine,quarter⟩ := orders fermat
  refine ⟨?_,?_,?_⟩
  · intro dv
    have neg : (2 : ZMod n)^d = -1 := by
      rcases sign with one | ⟨r,h⟩
      · have := (orders one).1 dv
        omega
      cases r with
      | zero => simpa using h
      | succ r =>
        have bad : (2 : ZMod 3)^(2^(r+1)*d) = -1 := by
          simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (ZMod.castHom dv (ZMod 3)) h
        rw [pow_succ', mul_assoc, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow] at bad
        exact absurd bad (by decide)
    have sq := square (a := (-2 : ZMod n)) (by rw [od.neg_pow, neg, neg_neg]) od
    refine ⟨?_,?_,?_⟩
    · by_contra no
      have j : jacobiSym (-2) n = -1 := by
        rw [jacobiSym.at_neg_two odd, ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega), if_neg no]
      exact ZMod.nonsquare_of_jacobiSym_eq_neg_one j (by simpa using sq)
    · intro h
      have := nine h
      omega
    · intro h
      have eq : (2 : ZMod n)^(d*2) = 1 := by rw [pow_mul, neg, neg_one_sq]
      have := (orders eq).2.1 h
      omega
  · intro dv
    have := five dv
    refine ⟨by omega,?_⟩
    intro h
    have := quarter h
    omega
  · intro dv
    have one : (2 : ZMod n)^d = 1 := by
      rcases sign with one | ⟨r,h⟩
      · exact one
      have bad : (2 : ZMod 7)^(2^r*d) = -1 := by
        simpa only [map_pow, map_ofNat, map_neg, map_one] using congrArg (ZMod.castHom dv (ZMod 7)) h
      have eq := congrArg (fun z : ZMod 7 => z^3) bad
      rw [← pow_mul, mul_comm, pow_mul, show (2 : ZMod 7)^3 = 1 by decide, one_pow] at eq
      exact absurd eq (by decide)
    have sq := square one od
    have := seven dv
    refine ⟨by omega,?_,?_⟩
    · by_contra no
      have j : jacobiSym 2 n = -1 := by
        rw [jacobiSym.at_two odd, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg no]
      exact ZMod.nonsquare_of_jacobiSym_eq_neg_one j (by simpa using sq)
    · intro h
      have := (orders one).2.1 h
      omega
