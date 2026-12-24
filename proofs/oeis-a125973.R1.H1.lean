import OMAReductions.R_oeis_a125973_R1

/- A primality certificate for N whose successor is completely factored.
In a quadratic algebra over a prime divisor q of N there are at most q²
elements. Thus an element of order N+1 excludes every q ≤ sqrt N. -/
namespace A125973Cert
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 20000 in
section

private abbrev Pair := ℕ × ℕ
private def mul (m t : ℕ) (u v : Pair) : Pair :=
  ((u.1*v.1+(m-1)*u.2*v.2)%m, (u.1*v.2+u.2*v.1+t*u.2*v.2)%m)

private def power (m t e : ℕ) : Pair :=
  if h : e=0 then (1,0) else
    let x := power m t (e/2)
    let y := mul m t x x
    if e%2=0 then y else mul m t y (0,1)
termination_by e
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private abbrev Q (q m t : ℕ) := QuadraticAlgebra (ZMod q) (↑(m-1)) (↑t)
private def castPair (q m t : ℕ) (z : Pair) : Q q m t := ⟨z.1,z.2⟩

private theorem cast_mod {q m : ℕ} (hm : q ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod q) = (x : ZMod q) := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
  exact Nat.mod_mod_of_dvd _ hm

private theorem cast_mul {q m t : ℕ} (hm : q ∣ m) (x y : Pair) :
    castPair q m t (mul m t x y) = castPair q m t x * castPair q m t y := by
  apply QuadraticAlgebra.ext <;>
    simp [castPair,mul,cast_mod hm]

private theorem cast_power {q m t : ℕ} (hm : q ∣ m) (e : ℕ) :
    castPair q m t (power m t e) = (castPair q m t (0,1))^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [power]
    split_ifs with he hb
    · subst e; simp [castPair]; rfl
    · rw [cast_mul hm,ih _ (Nat.div_lt_self (by omega) (by decide))]
      rw [←pow_add]
      congr 1
      omega
    · rw [cast_mul hm,cast_mul hm,ih _ (Nat.div_lt_self (by omega) (by decide))]
      rw [←pow_add,←pow_succ]
      congr 1
      omega

private def certified (n k t : ℕ) : Prop :=
  let m := k^(n-1)*(k+1)-1
  2 ≤ k ∧ 2 ≤ n ∧ 2 ≤ m ∧ power m t (m+1) = (1,0) ∧
  ∀ r ∈ (k*(k+1)).primeFactors,
    let z := power m t ((m+1)/r)
    (z.1+(m-1)).Coprime m ∨ z.2.Coprime m
private instance (n k t : ℕ) : Decidable (certified n k t) := by
  unfold certified
  infer_instance

private theorem sound {n k t : ℕ} (h : certified n k t) :
    (k^n+k^(n-1)-1).Prime := by
  let m := k^(n-1)*(k+1)-1
  obtain ⟨hk, hn, hm, hfull, hpartial⟩ := h
  have heq : k^(n-1)*(k+1) = k^n+k^(n-1) := by
    conv_rhs => lhs; rw [show n = (n-1)+1 by omega, pow_succ]
    ring
  change (k^n+k^(n-1)-1).Prime
  rw [←heq]
  change m.Prime
  by_contra hcomp
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by change m≠1; dsimp [m]; omega)
  have hc : q ∣ m := Nat.minFac_dvd _
  have small : q^2 ≤ m := Nat.minFac_sq_le_self (by dsimp [m]; omega) hcomp
  letI : NeZero q := ⟨hq.ne_zero⟩
  let z := castPair q m t (0,1)
  have hplus : m+1 = k^(n-1)*(k+1) := by
    dsimp [m]
    have : 0 < k^(n-1)*(k+1) := by positivity
    omega
  have full : z^(m+1) = 1 := by
    rw [←cast_power hc, hfull]
    apply QuadraticAlgebra.ext <;> simp [castPair] <;> rfl
  have ord : orderOf z = m+1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) full
    intro r hr hrm he
    have hrdiv : r ∣ k*(k+1) := by
      rw [hplus] at hrm
      rcases hr.dvd_mul.mp hrm with h | h
      · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h) _
      · exact dvd_mul_of_dvd_right h _
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr,hrdiv,by positivity⟩
    let u := power m t ((m+1)/r)
    have hcast : castPair q m t u = 1 := (cast_power hc _).trans he
    have h0 : (u.2 : ZMod q) = 0 := congr_arg QuadraticAlgebra.im hcast
    have h1 : (u.1 : ZMod q) = 1 := congr_arg QuadraticAlgebra.re hcast
    have hmz : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).mpr hc
    rcases hpartial r hrmem with hg | hg
    · have hzero : ((u.1 + (m-1) : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_add,Nat.cast_sub (by dsimp [m]; omega),h1,hmz]
        simp
      exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp hzero) hc hg
    · exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) hc hg
  let eqv := QuadraticAlgebra.equivProd (↑(m-1) : ZMod q) (↑t : ZMod q)
  letI : Fintype (Q q m t) := Fintype.ofEquiv _ eqv.symm
  have hcard : Fintype.card (Q q m t) = q^2 := by
    rw [Fintype.card_congr eqv,Fintype.card_prod,ZMod.card,pow_two]
  have bound : orderOf z ≤ Fintype.card (Q q m t) := orderOf_le_card_univ
  omega


private theorem case2 : ∃ k : ℕ, (k^2+k^(2-1)-1).Prime :=
  ⟨2,sound (t := 1) (by decide +kernel)⟩

private theorem case3 : ∃ k : ℕ, (k^3+k^(3-1)-1).Prime :=
  ⟨2,sound (t := 5) (by decide +kernel)⟩

private theorem case4 : ∃ k : ℕ, (k^4+k^(4-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case5 : ∃ k : ℕ, (k^5+k^(5-1)-1).Prime :=
  ⟨2,sound (t := 8) (by decide +kernel)⟩

private theorem case6 : ∃ k : ℕ, (k^6+k^(6-1)-1).Prime :=
  ⟨3,sound (t := 6) (by decide +kernel)⟩

private theorem case7 : ∃ k : ℕ, (k^7+k^(7-1)-1).Prime :=
  ⟨2,sound (t := 5) (by decide +kernel)⟩

private theorem case8 : ∃ k : ℕ, (k^8+k^(8-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case9 : ∃ k : ℕ, (k^9+k^(9-1)-1).Prime :=
  ⟨14,sound (t := 59) (by decide +kernel)⟩

private theorem case10 : ∃ k : ℕ, (k^10+k^(10-1)-1).Prime :=
  ⟨4,sound (t := 10) (by decide +kernel)⟩

private theorem case11 : ∃ k : ℕ, (k^11+k^(11-1)-1).Prime :=
  ⟨7,sound (t := 4) (by decide +kernel)⟩

private theorem case12 : ∃ k : ℕ, (k^12+k^(12-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case13 : ∃ k : ℕ, (k^13+k^(13-1)-1).Prime :=
  ⟨38,sound (t := 3) (by decide +kernel)⟩

private theorem case14 : ∃ k : ℕ, (k^14+k^(14-1)-1).Prime :=
  ⟨6,sound (t := 11) (by decide +kernel)⟩

private theorem case15 : ∃ k : ℕ, (k^15+k^(15-1)-1).Prime :=
  ⟨7,sound (t := 4) (by decide +kernel)⟩

private theorem case16 : ∃ k : ℕ, (k^16+k^(16-1)-1).Prime :=
  ⟨3,sound (t := 3) (by decide +kernel)⟩

private theorem case17 : ∃ k : ℕ, (k^17+k^(17-1)-1).Prime :=
  ⟨4,sound (t := 10) (by decide +kernel)⟩

private theorem case18 : ∃ k : ℕ, (k^18+k^(18-1)-1).Prime :=
  ⟨10,sound (t := 4) (by decide +kernel)⟩

private theorem case19 : ∃ k : ℕ, (k^19+k^(19-1)-1).Prime :=
  ⟨2,sound (t := 12) (by decide +kernel)⟩

private theorem case20 : ∃ k : ℕ, (k^20+k^(20-1)-1).Prime :=
  ⟨9,sound (t := 10) (by decide +kernel)⟩

private theorem case21 : ∃ k : ℕ, (k^21+k^(21-1)-1).Prime :=
  ⟨74,sound (t := 12) (by decide +kernel)⟩

private theorem case22 : ∃ k : ℕ, (k^22+k^(22-1)-1).Prime :=
  ⟨6,sound (t := 11) (by decide +kernel)⟩

private theorem case23 : ∃ k : ℕ, (k^23+k^(23-1)-1).Prime :=
  ⟨10,sound (t := 4) (by decide +kernel)⟩

private theorem case24 : ∃ k : ℕ, (k^24+k^(24-1)-1).Prime :=
  ⟨7,sound (t := 3) (by decide +kernel)⟩

private theorem case25 : ∃ k : ℕ, (k^25+k^(25-1)-1).Prime :=
  ⟨4,sound (t := 4) (by decide +kernel)⟩

private theorem case26 : ∃ k : ℕ, (k^26+k^(26-1)-1).Prime :=
  ⟨61,sound (t := 6) (by decide +kernel)⟩

private theorem case27 : ∃ k : ℕ, (k^27+k^(27-1)-1).Prime :=
  ⟨20,sound (t := 17) (by decide +kernel)⟩

private theorem case28 : ∃ k : ℕ, (k^28+k^(28-1)-1).Prime :=
  ⟨4,sound (t := 4) (by decide +kernel)⟩

private theorem case29 : ∃ k : ℕ, (k^29+k^(29-1)-1).Prime :=
  ⟨5,sound (t := 13) (by decide +kernel)⟩

private theorem case30 : ∃ k : ℕ, (k^30+k^(30-1)-1).Prime :=
  ⟨9,sound (t := 4) (by decide +kernel)⟩

private theorem case31 : ∃ k : ℕ, (k^31+k^(31-1)-1).Prime :=
  ⟨6,sound (t := 11) (by decide +kernel)⟩

private theorem case32 : ∃ k : ℕ, (k^32+k^(32-1)-1).Prime :=
  ⟨16,sound (t := 10) (by decide +kernel)⟩

private theorem case33 : ∃ k : ℕ, (k^33+k^(33-1)-1).Prime :=
  ⟨6,sound (t := 9) (by decide +kernel)⟩

private theorem case34 : ∃ k : ℕ, (k^34+k^(34-1)-1).Prime :=
  ⟨8,sound (t := 5) (by decide +kernel)⟩

private theorem case35 : ∃ k : ℕ, (k^35+k^(35-1)-1).Prime :=
  ⟨2,sound (t := 15) (by decide +kernel)⟩

private theorem case36 : ∃ k : ℕ, (k^36+k^(36-1)-1).Prime :=
  ⟨9,sound (t := 4) (by decide +kernel)⟩

private theorem case37 : ∃ k : ℕ, (k^37+k^(37-1)-1).Prime :=
  ⟨4,sound (t := 4) (by decide +kernel)⟩

private theorem case38 : ∃ k : ℕ, (k^38+k^(38-1)-1).Prime :=
  ⟨10,sound (t := 10) (by decide +kernel)⟩

private theorem case39 : ∃ k : ℕ, (k^39+k^(39-1)-1).Prime :=
  ⟨2,sound (t := 5) (by decide +kernel)⟩

private theorem case40 : ∃ k : ℕ, (k^40+k^(40-1)-1).Prime :=
  ⟨48,sound (t := 3) (by decide +kernel)⟩

private theorem case41 : ∃ k : ℕ, (k^41+k^(41-1)-1).Prime :=
  ⟨44,sound (t := 11) (by decide +kernel)⟩

private theorem case42 : ∃ k : ℕ, (k^42+k^(42-1)-1).Prime :=
  ⟨163,sound (t := 6) (by decide +kernel)⟩

private theorem case43 : ∃ k : ℕ, (k^43+k^(43-1)-1).Prime :=
  ⟨9,sound (t := 4) (by decide +kernel)⟩

private theorem case44 : ∃ k : ℕ, (k^44+k^(44-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case45 : ∃ k : ℕ, (k^45+k^(45-1)-1).Prime :=
  ⟨95,sound (t := 5) (by decide +kernel)⟩

private theorem case46 : ∃ k : ℕ, (k^46+k^(46-1)-1).Prime :=
  ⟨3,sound (t := 5) (by decide +kernel)⟩

private theorem case47 : ∃ k : ℕ, (k^47+k^(47-1)-1).Prime :=
  ⟨27,sound (t := 6) (by decide +kernel)⟩

private theorem case48 : ∃ k : ℕ, (k^48+k^(48-1)-1).Prime :=
  ⟨70,sound (t := 4) (by decide +kernel)⟩

private theorem case49 : ∃ k : ℕ, (k^49+k^(49-1)-1).Prime :=
  ⟨6,sound (t := 9) (by decide +kernel)⟩

private theorem case50 : ∃ k : ℕ, (k^50+k^(50-1)-1).Prime :=
  ⟨26,sound (t := 5) (by decide +kernel)⟩

private theorem case51 : ∃ k : ℕ, (k^51+k^(51-1)-1).Prime :=
  ⟨57,sound (t := 10) (by decide +kernel)⟩

private theorem case52 : ∃ k : ℕ, (k^52+k^(52-1)-1).Prime :=
  ⟨9,sound (t := 4) (by decide +kernel)⟩

private theorem case53 : ∃ k : ℕ, (k^53+k^(53-1)-1).Prime :=
  ⟨6,sound (t := 9) (by decide +kernel)⟩

private theorem case54 : ∃ k : ℕ, (k^54+k^(54-1)-1).Prime :=
  ⟨8,sound (t := 5) (by decide +kernel)⟩

private theorem case55 : ∃ k : ℕ, (k^55+k^(55-1)-1).Prime :=
  ⟨207,sound (t := 5) (by decide +kernel)⟩

private theorem case56 : ∃ k : ℕ, (k^56+k^(56-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case57 : ∃ k : ℕ, (k^57+k^(57-1)-1).Prime :=
  ⟨27,sound (t := 3) (by decide +kernel)⟩

private theorem case58 : ∃ k : ℕ, (k^58+k^(58-1)-1).Prime :=
  ⟨15,sound (t := 5) (by decide +kernel)⟩

private theorem case59 : ∃ k : ℕ, (k^59+k^(59-1)-1).Prime :=
  ⟨45,sound (t := 6) (by decide +kernel)⟩

private theorem case60 : ∃ k : ℕ, (k^60+k^(60-1)-1).Prime :=
  ⟨7,sound (t := 3) (by decide +kernel)⟩

private theorem case61 : ∃ k : ℕ, (k^61+k^(61-1)-1).Prime :=
  ⟨69,sound (t := 6) (by decide +kernel)⟩

private theorem case62 : ∃ k : ℕ, (k^62+k^(62-1)-1).Prime :=
  ⟨199,sound (t := 4) (by decide +kernel)⟩

private theorem case63 : ∃ k : ℕ, (k^63+k^(63-1)-1).Prime :=
  ⟨55,sound (t := 4) (by decide +kernel)⟩

private theorem case64 : ∃ k : ℕ, (k^64+k^(64-1)-1).Prime :=
  ⟨16,sound (t := 10) (by decide +kernel)⟩

private theorem case65 : ∃ k : ℕ, (k^65+k^(65-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case66 : ∃ k : ℕ, (k^66+k^(66-1)-1).Prime :=
  ⟨5,sound (t := 6) (by decide +kernel)⟩

private theorem case67 : ∃ k : ℕ, (k^67+k^(67-1)-1).Prime :=
  ⟨12,sound (t := 9) (by decide +kernel)⟩

private theorem case68 : ∃ k : ℕ, (k^68+k^(68-1)-1).Prime :=
  ⟨43,sound (t := 3) (by decide +kernel)⟩

private theorem case69 : ∃ k : ℕ, (k^69+k^(69-1)-1).Prime :=
  ⟨137,sound (t := 3) (by decide +kernel)⟩

private theorem case70 : ∃ k : ℕ, (k^70+k^(70-1)-1).Prime :=
  ⟨39,sound (t := 17) (by decide +kernel)⟩

private theorem case71 : ∃ k : ℕ, (k^71+k^(71-1)-1).Prime :=
  ⟨9,sound (t := 4) (by decide +kernel)⟩

private theorem case72 : ∃ k : ℕ, (k^72+k^(72-1)-1).Prime :=
  ⟨57,sound (t := 3) (by decide +kernel)⟩

private theorem case73 : ∃ k : ℕ, (k^73+k^(73-1)-1).Prime :=
  ⟨5,sound (t := 6) (by decide +kernel)⟩

private theorem case74 : ∃ k : ℕ, (k^74+k^(74-1)-1).Prime :=
  ⟨20,sound (t := 39) (by decide +kernel)⟩

private theorem case75 : ∃ k : ℕ, (k^75+k^(75-1)-1).Prime :=
  ⟨4,sound (t := 4) (by decide +kernel)⟩

private theorem case76 : ∃ k : ℕ, (k^76+k^(76-1)-1).Prime :=
  ⟨115,sound (t := 8) (by decide +kernel)⟩

private theorem case77 : ∃ k : ℕ, (k^77+k^(77-1)-1).Prime :=
  ⟨2,sound (t := 3) (by decide +kernel)⟩

private theorem case78 : ∃ k : ℕ, (k^78+k^(78-1)-1).Prime :=
  ⟨103,sound (t := 4) (by decide +kernel)⟩

private theorem case79 : ∃ k : ℕ, (k^79+k^(79-1)-1).Prime :=
  ⟨45,sound (t := 8) (by decide +kernel)⟩

private theorem case80 : ∃ k : ℕ, (k^80+k^(80-1)-1).Prime :=
  ⟨15,sound (t := 12) (by decide +kernel)⟩

private theorem case81 : ∃ k : ℕ, (k^81+k^(81-1)-1).Prime :=
  ⟨20,sound (t := 15) (by decide +kernel)⟩

private theorem case82 : ∃ k : ℕ, (k^82+k^(82-1)-1).Prime :=
  ⟨109,sound (t := 6) (by decide +kernel)⟩

private theorem case83 : ∃ k : ℕ, (k^83+k^(83-1)-1).Prime :=
  ⟨49,sound (t := 5) (by decide +kernel)⟩

private theorem case84 : ∃ k : ℕ, (k^84+k^(84-1)-1).Prime :=
  ⟨17,sound (t := 4) (by decide +kernel)⟩

private theorem case85 : ∃ k : ℕ, (k^85+k^(85-1)-1).Prime :=
  ⟨13,sound (t := 3) (by decide +kernel)⟩

private theorem case86 : ∃ k : ℕ, (k^86+k^(86-1)-1).Prime :=
  ⟨123,sound (t := 6) (by decide +kernel)⟩

private theorem case87 : ∃ k : ℕ, (k^87+k^(87-1)-1).Prime :=
  ⟨76,sound (t := 4) (by decide +kernel)⟩

private theorem case88 : ∃ k : ℕ, (k^88+k^(88-1)-1).Prime :=
  ⟨56,sound (t := 9) (by decide +kernel)⟩

private theorem case89 : ∃ k : ℕ, (k^89+k^(89-1)-1).Prime :=
  ⟨40,sound (t := 4) (by decide +kernel)⟩

private theorem case90 : ∃ k : ℕ, (k^90+k^(90-1)-1).Prime :=
  ⟨16,sound (t := 4) (by decide +kernel)⟩

private theorem case91 : ∃ k : ℕ, (k^91+k^(91-1)-1).Prime :=
  ⟨52,sound (t := 4) (by decide +kernel)⟩

private theorem case92 : ∃ k : ℕ, (k^92+k^(92-1)-1).Prime :=
  ⟨34,sound (t := 4) (by decide +kernel)⟩

private theorem case93 : ∃ k : ℕ, (k^93+k^(93-1)-1).Prime :=
  ⟨4,sound (t := 4) (by decide +kernel)⟩

private theorem case94 : ∃ k : ℕ, (k^94+k^(94-1)-1).Prime :=
  ⟨13,sound (t := 5) (by decide +kernel)⟩

private theorem case95 : ∃ k : ℕ, (k^95+k^(95-1)-1).Prime :=
  ⟨2,sound (t := 9) (by decide +kernel)⟩

private theorem case96 : ∃ k : ℕ, (k^96+k^(96-1)-1).Prime :=
  ⟨3,sound (t := 9) (by decide +kernel)⟩

private theorem case97 : ∃ k : ℕ, (k^97+k^(97-1)-1).Prime :=
  ⟨97,sound (t := 3) (by decide +kernel)⟩

private theorem case98 : ∃ k : ℕ, (k^98+k^(98-1)-1).Prime :=
  ⟨134,sound (t := 11) (by decide +kernel)⟩

private theorem case99 : ∃ k : ℕ, (k^99+k^(99-1)-1).Prime :=
  ⟨181,sound (t := 5) (by decide +kernel)⟩

private theorem case100 : ∃ k : ℕ, (k^100+k^(100-1)-1).Prime :=
  ⟨58,sound (t := 3) (by decide +kernel)⟩

end
end
end A125973Cert

theorem OMA.solution : OMA.R_oeis_a125973_R1.H1 := by
  intro n hn hu
  interval_cases n
  · exact ⟨2,by decide⟩
  · exact A125973Cert.case2
  · exact A125973Cert.case3
  · exact A125973Cert.case4
  · exact A125973Cert.case5
  · exact A125973Cert.case6
  · exact A125973Cert.case7
  · exact A125973Cert.case8
  · exact A125973Cert.case9
  · exact A125973Cert.case10
  · exact A125973Cert.case11
  · exact A125973Cert.case12
  · exact A125973Cert.case13
  · exact A125973Cert.case14
  · exact A125973Cert.case15
  · exact A125973Cert.case16
  · exact A125973Cert.case17
  · exact A125973Cert.case18
  · exact A125973Cert.case19
  · exact A125973Cert.case20
  · exact A125973Cert.case21
  · exact A125973Cert.case22
  · exact A125973Cert.case23
  · exact A125973Cert.case24
  · exact A125973Cert.case25
  · exact A125973Cert.case26
  · exact A125973Cert.case27
  · exact A125973Cert.case28
  · exact A125973Cert.case29
  · exact A125973Cert.case30
  · exact A125973Cert.case31
  · exact A125973Cert.case32
  · exact A125973Cert.case33
  · exact A125973Cert.case34
  · exact A125973Cert.case35
  · exact A125973Cert.case36
  · exact A125973Cert.case37
  · exact A125973Cert.case38
  · exact A125973Cert.case39
  · exact A125973Cert.case40
  · exact A125973Cert.case41
  · exact A125973Cert.case42
  · exact A125973Cert.case43
  · exact A125973Cert.case44
  · exact A125973Cert.case45
  · exact A125973Cert.case46
  · exact A125973Cert.case47
  · exact A125973Cert.case48
  · exact A125973Cert.case49
  · exact A125973Cert.case50
  · exact A125973Cert.case51
  · exact A125973Cert.case52
  · exact A125973Cert.case53
  · exact A125973Cert.case54
  · exact A125973Cert.case55
  · exact A125973Cert.case56
  · exact A125973Cert.case57
  · exact A125973Cert.case58
  · exact A125973Cert.case59
  · exact A125973Cert.case60
  · exact A125973Cert.case61
  · exact A125973Cert.case62
  · exact A125973Cert.case63
  · exact A125973Cert.case64
  · exact A125973Cert.case65
  · exact A125973Cert.case66
  · exact A125973Cert.case67
  · exact A125973Cert.case68
  · exact A125973Cert.case69
  · exact A125973Cert.case70
  · exact A125973Cert.case71
  · exact A125973Cert.case72
  · exact A125973Cert.case73
  · exact A125973Cert.case74
  · exact A125973Cert.case75
  · exact A125973Cert.case76
  · exact A125973Cert.case77
  · exact A125973Cert.case78
  · exact A125973Cert.case79
  · exact A125973Cert.case80
  · exact A125973Cert.case81
  · exact A125973Cert.case82
  · exact A125973Cert.case83
  · exact A125973Cert.case84
  · exact A125973Cert.case85
  · exact A125973Cert.case86
  · exact A125973Cert.case87
  · exact A125973Cert.case88
  · exact A125973Cert.case89
  · exact A125973Cert.case90
  · exact A125973Cert.case91
  · exact A125973Cert.case92
  · exact A125973Cert.case93
  · exact A125973Cert.case94
  · exact A125973Cert.case95
  · exact A125973Cert.case96
  · exact A125973Cert.case97
  · exact A125973Cert.case98
  · exact A125973Cert.case99
  · exact A125973Cert.case100
