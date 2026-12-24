import OMAReductions.R_oeis_a230811_R1_H2_R1_H3_R1

/- Sieve by the least prime divisor p of m. The order of -2 modulo p
divides p-1 and an odd divisor of 3m-1. The six allowed classes of m
make the latter coprime to 3, 5 and 7, so we remove small prime powers
from p-1 before generating complementary factors in their classes. -/

private def fast : ℕ → ℕ → ℕ → ℕ
  | 0, m, e => (2^e)%m
  | j+1, m, e =>
    let z := fast j m (e/2)
    (z*z*(2^(e%2)))%m

private theorem fast_ok (j m e : ℕ) : fast j m e = (2^e)%m := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    rw [fast, ih]
    have red : (2^(e/2))%m ≡ 2^(e/2) [MOD m] := Nat.mod_mod _ _
    have z := (red.mul red).mul_right (2^(e%2))
    rw [← pow_add, ← pow_add, show e/2+e/2+e%2 = e by omega] at z
    exact z

private def reduced (p : ℕ) := (p-1) / Nat.gcd (p-1) (210^14)

private def residue (i : ℕ) : ℕ :=
  if i = 0 then 41 else if i = 1 then 281 else if i = 2 then 401 else
  if i = 3 then 449 else if i = 4 then 521 else 569

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem sieve :
    ∀ a : Fin 101, ∀ c : Fin 100, let p := a.val*100+c.val
      2 ≤ p → p^12%840 = 1 →
      let t := reduced p
      2^(2*t)%p = 1 → (t%2 = 1 → 2^t%p = p-1) →
      ∀ i : Fin 6, ∀ b : Fin (100000000/p/840+1),
        let m := p*((p^11*residue i.val)%840+840*b.val)
        m ≤ 100000000 →
        2^(2*Nat.gcd t (3*m-1)) % p = 1 →
        fast 20 m (3*m-1) ≠ 1 := by
  intro a
  fin_cases a <;> decide +kernel

private theorem inv {p : ℕ} (cp : Nat.Coprime p 840) : p^12%840 = 1 := by
  have check : ∀ a : Fin 840, Nat.gcd a.val 840 = 1 → a.val^12%840 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  apply check ⟨p%840,by omega⟩
  change Nat.gcd (p%840) 840 = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact cp.gcd_eq_one

private theorem pospow {p j : ℕ} (lo : 1 < p) (h : (-2 : ZMod p)^j = 1) :
    2^(2*j)%p = 1 := by
  have hh : (2 : ZMod p)^(2*j) = 1 := by
    rw [mul_comm, pow_mul]
    have z := congrArg (fun a : ZMod p => a^2) h
    rw [← pow_mul, mul_comm, pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, one_pow] at z
    exact z
  have u : 2^(2*j) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hh)
  exact Eq.trans u (Nat.mod_eq_of_lt lo)

private theorem oddpow {p j : ℕ} (lo : 1 < p) (h : (-2 : ZMod p)^j = 1)
    (hj : j%2 = 1) : 2^j%p = p-1 := by
  rw [(Nat.odd_iff.mpr hj).neg_pow, neg_eq_iff_eq_neg] at h
  have hh : 2^j ≡ p-1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_sub (le_of_lt lo)] using h
  exact Eq.trans hh (Nat.mod_eq_of_lt (by omega))

theorem OMA.solution : OMA.R_oeis_a230811_R1_H2_R1_H3_R1.H1 := by
  rintro m res ⟨q,hq,small⟩ ⟨d,dvd,odd,pow⟩
  by_contra! low
  simp only [Finset.mem_insert, Finset.mem_singleton] at res
  have big : 1 < m := by omega
  have index : ∃ i : Fin 6, m%840 = residue i.val := by
    rcases res with h|h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  obtain ⟨i,hi⟩ := index
  let p := m.minFac
  have pr : p.Prime := Nat.minFac_prime big.ne'
  have pd : p ∣ m := Nat.minFac_dvd m
  have un : ¬ m.Prime := by
    intro prime
    obtain ⟨qp,dq,_⟩ := Nat.mem_primeFactors.mp hq
    exact small.ne ((Nat.prime_dvd_prime_iff_eq qp prime).mp dq)
  have pl : p < 10001 := by
    have le : p^2 ≤ m := Nat.minFac_sq_le_self (by omega) un
    nlinarith
  have cm : Nat.Coprime m 840 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hi]
    revert i
    exact fun i _ => (show ∀ j : Fin 6, Nat.gcd (residue j.val) 840 = 1 by decide) i
  have cd : Nat.Coprime d 210 := by
    have c : Nat.Coprime (3*m-1) 105 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
      rw [show (3*m-1)%105 = (3*residue i.val-1)%105 by omega]
      exact (show ∀ j : Fin 6, Nat.gcd ((3*residue j.val-1)%105) 105 = 1 by decide) i
    exact (Nat.coprime_two_right.mpr odd).mul_right (c.of_dvd_left dvd)
  have ip := inv (cm.of_dvd_left pd)
  have : Fact p.Prime := ⟨pr⟩
  have ret : (-2 : ZMod p)^d = 1 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using
      congrArg (ZMod.castHom (dvd_mul_of_dvd_right pd 3) (ZMod p)) pow
  let e := orderOf (-2 : ZMod p)
  have ed : e ∣ d := orderOf_dvd_of_pow_eq_one ret
  have ep : e ∣ p-1 := by
    apply ZMod.orderOf_dvd_card_sub_one
    intro h
    rw [h,zero_pow (show d ≠ 0 by have := Nat.odd_iff.mp odd; omega)] at ret
    exact zero_ne_one ret
  have et : e ∣ reduced p := by
    have cp := ((cd.of_dvd_left ed).pow_right 14).of_dvd_right (Nat.gcd_dvd_right (p-1) (210^14))
    apply cp.dvd_of_dvd_mul_left
    rw [reduced, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact ep
  have ht := orderOf_dvd_iff_pow_eq_one.mp et
  have hg := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd et (ed.trans dvd))
  let v := m/p
  have vm : p*v = m := Nat.mul_div_cancel' pd
  have vi : (p^11*residue i.val)%840 = v%840 := by
    rw [← hi, Nat.mul_mod_mod, ← vm, ← mul_assoc, ← pow_succ, Nat.mul_mod, ip, one_mul,
      Nat.mod_mod]
  have sub : v ≤ 100000000/p := Nat.div_le_div_right low
  have idx : v/840 < 100000000/p/840+1 := Nat.lt_succ_of_le (Nat.div_le_div_right sub)
  have fail := sieve ⟨p/100,by omega⟩ ⟨p%100,by omega⟩
  dsimp only at fail
  rw [show p/100*100+p%100=p by omega] at fail
  specialize fail pr.two_le ip (pospow pr.one_lt ht) (oddpow pr.one_lt ht) i ⟨v/840,idx⟩
  try dsimp only at fail
  rw [vi,Nat.mod_add_div,vm] at fail
  apply fail low (pospow pr.one_lt hg)
  have z : (-2 : ZMod m)^d = 1 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using
      congrArg (ZMod.castHom (dvd_mul_left m 3) (ZMod m)) pow
  have even : Even (3*m-1) := by rw [Nat.even_iff]; omega
  have last : (2 : ZMod m)^(3*m-1) = 1 := by
    obtain ⟨u,hu⟩ := dvd
    rw [← even.neg_pow (2 : ZMod m), hu, pow_mul, z, one_pow]
  have one : 2^(3*m-1) ≡ 1 [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp (by simpa using last)
  rw [fast_ok]
  exact Eq.trans one (Nat.mod_eq_of_lt big)
