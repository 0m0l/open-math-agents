import OMAReductions.R_oeis_a330382_R1

/-! Resolve the exceptional factor on the predecessor side. At a
repeated prime factor of the predecessor, Euler's theorem identifies
the cyclotomic value at the cofactor plus one modulo the prime square. -/
namespace OMA.R_oeis_a330382_R1_H2_R1
open OMA.R_oeis_a330382_R1 (cube_odd_factors cyclo_prime_cofactor cyclo_prime_orders)

private def C (n : ℕ) : ℕ := 1+(2^n-2)*((2^n-2)/3+1)

private def Shape (p r : ℕ) : Prop :=
  let n := p*r+1
  131074<n ∧ (n%20=3 ∨ n%20=7 ∨ n%20=19) ∧ ¬9∣n ∧ ¬n.Prime ∧
    (∀ l : ℕ, l.Prime → l∣n*(n-1) → l%8≠5) ∧ (p%24=1 ∨ p%24=19)

private def OrderShape (p r : ℕ) : Prop :=
  ∃ d : ℕ, 1<d ∧ d∣r+1 ∧ orderOf (2:ZMod p)=6*d ∧ ((r+1)/d).Coprime 6

private theorem repeatPrime {p r : ℕ} (hp : p.Prime) (big : 3<p) (repeated : p∣r)
    (div : p^2∣(2^(p*r+1))^2-2^(p*r+1)+1) :
    p^2∣(2^(r+1))^2-2^(r+1)+1 := by
  obtain ⟨s,hs⟩ := repeated
  have cop : Nat.Coprime 2 (p^2) := ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))).symm).pow_right _
  have tot : (p^2).totient = p*(p-1) := by
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
  have bare : p*r=r+(p^2).totient*s := by
    rw [tot,hs]
    have h : p-1+1=p := by omega
    calc
      p*(p*s) = p*((p-1+1)*s) := congrArg (fun x => p*(x*s)) h.symm
      _ = _ := by ring
  have exp : p*r+1=(r+1)+(p^2).totient*s := by
    calc
      _ = (r+(p^2).totient*s)+1 := congrArg (fun x => x+1) bare
      _ = _ := by ring
  have hc : 2^(p*r+1) ≡ 2^(r+1) [MOD p^2] := by
    conv_lhs => rw [exp,pow_add,pow_mul]
    simpa using ((Nat.ModEq.pow_totient cop).pow s).mul_left (2^(r+1))
  have castEq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  have castTest (e : ℕ) : p^2∣(2^e)^2-2^e+1 ↔
      ((2^e:ℕ):ZMod (p^2))^2-((2^e:ℕ):ZMod (p^2))+1=0 := by
    have le : 2^e≤(2^e)^2 := by
      simpa only [pow_two,mul_one] using Nat.mul_le_mul_left (2^e) (Nat.one_le_two_pow (n:=e))
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub le]
    rfl
  apply (castTest (r+1)).mpr
  have h := (castTest (p*r+1)).mp div
  rwa [castEq] at h

def H1 : Prop := ∀ p r : ℕ, p.Prime → Shape p r → OrderShape p r → p∣r →
  p^2∣(2^(r+1))^2-2^(r+1)+1 → ¬(p*r+1)*(p*r)∣(2^(p*r+1)-2)*C (p*r+1)

def H2 : Prop := ∀ p r : ℕ, p.Prime → Shape p r → OrderShape p r → ¬p∣r →
  p∣C (p*r+1) → ¬(p*r+1)*r∣(2^(p*r+1)-2)*C (p*r+1)

theorem main : H1 → H2 → OMA.R_oeis_a330382_R1.H2 := by
  intro first second p r q
  dsimp only
  intro large res noNine composite all hp h24 _ _ _ cyclo bad
  have shape : Shape p r := ⟨large,res,noNine,composite,all,h24⟩
  have hodd : Odd (p*r+1) := Nat.odd_iff.mpr (by omega)
  have pbig : 3<p := by
    have := hp.two_le
    omega
  have rp : 0<r+1 := by omega
  have order : OrderShape p r := (cyclo_prime_orders rp hp pbig cyclo).2
  have bigger : p∣(2^(p*r+1))^2-2^(p*r+1)+1 := by
    exact (cyclo_prime_cofactor hp r 1).mpr cyclo
  have oddFactors := cube_odd_factors (n:=p*r+1) (by omega) hodd
  change (2^(p*r+1))^2-2^(p*r+1)+1=3*C (p*r+1) ∧
     Nat.Coprime (2^(p*r+1)-2) (C (p*r+1)) ∧ _ at oddFactors
  have pc : p∣C (p*r+1) := by
    rw [oddFactors.1] at bigger
    exact (hp.dvd_mul.mp bigger).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) pbig)
  have cop : p.Coprime (2^(p*r+1)-2) := hp.coprime_iff_not_dvd.mpr fun h =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes oddFactors.2.1 h pc)
  have bad' : (p*r+1)*(p*r)∣(2^(p*r+1)-2)*C (p*r+1) := by
    simpa only [Nat.add_sub_cancel,C] using bad
  by_cases repeated : p∣r
  · have pd : p^2∣p*r := by simpa only [pow_two] using Nat.mul_dvd_mul_left p repeated
    have pc2 : p^2∣C (p*r+1) := (cop.pow_left 2).dvd_of_dvd_mul_left
      ((pd.trans (Nat.dvd_mul_left _ _)).trans bad')
    have poly : p^2∣(2^(p*r+1))^2-2^(p*r+1)+1 := oddFactors.1 ▸ dvd_mul_of_dvd_right pc2 3
    exact first p r hp shape order repeated (repeatPrime hp pbig repeated poly) bad'
  · have remain : (p*r+1)*r∣(2^(p*r+1)-2)*C (p*r+1) :=
      (show (p*r+1)*r∣(p*r+1)*(p*r) from ⟨p,by ring⟩).trans bad'
    exact second p r hp shape order repeated pc remain

end OMA.R_oeis_a330382_R1_H2_R1
