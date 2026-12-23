import OMAReductions.R_mse_4887134_R1_H2_R2

/-!
Use sixteen new primes for the remaining exponent classes. In each
class a divisor p of N has a base-two period t with a prime divisor
q ≥ 5, certified by the failure at exponent t/q. Any order allowed
by the Fermat test divides 3*2^k, so its coprimality with q forces
the smaller exponent to work, a contradiction.
-/
namespace OMA.R_mse_4887134_R1_H2_R2_H2_R1


private theorem reject {p q s r k : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (hp : (2:ZMod p)^(q*s)=1) (hr : (3:ZMod p)*(2:ZMod p)^r+1=0)
    (hb : (2:ZMod p)^s≠1) (hk : k%(q*s)=r)
    (pass : 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]) : False := by
  have hperiod : (2:ZMod p)^k=(2:ZMod p)^r := by
    calc
      _ = (2:ZMod p)^((q*s)*(k/(q*s)) + k%(q*s)) :=
        congrArg ((2:ZMod p)^·) (Nat.div_add_mod _ _).symm
      _ = _ := by rw [pow_add,pow_mul,hp,one_pow,one_mul,hk]
  have hd : p ∣ 3*2^k+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rwa [hperiod]
  have hcast := ZMod.natCast_eq_natCast_iff _ _ _ |>.2 (pass.of_dvd hd)
  push_cast at hcast
  have h₁ := orderOf_dvd_of_pow_eq_one hp
  have h₂ := orderOf_dvd_of_pow_eq_one hcast
  have hq3 : q.Coprime 3 := hq.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (show 3<q by omega)) (Nat.le_of_dvd (by decide) h)
  have hq2 : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (show 2<q by omega)) (Nat.le_of_dvd (by decide) h)
  have hcop : q.Coprime (orderOf (2:ZMod p)) := (hq3.mul_right (hq2.pow_right k)).coprime_dvd_right h₂
  have hfinal := hcop.symm.dvd_of_dvd_mul_left h₁
  exact hb (orderOf_dvd_iff_pow_eq_one.1 hfinal)


private def Old (k : ℕ) : Prop :=
  k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧
  k % 52 ≠ 9 ∧ k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧
  k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧ k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89

private def New (k : ℕ) : Prop :=
  k % 73 ≠ 10 ∧
  k % 102 ≠ 60 ∧
  k % 130 ≠ 123 ∧
  k % 156 ≠ 22 ∧
  k % 138 ≠ 28 ∧
  k % 121 ≠ 20 ∧
  k % 153 ≠ 133 ∧
  k % 117 ≠ 73 ∧
  k % 180 ≠ 34 ∧
  k % 148 ≠ 135 ∧
  k % 166 ≠ 98 ∧
  k % 169 ≠ 142 ∧
  k % 172 ≠ 59 ∧
  k % 183 ≠ 48 ∧
  k % 204 ≠ 91 ∧
  k % 178 ≠ 159

/-- Sixteen further residue classes cannot pass the base-two test. -/
def H1 : Prop := ∀ k : ℕ, 2^(3*2^k) ≡ 1 [MOD 3*2^k+1] → New k

/-- The remaining converse on exponents outside both sieves. -/
def H2 : Prop :=
  ∀ k : ℕ, 1≤k → Old k → New k →
    2^(3*2^k) ≡ 1 [MOD 3*2^k+1] → (3*2^k+1).Prime

theorem certificate : H1 := by
  intro k h
  unfold New
  repeat' apply And.intro
  · intro hr; exact reject (p:=439) (q:=73) (s:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=307) (q:=17) (s:=6)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=131) (q:=5) (s:=26)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=313) (q:=13) (s:=12)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=139) (q:=23) (s:=6)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=727) (q:=11) (s:=11)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=919) (q:=17) (s:=9)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=937) (q:=13) (s:=9)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=181) (q:=5) (s:=36)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=149) (q:=37) (s:=4)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=499) (q:=83) (s:=2)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=4057) (q:=13) (s:=13)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=173) (q:=43) (s:=4)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=367) (q:=61) (s:=3)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=409) (q:=17) (s:=12)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h
  · intro hr; exact reject (p:=179) (q:=89) (s:=2)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr h

theorem main : H1 → H2 → OMA.R_mse_4887134_R1_H2_R2.H2 := by
  intro sieve residual k hk ho h
  exact residual k hk ho (sieve k h) h

end OMA.R_mse_4887134_R1_H2_R2_H2_R1
