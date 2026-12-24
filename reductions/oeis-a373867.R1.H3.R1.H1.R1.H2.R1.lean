import OMAReductions.R_oeis_a373867_R1_H3_R1_H1_R1

/-!
# Odd powers in an even Leyland number

Write `A = y*v₂(x)` and `B = x*v₂(y)`. If `A ≠ B`, the sum has
2-adic valuation `min A B`. If `A = B`, the two reduced terms are odd
powers with even exponents, so both are congruent to one modulo four.
Their sum contributes exactly one further factor of two. In each case
an odd perfect-power exponent must divide the displayed valuation.
Removing the power of two leaves an odd root. It suffices to check
prime exponents, since an odd composite exponent has an odd prime divisor.
-/

namespace OMA.R_oeis_a373867_R1_H3_R1_H1_R1_H2_R1

private theorem write_power (x k : ℕ) :
    x^k = 2^(x.factorization 2*k) * (ordCompl[2] x)^k := by
  calc
    x^k = (2^(x.factorization 2) * ordCompl[2] x)^k :=
      congrArg (fun t : ℕ => t^k) (Nat.ordProj_mul_ordCompl_eq_self x 2).symm
    _ = _ := by rw [mul_pow,pow_mul]

private theorem odd_part {x : ℕ} (hx : x ≠ 0) : Odd (ordCompl[2] x) := by
  exact Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two hx h.two_dvd)

private theorem odd_power_mod_four {u n : ℕ} (hu : Odd u) (hn : Even n) : u^n%4=1 := by
  have hr : u%4=1 ∨ u%4=3 := by
    have ho := Nat.odd_iff.mp hu
    omega
  have hsq : u^2 ≡ 1 [MOD 4] := by
    have h := (Nat.mod_modEq u 4).symm.pow 2
    change u^2%4=(u%4)^2%4 at h
    rcases hr with h₁ | h₁ <;> rw [h₁] at h <;> exact h
  obtain ⟨j,rfl⟩ := hn
  have h := hsq.pow j
  change (u^2)^j%4=(1^j : ℕ)%4 at h
  rw [← two_mul,pow_mul]
  simpa only [one_pow,Nat.one_mod] using h

private theorem strip_power {k o z n : ℕ} (ho : Odd o) (hn : 0<n)
    (h : z^n = 2^k*o) : n∣k ∧ ∃ t : ℕ, Odd t ∧ t^n=o := by
  have ho0 : 0<o := ho.pos
  have hndvd : ¬ 2∣o := fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
  have htwo : 0 < (2 : ℕ)^k := Nat.two_pow_pos k
  have hz : z ≠ 0 := by
    intro hz
    have hpos : 0<(2:ℕ)^k*o := Nat.mul_pos htwo ho0
    rw [hz,zero_pow hn.ne'] at h
    exact hpos.ne' h.symm
  have hv := congrArg (fun t : ℕ => t.factorization 2) h
  rw [Nat.factorization_pow,Nat.factorization_mul htwo.ne' ho0.ne',
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hndvd,add_zero] at hv
  change n*z.factorization 2=k at hv
  have hzpow := write_power z n
  rw [Nat.mul_comm (z.factorization 2) n,hv] at hzpow
  exact ⟨⟨z.factorization 2,hv.symm⟩,ordCompl[2] z,odd_part hz,
    Nat.eq_of_mul_eq_mul_left htwo (hzpow.symm.trans h)⟩

private theorem factor_out {m a : ℕ} (ha : m≤a) (p : ℕ) :
    2^a*p=2^m*(2^(a-m)*p) := by
  calc
    2^a*p = 2^(m+(a-m))*p := by rw [Nat.add_sub_of_le ha]
    _ = _ := by rw [pow_add,mul_assoc]

private theorem odd_after_min {a b p q : ℕ} (hab : a≠b) (hp : Odd p) (hq : Odd q) :
    Odd (2^(a-min a b)*p + 2^(b-min a b)*q) := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le,Nat.sub_self,pow_zero,one_mul]
    exact hp.add_even (((even_two : Even (2 : ℕ)).pow_of_ne_zero (by omega)).mul_right q)
  · rw [min_eq_right h.le,Nat.sub_self,pow_zero,one_mul]
    exact (((even_two : Even (2 : ℕ)).pow_of_ne_zero (by omega)).mul_right p).add_odd hq

private theorem odd_half {p q : ℕ} (hp : p%4=1) (hq : q%4=1) :
    Odd ((p+q)/2) ∧ 2*((p+q)/2)=p+q :=
  ⟨Nat.odd_iff.mpr (by omega),by omega⟩

/-- Unequal valuations. Only exponents dividing the smaller valuation and
powers of an odd root in the reduced expression remain. -/
def H1 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) →
  (¬ ∃ a : ℕ, x = 2^a) →
  let A := x.factorization 2*y
  let B := y.factorization 2*x
  A≠B → ∀ n : ℕ, n.Prime → n≠2 → n∣min A B →
    ∀ t : ℕ, Odd t →
      2^(A-min A B)*(ordCompl[2] x)^y + 2^(B-min A B)*(ordCompl[2] y)^x ≠ t^n

/-- Equal valuations. One further factor of two is forced, so the possible
exponents divide the common valuation plus one and are coprime to both bases. -/
def H2 : Prop := ∀ x y : ℕ, 1 < x → x < y → x % 2 = 0 → y % 2 = 0 →
  ¬ ((x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)) →
  (¬ ∃ a : ℕ, x = 2^a) →
  let A := x.factorization 2*y
  let B := y.factorization 2*x
  A=B → x.factorization 2 < y.factorization 2 →
  (x.factorization 2).factorization 2 + y.factorization 2 =
    (y.factorization 2).factorization 2 + x.factorization 2 →
  ∀ n : ℕ, n.Prime → n≠2 → n∣(A+1) → n.Coprime x → n.Coprime y →
    ∀ t : ℕ, Odd t → ((ordCompl[2] x)^y + (ordCompl[2] y)^x)/2 ≠ t^n

theorem main : H1 → H2 → OMA.R_oeis_a373867_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 x y hx hxy hx2 hy2 he hxp z n hn hn2 heq
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have hp2 : p≠2 := by
    intro h
    subst p
    have hodd := Nat.odd_iff.mp hn
    omega
  obtain ⟨k,hk⟩ := hpn
  have heq' : x^y+y^x = (z^k)^p := by
    rw [← pow_mul,Nat.mul_comm k p,← hk]
    exact heq
  let A := x.factorization 2*y
  let B := y.factorization 2*x
  let P := (ordCompl[2] x)^y
  let Q := (ordCompl[2] y)^x
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hxo := odd_part hx0
  have hyo := odd_part hy0
  have hP : Odd P := hxo.pow
  have hQ : Odd Q := hyo.pow
  have hsum : x^y+y^x = 2^A*P + 2^B*Q := by
    rw [write_power x y,write_power y x]
  by_cases hab : A=B
  · have hp4 : P%4=1 := odd_power_mod_four (odd_part (by omega : x≠0)) (Nat.even_iff.mpr hy2)
    have hq4 : Q%4=1 := odd_power_mod_four (odd_part (by omega : y≠0)) (Nat.even_iff.mpr hx2)
    have ho : Odd ((P+Q)/2) := Nat.odd_iff.mpr (by omega)
    have hdouble : 2*((P+Q)/2)=P+Q := by omega
    have hdecomp : x^y+y^x = 2^(A+1)*((P+Q)/2) := by
      rw [hsum,← hab,← mul_add,pow_succ,mul_assoc,hdouble]
    obtain ⟨hd,t,ht,hpow⟩ := strip_power ho hp.pos (heq'.symm.trans hdecomp)
    have consecutive : (A+1).Coprime A := Nat.coprime_self_add_left.mpr (by simp)
    have hcop : p.Coprime A := consecutive.of_dvd_left hd
    have hxdiv : x ∣ A := by
      rw [hab]
      exact dvd_mul_left _ _
    have hydiv : y ∣ A := dvd_mul_left _ _
    have axpos : 0 < x.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hx0 (Nat.dvd_iff_mod_eq_zero.mpr hx2)
    have aypos : 0 < y.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hy0 (Nat.dvd_iff_mod_eq_zero.mpr hy2)
    have hlt : x.factorization 2 < y.factorization 2 := by
      by_contra! h
      have hless := Nat.mul_lt_mul_of_pos_left hxy axpos
      have hmore := Nat.mul_le_mul_right x h
      dsimp [A,B] at hab
      omega
    have hval := congrArg (fun j : ℕ => j.factorization 2) hab
    dsimp [A,B] at hval
    rw [Nat.factorization_mul axpos.ne' hy0,
      Nat.factorization_mul aypos.ne' hx0,Finsupp.add_apply,Finsupp.add_apply] at hval
    exact h2 x y hx hxy hx2 hy2 he hxp hab hlt hval p hp hp2 hd
      (hcop.of_dvd_right hxdiv) (hcop.of_dvd_right hydiv) t ht hpow.symm
  · let m := min A B
    let o := 2^(A-m)*P+2^(B-m)*Q
    have ho : Odd o := odd_after_min hab hP hQ
    have hdecomp : x^y+y^x = 2^m*o := by
      rw [hsum,factor_out (min_le_left A B) P,factor_out (min_le_right A B) Q,← mul_add]
    obtain ⟨hd,t,ht,hpow⟩ := strip_power ho hp.pos (heq'.symm.trans hdecomp)
    exact h1 x y hx hxy hx2 hy2 he hxp hab p hp hp2 hd t ht hpow.symm

end OMA.R_oeis_a373867_R1_H3_R1_H1_R1_H2_R1
