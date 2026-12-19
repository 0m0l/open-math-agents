import OMAReductions.R_oeis_a394410_R1_H2_R1

/-! A candidate divisor above the base plus one forces order exactly
twice the prime base. The quarter-power test then distinguishes the
even and odd multipliers in the candidate divisor. -/
namespace OMA.R_oeis_a394410_R1_H2_R1_H2_R1
open OMA.S_oeis_a394410

private theorem localOrder {p j : ℕ} (hp : p.Prime) (hj : 0<j)
    (hq : (4*p*j+1).Prime) (hd : (4*p*j+1)∣p^p+1) :
    let q := 4*p*j+1
    orderOf (p:ZMod q)=2*p ∧ (p:ZMod q)^((q-1)/4)=(-1:ZMod q)^j := by
  let q := 4*p*j+1
  change orderOf (p:ZMod q)=2*p ∧ (p:ZMod q)^((q-1)/4)=(-1:ZMod q)^j
  let : Fact q.Prime := ⟨hq⟩
  have pl := hp.two_le
  have min := Nat.le_mul_of_pos_right p hj
  have qlarge : p+1<q := by dsimp [q]; nlinarith
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have sign : (p:ZMod q)^p = -1 := by linear_combination h
  have negOne : (-1:ZMod q)≠1 := by
    intro e
    have e' : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -e
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<q)
      ((ZMod.natCast_eq_zero_iff _ _).mp e')
  have sq : (p:ZMod q)^2≠1 := by
    intro e
    have product : ((p:ZMod q)-1)*((p:ZMod q)+1)=0 := by linear_combination e
    rcases mul_eq_zero.mp product with a|b
    · have cast : ((p-1:ℕ):ZMod q)=0 := by
        rw [Nat.cast_sub (by omega),Nat.cast_one]
        exact a
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0<p-1) (by omega : p-1<q)
        ((ZMod.natCast_eq_zero_iff _ _).mp cast)
    · have cast : ((p+1:ℕ):ZMod q)=0 := by push_cast; exact b
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0<p+1) qlarge
        ((ZMod.natCast_eq_zero_iff _ _).mp cast)
  constructor
  · apply orderOf_eq_of_pow_and_pow_div_prime (by omega : 0<2*p)
    · rw [mul_comm,pow_mul,sign]
      norm_num
    · intro l hl ld
      rcases hl.dvd_mul.mp ld with h|h
      · have eq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
        subst l
        rw [Nat.mul_div_cancel_left _ (by decide : 0<2),sign]
        exact negOne
      · have eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp h
        subst l
        rw [Nat.mul_div_cancel _ hp.pos]
        exact sq
  · have exp : (q-1)/4=p*j := by
      change (4*p*j+1-1)/4=p*j
      rw [Nat.add_sub_cancel,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<4)]
    rw [exp,pow_mul,sign]

def H1 : Prop := ∀ n : ℕ, 11≤n → (a n).Prime → a n%8=5 →
  let p := a n
  ∀ j : ℕ, 0<j → Even j → let q := 4*p*j+1
    q.Prime → q^2≤(p^p+1)/(p+1) → orderOf (p:ZMod q)=2*p →
    (p:ZMod q)^((q-1)/4)=1 → ¬q∣p^p+1

def H2 : Prop := ∀ n : ℕ, 11≤n → (a n).Prime → a n%8=5 →
  let p := a n
  ∀ j : ℕ, 0<j → Odd j → let q := 4*p*j+1
    q.Prime → q^2≤(p^p+1)/(p+1) → orderOf (p:ZMod q)=2*p →
    (p:ZMod q)^((q-1)/4)=-1 → ¬q∣p^p+1

theorem main : H1 → H2 → OMA.R_oeis_a394410_R1_H2_R1.H2 := by
  intro first second n hn hp ho
  dsimp only
  intro j hj hq bound div
  obtain ⟨ord,phase⟩ := localOrder hp hj hq div
  rcases Nat.even_or_odd j with even|odd
  · exact first n hn hp ho j hj even hq bound ord
      (phase.trans even.neg_one_pow) div
  · exact second n hn hp ho j hj odd hq bound ord
      (phase.trans odd.neg_one_pow) div

end OMA.R_oeis_a394410_R1_H2_R1_H2_R1
