import OMAReductions.R_oeis_a373613_R2

-- Reduction oeis-a373613.R2.H2.R2 of step oeis-a373613.R2.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a373613_R2_H2_R2

/- Reuse the dyadic root and practical-number lemmas of @jh005479-sudo
and @timzbinden08-afk. For a repeated root modulo p², only the linear
condition modulo p is necessary, saving a factor p in the index. -/
open OMA.S_oeis_a373613 PracticalDecagonal

private theorem short_index (p a n : ℕ) (hp : 3 ≤ p) (hc : Nat.Coprime 2 p)
    (hd : p^2 ∣ 16*n+9) :
    ∃ k < 2^a*p, k*(4*k-3) ≡ n [MOD 2^a*p^2] := by
  have h8 : Nat.Coprime 8 p := hc.pow_left 3
  obtain ⟨v,hv⟩ := show 8 ∣ (Nat.chineseRemainder h8 0 3).val from Nat.dvd_of_mod_eq_zero (Nat.chineseRemainder h8 0 3).property.1
  have h3 := (Nat.chineseRemainder h8 0 3).property.2
  rw [hv] at h3
  obtain ⟨u,hu⟩ := root_two a n
  let x := Nat.chineseRemainder (hc.pow_left a) u v
  refine ⟨x.val,Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by omega),?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow a 2)).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index, (ZMod.natCast_eq_natCast_iff ..).mpr x.property.1, ← cast_index]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr hu
  · have hh : 8*x.val ≡ 3 [MOD p] := ((x.property.2).mul_left 8).trans h3
    have hs : (↑(p^2) : ℤ) ∣ (3-8*(x.val:ℤ))^2 := by
      have h := hh.dvd
      push_cast at *
      exact pow_dvd_pow_of_dvd h 2
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr hs
    have hn := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at he hn
    apply Nat.ModEq.cancel_left_of_coprime (c:=16) (hc.symm.pow 2 4)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,cast_index,Nat.cast_mul (α:=ZMod (p^2)) 16 n]
    push_cast
    linear_combination he - hn

private theorem dyadic (n p : ℕ) (hp : 3 ≤ p) (large : 13613214 ≤ n)
    (bound : 4*p^4 ≤ n) :
    ∃ a : ℕ, p ≤ 2*2^a ∧ 16 ≤ 2^a ∧ 4*(2^a*p)^2 ≤ n ∧ n < 16*(2^a*p)^2 := by
  let a := Nat.log 4 (n/(4*p^2))
  have pp : 0 < 4*p^2 := by positivity
  have pr : 4*p^2 ≤ n := by nlinarith [show 1 ≤ p^2 by nlinarith]
  have pos := Nat.div_pos pr pp
  have lo := (Nat.le_div_iff_mul_le pp).mp (Nat.pow_log_le_self 4 pos.ne')
  have hi := (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/(4*p^2)))
  have eq : 4^a = (2^a)^2 := by rw [← pow_mul,mul_comm a,pow_mul]; rfl
  change 4^a * _ ≤ n at lo
  change n < 4^(a+1) * _ at hi
  rw [eq] at lo
  rw [pow_succ,eq] at hi
  have hh : n < 16*(2^a*p)^2 := by nlinarith only [hi]
  have ple : p ≤ 2*2^a := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h.le
    have hu := Nat.pow_le_pow_left hm 2
    nlinarith only [hh,bound,hu]
  refine ⟨a,ple,?_,by nlinarith only [lo],hh⟩
  by_contra! h
  have hm : 2^a*p ≤ 15*30 := Nat.mul_le_mul (by omega) (by omega)
  nlinarith [Nat.pow_le_pow_left hm 2]

private theorem dyadic_sum (a : ℕ) : (∑ d ∈ (2^a : ℕ).divisors, d) + 1 = 2*2^a := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ,pow_succ]; omega

theorem repeated_root (n p : ℕ) (hp : p.Prime) (hd : p^2 ∣ 16*n+9)
    (large : 13613214 ≤ n) (bound : 4*p^4 ≤ n) : n ∉ S := by
  have hne : p ≠ 2 := by
    intro h
    subst p
    norm_num at hd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨a,ha,hs,lo,hi⟩ := dyadic n p hp3 large bound
  obtain ⟨k,hk,hr⟩ := short_index p a n hp3 (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hne)) hd
  let m := 2^a*p^2
  have hm : 0 < m := by dsimp [m]; positivity
  have h16 : 16 ∣ m := by
    have hh : 4 ≤ a := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 3 by omega)
      omega
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hh) _
  have hsig := abundant_base m hm h16
  have upper : n ≤ m*(∑ d ∈ m.divisors, d) := by
    have hp9 : 9 ≤ p^2 := by nlinarith
    have hh := Nat.mul_le_mul_left ((2^a*p)^2) hp9
    have hsq : 9*(2^a*p)^2 ≤ m*m := by dsimp [m]; nlinarith only [hh]
    nlinarith only [hi,hsq,Nat.mul_le_mul_left m hsig,Nat.zero_le ((2^a*p)^2)]
  have hklt : k*(4*k-3) < n := by
    have hh := Nat.mul_le_mul_left k (Nat.sub_le (4*k) 3)
    nlinarith only [hh,Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0),lo]
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hklt.le).mp hr
  have he : m*w+k*(4*k-3)=n := by dsimp [m]; omega
  have hw0 : 0 < w := by
    by_contra! hz
    rw [show w=0 by omega, mul_zero] at he
    omega
  have hwle : w ≤ ∑ d ∈ m.divisors, d :=
    Nat.le_of_mul_le_mul_left (le_trans (by omega : m*w ≤ n) upper) hm
  have hprac : IsPractical m := by
    have eq := dyadic_sum a
    have hfirst := practical_mul (practical_two_pow a) hp.pos (ha.trans_eq eq.symm)
    have hsum := sigma_mul_lower p (2^a) hp.pos (by positivity)
    rw [Nat.mul_comm p (2^a)] at hsum
    have hpos := one_le_sigma (m:=2^a) (by positivity)
    have hle := (Nat.le_mul_of_pos_right p hpos).trans hsum
    dsimp [m]
    rw [pow_two, ← mul_assoc]
    exact practical_mul hfirst hp.pos (by omega)
  intro hn
  exact hn.2 ⟨m*w,k,practical_mul hprac hw0 (by omega),he.symm⟩

/-- Exceptional values with squarefree discriminant. -/
def H1 : Prop := ∀ n ∈ S, n%15 ≠ 7 → n%15 ≠ 10 →
  Squarefree (16*n+9) → n ≤ 13613213

/-- The remaining square factors have a large prime base and a bounded cofactor. -/
def H2 : Prop := ∀ p c n : ℕ, p.Prime → 43 ≤ p → c < 64*p^2 →
  16*n+9 = p^2*c → n ∈ S → n%15 ≠ 7 → n%15 ≠ 10 → n ≤ 13613213

theorem main : H1 → H2 → OMA.R_oeis_a373613_R2.H2 := by
  intro h1 h2 n hn h7 h10
  by_cases sf : Squarefree (16*n+9)
  · exact h1 n hn h7 h10 sf
  rw [Nat.squarefree_iff_prime_squarefree] at sf
  push Not at sf
  obtain ⟨p,hp,hd⟩ := sf
  rw [← pow_two] at hd
  by_contra! h
  have hb : n < 4*p^4 := by
    by_contra! hg
    exact repeated_root n p hp hd h hg hn
  have h43 : 43 ≤ p := by
    by_contra! hg
    have := Nat.pow_le_pow_left (show p ≤ 42 by omega) 4
    omega
  obtain ⟨c,hc⟩ := hd
  have hlt : c < 64*p^2 := by
    by_contra! hge
    nlinarith only [Nat.mul_le_mul_left (p^2) hge,hc,show n+1 ≤ 4*p^4 by omega]
  exact h.not_ge (h2 p c n hp h43 hlt hc hn h7 h10)

end OMA.R_oeis_a373613_R2_H2_R2
