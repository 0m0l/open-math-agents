import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1

/-! Any odd prime divisor of the exponent must divide the totient of the
squarefree odd companion. Removing that prime from the exponent would
otherwise preserve every prime divisor of the companion, which is too large
to divide the smaller power plus one. The totient equation then gives
prime-specific congruences for the base. -/

-- Credit: @TheBeems

namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a376337
open scoped BigOperators

private theorem totient_relations {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 4 ≤ a) (haEven : Even a) (hTerm : IsTerm (p^a)) :
    let m := (p^a+1)/2
    Odd m ∧ 2*m = p^a+1 ∧ 2*m.totient = (p-1)*p^(a-1)+2 ∧
      2*m+1 = 2*m.totient+p^(a-1) := by
  let m := (p^a+1)/2
  obtain ⟨j, hj⟩ := haEven
  have hpMod : p ≡ 3 [MOD 4] := hp4
  have hpSq : p^2 ≡ 1 [MOD 4] := (hpMod.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
  have hMod : p^a ≡ 1 [MOD 4] := by
    rw [show a = 2*j by omega, pow_mul]
    simpa only [one_pow] using hpSq.pow j
  have hRem : p^a % 4 = 1 := hMod
  have hm : 2*m = p^a+1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨m/2, by dsimp [m]; omega⟩
  have hNat : (p^a).totient+2 = 2*(p^a+1).totient := by
    have hQ : (Nat.totient (p^a) : ℚ)+2 = 2*(Nat.totient (p^a+1) : ℚ) := by
      linear_combination 2 * hTerm.2
    exact_mod_cast hQ
  rw [← hm, Nat.totient_two_mul_of_odd hmOdd, Nat.totient_prime_pow hp (by omega : 0 < a)] at hNat
  have hPhi : 2*m.totient = (p-1)*p^(a-1)+2 := by
    simpa only [mul_comm (p^(a-1)) (p-1)] using hNat.symm
  have hPow : p^a = p*p^(a-1) := by
    calc
      _ = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hSplit : (p-1)*p^(a-1)+p^(a-1) = p*p^(a-1) := by
    calc
      _ = (p-1+1)*p^(a-1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hGap : 2*m+1 = 2*m.totient+p^(a-1) := by omega
  exact ⟨hmOdd, hm, hPhi, hGap⟩

private theorem coprime_odd_companion {p P m : ℕ} (hP : 0 < P) (hOdd : Odd m)
    (hPlus : p+1 ∣ P+1) (hm : 2*m = p*P+1) (hGap : 2*m+1 = 2*m.totient+P) :
    m.Coprime m.totient := by
  let g := m.gcd m.totient
  have hgM : g ∣ m := Nat.gcd_dvd_left _ _
  have hgPhi : g ∣ m.totient := Nat.gcd_dvd_right _ _
  have hgMinus : g ∣ P-1 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hgM 2) (dvd_mul_of_dvd_right hgPhi 2)
    rwa [show 2*m-2*m.totient = P-1 by omega] at h
  have hgPp : g ∣ p+1 := by
    have hgBig : g ∣ p*P+1 := hm ▸ dvd_mul_of_dvd_right hgM 2
    have h := Nat.dvd_sub hgBig (dvd_mul_of_dvd_right hgMinus p)
    have he : p*(P-1)+p = p*P := calc
      _ = p*(P-1)+p*1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hP]
    rwa [show p*P+1-p*(P-1) = p+1 by omega] at h
  have hgTwo : g ∣ 2 := by
    have h := Nat.dvd_sub (hgPp.trans hPlus) hgMinus
    rwa [show P+1-(P-1) = 2 by omega] at h
  change g = 1
  rcases (Nat.dvd_prime Nat.prime_two).mp hgTwo with he | h2
  · exact he
  · exact (hOdd.not_two_dvd_nat (h2 ▸ hgM)).elim

private theorem squarefree_of_coprime_totient {m : ℕ} (hc : m.Coprime m.totient) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hqD : q ∣ m := (dvd_mul_left q q).trans hq2
  have hqMul : q ∣ (q^2).totient := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2-1 = 1 by decide, pow_one]
    exact dvd_mul_right q (q-1)
  have hqPhi := hqMul.trans (Nat.totient_dvd_of_dvd (show q^2 ∣ m by simpa only [pow_two] using hq2))
  have hone := Nat.dvd_gcd hqD hqPhi
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hone
  exact hq.not_dvd_one hone

private theorem odd_prime_exponent_dvd_totient {p a m l : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (hm : 2*m = p^a+1) (hs : Squarefree m) (hl : l.Prime) (hl2 : l ≠ 2) (haD : l ∣ a) :
    l ∣ m.totient := by
  by_contra hNot
  obtain ⟨b,hb⟩ := haD
  have hbPos : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [hb,e] at ha)
  have hExp : a=b*l := by rw [hb, mul_comm]
  have hEach (q : ℕ) (hq : q ∈ m.primeFactors) : q ∣ p^b+1 := by
    have hqP := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqP⟩
    let z : ZMod q := -(p : ZMod q)^b
    have hDiv : q ∣ p^a+1 := hm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
    have hz : (p : ZMod q)^a+1=0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (p^a+1) q).mpr hDiv
    have hpPow : (p : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
    have hzL : z^l=1 := calc
      _ = ((-1 : ZMod q)*(p : ZMod q)^b)^l := by simp [z]
      _ = (-1 : ZMod q)^l * (p : ZMod q)^(b*l) := by rw [mul_pow, ← pow_mul]
      _ = 1 := by rw [(hl.odd_of_ne_two hl2).neg_one_pow, ← hExp, hpPow]; ring
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow hl.ne_zero] at hzL
      exact zero_ne_one hzL
    have hF := ZMod.pow_card_sub_one_eq_one hz0
    have hOrder : orderOf z = 1 := by
      rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hzL) with h | h
      · exact h
      · have hqPhi : q-1 ∣ m.totient := by
          simpa only [Nat.totient_prime hqP] using Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
        have hDegree := orderOf_dvd_of_pow_eq_one hF
        rw [h] at hDegree
        exact (hNot (hDegree.trans hqPhi)).elim
    have hOne := orderOf_eq_one_iff.mp hOrder
    have hZero : (p : ZMod q)^b+1=0 := by dsimp [z] at hOne; linear_combination -hOne
    apply (ZMod.natCast_eq_zero_iff (p^b+1) q).mp
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hZero
  have hSmaller : m ∣ p^b+1 := by
    have hSub : m.primeFactors ⊆ (p^b+1).primeFactors := by
      intro q hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hEach q hq, by positivity⟩
    have h := (Nat.prod_primeFactors_dvd_iff (show p^b+1 ≠ 0 by positivity)).mpr hSub
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  let T := p^b
  have hT : 2 ≤ T := calc
    _ ≤ p^1 := by simpa only [pow_one] using hp
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < p) hbPos
  have hTp : 0 < T := by omega
  have hT3 : T^3 ≤ T^l := Nat.pow_le_pow_right hTp (by have := hl.two_le; omega)
  have hSquare := Nat.mul_le_mul_right T hT
  have hCube := Nat.mul_le_mul_right (T^2) hT
  have hGrow : 4*T ≤ T^3 := by nlinarith only [hSquare, hCube]
  have hEq : p^a = T^l := by rw [hExp, pow_mul]
  have hM : m ≤ T+1 := Nat.le_of_dvd (by positivity) hSmaller
  rw [hEq] at hm
  omega

private theorem base_mod_of_dvd_totient {p a m l : ℕ} (hp : 0 < p) (ha : 0 < a) (hl : l.Prime)
    (hpL : ¬ l ∣ p) (haL : l-1 ∣ a) (hPhi : 2*m.totient = (p-1)*p^(a-1)+2)
    (hDiv : l ∣ m.totient) : (3 : ZMod l)*(p : ZMod l)=1 := by
  have : Fact l.Prime := ⟨hl⟩
  have hp0 : (p : ZMod l) ≠ 0 := fun h => hpL ((ZMod.natCast_eq_zero_iff p l).mp h)
  have hF := ZMod.pow_card_sub_one_eq_one hp0
  have hPower : (p : ZMod l)^a = 1 := by
    obtain ⟨i,hi⟩ := haL
    rw [hi, pow_mul, hF, one_pow]
  have hMul : (p : ZMod l)^(a-1)*(p : ZMod l) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel ha, hPower]
  have hCast := congrArg (fun n : ℕ => (n : ZMod l)) hPhi
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hCast
  have hz := (ZMod.natCast_eq_zero_iff m.totient l).mpr hDiv
  rw [Nat.cast_sub hp, Nat.cast_one, hz, mul_zero] at hCast
  have hZero : (((p : ZMod l)-1)*(p : ZMod l)^(a-1)+2)*(p : ZMod l) = 0 := by
    rw [← hCast, zero_mul]
  linear_combination hZero-((p : ZMod l)-1)*hMul

private theorem coprime_index {u m : ℕ} (ho : Odd m) (hc : m.Coprime m.totient)
    (hDiv : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ u → q ∣ m.totient) : u.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨q,hq,hqG⟩ := Nat.exists_prime_and_dvd h
  have hqM := hqG.trans (Nat.gcd_dvd_right u m)
  have hqU := hqG.trans (Nat.gcd_dvd_left u m)
  have hq2 : q ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hqM)
  have hOne := Nat.dvd_gcd hqM (hDiv q hq hq2 hqU)
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hOne
  exact hq.not_dvd_one hOne

private theorem index_properties {p u : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp11 : 11 ≤ p)
    (hu : 0 < u) (ht : IsTerm (p^(8*u))) :
    let m := (p^(8*u)+1)/2
    Squarefree m ∧ u.Coprime m ∧ ¬ 3 ∣ u ∧ (5 ∣ u → p%5=2) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) ∧
      (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1) := by
  let m := (p^(8*u)+1)/2
  let P := p^(8*u-1)
  have hp4 : p%4=3 := by
    have h : (p%8)%4=3 := by rw [hp8]
    simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)] using h
  have ha : 0 < 8*u := by omega
  have hEven : Even (8*u) := ⟨4*u, by omega⟩
  obtain ⟨ho,hm,hPhi,hGap⟩ := totient_relations hp hp4 (by omega : 4 ≤ 8*u) hEven ht
  change 2*m = p^(8*u)+1 at hm
  have hPrev : Odd (8*u-1) := ⟨4*u-1, by omega⟩
  have hPlus : p+1 ∣ P+1 := by
    simpa only [P, one_pow] using hPrev.nat_add_dvd_pow_add_pow p 1
  have hPow : p^(8*u) = p*P := by
    dsimp only [P]
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
    rw [mul_comm]
  have hProd : 2*m = p*P+1 := hm.trans (congrArg (·+1) hPow)
  have hC := coprime_odd_companion (show 0 < P by positivity) ho hPlus hProd hGap
  have hs := squarefree_of_coprime_totient hC
  have hDiv (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hlu : l ∣ u) : l ∣ m.totient :=
    odd_prime_exponent_dvd_totient hp.two_le ha hm hs hl hl2 (dvd_mul_of_dvd_right hlu 8)
  have hMod (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hlu : l ∣ u)
      (hlA : l-1 ∣ 8*u) (hlp : l ≠ p) : (3*p)%l=1 := by
    have hNot : ¬ l ∣ p := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)
    have hZ := base_mod_of_dvd_totient hp.pos ha hl hNot hlA hPhi (hDiv l hl hl2 hlu)
    have hZ' : ((3*p : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hZ
    have h := (ZMod.natCast_eq_natCast_iff' (3*p) 1 l).mp hZ'
    simpa only [Nat.mod_eq_of_lt hl.one_lt] using h
  have h3 : ¬ 3 ∣ u := by
    intro h
    have hBad := hMod 3 (by decide) (by decide) h (show 2 ∣ 8*u from ⟨4*u, by omega⟩) (by omega)
    omega
  have h5 : 5 ∣ u → p%5=2 := by
    intro h
    have hValue := hMod 5 (by decide) (by decide) h (show 4 ∣ 8*u from ⟨2*u, by omega⟩) (by omega)
    omega
  exact ⟨hs,coprime_index ho hC hDiv,h3,h5,hDiv,hMod⟩

/-- The index is a multiple of five and the base is two modulo five. -/
def H1 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → 5 ∣ u → p%5=2 →
  let m := (p^(8*u)+1)/2
  Squarefree m → u.Coprime m →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1) →
  ¬ IsTerm (p^(8*u))

/-- The index is prime to fifteen. -/
def H2 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → ¬ 5 ∣ u →
  let m := (p^(8*u)+1)/2
  Squarefree m → u.Coprime m →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1) →
  ¬ IsTerm (p^(8*u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p u hp hp8 hp11 hu ht
  obtain ⟨hs,hcop,h3,h5,hDiv,hMod⟩ := index_properties hp hp8 hp11 hu ht
  by_cases hu5 : 5 ∣ u
  · exact h1 p u hp hp8 hp11 hu h3 hu5 (h5 hu5) hs hcop hDiv hMod ht
  · exact h2 p u hp hp8 hp11 hu h3 hu5 hs hcop hDiv hMod ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1
