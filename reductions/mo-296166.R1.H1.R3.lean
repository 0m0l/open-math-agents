import OMAReductions.R_mo_296166_R1

/-!
# Inner order restrictions for the positive Mersenne branch

For a viable exponent d, the order of 2 modulo d divides du-1 and is
coprime to d, with neither 3 nor 4 dividing the order. When d is prime,
a composite outer divisor gives strictly ordered coefficients a < b.
The order and parity restrict a+b+2ab-1 and yield an order-dependent
lower bound on u.

Credit: @pRizz. The modulo-eight shape argument follows
@AlfredMelson's earlier sign reduction of this step.
-/

namespace OMA.R_mo_296166_R1_H1_R3

/-! Restrictions on the base-two order at the inner exponent. -/

open OMA.S_mo_296166
namespace MersenneInnerOrder

private theorem outer_mod4 {d u c : ℕ} (hd : Odd d) (hu : Odd u)
    (he : 2^d-1 = (2*(d*u)+1)*c) : d*u % 4 = 3 := by
  let m := d*u
  let N := 2*m+1
  have hN : Odd N := ⟨m,rfl⟩
  have hm := Nat.odd_iff.mp (hd.mul hu)
  have hpos : 0 < 2^d := by positivity
  have heq : 2^d = N*c+1 := by change 2^d-1 = N*c at he; omega
  have hn : (2:ℕ)^d ≡ 1 [MOD N] := by
    rw [heq]
    simp [Nat.ModEq, Nat.add_mod]
  have hz : (2:ℤ)^d ≡ 1 [ZMOD N] := by
    exact_mod_cast (Int.natCast_modEq_iff.mpr hn)
  have h := jacobiSym.mod_left' hz
  rw [jacobiSym.pow_left, jacobiSym.one_left, jacobiSym.at_two hN,
    ZMod.χ₈_nat_eq_if_mod_eight] at h
  have hn3 : N%8 ≠ 3 := by
    intro he3
    simp [Nat.odd_iff.mp hN, he3, hd.neg_one_pow] at h
  dsimp [N,m] at *
  omega

private theorem mod_three_excluded {d N : ℕ} (hd : Odd d) (h : N ∣ 2^d-1) :
    ¬3 ∣ N := by
  intro h3
  have hp : 0 < 2^d := by positivity
  have h1 : (2:ℕ)^d ≡ 1 [MOD 3] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ (2:ℕ)^d)).mpr (dvd_trans h3 h)).symm
  have a : (2:ℤ)^d ≡ 1 [ZMOD 3] := by
    exact_mod_cast (Int.natCast_modEq_iff.mpr h1)
  have b : (2:ℤ) ≡ -1 [ZMOD 3] := by decide
  have bb : (2:ℤ)^d ≡ -1 [ZMOD 3] := by simpa only [hd.neg_one_pow] using b.pow d
  exact (by decide : ¬ ((1:ℤ) ≡ -1 [ZMOD 3])) (a.symm.trans bb)

theorem restrictions {d u c : ℕ} (od : Odd d) (ou : Odd u)
    (he : 2^d-1 = (2*(d*u)+1)*c) (hs : StrongProbablePrime (d*u)) :
    d*u % 4 = 3 ∧ orderOf (2 : ZMod d) ∣ d*u-1 ∧
      d.Coprime (orderOf (2 : ZMod d)) ∧ ¬3 ∣ orderOf (2 : ZMod d) ∧
      ¬4 ∣ orderOf (2 : ZMod d) := by
  let m := d*u
  let t := orderOf (2 : ZMod d)
  have hm : m%4 = 3 := outer_mod4 od ou he
  have hhalf : m = 2*(m/2)+1 := by omega
  have hh : Odd (m/2) := Nat.odd_iff.mpr (by omega)
  have hsign := OMA.R_mo_296166_R1.strong_sign hs hhalf hh
  have hpow : (2 : ZMod m)^(m-1) = 1 := by
    rw [show m-1 = (m/2)*2 by omega, pow_mul]
    rcases hsign with hp | hn
    · rw [hp, one_pow]
    · rw [hn, neg_one_sq]
  have hnat : (2:ℕ)^(m-1) ≡ 1 [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hpow)
  have hred := hnat.of_dvd (show d ∣ m by exact dvd_mul_right _ _)
  have hmod : (2 : ZMod d)^(m-1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hred
  have ht : t ∣ m-1 := orderOf_dvd_of_pow_eq_one hmod
  have hcop : d.Coprime t := by
    change Nat.gcd d t = 1
    have hgd := Nat.gcd_dvd_left d t
    have hgt := Nat.gcd_dvd_right d t
    have hgm : Nat.gcd d t ∣ m := dvd_mul_of_dvd_left hgd u
    have hsub := Nat.dvd_sub hgm (dvd_trans hgt ht)
    rw [show m-(m-1)=1 by omega] at hsub
    simpa only [Nat.dvd_one] using hsub
  have hN : 2*m+1 ∣ 2^d-1 := he ▸ dvd_mul_right _ _
  refine ⟨hm,ht,hcop,?_,?_⟩
  · intro ht3
    have hrem := Nat.mod_eq_zero_of_dvd (dvd_trans ht3 ht)
    exact mod_three_excluded od hN (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
  · intro ht4
    have hrem := Nat.mod_eq_zero_of_dvd (dvd_trans ht4 ht)
    omega

theorem prime_factor_form {d p N : ℕ} (hd : d.Prime) (od : Odd d) (hp : p.Prime)
    (hn : p ∣ N) (hodd : Odd N) (hM : N ∣ 2^d-1) :
    ∃ a, 1 ≤ a ∧ p = 2*d*a+1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hn
    obtain ⟨j,hj⟩ := hodd
    omega
  have hpd := dvd_trans hn hM
  have hpos : 0 < 2^d := by positivity
  have hnat : (2:ℕ)^d ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ (2:ℕ)^d)).mpr hpd).symm
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact d.Prime := ⟨hd⟩
  have hz : (2 : ZMod p)^d = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hnat
  have hne : (2 : ZMod p) ≠ 1 := by
    intro h
    have hbad : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero hbad
  have h0 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hd.ne_zero] at hz
    exact zero_ne_one hz
  have horder := ZMod.orderOf_dvd_card_sub_one h0
  rw [orderOf_eq_prime hz hne] at horder
  have htwo : 2*d ∣ p-1 := by
    apply (Nat.coprime_two_left.mpr od).mul_dvd_of_dvd_of_dvd _ horder
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp2
    exact ⟨a,by omega⟩
  obtain ⟨a,ha⟩ := htwo
  have he : p = 2*d*a+1 := by have := hp.two_le; omega
  refine ⟨a, ?_, he⟩
  by_contra! h
  have hzero : a = 0 := by omega
  rw [hzero, mul_zero, zero_add] at he
  exact hp.ne_one he

end MersenneInnerOrder

/-! A prime exponent forces a two-factor coefficient identity and an order window. -/

open OMA.S_mo_296166 MersenneInnerOrder
namespace MersennePrimeExponent

theorem coefficient_form {d u c : ℕ} (hd : d.Prime) (od : Odd d) (hu : 3 ≤ u)
    (ou : Odd u) (he : 2^d-1 = (2*(d*u)+1)*c) (hn : ¬ (2*(d*u)+1).Prime) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ (2*d*a+1).Prime ∧ u = a+b+2*d*a*b := by
  let N := 2*(d*u)+1
  let p := N.minFac
  have hN : 1 < N := by dsimp [N]; nlinarith [hd.two_le]
  have hdpos := hd.pos
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hpn : p ∣ N := Nat.minFac_dvd N
  have ho : Odd N := ⟨d*u,rfl⟩
  have hM : N ∣ 2^d-1 := he ▸ dvd_mul_right _ _
  obtain ⟨a,ha,hpa⟩ := prime_factor_form hd od hp hpn ho hM
  obtain ⟨q,hq⟩ := hpn
  have hpq : p ≤ q := by
    have hs : p*p ≤ N := by
      simpa only [p,pow_two] using Nat.minFac_sq_le_self (show 0<N by omega) hn
    rw [hq] at hs
    exact Nat.le_of_mul_le_mul_left hs hp.pos
  have hq1 : 1 ≤ q := (by decide : 1 ≤ 2).trans (hp.two_le.trans hpq)
  have hpm : p ≡ 1 [MOD 2*d] := by
    rw [hpa]
    simp [Nat.ModEq, Nat.add_mod]
  have hNm : N ≡ 1 [MOD 2*d] := by
    change (2*(d*u)+1) ≡ 1 [MOD 2*d]
    rw [← Nat.mul_assoc]
    simp [Nat.ModEq, Nat.add_mod]
  have hqm : q ≡ 1 [MOD 2*d] := by
    rw [hq] at hNm
    simpa only [one_mul] using (hpm.mul_right q).symm.trans hNm
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hq1).mp hqm.symm
  have hqb : q = 2*d*b+1 := by omega
  have hab : a ≤ b := by
    rw [hpa,hqb] at hpq
    have hmul : (2*d)*a ≤ (2*d)*b := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hEq : (2*d)*u+1 = (2*d)*(a+b+2*d*a*b)+1 := by
    calc
      _ = N := by dsimp [N]; ring
      _ = _ := by rw [hq,hpa,hqb]; ring
  have heq : u = a+b+2*d*a*b :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel hEq)
  have hlt : a < b := by
    by_contra! h
    have hsame : b = a := by omega
    rw [hsame] at heq
    obtain ⟨v,hv⟩ := ou
    have hterm : 2*d*a*a = 2*(d*a*a) := by ring
    omega
  exact ⟨a,b,ha,hlt,hpa ▸ hp,heq⟩

theorem order_at_prime {d u : ℕ} (hd : d.Prime) (od : Odd d) (hu : 1 ≤ u)
    (h : orderOf (2 : ZMod d) ∣ d*u-1) :
    orderOf (2 : ZMod d) ∣ u-1 ∧ orderOf (2 : ZMod d) ∣ d-1 := by
  let _ : Fact d.Prime := ⟨hd⟩
  have h3 : 2 < d := by
    have hodd := Nat.odd_iff.mp od
    have := hd.two_le
    omega
  have hz : (2 : ZMod d) ≠ 0 := by
    intro hzero
    have hdiv : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using hzero)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hdvd := ZMod.orderOf_dvd_card_sub_one hz
  have hmul : orderOf (2 : ZMod d) ∣ (d-1)*u := dvd_mul_of_dvd_left hdvd u
  have heq : d*u-1 = (d-1)*u+(u-1) := by
    have hdpos := hd.pos
    have hle : u ≤ d*u := Nat.le_mul_of_pos_left u hdpos
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  rw [heq] at h
  exact ⟨(Nat.dvd_add_iff_right hmul).mpr h,hdvd⟩

private theorem coefficient_arithmetic {d u a b : ℕ} (hd : 1 ≤ d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : u = a+b+2*d*a*b) :
    u-1 = (a+b+2*a*b-1)+(d-1)*(2*a*b) ∧
      a+b+2*a*b-1 ≤ 3*(a*b) := by
  have hmul : 2*d*a*b = (d-1)*(2*a*b)+2*a*b := by
    conv_lhs => rw [show d = (d-1)+1 by omega]
    ring
  have hsum : a+b ≤ a*b+1 := by
    obtain ⟨x,rfl⟩ : ∃ x : ℕ, a=x+1 := ⟨a-1,by omega⟩
    obtain ⟨y,rfl⟩ : ∃ y : ℕ, b=y+1 := ⟨b-1,by omega⟩
    nlinarith only [Nat.zero_le (x*y)]
  constructor
  · rw [h, hmul]
    omega
  · rw [mul_assoc 2 a b]
    omega

theorem coefficient_order {d u a b t : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : u = a+b+2*d*a*b) (hu : t ∣ u-1) (ht : t ∣ d-1) :
    t ∣ a+b+2*a*b-1 := by
  rw [(coefficient_arithmetic hd ha hb h).1] at hu
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ht (2*a*b))).mpr hu

theorem coefficient_parity_order {d u a b t : ℕ} (od : Odd d) (ou : Odd u)
    (hm : d*u%4=3) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hu : u = a+b+2*d*a*b) (hC : t ∣ a+b+2*a*b-1) :
    Nat.lcm (if d%4=3 then 4 else 2) t ∣ a+b+2*a*b-1 := by
  let C := a+b+2*a*b-1
  have hEq := (coefficient_arithmetic od.pos ha hb hu).1
  have hmod (s : ℕ) (hU : s ∣ u-1) (hD : s ∣ (d-1)*(2*a*b)) : s ∣ C := by
    rw [hEq] at hU
    exact (Nat.dvd_add_iff_left hD).mpr hU
  have hpow : (if d%4=3 then 4 else 2) ∣ C := by
    by_cases hd4 : d%4=3
    · rw [if_pos hd4]
      refine hmod 4 ?_ ?_
      · rw [Nat.dvd_iff_mod_eq_zero]
        rw [Nat.mul_mod, hd4] at hm
        omega
      · obtain ⟨j,hj⟩ := od
        have hd1 : d-1=2*j := by omega
        rw [hd1,show (2*j)*(2*a*b) = 4*(j*a*b) by ring]
        exact dvd_mul_right _ _
    · rw [if_neg hd4]
      refine hmod 2 ?_ ?_
      · obtain ⟨j,hj⟩ := ou
        have hp : u-1=2*j := by omega
        rw [hp]
        exact dvd_mul_right _ _
      · refine ⟨(d-1)*(a*b),?_⟩
        ring
  exact Nat.lcm_dvd hpow hC

theorem prime_order_window {d u c : ℕ} (hd : d.Prime) (od : Odd d) (hu : 3 ≤ u)
    (ou : Odd u) (he : 2^d-1 = (2*(d*u)+1)*c) (hs : StrongProbablePrime (d*u))
    (hsmall : 3*(u-1) <
      (2*d+1)*Nat.lcm (if d%4=3 then 4 else 2) (orderOf (2 : ZMod d))) :
    (2*(d*u)+1).Prime := by
  by_contra hn
  obtain ⟨a,b,ha,hab,_,hcoef⟩ := coefficient_form hd od hu ou he hn
  have hr := restrictions od ou he hs
  obtain ⟨huorder,hdorder⟩ := order_at_prime hd od (by omega) hr.2.1
  have hb := ha.trans hab.le
  have hC := coefficient_order hd.pos ha hb hcoef huorder hdorder
  have hparity := coefficient_parity_order od ou hr.1 ha hb hcoef hC
  let L := Nat.lcm (if d%4=3 then 4 else 2) (orderOf (2 : ZMod d))
  let C := a+b+2*a*b-1
  have hL : L ≤ C := Nat.le_of_dvd (by dsimp [C]; omega) hparity
  obtain ⟨hEq, hmax⟩ := coefficient_arithmetic hd.pos ha hb hcoef
  change u-1 = C+(d-1)*(2*a*b) at hEq
  change C ≤ 3*(a*b) at hmax
  have hlarge : (2*d+1)*C ≤ 3*(u-1) := by
    rw [hEq, show 2*d+1 = 3+2*(d-1) by have := hd.pos; omega, Nat.add_mul, Nat.mul_add]
    apply Nat.add_le_add_left
    calc
      2*(d-1)*C ≤ 2*(d-1)*(3*(a*b)) := Nat.mul_le_mul_left _ hmax
      _ = 3*((d-1)*(2*a*b)) := by ring
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hL).trans hlarge)) hsmall

end MersennePrimeExponent

/-! Composite and prime exponent branches with the exact inner order restrictions. -/

open OMA.S_mo_296166 MersenneInnerOrder MersennePrimeExponent

/-- Composite exponents whose inner order is coprime to the exponent,
not divisible by three or four, and divides the inner Fermat exponent. -/
def H1 : Prop := ∀ d u c : ℕ, 1 < d → ¬d.Prime → Odd d → 3 ≤ u → Odd u → 3 ≤ c →
    d*u % 4 = 3 →
    d.Coprime (orderOf (2 : ZMod d)) →
    (¬3 ∣ orderOf (2 : ZMod d)) → (¬4 ∣ orderOf (2 : ZMod d)) →
    orderOf (2 : ZMod d) ∣ d*u-1 →
    2^d-1 = (2*(d*u)+1)*c →
    StrongProbablePrime (d*u) → (2*(d*u)+1).Prime

/-- For prime exponents, rule out a pair of strictly ordered coefficients
that passes the inner order congruence beyond the proved window. -/
def H2 : Prop := ∀ d u c a b : ℕ, d.Prime → Odd d →
    3 ≤ u → Odd u → 3 ≤ c → d*u % 4 = 3 →
    (¬3 ∣ orderOf (2 : ZMod d)) → (¬4 ∣ orderOf (2 : ZMod d)) →
    1 ≤ a → a < b → (2*d*a+1).Prime → u = a+b+2*d*a*b →
    Nat.lcm (if d%4=3 then 4 else 2) (orderOf (2 : ZMod d)) ∣ a+b+2*a*b-1 →
    (2*d+1)*Nat.lcm (if d%4=3 then 4 else 2) (orderOf (2 : ZMod d)) ≤ 3*(u-1) →
    2^d-1 = (2*(d*u)+1)*c →
    StrongProbablePrime (d*u) → False

theorem main : H1 → H2 → OMA.R_mo_296166_R1.H1 := by
  intro hcomposite hprime d u c hd od hu ou hc he hs
  obtain ⟨hm,hord,hcop,h3,h4⟩ := restrictions od ou he hs
  by_cases hp : d.Prime
  · by_contra hn
    obtain ⟨a,b,ha,hab,hpa,hcoef⟩ := coefficient_form hp od hu ou he hn
    obtain ⟨hr,ht⟩ := order_at_prime hp od (by omega) hord
    have hC := coefficient_order hp.pos ha (ha.trans hab.le) hcoef hr ht
    have hparity := coefficient_parity_order od ou hm ha (ha.trans hab.le) hcoef hC
    have hlarge : (2*d+1)*Nat.lcm (if d%4=3 then 4 else 2) (orderOf (2 : ZMod d)) ≤ 3*(u-1) := by
      apply le_of_not_gt
      intro hsmall
      exact hn (prime_order_window hp od hu ou he hs hsmall)
    exact hprime d u c a b hp od hu ou hc hm h3 h4 ha hab hpa hcoef hparity hlarge he hs
  · exact hcomposite d u c hd hp od hu ou hc hm hcop h3 h4 hord he hs

end OMA.R_mo_296166_R1_H1_R3
