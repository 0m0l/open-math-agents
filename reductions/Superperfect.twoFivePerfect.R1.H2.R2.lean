import OMAReductions.R_Superperfect_twoFivePerfect_R1
import Mathlib

/-! A finite index sieve for the negative-one residue branch of (2,5)-perfect numbers.
H1 is a special case of Ljunggren's square theorem (Norsk Mat. Tidsskr. 25,
1943, 17–20). H2 and H3 test the odd part of the stripped input. In H3 the
cofactor and index determine the distinguished prime.
The unconditional bound is t ∣ L², where L is the order of two modulo the odd
part of the cofactor. With H1 the bound improves to t ∣ L.
-/
namespace OMA.R_Superperfect_twoFivePerfect_R1_H2_R2
open ArithmeticFunction ArithmeticFunction.sigma

/-- Ljunggren's square theorem restricted to the even bases and odd prime
lengths that can arise in the index argument. -/
def H1 : Prop := ∀ g r y : ℕ, Odd g → r.Prime → Odd r → r ∣ g →
  (∑ i ∈ Finset.range r, (2^g)^i) ≠ y^2

/-- For the indices dividing the period, first consider M dividing u. -/
def H2 : Prop := ∀ u t p e : ℕ, 0 < u → 2 ≤ t →
    t ∣ orderOf (2 : ZMod (u / 2^u.factorization 2)) → 2^t-1 ∣ u →
    p.Prime → p.Coprime u → (p : ZMod 5)=4 → 2 ∣ e+1 →
    let n := (σ 1 (p^e)/5) * σ 1 u
    n.factorization 2 + 1 = t → σ 1 (n / 2^n.factorization 2) ≠ p^e * (u / (2^t-1))

/-- When M does not divide u, its residual and hence the prime p are determined
by the cofactor and the index. -/
def H3 : Prop := ∀ u t j e : ℕ, 0 < u → 2 ≤ t →
    t ∣ orderOf (2 : ZMod (u / 2^u.factorization 2)) → ¬ 2^t-1 ∣ u →
    let M := 2^t-1
    let C := M / M.gcd u
    let p := C.minFac
    let n := (σ 1 (p^e)/5) * σ 1 u
    0 < j → j ≤ e → C = p^j → p.Prime → p.Coprime u →
    (p : ZMod 5)=4 → 2 ∣ e+1 → n.factorization 2+1=t →
    σ 1 (n / 2^n.factorization 2) ≠ p^(e-j) * (u / M.gcd u)

section

/-- A Mersenne factor at least 3 is never a power of a residue -1 modulo 5. -/
theorem mersenne_ne_power (p a k : ℕ) (hp : (p : ZMod 5) = 4) :
    2^(a+2) ≠ p^k+1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  rcases Nat.even_or_odd k with ⟨t,ht⟩|hk
  · have h4 := congrArg (fun z : ℕ => (z : ZMod 4)) h
    push_cast at h4
    rw [ht,pow_add (p : ZMod 4),pow_add (2 : ZMod 4)] at h4
    have hz : (2 : ZMod 4)^2=0 := by decide
    rw [hz,mul_zero] at h4
    exact (by decide : ∀ x : ZMod 4, 0 ≠ x*x+1) _ h4
  · have h5 := congrArg (fun z : ℕ => (z : ZMod 5)) h
    push_cast at h5
    rw [hp,show (4 : ZMod 5) = -1 by decide,hk.neg_one_pow,neg_add_cancel] at h5
    exact (pow_ne_zero _ (by decide : (2 : ZMod 5) ≠ 0)) h5

private lemma sigma_two (a : ℕ) : σ 1 (2^a) + 1 = 2^(a+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (a+1)]
    omega

private lemma pair_sum (p k : ℕ) : p+1 ∣ ∑ i ∈ Finset.range (2*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,pow_succ p (2*k)]
    rw [add_assoc, show p^(2*k) + p^(2*k)*p = p^(2*k)*(p+1) by ring]
    exact dvd_add ih (dvd_mul_left (p+1) (p^(2*k)))

private lemma stripped (p e : ℕ) (hp : p.Prime) (h5 : (p : ZMod 5) = 4)
    (he : 2 ∣ e+1) : ∃ k > 0, σ 1 (p^e)/5 = 2*k := by
  have hodd : Odd p := hp.odd_of_ne_two (by rintro rfl; exact (by decide : (2 : ZMod 5) ≠ 4) h5)
  have hdiv : p+1 ∣ σ 1 (p^e) := by
    obtain ⟨k,hk⟩ := he
    rw [sigma_one_apply_prime_pow hp,hk]
    exact pair_sum _ _
  have hp5 : 5 ∣ p+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h5]
    decide
  have hp2 : 2 ∣ p+1 := by obtain ⟨t,ht⟩ := hodd; omega
  have hd : 10 ∣ σ 1 (p^e) := ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hp2 hp5).trans hdiv
  obtain ⟨k,hk⟩ := hd
  have hk' : σ 1 (p^e)/5 = 2*k := by omega
  have hkpos : 0 < k := by have := sigma_pos 1 (p^e) (pow_ne_zero _ hp.ne_zero); omega
  exact ⟨k,hkpos,hk'⟩

open Finset

private lemma rep_spec (x h : ℕ) (hx : 1 ≤ x) :
    (∑ i ∈ range h, x^i) * (x-1) = x^h-1 := geom_sum_mul_of_one_le hx h

private lemma rep_large {x h : ℕ} (hx : 1 < x) (hh : 2 ≤ h) : h < (∑ i ∈ range h, x^i) := by
  induction h, hh using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]; omega
  | succ k hk ih =>
    rw [sum_range_succ]
    have : 0 < x^k := pow_pos (by omega) k
    omega

private lemma rep_mul (x a b : ℕ) (hx : 1 < x) : (∑ i ∈ range (a*b), x^i) = (∑ i ∈ range b, (x^a)^i) * (∑ i ∈ range a, x^i) := by
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < x-1)
  rw [rep_spec _ _ (by omega), Nat.mul_assoc,rep_spec _ _ (by omega),
      rep_spec _ _ (Nat.one_le_pow _ _ (by omega)), ←pow_mul]

private lemma p_dvd_of_large {p A e : ℕ} (hp : p.Prime) (hA : 1 < A) (hd : A ∣ p^e) : p ∣ A := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  apply dvd_pow_self
  rintro rfl
  simp at hA

/-- A repunit in base x>1 which divides a power of an odd prime has prime
length, unless it has length at most one. -/
theorem rep_length_prime {p x h e : ℕ} (hp : p.Prime) (ho : Odd p) (hx : 1 < x)
    (hh : 2 ≤ h) (hd : (∑ i ∈ range h, x^i) ∣ p^e) : h.Prime := by
  by_contra hn
  let r := h.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ h := Nat.minFac_dvd _
  obtain ⟨a,ha⟩ := hrd
  have ha2 : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp_all
  rw [ha,Nat.mul_comm r a,rep_mul _ _ _ hx] at hd
  -- Both geometric factors have p as a divisor. Reduction modulo p makes
  -- the outer length equal to p. Lifting the exponent gives valuation one.
  let Y := x^a
  have hy : 1 < Y := one_lt_pow₀ hx (by omega)
  have left : (∑ i ∈ range a, x^i) ∣ p^e := (dvd_mul_left ..).trans hd
  have right : (∑ i ∈ range r, Y^i) ∣ p^e := (dvd_mul_right ..).trans hd
  have pleft := p_dvd_of_large hp (lt_trans (by omega) (rep_large hx ha2)) left
  have pright := p_dvd_of_large hp (lt_trans (by have := hr.two_le; omega) (rep_large hy hr.two_le)) right
  have py : p ∣ Y-1 := rep_spec x a (by omega) ▸ dvd_mul_of_dvd_left pleft _
  have hyz : (Y : ZMod p) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr py
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_eq_zero] at hz
    exact hz
  have hpr : p ∣ r := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr pright
    change ((∑ i ∈ range r, Y^i : ℕ) : ZMod p) = 0 at hz
    push_cast at hz
    simpa [hyz] using hz
  have rp : r = p := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr |>.symm
  rw [rp] at right
  have hzdiv : (p : ℤ) ∣ (Y : ℤ)-1 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ Y)]
    exact_mod_cast py
  have hzn : ¬ (p : ℤ) ∣ (Y : ℤ) := by
    intro hz
    have := dvd_sub hz hzdiv
    simp only [sub_sub_cancel] at this
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa)).not_dvd_one this
  have hmult := emultiplicity_geom_sum₂_eq_one (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)) ho hzdiv hzn
  have honce : ¬ p^2 ∣ (∑ i ∈ range p, Y^i) := by
    have hnz := (emultiplicity_eq_coe.mp (show emultiplicity (p : ℤ)
        (∑ i ∈ range p, (Y : ℤ)^i * (1 : ℤ)^(p-1-i)) = (↑(1 : ℕ) : ℕ∞) from hmult)).2
    simp only [one_pow,mul_one] at hnz
    intro h
    apply hnz
    exact_mod_cast h
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp right
  have hl := rep_large hy hp.two_le
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  exact honce (hk ▸ pow_dvd_pow p hk2)

/-- If M_t divides p^e M_L, every prime factor of t already divides L, and
t/gcd(t,L) has at most one prime factor counted with multiplicity. -/
theorem index_shape (p e t L : ℕ) (hp : p.Prime) (h5 : (p : ZMod 5) = 4)
    (ht : 0 < t) (hd : 2^t-1 ∣ p^e * (2^L-1)) :
    (t ∣ L ∨ ∃ r : ℕ, r.Prime ∧ r ∣ L ∧ t = t.gcd L * r ∧ (∑ i ∈ range r, (2^(t.gcd L))^i) ∣ p^e) ∧ t ∣ L^2 := by
  -- A prime index r missing from L would make the full Mersenne number
  -- 2^r - 1 divide a power of p.
  have primes (r : ℕ) (hr : r.Prime) (hrt : r ∣ t) : r ∣ L := by
    by_contra hn
    have cop : (2^r-1).Coprime (2^L-1) := by
      change (2^r-1).gcd (2^L-1) = 1
      rw [Nat.pow_sub_one_gcd_pow_sub_one, hr.coprime_iff_not_dvd.mpr hn |>.gcd_eq_one]
      decide
    have hpow := cop.dvd_of_dvd_mul_right ((Nat.pow_sub_one_dvd_pow_sub_one (x := 2) hrt).trans hd)
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hpow
    apply mersenne_ne_power p (r-2) k h5
    have := hr.two_le
    rw [show r-2+2=r by omega, ←hk,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  -- The quotient after removing the gcd is a geometric sum of length t/g.
  let g := t.gcd L
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ht
  obtain ⟨h,hh⟩ := Nat.gcd_dvd_left t L
  change t = g*h at hh
  have hgL : g ∣ L := Nat.gcd_dvd_right t L
  have shape : t ∣ L ∨ ∃ r : ℕ, r.Prime ∧ r ∣ L ∧ t=g*r ∧ (∑ i ∈ range r, (2^g)^i) ∣ p^e := by
    by_cases h1 : h=1
    · have eqtg : t = g := by simpa only [h1,Nat.mul_one] using hh
      exact Or.inl (eqtg ▸ hgL)
    right
    have htwo : 2 ≤ h := by
      by_contra! h'
      interval_cases h <;> simp_all
    have gx : 1 < 2^g := one_lt_pow₀ (by decide) hg.ne'
    have spec : (∑ i ∈ range h, (2^g)^i) * (2^g-1) = 2^t-1 := by rw [rep_spec _ _ gx.le,←pow_mul,←hh]
    have scaled := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hd
    rw [Nat.pow_sub_one_gcd_pow_sub_one,←spec] at scaled
    have sub : (∑ i ∈ range h, (2^g)^i) ∣ p^e :=
      (Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < 2^g-1) scaled).trans (Nat.gcd_dvd_right _ _)
    have ho := hp.odd_of_ne_two (by rintro rfl; exact (by decide : (2 : ZMod 5) ≠ 4) h5)
    have hr := rep_length_prime hp ho gx htwo sub
    exact ⟨h,hr,primes h hr (hh ▸ dvd_mul_left _ _),hh,sub⟩
  refine ⟨shape,?_⟩
  rw [pow_two]
  rcases shape with hv|⟨r,_,hr,heq,_⟩
  · exact hv.trans (dvd_mul_right ..)
  · rw [heq]; exact Nat.mul_dvd_mul hgL hr

private lemma period_spec (u : ℕ) (hu : 0 < u) :
    let U := u / 2 ^ u.factorization 2
    let L := orderOf (2 : ZMod U)
    0 < L ∧ U ∣ 2 ^ L - 1 := by
  intro U L
  have co : Nat.Coprime 2 U := Nat.coprime_ordCompl Nat.prime_two hu.ne'
  have oddpos : 0 < U := Nat.ordCompl_pos _ hu.ne'
  have htot := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp (Nat.ModEq.pow_totient co).symm
  have cast_one (k : ℕ) : U ∣ 2^k-1 ↔ (2 : ZMod U)^k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast
    exact sub_eq_zero
  have hdiv := orderOf_dvd_of_pow_eq_one ((cast_one _).mp htot)
  exact ⟨Nat.pos_of_dvd_of_pos hdiv (Nat.totient_pos.mpr oddpos), (cast_one L).mpr (pow_orderOf_eq_one _)⟩

private lemma split_even_base {z r p e : ℕ} (hz : 1 < z) (hr : 1 < r) (ho : Odd r)
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (∑ i ∈ range r, (z^2)^i) ∣ p^e := by
  intro hd
  have hsplit := ho.nat_add_dvd_pow_add_pow (x := z) (y := 1)
  simp only [one_pow] at hsplit
  obtain ⟨b,hb⟩ := hsplit
  have id : (∑ i ∈ range r, (z^2)^i) * (∑ i ∈ range 2, z^i) = (∑ i ∈ range 2, (z^r)^i) * (∑ i ∈ range r, z^i) := by
    rw [←rep_mul _ _ _ hz, ←rep_mul _ _ _ hz,Nat.mul_comm 2 r]
  have two (v : ℕ) : (∑ i ∈ range 2, v^i) = v+1 := by simp [Finset.sum_range_succ,add_comm]
  rw [two,two,hb] at id
  have fac : (∑ i ∈ range r, (z^2)^i) = (∑ i ∈ range r, z^i) * b := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < z+1)
    calc
      _ = _ := id
      _ = _ := by ring
  have hzr : z < z^r := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hz hr
  have hb2 : 1 < b := by
    by_contra! h
    interval_cases b <;> simp_all
  rw [fac] at hd
  have hA := p_dvd_of_large hp (lt_trans hr (rep_large hz hr)) ((dvd_mul_right ..).trans hd)
  have hB := p_dvd_of_large hp hb2 ((dvd_mul_left ..).trans hd)
  have hminus : p ∣ z^r-1 := rep_spec z r hz.le ▸ dvd_mul_of_dvd_left hA _
  have hplus : p ∣ z^r+1 := hb ▸ dvd_mul_of_dvd_right hB _
  have one : 1 ≤ z^r := by omega
  have h := Nat.dvd_sub hplus hminus
  rw [show z^r+1-(z^r-1)=2 by omega] at h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

private lemma square_mod_five (x : ZMod 5) (n : ℕ) : (x^n)^2 = (x^2)^n := by
  rw [←pow_mul,←pow_mul,Nat.mul_comm]

private lemma length_one_mod_four {p g r b : ℕ} (h5 : (p : ZMod 5)=4) (hg : Odd g)
    (hr : 0 < r) (he : (∑ i ∈ range r, (2^g)^i) = p^(b+b)) : 4 ∣ r-1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let x := (2 : ZMod 5)^g
  have hx : x^2 = -1 := by
    rw [show x^2 = ((2 : ZMod 5)^2)^g from square_mod_five _ _,
      show (2 : ZMod 5)^2 = -1 by decide,hg.neg_one_pow]
  have hx0 : x ≠ 0 := pow_ne_zero _ (by decide)
  have horder : orderOf x = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · simp only [pow_one,hx]; decide
    · change x^(2*2)=1
      rw [pow_mul,hx,neg_one_sq]
  have cast := congrArg (fun v : ℕ => (v : ZMod 5)) he
  push_cast at cast
  rw [h5,←Nat.two_mul, pow_mul,show (4 : ZMod 5)^2 = 1 by decide,one_pow] at cast
  have id := geom_sum_mul x r
  rw [show (∑ i ∈ range r, x^i)=1 from cast,one_mul] at id
  have eq : x^r = x := sub_left_inj.mp id.symm
  have prev : x^(r-1) = 1 := by
    apply mul_right_cancel₀ hx0
    rw [←pow_succ,show r-1+1=r by omega,eq,one_mul]
  exact horder ▸ orderOf_dvd_of_pow_eq_one prev

private lemma exceptional {p e g r : ℕ} (hp : p.Prime) (h5 : (p : ZMod 5)=4)
    (hg : 0 < g) (hr : r.Prime) (hrg : r ∣ g) (hd : (∑ i ∈ range r, (2^g)^i) ∣ p^e) :
    Odd g ∧ Odd r ∧ 4 ∣ r-1 ∧ ∃ y : ℕ, (∑ i ∈ range r, (2^g)^i) = y^2 := by
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : (2 : ZMod 5) ≠ 4) h5
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have oddg : Odd g := by
    rcases Nat.even_or_odd g with he|ho
    · exfalso
      by_cases h2 : r=2
      · subst r
        have cast := congrArg (fun n : ℕ => (n : ZMod 5)) hk
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
          Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at cast
        have z : ((2 : ZMod 5)^g)^2 = 1 := by
          rw [square_mod_five,show (2 : ZMod 5)^2 = -1 by decide,he.neg_one_pow]
        have w : ((p : ZMod 5)^k)^2 = 1 := by rw [square_mod_five,h5,show (4 : ZMod 5)^2 = 1 by decide,one_pow]
        rw [←cast] at w
        exact (by decide : ∀ x : ZMod 5, x^2=1 → (1+x)^2≠1) _ z w
      · obtain ⟨a,ha⟩ := he
        have ha' : g = a*2 := by omega
        have hz : 1 < 2^a := one_lt_pow₀ (by decide) (by omega)
        apply split_even_base hz hr.one_lt (hr.odd_of_ne_two h2) hp hp2
        simpa only [ha',pow_mul] using hd
    · exact ho
  have oddr := hr.odd_of_ne_two (by
    rintro rfl
    obtain ⟨k,hk⟩ := oddg
    omega)
  refine ⟨oddg,oddr,?_⟩
  rcases Nat.even_or_odd k with ⟨b,hb⟩|hkodd
  · refine ⟨length_one_mod_four h5 oddg hr.pos (hb ▸ hk),p^b,?_⟩
    rw [hk,hb,pow_add,pow_two]
  exfalso
  let x := (2 : ZMod 5)^g
  have hx : x^2 = -1 := by
    rw [show x^2 = ((2 : ZMod 5)^2)^g from square_mod_five _ _,show (2 : ZMod 5)^2 = -1 by decide,oddg.neg_one_pow]
  have hy : (x^r)^2 = -1 := by rw [square_mod_five,hx,oddr.neg_one_pow]
  have cast := congrArg (fun n : ℕ => (n : ZMod 5)) hk
  change ((∑ i ∈ range r, (2^g)^i : ℕ) : ZMod 5) = _ at cast
  push_cast at cast
  rw [h5,show (4 : ZMod 5) = -1 by decide,hkodd.neg_one_pow] at cast
  have id := geom_sum_mul x r
  rw [show (∑ i ∈ range r, x^i) = -1 from cast] at id
  exact (by decide : ∀ x y : ZMod 5, x^2 = -1 → y^2 = -1 → (-1)*(x-1) ≠ y-1) _ _ hx hy id

theorem index_dvd_period (h1 : H1) {p e t L : ℕ} (hp : p.Prime) (h5 : (p : ZMod 5)=4)
    (ht : 0 < t) (hd : 2^t-1 ∣ p^e*(2^L-1)) : t ∣ L := by
  rcases (index_shape p e t L hp h5 ht hd).1 with h|⟨r,hr,hrL,htg,hd⟩
  · exact h
  have hrT : r ∣ t := htg ▸ dvd_mul_left _ _
  obtain ⟨hg,hor,_,y,hy⟩ := exceptional hp h5 (Nat.gcd_pos_of_pos_left _ ht) hr (Nat.dvd_gcd hrT hrL) hd
  exact (h1 _ _ _ hg hr hor (Nat.dvd_gcd hrT hrL) hy).elim

/-- An unconditional criterion. A missing index would require an odd gcd
and a prime divisor of L congruent to 1 modulo four. -/
theorem index_dvd_without_exceptional_prime {p e t L : ℕ} (hp : p.Prime)
    (h5 : (p : ZMod 5)=4) (ht : 0 < t) (hd : 2^t-1 ∣ p^e*(2^L-1))
    (clean : Even (t.gcd L) ∨ ∀ r : ℕ, r.Prime → r ∣ L → ¬ 4 ∣ r-1) : t ∣ L := by
  rcases (index_shape p e t L hp h5 ht hd).1 with h|⟨r,hr,hrL,htg,hd⟩
  · exact h
  have hrT : r ∣ t := htg ▸ dvd_mul_left _ _
  obtain ⟨hg,_,h4,_⟩ := exceptional hp h5 (Nat.gcd_pos_of_pos_left _ ht) hr (Nat.dvd_gcd hrT hrL) hd
  rcases clean with he|hc
  · obtain ⟨i, hi⟩ := hg
    obtain ⟨j, hj⟩ := he
    omega
  · exact (hc r hr hrL h4).elim

private lemma residual_spec {t u p e : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hd : 2^t-1 ∣ p^e*u) (hu : ¬ 2^t-1 ∣ u) :
    let M := 2^t-1
    let C := M / M.gcd u
    ∃ k > 0, k ≤ e ∧ C = p^k ∧ C.minFac = p := by
  intro M C
  have hm : 0 < M := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) ht.ne')
  have hg : 0 < M.gcd u := Nat.gcd_pos_of_pos_left _ hm
  have fac : C * M.gcd u = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have div' : C * M.gcd u ∣ M.gcd (p^e) * M.gcd u := by
    rw [fac]
    exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hd
  have hres := (Nat.dvd_of_mul_dvd_mul_right hg div').trans (Nat.gcd_dvd_right _ _)
  obtain ⟨k,hle,hk⟩ := (Nat.dvd_prime_pow hp).mp hres
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [hk,pow_zero,one_mul] at fac
    apply hu
    change M ∣ u
    rw [←fac]; exact Nat.gcd_dvd_right _ _
  exact ⟨k,Nat.pos_of_ne_zero hk0,hle,hk,hk ▸ hp.pow_minFac hk0⟩

end

theorem main : H1 → H2 → H3 → OMA.R_Superperfect_twoFivePerfect_R1.H2 := by
  intro h1 h2 h3 p e u hp hc hu h5 he bad
  let n := (σ 1 (p^e)/5) * σ 1 u
  let a := n.factorization 2
  let t := a+1
  let M := 2^t-1
  change σ 1 n = p^e*u at bad
  obtain ⟨k,hkpos,hk⟩ := stripped p e hp h5 he
  have hs := sigma_pos 1 u hu.ne'
  have hn : n = 2*k * σ 1 u := by simp only [n,hk]
  have hn0 : n ≠ 0 := by rw [hn]; positivity
  have hn2 : 2 ∣ n := hn ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn0 hn2
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hm : 0 < M := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega : t ≠ 0))
  have hM : σ 1 (2^a) = M := by have := sigma_two a; dsimp [M,t]; omega
  have fac : M * σ 1 (n / 2^n.factorization 2) = p^e*u := by
    rw [← bad,←hM,←isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl Nat.prime_two hn0).pow_left a)]
    exact congrArg (σ 1) (Nat.ordProj_mul_ordCompl_eq_self n 2)
  have hd : M ∣ p^e*u := ⟨_,fac.symm⟩
  have hodd : Odd M := by
    change Odd (2^(a+1)-1)
    rw [pow_succ]
    have := Nat.one_le_pow a 2 (by decide)
    exact Nat.odd_iff.mpr (by omega)
  have usplit : p^e*u = (p^e*(u / 2^u.factorization 2))*2^(u.factorization 2) := by
    rw [Nat.mul_assoc, Nat.mul_comm (u / 2^u.factorization 2), Nat.ordProj_mul_ordCompl_eq_self]
  have oddhd : M ∣ p^e*(u / 2^u.factorization 2) :=
    (hodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_right (usplit ▸ hd)
  have hperiod := index_dvd_period h1 hp h5 (by omega : 0<t)
    (oddhd.trans (Nat.mul_dvd_mul_left _ (period_spec u hu).2))
  by_cases hmu : M ∣ u
  · apply h2 u t p e hu ht hperiod hmu hp hc h5 he rfl
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [fac,Nat.mul_left_comm,Nat.mul_div_cancel' hmu]
  · obtain ⟨j,hj,hle,hr,hp'⟩ := residual_spec (by omega : 0<t) hp hd hmu
    have goal := h3 u t j e hu ht hperiod hmu
    dsimp only at goal
    rw [hp'] at goal
    apply goal hj hle hr hp hc h5 he rfl
    apply Nat.eq_of_mul_eq_mul_left hm
    have hg := Nat.gcd_dvd_right M u
    have mfac : M = p^j * M.gcd u := by
      rw [←hr]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left M u)).symm
    calc
      _ = p^e*u := fac
      _ = (p^j * p^(e-j))*(M.gcd u * (u / M.gcd u)) := by
        rw [←pow_add, Nat.add_sub_of_le hle, Nat.mul_div_cancel' hg]
      _ = M * (p^(e-j)*(u/M.gcd u)) := by
        calc
          _ = (p^j*M.gcd u) * (p^(e-j)*(u/M.gcd u)) := by ring
          _ = _ := by rw [←mfac]

end OMA.R_Superperfect_twoFivePerfect_R1_H2_R2
