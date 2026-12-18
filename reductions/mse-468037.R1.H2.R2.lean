import OMAReductions.R_mse_468037_R1
import Mathlib

/-!
# Counting sources of 101 in the divisor sum

For each prime power r^e exactly dividing a perfect number N, count its
contribution to the 101-adic valuation of the divisor sum. If r ≡ 1 modulo 101,
the contribution is the valuation of e+1. For other residues it vanishes unless
r^(e+1) ≡ 1. If that congruence holds, it equals the sum of the valuations of
r^100-1 and e+1, by lifting the exponent twice.

The Euler-prime case forces 51² to divide N. Here 5 cannot contribute: the
divisor 3²·5⁴·11·71·101 forced by its contribution is abundant. A contributing
prime smaller than 137 must come from six specific primes and its 24th power
divides N. In the square-component case two copies of 101 need either two
distinct sources or one source satisfying a stronger congruence. No prime
smaller than 181 lifts to a 100th root of unity modulo 101².

Source: https://math.stackexchange.com/questions/468037. Related project work
on individual source orders and the exclusion of base 5 when 3 divides N is
due to @Cameron-Lyons (notes #459970 and #463327, PR #111561). Here an
alternative abundant divisor gives that exclusion. The exact prime-power
valuation yields the two-source test and the threshold 181.
-/

-- uses note #459970
-- uses note #463327
namespace OMA.R_mse_468037_R1_H2_R2
open ArithmeticFunction Finset

/-- Eliminate the Euler-prime case after extracting the forced square and a
non-Euler source, including the exponent bound on all its small candidates. -/
def H1 : Prop := ∀ k m : ℕ, k%4=1 → Nat.Coprime 101 m → Odd (101^k*m^2) →
  let N : ℕ := 101^k*m^2
  51^2∣N → (∃ r ∈ N.primeFactors, r≠101 ∧ (r:ZMod 101)^25=1 ∧
    101∣sigma 1 (r^N.factorization r) ∧
    (137≤r ∨ r ∈ ([19,31,37,71,79,97] : List ℕ) ∧ r^24∣N)) → ¬N.Perfect

/-- Eliminate the square-component case after accounting for two copies of
101 in the divisor sum, which may come from one or two distinct primes. -/
def H2 : Prop := ∀ N q k m : ℕ, Odd N → q.Prime → q%4=1 → k%4=1 → q.Coprime m →
  q≠101 → N=q^k*m^2 → 101^2∣N →
  ((∃ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors, a≠b ∧
      101∣sigma 1 (a^N.factorization a) ∧ 101∣sigma 1 (b^N.factorization b)) ∨
   ∃ r ∈ N.primeFactors, 101^2∣sigma 1 (r^N.factorization r) ∧
      (101∣N.factorization r+1 ∨ 181≤r ∧ r^100%10201=1)) → ¬N.Perfect

private theorem prime101 : Nat.Prime 101 := by decide
private theorem odd101 : Odd 101 := by decide

theorem valuation_sum (N : ℕ) (h : N.Perfect) :
    N.factorization 101 = ∑ r ∈ N.primeFactors, (sigma 1 (r^N.factorization r)).factorization 101 := by
  have hs : sigma 1 N=2*N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h
  have hex := congrArg (fun a : ℕ => a.factorization 101) hs
  rw [isMultiplicative_sigma.multiplicative_factorization _ h.2.ne',Nat.prod_factorization_eq_prod_primeFactors,
    Nat.factorization_prod_apply (fun r hr => (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne'),
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬101 ∣ 2),zero_add] at hex
  exact hex.symm

theorem prime_power_formula {r e : ℕ} (hr : r.Prime) :
    padicValNat 101 (sigma 1 (r^e)) =
      if r%101=1 then padicValNat 101 (e+1)
      else if r^(e+1)%101=1 then padicValNat 101 (r^100-1)+padicValNat 101 (e+1)
      else 0 := by
  let _ : Fact (Nat.Prime 101) := ⟨prime101⟩
  let s := sigma 1 (r^e)
  have hs : s≠0 := (sigma_pos _ _ (pow_ne_zero _ hr.ne_zero)).ne'
  have hgeom : s*(r-1)=r^(e+1)-1 := by
    dsimp [s]
    rw [sigma_one_apply_prime_pow hr,geom_sum_mul_of_one_le hr.one_lt.le]
  have val := congrArg (padicValNat 101) hgeom
  rw [padicValNat.mul hs (by have := hr.one_lt; omega)] at val
  change padicValNat 101 s = _
  by_cases h1 : r%101=1
  · rw [if_pos h1]
    have lte := padicValNat.pow_sub_pow (p:=101) odd101 hr.one_lt (by omega)
      (by omega : ¬101∣r) (n:=e+1) (by omega)
    simp only [one_pow] at lte
    omega
  rw [if_neg h1]
  by_cases h2 : r^(e+1)%101=1
  · rw [if_pos h2]
    have rbig := one_lt_pow₀ hr.one_lt (show e+1≠0 by omega)
    have r100 := one_lt_pow₀ hr.one_lt (by decide : 100≠0)
    have nd : ¬101∣r := by
      intro d
      have zz := d.trans (dvd_pow_self r (by omega : e+1≠0))
      omega
    have cop := (prime101.coprime_iff_not_dvd.mpr nd).symm
    have fer := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime prime101] at fer
    change r^100%101=1 at fer
    have A := padicValNat.pow_sub_pow (p:=101) odd101 r100 (by omega)
      (fun d => nd (prime101.dvd_of_dvd_pow d)) (n:=e+1) (by omega)
    have B := padicValNat.pow_sub_pow (p:=101) odd101 rbig (by omega)
      (fun d => nd (prime101.dvd_of_dvd_pow d)) (n:=100) (by decide)
    simp only [one_pow,←pow_mul] at A B
    rw [Nat.mul_comm 100 (e+1)] at A
    have zr := padicValNat.eq_zero_of_not_dvd (p:=101) (n:=r-1) (by have := hr.one_lt; omega)
    have z100 := padicValNat.eq_zero_of_not_dvd (by decide : ¬101∣100)
    omega
  · rw [if_neg h2]
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have zz : 101 ∣ r^(e+1)-1 := hgeom ▸ hd.mul_right (r-1)
    have := one_lt_pow₀ hr.one_lt (show e+1≠0 by omega)
    omega

theorem raised_source {r e : ℕ} (hr : r.Prime) (hs : 101^2 ∣ sigma 1 (r^e)) :
    101 ∣ e+1 ∨ 181 ≤ r ∧ r^100%10201=1 := by
  let _ : Fact (Nat.Prime 101) := ⟨prime101⟩
  by_contra! bad
  have hs0 := (sigma_pos 1 _ (pow_ne_zero e hr.ne_zero)).ne'
  have val := (padicValNat_dvd_iff_le (p:=101) hs0).mp hs
  have z := padicValNat.eq_zero_of_not_dvd bad.1
  rw [prime_power_formula hr,z] at val
  split_ifs at val with h1 h2 <;> try omega
  have big := one_lt_pow₀ hr.one_lt (by decide : 100≠0)
  have dv := (padicValNat_dvd_iff_le (p:=101) (a:=r^100-1) (n:=2) (by omega)).mpr (by omega)
  have lift : r^100%10201=1 := by change 10201 ∣ r^100-1 at dv; omega
  have check : ∀ a : Fin 181, a.val.Prime → a.val^100%10201 ≠ 1 := by decide +kernel
  have ge : 181≤r := by
    by_contra! lt
    exact check ⟨r,lt⟩ hr lift
  exact bad.2 ge lift

theorem sigma_component {N r : ℕ} (hn : N.Perfect) (hr : r ∈ N.primeFactors) :
    sigma 1 (r^N.factorization r) ∣ 2*N := by
  have he := (sigma_one_apply N).trans ((Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn)
  rw [←he,isMultiplicative_sigma.multiplicative_factorization _ hn.2.ne',
    Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem _ hr

private theorem block_divides (r b t : ℕ) :
    (∑ j ∈ range b,r^j) ∣ ∑ i ∈ range (b*t),r^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Finset.sum_range_add]
    simp_rw [pow_add]
    rw [←Finset.mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private theorem abundant : Nat.Abundant ((3^2*5^4)*(11*(71*101))) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [←sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^2*5^4).Coprime (11*(71*101))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^2).Coprime (5^4)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 11 (71*101)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 71 101),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  rw [show (11:ℕ)=11^1 by decide,show (71:ℕ)=71^1 by decide,show (101:ℕ)=101^1 by decide,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),sigma_one_apply_prime_pow (by decide : Nat.Prime 71),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 101)]
  decide

theorem five_with_nine {N : ℕ} (h : N.Perfect) (hn : 9∣N) :
    ¬101 ∣ sigma 1 (5^N.factorization 5) := by
  let _ : Fact (Nat.Prime 101) := ⟨prime101⟩
  let e := N.factorization 5
  change ¬101 ∣ sigma 1 (5^e)
  intro hs
  have h5 : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨h5⟩
  have hv := (padicValNat_dvd_iff_le (p:=101) (n:=1)
    (sigma_pos 1 (5^e) (pow_ne_zero e h5.ne_zero)).ne').mp (by simpa using hs)
  rw [prime_power_formula h5,if_neg (by decide : ¬5%101=1)] at hv
  have heq : 5^(e+1)%101=1 := by by_contra he; simp [he] at hv
  have hz : (5:ZMod 101)^(e+1)=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show 5^(e+1) ≡ 1 [MOD 101] from heq)
  have ho : orderOf (5:ZMod 101)=25 :=
    orderOf_eq_prime_pow (p:=5) (n:=1) (by decide +kernel) (by decide +kernel)
  have hd := orderOf_dvd_of_pow_eq_one hz
  rw [ho] at hd
  have he : 4≤e := by omega
  have h625 : 5^4 ∣ N := (h5.pow_dvd_iff_le_factorization h.2.ne').mpr he
  have hm : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h5, (dvd_pow_self 5 (by decide : 4≠0)).trans h625,h.2.ne'⟩
  have block : (11*(71*101)) ∣ sigma 1 (5^e) := by
    rw [sigma_one_apply_prime_pow h5]
    obtain ⟨t,ht⟩ := hd
    rw [ht]
    exact (by decide +kernel : (11*(71*101)) ∣ ∑ i ∈ range 25, 5^i).trans (block_divides 5 25 t)
  have hN := (by decide : Nat.Coprime (11*(71*101)) 2).dvd_of_dvd_mul_left
    (block.trans (sigma_component h hm))
  have hsmall := (by decide : Nat.Coprime (3^2) (5^4)).mul_dvd_of_dvd_of_dvd hn h625
  have hwhole := (by decide : Nat.Coprime (3^2*5^4) (11*(71*101))).mul_dvd_of_dvd_of_dvd hsmall hN
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient h.2.ne).mp h).1 (abundant.of_dvd hwhole h.2.ne')

private theorem sum_cases {α : Type*} {S : Finset α} {f : α → ℕ} (h : 2≤∑ x ∈ S, f x) :
    (∃ a ∈ S, ∃ b ∈ S, a≠b ∧ 0<f a ∧ 0<f b) ∨ ∃ a ∈ S, 2≤f a := by
  classical
  obtain ⟨a,ha,fa⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (∑ x ∈ S, f x)≠0 by omega)
  by_cases ot : ∃ b ∈ S, b≠a ∧ f b≠0
  · obtain ⟨b,hb,ne,fb⟩ := ot
    exact Or.inl ⟨a,ha,b,hb,ne.symm,by omega,by omega⟩
  · have he : ∑ x ∈ S, f x = f a := by
      apply Finset.sum_eq_single a
      · intro b hb ne
        by_contra hn
        exact ot ⟨b,hb,ne,hn⟩
      · exact fun hh => (hh ha).elim
    exact Or.inr ⟨a,ha,by omega⟩

theorem twice {N : ℕ} (hn : N.Perfect) (h2 : 101^2 ∣ N) :
    (∃ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors, a≠b ∧
       101 ∣ sigma 1 (a^N.factorization a) ∧ 101 ∣ sigma 1 (b^N.factorization b)) ∨
    ∃ r ∈ N.primeFactors, 101^2 ∣ sigma 1 (r^N.factorization r) ∧
       (101∣N.factorization r+1 ∨ 181≤r ∧ r^100%10201=1) := by
  have ht := (prime101.pow_dvd_iff_le_factorization hn.2.ne').mp h2
  rw [valuation_sum N hn] at ht
  have nz (r) (hr : r ∈ N.primeFactors) := (sigma_pos 1 _
    (pow_ne_zero (N.factorization r) (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne'
  rcases sum_cases ht with ⟨a,ha,b,hb,ne,h1,h2⟩ | ⟨r,hr,h2⟩
  · exact Or.inl ⟨a,ha,b,hb,ne,
      (prime101.dvd_iff_one_le_factorization (nz a ha)).mpr h1,
      (prime101.dvd_iff_one_le_factorization (nz b hb)).mpr h2⟩
  · have dv := (prime101.pow_dvd_iff_le_factorization (nz r hr)).mpr h2
    exact Or.inr ⟨r,hr,dv,raised_source (Nat.prime_of_mem_primeFactors hr) dv⟩

theorem special {N k m : ℕ} (hn : N.Perfect) (hk : k%4=1)
    (hform : N=101^k*m^2) (hcop : Nat.Coprime 101 m) :
    51^2 ∣ N ∧ ∃ r ∈ N.primeFactors, r≠5 ∧ r≠101 ∧
      101 ∣ sigma 1 (r^N.factorization r) := by
  have hx : 2 ∣ k+1 := by omega
  have hg : 51 ∣ sigma 1 (101^k) := by
    rw [sigma_one_apply_prime_pow prime101]
    obtain ⟨t,ht⟩ := hx
    rw [ht]
    exact (by decide : 51 ∣ ∑ i ∈ range 2, (101:ℕ)^i).trans (block_divides 101 2 t)
  have hsig := (sigma_one_apply N).trans ((Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn)
  have hc : sigma 1 (101^k) ∣ 2*N := by
    rw [←hsig,hform,isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left k).pow_right 2)]
    exact dvd_mul_right _ _
  have h51 : 51∣N := (by decide : Nat.Coprime 51 2).dvd_of_dvd_mul_left (hg.trans hc)
  have hsq : 51∣m^2 := ((by decide : Nat.Coprime 51 101).pow_right k).dvd_of_dvd_mul_left (hform ▸ h51)
  have m3 := (by decide : Nat.Prime 3).dvd_of_dvd_pow ((by decide : 3∣51).trans hsq)
  have m17 := (by decide : Nat.Prime 17).dvd_of_dvd_pow ((by decide : 17∣51).trans hsq)
  have m51 : 51∣m := (by decide : Nat.Coprime 3 17).mul_dvd_of_dvd_of_dvd m3 m17
  have n51 : 51^2∣N := hform ▸ (pow_dvd_pow_of_dvd m51 2).trans (dvd_mul_left _ _)
  refine ⟨n51,?_⟩
  have nd : 101∣N := hform ▸ (dvd_pow_self 101 (by omega : k≠0)).trans (dvd_mul_right _ _)
  have pos := (prime101.dvd_iff_one_le_factorization hn.2.ne').mp nd
  rw [valuation_sum N hn] at pos
  obtain ⟨r,hr,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ z ∈ N.primeFactors, (sigma 1 (z^N.factorization z)).factorization 101)≠0 by omega)
  have hs := (prime101.dvd_iff_one_le_factorization
    ((sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)).ne')).mpr (by omega :
    1≤(sigma 1 (r^N.factorization r)).factorization 101)
  refine ⟨r,hr,?_,?_,hs⟩
  · rintro rfl
    exact five_with_nine hn ((by decide : 9∣51^2).trans n51) hs
  · rintro rfl
    rw [sigma_one_apply_prime_pow prime101,geom_sum_succ] at hs
    exact (by omega : ¬101 ∣ 101 * (∑ i ∈ range (N.factorization 101), (101:ℕ)^i) + 1) hs

theorem square_div {N q k m : ℕ} (hq : q.Prime) (hneq : q≠101)
    (form : N=q^k*m^2) (d : 101∣N) : 101^2∣N := by
  have nd : ¬101∣q := fun h => hneq ((Nat.prime_dvd_prime_iff_eq prime101 hq).mp h).symm
  have dm := (prime101.dvd_mul.mp (form ▸ d)).resolve_left (fun h => nd (prime101.dvd_of_dvd_pow h))
  exact form ▸ (pow_dvd_pow_of_dvd (prime101.dvd_of_dvd_pow dm) 2).trans (dvd_mul_left _ _)

theorem square_source {r e : ℕ} (hr : r.Prime) (even : Even e)
    (hs : 101 ∣ sigma 1 (r^e)) : (r:ZMod 101)^25=1 := by
  let _ : Fact (Nat.Prime 101) := ⟨prime101⟩
  have nz : (r:ZMod 101)≠0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq prime101 hr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    subst r
    rw [sigma_one_apply_prime_pow prime101,geom_sum_succ] at hs
    omega
  have dvd100 := ZMod.orderOf_dvd_card_sub_one nz
  change orderOf (r:ZMod 101) ∣ 4*25 at dvd100
  have hz := (ZMod.natCast_eq_zero_iff _ 101).mpr hs
  rw [sigma_one_apply_prime_pow hr,Nat.cast_sum] at hz
  simp only [Nat.cast_pow] at hz
  have g := geom_sum_mul (r:ZMod 101) (e+1)
  rw [hz,zero_mul] at g
  have dn := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp g.symm)
  have odd : Odd (orderOf (r:ZMod 101)) := by
    rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
    intro h
    have div := h.trans dn
    obtain ⟨t,ht⟩ := even
    omega
  have cop : (orderOf (r:ZMod 101)).Coprime 4 := odd.coprime_two_right.pow_right 2
  exact (orderOf_dvd_iff_pow_eq_one).mp (cop.dvd_of_dvd_mul_left dvd100)

theorem special_sharp {N k m : ℕ} (hn : N.Perfect) (hk : k%4=1)
    (form : N=101^k*m^2) (cop : Nat.Coprime 101 m) :
    51^2∣N ∧ ∃ r ∈ N.primeFactors, r≠101 ∧ (r:ZMod 101)^25=1 ∧
      101 ∣ sigma 1 (r^N.factorization r) ∧
      (137≤r ∨ r ∈ ([19,31,37,71,79,97] : List ℕ) ∧ r^24∣N) := by
  obtain ⟨d51,r,hr,r5,r101,src⟩ := special hn hk form cop
  have hm : m≠0 := by rintro rfl; have hpN := hn.2; simp [form] at hpN
  have exp : N.factorization r=2*m.factorization r := by
    rw [form,Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hm)]
    simp [Nat.factorization_pow,prime101.factorization,r101]
  have rprime := Nat.prime_of_mem_primeFactors hr
  have quart := square_source rprime (by rw [exp]; exact even_two_mul _) src
  refine ⟨d51,r,hr,r101,quart,src,?_⟩
  by_cases large : 137≤r
  · exact Or.inl large
  · have small : ∀ a : Fin 137, a.val.Prime → a.val ≠ 5 → (a.val:ZMod 101)^25=1 →
        a.val ∈ ([19,31,37,71,79,97] : List ℕ) ∧ (a.val:ZMod 101)^5≠1 := by decide +kernel
    obtain ⟨mem,not5⟩ := small ⟨r,by omega⟩ rprime r5 quart
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have ord : orderOf (r:ZMod 101)=25 := orderOf_eq_prime_pow (p:=5) (n:=1) not5 quart
    have hz := (ZMod.natCast_eq_zero_iff _ 101).mpr src
    rw [sigma_one_apply_prime_pow rprime,Nat.cast_sum] at hz
    simp only [Nat.cast_pow] at hz
    have g := geom_sum_mul (r:ZMod 101) (N.factorization r+1)
    rw [hz,zero_mul] at g
    have dn := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp g.symm)
    rw [ord] at dn
    exact Or.inr ⟨mem,(rprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩


theorem main : H1 → H2 → OMA.R_mse_468037_R1.H2 := by
  intro specialCase squareCase N q k m ho hn hq hq4 hk cop form hd
  by_cases eq : q=101
  · subst q
    subst N
    obtain ⟨sq,source⟩ := special_sharp hn hk rfl cop
    exact specialCase k m hk cop ho sq source hn
  · have sq := square_div hq eq form hd
    exact squareCase N q k m ho hq hq4 hk cop eq form sq (twice hn sq) hn

end OMA.R_mse_468037_R1_H2_R2
