import OMAReductions.R_mo_506281_R1

/-!
## Odd-core bitset search

DevinWatson's R1 reconstructs the repeated prime and its exponent from
a coprime cofactor. Here the single unknown is instead the full odd part.
It determines the power of two, hence a target excess h. A scan of
divisors no larger than h takes only h+1 bits of state; the cubic prime
test involves neither its precise exponent nor a primitivity check.

For the reverse direction: each primitive witness uses the first power
of two making its odd part abundant. Its p-parent is nonabundant, so
the excess is at most the divisor sum of its p-free part. This implies
the H3 bound after multiplication by p+p^2+p^3.
-/
namespace OMA.R_mo_506281_R1_H2_R1

open ArithmeticFunction

theorem dyadic {P : ℕ} (ho : Odd P) (hp : 1 < P) :
    let s := sigma 1 P
    let k := Nat.log 2 (s/(s-P))
    let h := (2^(k+1)-1)*(s-P)-P
    0 < h ∧ sigma 1 (2^k*P) = 2*(2^k*P)+h := by
  intro s k h
  have hl : P < s := by
    have h1 := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_properDivisors.mpr ⟨one_dvd P,hp⟩)
    unfold s
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hs : s < 2^(k+1)*(s-P) :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hl)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hb : (2^(k+1)-1)+1 = 2^(k+1) := Nat.sub_add_cancel (show 0 < 2^(k+1) by positivity)
  have hx : P < (2^(k+1)-1)*(s-P) := by
    nlinarith only [hs,congrArg (· * (s-P)) hb,show s-P+P=s by omega]
  refine ⟨Nat.sub_pos_of_lt hx,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_two_left.mpr ho).pow_left _), sigma_one_apply_prime_pow Nat.prime_two]
  have hg : (∑ i ∈ Finset.range (k+1), 2^i : ℕ) = 2^(k+1)-1 := by
    have hh := geom_sum_mul_add (1 : ℕ) (k+1)
    simp at hh
    omega
  rw [hg]
  change (2^(k+1)-1)*s = _
  have ee := Nat.sub_add_cancel hx.le
  change h+P=_ at ee
  nlinarith only [ee,congrArg (· * P) hb,congrArg ((2^(k+1)-1) * ·)
    (show s-P+P=s by omega),congrArg (· * P) (pow_succ 2 k)]

/-- The excess window forces the cube in every abundant divisor. -/
def H1 : Prop :=
  ∀ n p h : ℕ, 0 < n → p.Prime → p^3 ∣ n → sigma 1 n = 2*n+h →
    (p+p^2+p^3)*h ≤ 2*n →
    ∀ d : ℕ, d ∣ n → d.Abundant → p^3 ∣ d

/-- A truncated shift-and-union scan decides weirdness at positive excess. -/
def H2 : Prop :=
  ∀ n h : ℕ, 0 < n → 0 < h → sigma 1 n = 2*n+h →
    let coins := (List.range (h+1)).filter (fun d => decide (d ∣ n ∧ d < n))
    let bits := coins.foldr (fun d b => (b ||| (b <<< d)) % 2^(h+1)) 1
    n.Weird ↔ Nat.testBit bits h = false

/-- Search one odd integer. All tests on a fixed odd part are finite. -/
def H3 : Prop :=
  ∃ P : ℕ, Odd P ∧
    let s := sigma 1 P
    let k := Nat.log 2 (s/(s-P))
    let n := 2^k * P
    let h := (2^(k+1)-1)*(s-P)-P
    let coins := (List.range (h+1)).filter (fun d => decide (d ∣ n ∧ d < n))
    let bits := coins.foldr (fun d b => (b ||| (b <<< d)) % 2^(h+1)) 1
    (∃ p ∈ P.primeFactors, p^3 ∣ P ∧ (p+p^2+p^3)*h ≤ 2*n) ∧
    Nat.testBit bits h = false

theorem main : H1 → H2 → H3 → OMA.R_mo_506281_R1.H2 := by
  classical
  intro retain scan search
  obtain ⟨P,ho,hit⟩ := search
  let s := sigma 1 P
  let k := Nat.log 2 (s/(s-P))
  let n := 2^k * P
  let h := (2^(k+1)-1)*(s-P)-P
  obtain ⟨⟨p,hp,hc,he⟩,hb⟩ := hit
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  have hP := prime.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dvd)
  have pos : 0 < n := Nat.mul_pos (by positivity) (by omega)
  have cube : p^3 ∣ n := dvd_mul_of_dvd_right hc _
  obtain ⟨hh,eq⟩ := dyadic ho hP
  have weird : n.Weird := (scan n h pos hh eq).mpr hb
  have existsW : ∃ d : ℕ, d ∣ n ∧ d.Weird := ⟨n,dvd_rfl,weird⟩
  let d := Nat.find existsW
  obtain ⟨hd,hw⟩ := Nat.find_spec existsW
  change d ∣ n at hd
  change d.Weird at hw
  apply OMA.R_mo_506281_R1.search_of_witness
  refine ⟨p,d,prime,ho.of_dvd_nat dvd,hw.pos,retain n p h pos prime cube eq he d hd hw.1,hw,?_⟩
  intro t ht htw
  obtain ⟨htd,hlt⟩ := Nat.mem_properDivisors.mp ht
  exact Nat.find_min existsW hlt ⟨htd.trans hd,htw⟩

end OMA.R_mo_506281_R1_H2_R1
