import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1

/-!
For the larger prime q write b for the order of 2 modulo q. In a
counterexample b is 4 modulo 8. The residues ±2·2^(b/4) give the two
square roots of -4. The odd representative below q determines n and p.
Split according to whether q alone realizes the full order.
-/

namespace OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R2

private theorem two_ne_zero_of_lt {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff 2 p).mp h)

private theorem orderFacts {r d : ℕ} (hr : 2 < r) (hd : d % 4 = 2)
    (hv : r ∣ 2 ^ d + 1) :
    orderOf (2 : ZMod r) ∣ 2 * d ∧ orderOf (2 : ZMod r) % 8 = 4 := by
  let x := (2 : ZMod r)
  let s := orderOf x
  have hz : x ^ d + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hv
  have hs : s ∣ 2 * d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 d, pow_mul, eq_neg_of_add_eq_zero_left hz, neg_one_sq]
  have hnd : ¬ s ∣ d := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one.mp h, one_add_one_eq_two] at hz
    exact two_ne_zero_of_lt hr hz
  refine ⟨hs, ?_⟩
  obtain ⟨k, hk⟩ := hs
  have hodd : k % 2 = 1 := by
    by_contra h
    obtain ⟨l, hl⟩ := (show 2 ∣ k by omega)
    apply hnd
    refine ⟨l, ?_⟩
    rw [hl, mul_left_comm] at hk
    omega
  have hprod : s % 8 * (k % 8) % 8 = 4 := by
    rw [← Nat.mul_mod, ← hk]
    omega
  have key : ∀ i j : Fin 8, j.val % 2 = 1 → i.val * j.val % 8 = 4 → i.val = 4 := by
    decide
  exact key ⟨s % 8, Nat.mod_lt _ (by decide)⟩ ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    (show (k % 8) % 2 = 1 by omega) hprod

private theorem halfOrder {q : ℕ} (hq : q.Prime) (hb : orderOf (2 : ZMod q) % 8 = 4) :
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let x := (2 : ZMod q)
  let b := orderOf x
  change b % 8 = 4 at hb
  have hs : (x ^ (b / 2)) ^ 2 = (1 : ZMod q) ^ 2 := by
    rw [← pow_mul, show b / 2 * 2 = b by omega, one_pow]
    exact pow_orderOf_eq_one x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · have ht : b ∣ b / 2 := orderOf_dvd_of_pow_eq_one h
    have := Nat.le_of_dvd (by omega : 0 < b / 2) ht
    omega
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact (congrArg (· + 1) h).trans (neg_add_cancel _)

private theorem dvd_other_sub_one {a p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : a ∣ p - 1) (hprod : a ∣ p * q - 1) : a ∣ q - 1 := by
  have hm : 1 ≡ p [MOD a] := (Nat.modEq_iff_dvd' hp).2 h
  have hm' : 1 ≡ p * q [MOD a] :=
    (Nat.modEq_iff_dvd' (Nat.mul_pos hp hq)).2 hprod
  have hqmod : q ≡ p * q [MOD a] := by
    simpa only [one_mul] using hm.mul_right q
  exact (Nat.modEq_iff_dvd' hq).1 (hm'.trans hqmod.symm)

private theorem residueEq {d q : ℕ} (hd : d % 2 = 0) (hq : q ∣ 2 ^ d + 1) :
    (((2 * 2 ^ (d / 2)) % q : ℕ) : ZMod q) ^ 2 + 4 = 0 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  have ht : (((2 * 2 ^ (d / 2)) % q : ℕ) : ZMod q) = ((2 * 2 ^ (d / 2) : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
  rw [ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul,
    show d / 2 * 2 = d by omega]
  calc
    _ = 4 * ((2 : ZMod q) ^ d + 1) := by ring
    _ = 0 := by rw [h, mul_zero]

private theorem oddPrime {q : ℕ} (hq : q.Prime) (h : 2 < q) : q % 2 = 1 := by
  by_contra hh
  have t : 2 ∣ q := by omega
  rcases (Nat.dvd_prime hq).mp t with hx | hx <;> omega

private theorem forcedRoot {p q n : ℕ} (hq : q.Prime) (hl : 2 < q)
    (hb : orderOf (2 : ZMod q) % 8 = 4) (hle : p ≤ q) (hn : n % 2 = 1)
    (he : p * q = 4 + n ^ 2) :
    let z := (2 * 2 ^ (orderOf (2 : ZMod q) / 4)) % q
    n = if z % 2 = 1 then z else q - z := by
  let b := orderOf (2 : ZMod q)
  let z := (2 * 2 ^ (b / 4)) % q
  have hres : (z : ZMod q) ^ 2 + 4 = 0 := by
    change b % 8 = 4 at hb
    have hr := residueEq (by omega : b / 2 % 2 = 0) (halfOrder hq hb)
    rw [show b / 2 / 2 = b / 4 by omega] at hr
    exact hr
  let : Fact q.Prime := ⟨hq⟩
  have hlq : n < q := by
    by_contra hh
    have h₁ := Nat.mul_le_mul_right q hle
    have h₂ := Nat.pow_le_pow_left (Nat.le_of_not_gt hh) 2
    rw [← sq] at h₁
    omega
  have ho := oddPrime hq hl
  have hvn : q ∣ n ^ 2 + 4 := by
    rw [add_comm, ← he]
    exact dvd_mul_left _ _
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hvn
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hzero
  have hs : (n : ZMod q) ^ 2 = (z : ZMod q) ^ 2 :=
    add_right_cancel (hzero.trans hres.symm)
  have hlt : z < q := Nat.mod_lt _ hq.pos
  change n = if z % 2 = 1 then z else q - z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlq, Nat.mod_eq_of_lt hlt] at h
    split <;> omega
  · have hdiv : q ∣ n + z := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
    have hlo := Nat.le_of_dvd (by omega : 0 < n + z) hdiv
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega : n + z - q < q)] at hm
    split <;> omega

/-- Full order at q. Exclude the case where the order at p divides b. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 73 < q →
    let b := orderOf (2 : ZMod q)
    b % 8 = 4 → 2404 < b →
    let z := (2 * 2 ^ (b / 4)) % q
    let n := if z % 2 = 1 then z else q - z
    let p := (4 + n ^ 2) / q
    73 < p → p.Prime → b ∣ p - 1 →
    let a := orderOf (2 : ZMod p)
    a % 8 = 4 → ¬ a ∣ b

/-- Larger joint order. Exclude the remaining cross-divisibility. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 73 < q →
    let b := orderOf (2 : ZMod q)
    b % 8 = 4 →
    let z := (2 * 2 ^ (b / 4)) % q
    let n := if z % 2 = 1 then z else q - z
    let p := (4 + n ^ 2) / q
    73 < p → p.Prime → b ∣ p - 1 →
    let a := orderOf (2 : ZMod p)
    a % 8 = 4 → ¬ a ∣ b → 2404 < Nat.lcm a b → ¬ a ∣ q - 1

/-- The odd root and its partner are fixed by q. The lcm of the two
orders must be exactly twice the exponent of the original step. -/
theorem main : H1 → H2 → OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1.H4 := by
  intro h1 h2 d hd hmod p q hp hq hu hv hp73 hpq hord n hn hdiv he
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let a := orderOf (2 : ZMod p)
  let b := orderOf (2 : ZMod q)
  have hq73 : 73 < q := by omega
  obtain ⟨ha, ha8⟩ := orderFacts (by omega : 2 < p) hmod hu
  obtain ⟨hb, hb8⟩ := orderFacts (by omega : 2 < q) hmod hv
  have hD : Nat.lcm a b = 2 * d := by
    rw [Prod.orderOf_mk] at hord
    change d = Nat.lcm a b / 2 at hord
    have hle : Nat.lcm a b ≤ 2 * d :=
      Nat.le_of_dvd (by omega) (Nat.lcm_dvd ha hb)
    omega
  have hprod : 2 * d ∣ p * q - 1 := by
    rw [he, show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega]
    exact hdiv
  have haq : a ∣ q - 1 := dvd_other_sub_one hp.pos hq.pos
    (ZMod.orderOf_dvd_card_sub_one (two_ne_zero_of_lt (by omega : 2 < p))) (ha.trans hprod)
  have hbp : b ∣ p - 1 := dvd_other_sub_one hq.pos hp.pos
    (ZMod.orderOf_dvd_card_sub_one (two_ne_zero_of_lt (by omega : 2 < q)))
    (hb.trans (by rw [mul_comm q p]; exact hprod))
  let z := (2 * 2 ^ (b / 4)) % q
  let N := if z % 2 = 1 then z else q - z
  let P := (4 + N ^ 2) / q
  have hn' : n = N := forcedRoot hq (by omega) hb8 hpq hn he
  have hp' : P = p := by
    change (4 + N ^ 2) / q = p
    rw [← hn', ← he, Nat.mul_div_cancel _ hq.pos]
  by_cases hab : a ∣ b
  · rw [Nat.lcm_eq_right hab] at hD
    have hh := h1 q hq hq73 hb8 (show 2404 < b by omega)
    change 73 < P → P.Prime → b ∣ P - 1 →
      orderOf (2 : ZMod P) % 8 = 4 → ¬ orderOf (2 : ZMod P) ∣ b at hh
    rw [hp'] at hh
    exact hh hp73 hp hbp ha8 hab
  · have hh := h2 q hq hq73 hb8
    change 73 < P → P.Prime → b ∣ P - 1 → orderOf (2 : ZMod P) % 8 = 4 →
      ¬ orderOf (2 : ZMod P) ∣ b → 2404 < Nat.lcm (orderOf (2 : ZMod P)) b →
      ¬ orderOf (2 : ZMod P) ∣ q - 1 at hh
    rw [hp'] at hh
    exact hh hp73 hp hbp ha8 hab (show 2404 < Nat.lcm a b by omega) haq

end OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R2
