import OMAReductions.R_oeis_a387760_R2
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @para1lel
-- Source: https://oeis.org/A387760/a387760.py.txt (Ken Clements's periodic divisor method)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11d3534c4e1cf860bec9015bb71a7df572a2bc66/reductions/oeis-a387760.R2.H2.R1.lean (periodic rule proof)

/-!
For exponents congruent to 3 modulo 4, certify 21 periodic divisibility rules.
Through exponent 4103, these rules handle 833 cases, explicit proper divisors
handle 151 more, and base-two Fermat certificates handle the remaining 40.
-/
namespace OMA.R_oeis_a387760_R2_H3_R1

private def termAt (plus : Bool) (k : ℕ) : ℕ :=
  if plus then 64 * 3 ^ k + 1 else 64 * 3 ^ k - 1

private theorem term_positive (plus : Bool) (k : ℕ) : 1 < termAt plus k := by
  have h : 0 < (3 : ℕ) ^ k := by positivity
  cases plus <;> simp [termAt] <;> omega

private theorem compositeAt {k : ℕ} {plus : Bool} (h : ¬ (termAt plus k).Prime) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  intro both
  cases plus
  · exact h both.1
  · exact h both.2

private structure Rule where
  period : ℕ
  residue : ℕ
  divisor : ℕ
  plus : Bool

private def periodicRules : List Rule :=
  [⟨6, 3, 7, true⟩, ⟨5, 3, 11, false⟩, ⟨11, 2, 23, false⟩,
   ⟨23, 13, 47, false⟩, ⟨29, 8, 59, false⟩, ⟨10, 9, 61, false⟩,
   ⟨22, 21, 67, true⟩, ⟨41, 17, 83, false⟩, ⟨34, 5, 103, true⟩,
   ⟨53, 9, 107, false⟩, ⟨65, 27, 131, false⟩, ⟨50, 5, 151, true⟩,
   ⟨83, 31, 167, false⟩, ⟨89, 84, 179, false⟩, ⟨95, 1, 191, false⟩,
   ⟨113, 49, 227, false⟩, ⟨34, 29, 307, true⟩, ⟨122, 23, 367, true⟩,
   ⟨43, 26, 431, false⟩, ⟨102, 59, 613, false⟩, ⟨55, 22, 1321, true⟩]

private def hits (k : ℕ) (r : Rule) : Bool := decide (k % r.period = r.residue)

private def Survives (k : ℕ) : Prop := periodicRules.any (hits k) = false

private def Valid (r : Rule) : Prop :=
  1 < r.divisor ∧ r.divisor < 64 * 3 ^ 11 - 1 ∧
    3 ^ r.period ≡ 1 [MOD r.divisor] ∧ r.divisor ∣ termAt r.plus r.residue

private instance (r : Rule) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

private theorem rule_valid {r : Rule} (hr : r ∈ periodicRules) : Valid r := by
  have h : periodicRules.all (fun r => decide (Valid r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem no_twins_of_hit {k : ℕ} (hk : 11 ≤ k) {r : Rule}
    (hv : Valid r) (hr : hits k r = true) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  have he : k % r.period = r.residue := of_decide_eq_true hr
  obtain ⟨hd1, hd2, hperiod, hdvd⟩ := hv
  have hpow := (hperiod.pow (k / r.period)).mul_right (3 ^ (k % r.period))
  have hc : 3 ^ k ≡ 3 ^ (k % r.period) [MOD r.divisor] := by
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using hpow
  rw [he] at hc
  have hm := hc.mul_left 64
  have positive_center (j : ℕ) : 1 ≤ 64 * 3 ^ j := by
    have hp : 0 < (3 : ℕ) ^ j := by positivity
    omega
  have hcong : termAt r.plus k ≡ termAt r.plus r.residue [MOD r.divisor] := by
    cases h : r.plus
    · simpa only [termAt, h, Bool.false_eq_true, ↓reduceIte] using
        hm.sub (positive_center k) (positive_center r.residue) (Nat.ModEq.refl 1)
    · simpa only [termAt, h, ↓reduceIte] using hm.add_right 1
  have hdiv : r.divisor ∣ termAt r.plus k := (hcong.dvd_iff dvd_rfl).mpr hdvd
  have hsize : r.divisor < termAt r.plus k := by
    have hp : (3 : ℕ) ^ 11 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    cases r.plus <;> simp [termAt] <;> omega
  exact compositeAt (Nat.not_prime_of_dvd_of_lt hdiv hd1 hsize)

private theorem sieve_sound {k : ℕ} (hk : 11 ≤ k) (h : periodicRules.any (hits k) = true) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp h
  exact no_twins_of_hit hk (rule_valid hr) hit

/-- Compute a modular power by halving the exponent and reducing after each square. -/
private def squarePower (m a e : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let x := squarePower m a (e / 2) fuel
      (x * x * (if e % 2 = 0 then 1 else a)) % m

private theorem squarePower_eq (m a fuel : ℕ) {e : ℕ} (he : e < 2 ^ fuel) :
    squarePower m a e fuel = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, squarePower]
  | succ fuel ih =>
    by_cases h : e = 0
    · simp [h, squarePower]
    have hh : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    rw [squarePower, if_neg h]
    dsimp only
    have hd : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
      rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hd]
    have hc : squarePower m a (e / 2) fuel ≡ a ^ (e / 2) [MOD m] := by
      rw [ih hh]
      exact Nat.mod_modEq _ _
    have hh := (hc.mul hc).mul_right (a ^ (e % 2))
    rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega] at hh
    exact hh

private def fermatResidue (n : ℕ) : ℕ :=
  squarePower n 2 (n - 1) (Nat.log2 n + 1)

private theorem fermat_sound {k : ℕ} {plus : Bool} (h : fermatResidue (termAt plus k) ≠ 1) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  apply compositeAt
  intro hp
  let n := termAt plus k
  have hn : 1 < n := term_positive plus k
  have ho : Odd n := by
    cases plus
    · refine ⟨32 * 3 ^ k - 1, ?_⟩
      have hpos : 0 < (3 : ℕ) ^ k := by positivity
      simp only [n, termAt, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact ⟨32 * 3 ^ k, by simp only [n, termAt, ↓reduceIte]; ring⟩
  have small : n - 1 < 2 ^ (Nat.log2 n + 1) := by
    have hn' := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
    rw [Nat.log2_eq_log_two]
    omega
  have hprime := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr ho)
  change 2 ^ (n - 1) % n = 1 % n at hprime
  apply h
  change squarePower n 2 (n - 1) (Nat.log2 n + 1) = 1
  rw [squarePower_eq _ _ _ small]
  exact hprime.trans (Nat.mod_eq_of_lt hn)

/-- Zero uses the periodic sieve. Codes 1 and 2 select a Fermat certificate.
Larger codes store twice a proper divisor plus the sign bit. -/
private def finiteCheck (k code : ℕ) : Bool :=
  if code = 0 then decide (11 ≤ k) && periodicRules.any (hits k)
  else if code ≤ 2 then fermatResidue (termAt (code == 2) k) != 1
  else
    let p := code / 2
    let n := termAt (code % 2 == 1) k
    decide (2 ≤ p ∧ p < n ∧ n % p = 0)

private theorem finiteCheck_sound {k code : ℕ} (h : finiteCheck k code = true) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  unfold finiteCheck at h
  split at h
  · have hh := Bool.and_eq_true_iff.mp h
    exact sieve_sound (of_decide_eq_true hh.1) hh.2
  · split at h
    · exact fermat_sound (bne_iff_ne.mp h)
    · obtain ⟨hp, hp', hd⟩ := of_decide_eq_true h
      exact compositeAt (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) hp hp')

private def data0 : ℕ :=
  0x8d8e01a52c0000000000004ebe000000000010000000000000aaf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d580000000000000000000000000000000000000000000077b3b0000000000000000000000000d18007bf00000000000000000000000022ec000000000000000000000000000000000000000000000068e

private def data1 : ℕ :=
  0x3332000004000000000000000000000000000000000000000000000549f000000000000000000000000000000000000000000000000040000000000000000000000000000f102c0000000000000000000000002b600000800000000000000000000000026e000000000000000000050e000000000000000000000000000000000000000000000000080000000000000000000000000001026cc00000

private def data2 : ℕ :=
  0x1c7800000001e3c00000000000000000000000000000000000000000000033da0000000000000000000c0f00000000000000000000000000000dec3000000000000000000000000000014ed7000000000000000000000000ccc8000000000000a8923b49c80000000000000000000000000000000000000000000003fff000000055170000000000000000400000000000000000000000000000000800000000000000000000040000000000000000

private def data3 : ℕ :=
  0x2f980000000000000000000000000001417280000000000001fb3000000000000000000000000000030e0e00000000000000000000000000000000000000000000000dbc004660000000000000000000000045ea8000000000000000004b9c800000000000000000000000000000000000000000000000000000000599e0000000000000000000000000000000000000000000000141c0000000000000000000000000000000000000000000000000

private def data4 : ℕ :=
  0xccc8000000000000000000000000000000000000000000000089e00000000000000000000000000000184a082ec8000000000000000000000000000000000000000000000000100000000000000000000000000001cd97000000000000000000000000000000000000000001f600000400000000000000000000000000000537c0000000000001107000000000000000000000000000002b360000000000000000000000

private def data5 : ℕ :=
  0xf9c000000000000000000000000000000000000000000002680b0d8ffc000000000000000000000000000000bf80000000000001a1f0000000333200000000000009a78000000000000000000000000000000004000000000000000002871c000000000040000000000000000000dd8000000000000000000000000000000000000000000000718a00000000001000000000000016bc017f7

private def data6 : ℕ :=
  0x1000000000000000000000100000000000000000000000000000000100000000000000004000000000000000000000000000000000000000000000000000000000000001a3800000000000000010000000094600000000000000000001de000000000000000000000000000000000000000000000007d8000000028bc000000000000000100000400000000000000000000001b6d6001d9800000000000000000000000482e

private def data7 : ℕ :=
  0x3332000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000015b8600000000000000000019ef000000008bb000000000000000000000000000000000000000000000000043166a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def data8 : ℕ :=
  0x40000000000000000000000fabf300000000000000000000010000000000000000000000000000019f600000000000000000000000000007658700000000000000000000000009b80000000000000f1a0000000000000000000000000000000000000000000000000000000000000000000000000000000f12c00000000000000000000000000000000000000000000000000147b800000001fd800000000000033464bdb580000000000000000

private def data9 : ℕ :=
  0x89ca8000000000000000000000000000000000000000000000000000141c00000000000000010000000000000000000000007a1c056d20000000000000000000000000000002ce0000000000000000000000000000000000000000e3f70214280000000000000000000000000000065ac000000000000000000000000000000000000000000000c82b000000000000000000000000000001fb30000000000000c478000000037bc000000000000385a

private def data10 : ℕ :=
  0x1330a1cd948000000000000000000000000000007fd80000000000000000000000005af000000000000000000289a00000000000000000000000000000000000000000000013cd8000000000000000000000000000097c8c0000000000000000000000008bb000000000000000000000000000000000000000000000007d808d020000000000000000000000000004000000000000000000000400000

private def data11 : ℕ :=
  0xdec30000000000000000000000000000000000000000000000000000000000000000000000000110700000400000000000000000000000000000000000000000bf8922bf0000000000000000000000000000000000000000000000696c00000000fb800000000000000000000000000000000000000000000016ae00000000000000001046f7000000014df00000000000000000000000000000000000000000000001aa800000

private def data12 : ℕ :=
  0x8dab00000000000000000000006c68dc0373b00000000000000000000000000040000000000000001000dbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e98000000000000000000000000000006e4c000000000000000000000000f1600135c0000000000000000000000c50a3000000000000000000000100000000000

private def data13 : ℕ :=
  0x3415b0000000000000000000001000000000000000000000000000400aef000000000000012b8000000000000000000000000c1a00000000000000000000000000000196b00000000000000000000000000000000000000000000000000007ca00000000000000000000000000000e0c700000000000000d18000000000000000000000000000000004000000000000000000000000000001efc000000000000000000000000b2600000000000

private def data14 : ℕ :=
  0x3e700000000000000000000000000040050700000000000000000000000000040000100000000000000000000000000000000000000000000000004000000000000000000000000000022d7c00000000000005af00000000000000000000000000000000000000000000000000000000062f8000000000000000000000000000000000000000000004c60a02289c0000000000000000000000000000000000000000000000000

private def data15 : ℕ :=
  0x655d800000000000000000000000026e00000000000000000000000000000000000000000000000778007bf0000000000000000000000000000000000000000000000000000000000000000000000001845f001aa8000000000000000000000001c96000000000000000000000000000000000000000000000000000000000000000000001e58000000268d8000000000001546b000000000000000000000000000000001

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert0 : ∀ i : Fin 64, finiteCheck (11 + 256 * 0 + 4 * i.val)
    (data0 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert1 : ∀ i : Fin 64, finiteCheck (11 + 256 * 1 + 4 * i.val)
    (data1 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert2 : ∀ i : Fin 64, finiteCheck (11 + 256 * 2 + 4 * i.val)
    (data2 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert3 : ∀ i : Fin 64, finiteCheck (11 + 256 * 3 + 4 * i.val)
    (data3 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert4 : ∀ i : Fin 64, finiteCheck (11 + 256 * 4 + 4 * i.val)
    (data4 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert5 : ∀ i : Fin 64, finiteCheck (11 + 256 * 5 + 4 * i.val)
    (data5 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert6 : ∀ i : Fin 64, finiteCheck (11 + 256 * 6 + 4 * i.val)
    (data6 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert7 : ∀ i : Fin 64, finiteCheck (11 + 256 * 7 + 4 * i.val)
    (data7 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert8 : ∀ i : Fin 64, finiteCheck (11 + 256 * 8 + 4 * i.val)
    (data8 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert9 : ∀ i : Fin 64, finiteCheck (11 + 256 * 9 + 4 * i.val)
    (data9 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert10 : ∀ i : Fin 64, finiteCheck (11 + 256 * 10 + 4 * i.val)
    (data10 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert11 : ∀ i : Fin 64, finiteCheck (11 + 256 * 11 + 4 * i.val)
    (data11 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert12 : ∀ i : Fin 64, finiteCheck (11 + 256 * 12 + 4 * i.val)
    (data12 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert13 : ∀ i : Fin 64, finiteCheck (11 + 256 * 13 + 4 * i.val)
    (data13 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert14 : ∀ i : Fin 64, finiteCheck (11 + 256 * 14 + 4 * i.val)
    (data14 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
private theorem cert15 : ∀ i : Fin 64, finiteCheck (11 + 256 * 15 + 4 * i.val)
    (data15 / (2 ^ 22) ^ i.val % 2 ^ 22) = true := by
  decide +kernel

private theorem finite_covered (k : ℕ) (hk : 11 ≤ k) (h4 : k % 4 = 3) (upper : k ≤ 4103) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  let b := (k - 11) / 256
  let j := ((k - 11) / 4) % 64
  have hb : b < 16 := by dsimp [b]; omega
  have hj : j < 64 := Nat.mod_lt _ (by decide)
  have he : k = 11 + 256 * b + 4 * j := by dsimp [b, j]; omega
  rw [he]
  interval_cases b
  · exact finiteCheck_sound (cert0 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert1 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert2 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert3 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert4 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert5 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert6 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert7 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert8 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert9 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert10 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert11 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert12 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert13 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert14 ⟨j, hj⟩)
  · exact finiteCheck_sound (cert15 ⟨j, hj⟩)

private theorem remaining_classes {k : ℕ} (h4 : k % 4 = 3) (hs : Survives k) :
    k % 12 = 7 ∨ k % 12 = 11 := by
  have hmiss : hits k ⟨6, 3, 7, true⟩ = false := by
    simpa only [Bool.not_eq_true] using
      List.any_eq_false.mp hs ⟨6, 3, 7, true⟩ (by simp [periodicRules])
  simp only [hits, decide_eq_false_iff_not] at hmiss
  omega

/-- Exponents congruent to 7 modulo 12 that survive the finite and periodic exclusions. -/
def H1 : Prop := ∀ k : ℕ, 4103 < k → k % 12 = 7 → Survives k →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

/-- Exponents congruent to 11 modulo 12 that survive the same exclusions. -/
def H2 : Prop := ∀ k : ℕ, 4103 < k → k % 12 = 11 → Survives k →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a387760_R2.H3 := by
  intro h1 h2 k hk h4
  have hk11 : 11 ≤ k := by omega
  by_cases small : k ≤ 4103
  · exact finite_covered k hk11 h4 small
  by_cases hs : Survives k
  · rcases remaining_classes h4 hs with left | right
    · exact h1 k (by omega) left hs
    · exact h2 k (by omega) right hs
  · have hit : periodicRules.any (hits k) = true := by simpa [Survives] using hs
    exact sieve_sound hk11 hit

end OMA.R_oeis_a387760_R2_H3_R1
