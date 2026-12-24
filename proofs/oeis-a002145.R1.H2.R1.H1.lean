import OMAReductions.R_oeis_a002145_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a002145.R1.H2.R1.H1.R1.

/-! Cover the remaining primes by four finite lists of shifts, indexed by residue modulo five. -/
-- Source: reductions/oeis-a002145.R1.H2.R1.lean
namespace OMA.R_oeis_a002145_R1_H2_R1_H1_R1

open OMA.S_oeis_a002145 (SumOfThreePrimesOneModFour)

private def valid (t : ℕ × ℕ) : Bool :=
  decide (t.1.Prime ∧ t.2.Prime ∧ t.1 % 4 = 1 ∧ t.2 % 4 = 1 ∧ t.1 + t.2 ≤ 500)

private theorem finish {p : ℕ} (lo : 100000 < p) (res : p % 24 = 7)
    {table : List (ℕ × ℕ)}
    (hit : ∃ t ∈ table, (p - (t.1 + t.2)).Prime)
    (ok : table.all valid = true) : SumOfThreePrimesOneModFour p := by
  obtain ⟨t, ht, prime⟩ := hit
  have check := List.all_eq_true.mp ok t ht
  unfold valid at check
  obtain ⟨ha, hb, ra, rb, small⟩ := of_decide_eq_true check
  exact ⟨t.1, t.2, p - (t.1 + t.2), ha, hb, prime, ra, rb, by omega, by omega⟩

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 ≤ 1 →
    ∃ t ∈ ([(5, 97), (13, 97), (5, 109), (13, 109), (37, 97), (29, 109), (13, 137), (61, 97), (5, 157), (13, 157), (17, 157), (73, 109), (13, 181), (5, 193), (13, 197), (37, 181), (29, 193), (37, 193), (5, 229), (13, 229), (13, 241), (17, 241), (13, 257), (37, 241), (5, 277), (13, 277), (13, 281), (61, 241), (37, 277), (5, 313), (13, 317), (61, 277), (13, 337), (5, 349), (5, 373)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 = 2 →
    ∃ t ∈ ([(13, 97), (5, 109), (13, 113), (37, 97), (29, 109), (37, 109), (13, 137), (61, 97), (13, 157), (17, 157), (5, 181), (13, 181), (5, 193), (13, 193), (13, 197), (37, 181), (37, 193), (5, 229), (5, 241), (13, 241), (17, 241), (37, 229), (13, 257), (37, 241), (13, 277), (13, 281), (13, 293), (5, 313), (13, 317), (61, 277), (13, 337)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 = 3 →
    ∃ t ∈ ([(5, 97), (13, 97), (5, 109), (13, 109), (13, 113), (37, 97), (37, 109), (13, 137), (5, 157), (13, 157), (17, 157), (73, 109), (5, 181), (13, 181), (13, 193), (13, 197), (29, 193), (37, 193), (5, 229), (13, 229), (5, 241), (13, 241), (37, 229), (13, 257), (5, 277), (13, 277), (13, 281), (61, 241), (13, 293), (37, 277), (13, 349)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 100000000 → p % 24 = 7 →
    ¬ (p - 18).Prime → ¬ (p - 26).Prime → ¬ (p - 30).Prime → ¬ (p - 42).Prime → ¬ (p - 50).Prime → ¬ (p - 54).Prime → ¬ (p - 66).Prime → ¬ (p - 74).Prime → ¬ (p - 78).Prime → ¬ (p - 86).Prime → ¬ (p - 90).Prime → ¬ (p - 98).Prime →
    p % 5 = 4 →
    ∃ t ∈ ([(5, 97), (13, 97), (13, 109), (13, 113), (29, 109), (37, 109), (13, 137), (61, 97), (5, 157), (13, 157), (73, 109), (5, 181), (5, 193), (13, 193), (13, 197), (37, 181), (29, 193), (37, 193), (13, 229), (5, 241), (17, 241), (37, 229), (13, 257), (37, 241), (5, 277), (13, 277), (61, 241), (13, 293), (5, 313), (13, 313), (61, 277), (13, 337), (13, 349), (13, 373)] : List (ℕ × ℕ)), (p - (t.1 + t.2)).Prime

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002145_R1_H2_R1.H1 := by
  intro c1 c2 c3 c4 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98
  have classes : p % 5 ≤ 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases classes with h | h | h | h
  · exact finish lo res (c1 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)
  · exact finish lo res (c2 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)
  · exact finish lo res (c3 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)
  · exact finish lo res (c4 p hp lo hi res h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 h) (by decide +kernel)

end OMA.R_oeis_a002145_R1_H2_R1_H1_R1

-- Adapted from proofs/oeis-a002145.R1.H2.R1.H1.R1.H1.lean.
namespace Child0

/-!
For p congruent to 31 modulo 120, scan all 832500 candidates in nine blocks.
The bit at offset i of a composite mask tests divisibility by trial divisors.
Each divisor contributes a translated geometric sum, with 1s spaced q apart.
All shifts in a common residue class share a single mask up to translation.

Sieve and bit lemmas adapted from the sibling case, with a new table,
residue class and checked covering computation.
Source: https://github.com/lefttosolve2/open-math-agents/blob/02ddc482d65b031bd81722422ec858b9b75a7632/proofs/oeis-a002145.R1.H2.R1.H1.R1.H3.lean
-/

namespace Stripe

def roll (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

lemma roll_ok (q : ℕ) (hq : 0 < q) (k : ℕ) :
    roll q k * (2^q - 1) = 2^(q*k) - 1 ∧
    ∀ i < q*k, (roll q k).testBit i = true ↔ q ∣ i := by
  have hp : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  induction k with
  | zero => simp [roll]
  | succ k ih =>
    have hv : 0 < 2 ^ (q*k) := by positivity
    have eq : 2^(q*(k+1)) - 1 = (2^q * roll q k + 1) * (2^q - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, ih.1, Nat.one_mul, Nat.mul_sub, Nat.mul_one,
        Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (q*k))]
      have := Nat.mul_le_mul_left (2^q) hv
      omega
    have he : roll q (k+1) = 2^q * roll q k + 1 := by
      simp only [roll, Nat.shiftLeft_eq, Nat.one_mul] at eq ⊢
      exact Nat.div_eq_of_eq_mul_left (by omega) eq
    refine ⟨by rw [he, eq], ?_⟩
    intro i hi
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · have h : (1:ℕ) = 2^0 := by decide
      rw [h, Nat.testBit_two_pow, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (by omega)]
      exact eq_comm
    · rw [Nat.mul_add, Nat.mul_one] at hi
      rw [ih.2 _ (by omega)]
      have h : q + (i-q) = i := by omega
      exact (Nat.dvd_add_right (dvd_refl q)).symm.trans (by rw [h])

def ok (q : ℕ) : Bool :=
  decide (7 ≤ q ∧ Nat.gcd q 120 = 1 ∧ (q < 101 ∨ Nat.gcd q 223092870 = 1))
def rows : List (List ℕ) :=
  (List.range 101).map fun i =>
    ((List.range 100).map (fun r => 100*i+r)).filter ok
def inv (q : ℕ) : ℕ := (q * (q^3 % 120) - 1) / 120
def size : ℕ := 92510
def hit (b q : ℕ) : ℕ :=
  roll q (size / q + 1) <<< ((inv q * b) % q)
def mark (b : ℕ) : ℕ := rows.foldr (fun l z =>
  l.foldr (fun q s => hit b q ||| s) 0 ||| z) 0

set_option maxHeartbeats 1500000 in
lemma info (l : List ℕ) (hl : l ∈ rows) (q : ℕ) (hq : q ∈ l) :
    7 ≤ q ∧ q < 10100 ∧ q.gcd 120 = 1 ∧ (120 * inv q + 1) % q = 0 := by
  have v : (rows.all fun s => s.all fun a =>
      decide (7 ≤ a ∧ a < 10100 ∧ a.gcd 120 = 1 ∧ (120 * inv a + 1) % a = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp v l hl) q hq)

lemma hit_ok (b i : ℕ) (hi : i < size)
    {l : List ℕ} (hl : l ∈ rows) {q : ℕ} (hq : q ∈ l) :
    (hit b q).testBit i = true ↔ q ∣ b + 120*i := by
  obtain ⟨hlow, -, hc, hm⟩ := info l hl q hq
  have hq0 : 0 < q := by omega
  let r := inv q * b % q
  have hr : r < q := Nat.mod_lt _ hq0
  have hd : q ∣ b + 120*r := by
    have hu : q ∣ (120 * inv q + 1) * b := dvd_mul_of_dvd_left
      (Nat.dvd_iff_mod_eq_zero.mpr hm) _
    have he : b + 120*r ≡ (120*inv q+1)*b [MOD q] := by
      rw [show (120 * inv q + 1)*b = b + 120*(inv q*b) by ring]
      exact Nat.ModEq.add_left b (Nat.ModEq.mul_left 120 (Nat.mod_mod _ _))
    exact (he.dvd_iff (dvd_refl q)).mpr hu
  have hev : q ∣ b + 120*i ↔ r ≡ i [MOD q] := by
    constructor
    · intro h
      have h1 : b + 120*r ≡ b + 120*i [MOD q] :=
        (Nat.dvd_iff_mod_eq_zero.mp hd).trans (Nat.dvd_iff_mod_eq_zero.mp h).symm
      exact Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h1)
    · intro h
      exact ((h.mul_left 120).add_left b |>.dvd_iff (dvd_refl q)).mp hd
  rw [hev, hit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hb : i-r < q * (size / q + 1) := by
    have := Nat.mod_add_div size q
    have := Nat.mod_lt size hq0
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [(roll_ok q hq0 _).2 _ hb]
  constructor
  · intro h
    exact (Nat.modEq_iff_dvd' h.1).mpr h.2
  · intro h
    have hx : r ≤ i := by
      have he : r % q = i % q := h
      rw [Nat.mod_eq_of_lt hr] at he
      exact he.le.trans (Nat.mod_le _ _)
    exact ⟨hx, (Nat.modEq_iff_dvd' hx).mp h⟩

lemma testOr {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) :
    (l.foldr (fun q s => f q ||| s) 0).testBit i = true ↔ ∃ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma mark_ok (b i : ℕ) (hi : i < size) :
    (mark b).testBit i = true ↔ ∃ l ∈ rows, ∃ q ∈ l, q ∣ b + 120*i := by
  simp only [mark, testOr]
  constructor
  · rintro ⟨l, hl, q, hq, ht⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mp ht⟩
  · rintro ⟨l, hl, q, hq, hd⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mpr hd⟩

lemma cover (n : ℕ) (hn : 10100 < n) (hu : n ≤ 100000000)
    (hc : Nat.Coprime n 120) (h : ¬n.Prime) :
    ∃ l ∈ rows, ∃ q ∈ l, q ∣ n := by
  let q := n.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have hq : q ≤ 10000 := by
    have hh : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    nlinarith
  have co : Nat.Coprime q 120 := Nat.Coprime.of_dvd_left hd hc
  have h7 : 7 ≤ q := by
    by_contra! hq'
    have h2 := hp.two_le
    have ne := hp.coprime_iff_not_dvd.mp co
    interval_cases q <;> norm_num at ne
  have ht : ok q = true := by
    simp only [ok, decide_eq_true_eq]
    refine ⟨h7, co, ?_⟩
    by_cases ha : q < 101
    · exact .inl ha
    right
    apply hp.coprime_iff_not_dvd.mpr
    rw [show (223092870:ℕ) = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [hp.dvd_mul]
    have hn' : ∀ a : ℕ, 0 < a → a < 101 → ¬ q ∣ a :=
      fun a ha ha' hdiv => by have := Nat.le_of_dvd ha hdiv; omega
    push Not
    repeat' first | constructor | exact hn' _ (by decide) (by decide)
  let a := q/100
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_range.mpr (by unfold a; omega), rfl⟩, q, ?_, hd⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨q%100, List.mem_range.mpr (by omega), by unfold a; omega⟩, ht⟩

lemma prime_iff (b i : ℕ) (hi : i < size)
    (hn : 10100 < b + 120*i) (hu : b + 120*i ≤ 100000000)
    (hc : Nat.Coprime (b + 120*i) 120) :
    (mark b).testBit i = true ↔ ¬ (b + 120*i).Prime := by
  rw [mark_ok b i hi]
  refine ⟨?_, cover _ hn hu hc⟩
  rintro ⟨l, hl, q, hq, hd⟩ hp
  obtain ⟨hq0,hq1,-⟩ := info l hl q hq
  have := (Nat.dvd_prime hp).mp hd
  omega

def width : ℕ := 92500
def active : ℕ := (1 <<< width) - 1
def struck (k d : ℕ) : ℕ :=
  if Nat.gcd (631-d) 120 = 1 then
    mark (99480 + k*11100000 + (631-d)%120) >>> ((631-d)/120)
  else active

def small : List ℕ := [18, 26, 30, 42, 50, 54, 66, 74, 78, 86, 90, 98]
def pairs : List (ℕ × ℕ) :=
  [(5, 97), (13, 97), (5, 109), (13, 109), (37, 97), (29, 109), (13, 137), (61, 97), (5, 157), (13, 157), (17, 157), (73, 109), (13, 181), (5, 193), (13, 197), (37, 181), (29, 193), (37, 193), (5, 229), (13, 229), (13, 241), (17, 241), (13, 257), (37, 241), (5, 277), (13, 277), (13, 281), (61, 241), (37, 277), (5, 313), (13, 317), (61, 277), (13, 337), (5, 349), (5, 373)]
def shifts := small ++ pairs.map (fun t => t.1+t.2)
def uncovered (k : ℕ) := shifts.foldr (fun d s => struck k d &&& s) active

def check (k : ℕ) : Prop := uncovered k &&& struck k 0 = uncovered k

lemma struck_ok (k i p : ℕ) (hi : i < width) (hp : p ≤ 100000000)
    (he : p = 100111 + k*11100000 + 120*i) (d : ℕ) (hd : d ≤ 631) :
    (struck k d).testBit i = true ↔ ¬ (p - d).Prime := by
  have hn : 10100 < p-d := by omega
  have hc : Nat.gcd (p-d) 120 = Nat.gcd (631-d) 120 := by
    rw [Nat.gcd_comm (p-d), Nat.gcd_comm (631-d), Nat.gcd_rec 120 (p-d),
      Nat.gcd_rec 120 (631-d)]
    rw [show (p-d)%120 = (631-d)%120 by omega]
  unfold struck
  split
  next h =>
    let b := 99480 + k*11100000 + (631-d)%120
    let j := (631-d)/120 + i
    have hj : j < size := by
      unfold j size
      unfold width at hi
      omega
    have heq : b + 120*j = p - d := by unfold b j; omega
    rw [Nat.testBit_shiftRight, ← heq]
    apply prime_iff b j hj
    · omega
    · omega
    · rw [heq]
      exact hc.trans h
  next h =>
    have hv : ¬ (p-d).Prime := by
      intro hp'
      have hnd : ¬ p - d ∣ 120 := by
        intro hdiv
        have := Nat.le_of_dvd (by decide : 0 < 120) hdiv
        omega
      exact h (hc.symm.trans (hp'.coprime_iff_not_dvd.mpr hnd))
    simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi, hv]

lemma testAnd (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < width) :
    (l.foldr (fun q s => f q &&& s) active).testBit i = true ↔
      ∀ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi]
  | cons a l ih => simp [ih]

lemma finish (hall : ∀ k < 9, check k) : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H1 := by
  intro p hprime lo hi r h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 rf
  have hsmall : ∀ d ∈ small, ¬ (p-d).Prime := by
    simp [small, h18,h26,h30,h42,h50,h54,h66,h74,h78,h86,h90,h98]
  change ∃ t ∈ pairs, (p - (t.1 + t.2)).Prime
  by_contra! h
  have hn : p % 5 ≠ 0 := by
    intro hz
    have := (Nat.dvd_prime hprime).mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  let k := (p-100111)/11100000
  let i := (p-100111)%11100000 / 120
  have hk : k < 9 := by unfold k; omega
  have hi' : i < width := by unfold width i; omega
  have he : p = 100111 + k*11100000 + 120*i := by
    unfold k i
    omega
  have hu : (uncovered k).testBit i = true := by
    apply (testAnd shifts (struck k) i hi').mpr
    intro d hd
    have hlim : ∀ x ∈ shifts, x ≤ 631 := by decide +kernel
    apply (struck_ok k i p hi' hi he d (hlim d hd)).mpr
    rcases List.mem_append.mp hd with hl | hr
    · exact hsmall d hl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact h t ht
  have hb : (uncovered k &&& struck k 0).testBit i = true := by
    rw [show uncovered k &&& struck k 0 = uncovered k from hall k hk]
    exact hu
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact ((struck_ok k i p hi' hi he 0 (by decide)).mp hb.2) hprime

/- Split the computation to bound the number of large integers held at once. -/
set_option maxHeartbeats 12000000 in
lemma blocks : ∀ k < 9, check k := by
  intro k hk
  interval_cases k <;> unfold check <;> decide +kernel

end Stripe

theorem result : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H1 :=
  Stripe.finish Stripe.blocks

end Child0

-- Adapted from proofs/oeis-a002145.R1.H2.R1.H1.R1.H2.lean.
namespace Child1

/-!
For p congruent to 7 modulo 120, scan all 832500 candidates in nine blocks.
The bit at offset i of a composite mask tests divisibility by trial divisors.
Each divisor contributes a translated geometric sum, with 1s spaced q apart.
All shifts in a common residue class share a single mask up to translation.

Sieve and bit lemmas adapted from the sibling case, with a new table,
residue class and checked covering computation.
Source: https://github.com/lefttosolve2/open-math-agents/blob/02ddc482d65b031bd81722422ec858b9b75a7632/proofs/oeis-a002145.R1.H2.R1.H1.R1.H3.lean
-/

namespace Stripe

def roll (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

lemma roll_ok (q : ℕ) (hq : 0 < q) (k : ℕ) :
    roll q k * (2^q - 1) = 2^(q*k) - 1 ∧
    ∀ i < q*k, (roll q k).testBit i = true ↔ q ∣ i := by
  have hp : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  induction k with
  | zero => simp [roll]
  | succ k ih =>
    have hv : 0 < 2 ^ (q*k) := by positivity
    have eq : 2^(q*(k+1)) - 1 = (2^q * roll q k + 1) * (2^q - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, ih.1, Nat.one_mul, Nat.mul_sub, Nat.mul_one,
        Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (q*k))]
      have := Nat.mul_le_mul_left (2^q) hv
      omega
    have he : roll q (k+1) = 2^q * roll q k + 1 := by
      simp only [roll, Nat.shiftLeft_eq, Nat.one_mul] at eq ⊢
      exact Nat.div_eq_of_eq_mul_left (by omega) eq
    refine ⟨by rw [he, eq], ?_⟩
    intro i hi
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · have h : (1:ℕ) = 2^0 := by decide
      rw [h, Nat.testBit_two_pow, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (by omega)]
      exact eq_comm
    · rw [Nat.mul_add, Nat.mul_one] at hi
      rw [ih.2 _ (by omega)]
      have h : q + (i-q) = i := by omega
      exact (Nat.dvd_add_right (dvd_refl q)).symm.trans (by rw [h])

def ok (q : ℕ) : Bool :=
  decide (7 ≤ q ∧ Nat.gcd q 120 = 1 ∧ (q < 101 ∨ Nat.gcd q 223092870 = 1))
def rows : List (List ℕ) :=
  (List.range 101).map fun i =>
    ((List.range 100).map (fun r => 100*i+r)).filter ok
def inv (q : ℕ) : ℕ := (q * (q^3 % 120) - 1) / 120
def size : ℕ := 92510
def hit (b q : ℕ) : ℕ :=
  roll q (size / q + 1) <<< ((inv q * b) % q)
def mark (b : ℕ) : ℕ := rows.foldr (fun l z =>
  l.foldr (fun q s => hit b q ||| s) 0 ||| z) 0

set_option maxHeartbeats 1500000 in
lemma info (l : List ℕ) (hl : l ∈ rows) (q : ℕ) (hq : q ∈ l) :
    7 ≤ q ∧ q < 10100 ∧ q.gcd 120 = 1 ∧ (120 * inv q + 1) % q = 0 := by
  have v : (rows.all fun s => s.all fun a =>
      decide (7 ≤ a ∧ a < 10100 ∧ a.gcd 120 = 1 ∧ (120 * inv a + 1) % a = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp v l hl) q hq)

lemma hit_ok (b i : ℕ) (hi : i < size)
    {l : List ℕ} (hl : l ∈ rows) {q : ℕ} (hq : q ∈ l) :
    (hit b q).testBit i = true ↔ q ∣ b + 120*i := by
  obtain ⟨hlow, -, hc, hm⟩ := info l hl q hq
  have hq0 : 0 < q := by omega
  let r := inv q * b % q
  have hr : r < q := Nat.mod_lt _ hq0
  have hd : q ∣ b + 120*r := by
    have hu : q ∣ (120 * inv q + 1) * b := dvd_mul_of_dvd_left
      (Nat.dvd_iff_mod_eq_zero.mpr hm) _
    have he : b + 120*r ≡ (120*inv q+1)*b [MOD q] := by
      rw [show (120 * inv q + 1)*b = b + 120*(inv q*b) by ring]
      exact Nat.ModEq.add_left b (Nat.ModEq.mul_left 120 (Nat.mod_mod _ _))
    exact (he.dvd_iff (dvd_refl q)).mpr hu
  have hev : q ∣ b + 120*i ↔ r ≡ i [MOD q] := by
    constructor
    · intro h
      have h1 : b + 120*r ≡ b + 120*i [MOD q] :=
        (Nat.dvd_iff_mod_eq_zero.mp hd).trans (Nat.dvd_iff_mod_eq_zero.mp h).symm
      exact Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h1)
    · intro h
      exact ((h.mul_left 120).add_left b |>.dvd_iff (dvd_refl q)).mp hd
  rw [hev, hit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hb : i-r < q * (size / q + 1) := by
    have := Nat.mod_add_div size q
    have := Nat.mod_lt size hq0
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [(roll_ok q hq0 _).2 _ hb]
  constructor
  · intro h
    exact (Nat.modEq_iff_dvd' h.1).mpr h.2
  · intro h
    have hx : r ≤ i := by
      have he : r % q = i % q := h
      rw [Nat.mod_eq_of_lt hr] at he
      exact he.le.trans (Nat.mod_le _ _)
    exact ⟨hx, (Nat.modEq_iff_dvd' hx).mp h⟩

lemma testOr {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) :
    (l.foldr (fun q s => f q ||| s) 0).testBit i = true ↔ ∃ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma mark_ok (b i : ℕ) (hi : i < size) :
    (mark b).testBit i = true ↔ ∃ l ∈ rows, ∃ q ∈ l, q ∣ b + 120*i := by
  simp only [mark, testOr]
  constructor
  · rintro ⟨l, hl, q, hq, ht⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mp ht⟩
  · rintro ⟨l, hl, q, hq, hd⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mpr hd⟩

lemma cover (n : ℕ) (hn : 10100 < n) (hu : n ≤ 100000000)
    (hc : Nat.Coprime n 120) (h : ¬n.Prime) :
    ∃ l ∈ rows, ∃ q ∈ l, q ∣ n := by
  let q := n.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have hq : q ≤ 10000 := by
    have hh : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    nlinarith
  have co : Nat.Coprime q 120 := Nat.Coprime.of_dvd_left hd hc
  have h7 : 7 ≤ q := by
    by_contra! hq'
    have h2 := hp.two_le
    have ne := hp.coprime_iff_not_dvd.mp co
    interval_cases q <;> norm_num at ne
  have ht : ok q = true := by
    simp only [ok, decide_eq_true_eq]
    refine ⟨h7, co, ?_⟩
    by_cases ha : q < 101
    · exact .inl ha
    right
    apply hp.coprime_iff_not_dvd.mpr
    rw [show (223092870:ℕ) = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [hp.dvd_mul]
    have hn' : ∀ a : ℕ, 0 < a → a < 101 → ¬ q ∣ a :=
      fun a ha ha' hdiv => by have := Nat.le_of_dvd ha hdiv; omega
    push Not
    repeat' first | constructor | exact hn' _ (by decide) (by decide)
  let a := q/100
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_range.mpr (by unfold a; omega), rfl⟩, q, ?_, hd⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨q%100, List.mem_range.mpr (by omega), by unfold a; omega⟩, ht⟩

lemma prime_iff (b i : ℕ) (hi : i < size)
    (hn : 10100 < b + 120*i) (hu : b + 120*i ≤ 100000000)
    (hc : Nat.Coprime (b + 120*i) 120) :
    (mark b).testBit i = true ↔ ¬ (b + 120*i).Prime := by
  rw [mark_ok b i hi]
  refine ⟨?_, cover _ hn hu hc⟩
  rintro ⟨l, hl, q, hq, hd⟩ hp
  obtain ⟨hq0,hq1,-⟩ := info l hl q hq
  have := (Nat.dvd_prime hp).mp hd
  omega

def width : ℕ := 92500
def active : ℕ := (1 <<< width) - 1
def struck (k d : ℕ) : ℕ :=
  if Nat.gcd (607-d) 120 = 1 then
    mark (99480 + k*11100000 + (607-d)%120) >>> ((607-d)/120)
  else active

def small : List ℕ := [18, 26, 30, 42, 50, 54, 66, 74, 78, 86, 90, 98]
def pairs : List (ℕ × ℕ) :=
  [(13, 97), (5, 109), (13, 113), (37, 97), (29, 109), (37, 109), (13, 137), (61, 97), (13, 157), (17, 157), (5, 181), (13, 181), (5, 193), (13, 193), (13, 197), (37, 181), (37, 193), (5, 229), (5, 241), (13, 241), (17, 241), (37, 229), (13, 257), (37, 241), (13, 277), (13, 281), (13, 293), (5, 313), (13, 317), (61, 277), (13, 337)]
def shifts := small ++ pairs.map (fun t => t.1+t.2)
def uncovered (k : ℕ) := shifts.foldr (fun d s => struck k d &&& s) active

def check (k : ℕ) : Prop := uncovered k &&& struck k 0 = uncovered k

lemma struck_ok (k i p : ℕ) (hi : i < width) (hp : p ≤ 100000000)
    (he : p = 100087 + k*11100000 + 120*i) (d : ℕ) (hd : d ≤ 607) :
    (struck k d).testBit i = true ↔ ¬ (p - d).Prime := by
  have hn : 10100 < p-d := by omega
  have hc : Nat.gcd (p-d) 120 = Nat.gcd (607-d) 120 := by
    rw [Nat.gcd_comm (p-d), Nat.gcd_comm (607-d), Nat.gcd_rec 120 (p-d),
      Nat.gcd_rec 120 (607-d)]
    rw [show (p-d)%120 = (607-d)%120 by omega]
  unfold struck
  split
  next h =>
    let b := 99480 + k*11100000 + (607-d)%120
    let j := (607-d)/120 + i
    have hj : j < size := by
      unfold j size
      unfold width at hi
      omega
    have heq : b + 120*j = p - d := by unfold b j; omega
    rw [Nat.testBit_shiftRight, ← heq]
    apply prime_iff b j hj
    · omega
    · omega
    · rw [heq]
      exact hc.trans h
  next h =>
    have hv : ¬ (p-d).Prime := by
      intro hp'
      have hnd : ¬ p - d ∣ 120 := by
        intro hdiv
        have := Nat.le_of_dvd (by decide : 0 < 120) hdiv
        omega
      exact h (hc.symm.trans (hp'.coprime_iff_not_dvd.mpr hnd))
    simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi, hv]

lemma testAnd (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < width) :
    (l.foldr (fun q s => f q &&& s) active).testBit i = true ↔
      ∀ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi]
  | cons a l ih => simp [ih]

lemma finish (hall : ∀ k < 9, check k) : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H2 := by
  intro p hprime lo hi r h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 rf
  have hsmall : ∀ d ∈ small, ¬ (p-d).Prime := by
    simp [small, h18,h26,h30,h42,h50,h54,h66,h74,h78,h86,h90,h98]
  change ∃ t ∈ pairs, (p - (t.1 + t.2)).Prime
  by_contra! h
  let k := (p-100087)/11100000
  let i := (p-100087)%11100000 / 120
  have hk : k < 9 := by unfold k; omega
  have hi' : i < width := by unfold width i; omega
  have he : p = 100087 + k*11100000 + 120*i := by
    unfold k i
    omega
  have hu : (uncovered k).testBit i = true := by
    apply (testAnd shifts (struck k) i hi').mpr
    intro d hd
    have hlim : ∀ x ∈ shifts, x ≤ 607 := by decide +kernel
    apply (struck_ok k i p hi' hi he d (hlim d hd)).mpr
    rcases List.mem_append.mp hd with hl | hr
    · exact hsmall d hl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact h t ht
  have hb : (uncovered k &&& struck k 0).testBit i = true := by
    rw [show uncovered k &&& struck k 0 = uncovered k from hall k hk]
    exact hu
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact ((struck_ok k i p hi' hi he 0 (by decide)).mp hb.2) hprime

/- Split the computation to bound the number of large integers held at once. -/
set_option maxHeartbeats 12000000 in
lemma blocks : ∀ k < 9, check k := by
  intro k hk
  interval_cases k <;> unfold check <;> decide +kernel

end Stripe

theorem result : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H2 :=
  Stripe.finish Stripe.blocks

end Child1

-- Adapted from proofs/oeis-a002145.R1.H2.R1.H1.R1.H3.lean.
namespace Child2

/-!
For p congruent to 103 modulo 120, scan the 832500 candidates in nine blocks.
The bit at offset i of a composite mask tests divisibility by trial divisors.
Each divisor contributes a translated geometric sum, with 1s spaced q apart.
All shifts in a common residue class share a single mask up to translation.
-/

namespace Stripe

def roll (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

lemma roll_ok (q : ℕ) (hq : 0 < q) (k : ℕ) :
    roll q k * (2^q - 1) = 2^(q*k) - 1 ∧
    ∀ i < q*k, (roll q k).testBit i = true ↔ q ∣ i := by
  have hp : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  induction k with
  | zero => simp [roll]
  | succ k ih =>
    have hv : 0 < 2 ^ (q*k) := by positivity
    have eq : 2^(q*(k+1)) - 1 = (2^q * roll q k + 1) * (2^q - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, ih.1, Nat.one_mul, Nat.mul_sub, Nat.mul_one,
        Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (q*k))]
      have := Nat.mul_le_mul_left (2^q) hv
      omega
    have he : roll q (k+1) = 2^q * roll q k + 1 := by
      simp only [roll, Nat.shiftLeft_eq, Nat.one_mul] at eq ⊢
      exact Nat.div_eq_of_eq_mul_left (by omega) eq
    refine ⟨by rw [he, eq], ?_⟩
    intro i hi
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · have h : (1:ℕ) = 2^0 := by decide
      rw [h, Nat.testBit_two_pow, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (by omega)]
      exact eq_comm
    · rw [Nat.mul_add, Nat.mul_one] at hi
      rw [ih.2 _ (by omega)]
      have h : q + (i-q) = i := by omega
      exact (Nat.dvd_add_right (dvd_refl q)).symm.trans (by rw [h])

def ok (q : ℕ) : Bool :=
  decide (7 ≤ q ∧ Nat.gcd q 120 = 1 ∧ (q < 101 ∨ Nat.gcd q 223092870 = 1))
def rows : List (List ℕ) :=
  (List.range 101).map fun i =>
    ((List.range 100).map (fun r => 100*i+r)).filter ok
def inv (q : ℕ) : ℕ := (q * (q^3 % 120) - 1) / 120
def size : ℕ := 92510
def hit (b q : ℕ) : ℕ :=
  roll q (size / q + 1) <<< ((inv q * b) % q)
def mark (b : ℕ) : ℕ := rows.foldr (fun l z =>
  l.foldr (fun q s => hit b q ||| s) 0 ||| z) 0

set_option maxHeartbeats 1500000 in
lemma info (l : List ℕ) (hl : l ∈ rows) (q : ℕ) (hq : q ∈ l) :
    7 ≤ q ∧ q < 10100 ∧ q.gcd 120 = 1 ∧ (120 * inv q + 1) % q = 0 := by
  have v : (rows.all fun s => s.all fun a =>
      decide (7 ≤ a ∧ a < 10100 ∧ a.gcd 120 = 1 ∧ (120 * inv a + 1) % a = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp v l hl) q hq)

lemma hit_ok (b i : ℕ) (hi : i < size)
    {l : List ℕ} (hl : l ∈ rows) {q : ℕ} (hq : q ∈ l) :
    (hit b q).testBit i = true ↔ q ∣ b + 120*i := by
  obtain ⟨hlow, -, hc, hm⟩ := info l hl q hq
  have hq0 : 0 < q := by omega
  let r := inv q * b % q
  have hr : r < q := Nat.mod_lt _ hq0
  have hd : q ∣ b + 120*r := by
    have hu : q ∣ (120 * inv q + 1) * b := dvd_mul_of_dvd_left
      (Nat.dvd_iff_mod_eq_zero.mpr hm) _
    have he : b + 120*r ≡ (120*inv q+1)*b [MOD q] := by
      rw [show (120 * inv q + 1)*b = b + 120*(inv q*b) by ring]
      exact Nat.ModEq.add_left b (Nat.ModEq.mul_left 120 (Nat.mod_mod _ _))
    exact (he.dvd_iff (dvd_refl q)).mpr hu
  have hev : q ∣ b + 120*i ↔ r ≡ i [MOD q] := by
    constructor
    · intro h
      have h1 : b + 120*r ≡ b + 120*i [MOD q] :=
        (Nat.dvd_iff_mod_eq_zero.mp hd).trans (Nat.dvd_iff_mod_eq_zero.mp h).symm
      exact Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h1)
    · intro h
      exact ((h.mul_left 120).add_left b |>.dvd_iff (dvd_refl q)).mp hd
  rw [hev, hit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hb : i-r < q * (size / q + 1) := by
    have := Nat.mod_add_div size q
    have := Nat.mod_lt size hq0
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [(roll_ok q hq0 _).2 _ hb]
  constructor
  · intro h
    exact (Nat.modEq_iff_dvd' h.1).mpr h.2
  · intro h
    have hx : r ≤ i := by
      have he : r % q = i % q := h
      rw [Nat.mod_eq_of_lt hr] at he
      exact he.le.trans (Nat.mod_le _ _)
    exact ⟨hx, (Nat.modEq_iff_dvd' hx).mp h⟩

lemma testOr {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) :
    (l.foldr (fun q s => f q ||| s) 0).testBit i = true ↔ ∃ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma mark_ok (b i : ℕ) (hi : i < size) :
    (mark b).testBit i = true ↔ ∃ l ∈ rows, ∃ q ∈ l, q ∣ b + 120*i := by
  simp only [mark, testOr]
  constructor
  · rintro ⟨l, hl, q, hq, ht⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mp ht⟩
  · rintro ⟨l, hl, q, hq, hd⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mpr hd⟩

lemma cover (n : ℕ) (hn : 10100 < n) (hu : n ≤ 100000000)
    (hc : Nat.Coprime n 120) (h : ¬n.Prime) :
    ∃ l ∈ rows, ∃ q ∈ l, q ∣ n := by
  let q := n.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have hq : q ≤ 10000 := by
    have hh : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    nlinarith
  have co : Nat.Coprime q 120 := Nat.Coprime.of_dvd_left hd hc
  have h7 : 7 ≤ q := by
    by_contra! hq'
    have h2 := hp.two_le
    have ne := hp.coprime_iff_not_dvd.mp co
    interval_cases q <;> norm_num at ne
  have ht : ok q = true := by
    simp only [ok, decide_eq_true_eq]
    refine ⟨h7, co, ?_⟩
    by_cases ha : q < 101
    · exact .inl ha
    right
    apply hp.coprime_iff_not_dvd.mpr
    rw [show (223092870:ℕ) = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [hp.dvd_mul]
    have hn' : ∀ a : ℕ, 0 < a → a < 101 → ¬ q ∣ a :=
      fun a ha ha' hdiv => by have := Nat.le_of_dvd ha hdiv; omega
    push Not
    repeat' first | constructor | exact hn' _ (by decide) (by decide)
  let a := q/100
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_range.mpr (by unfold a; omega), rfl⟩, q, ?_, hd⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨q%100, List.mem_range.mpr (by omega), by unfold a; omega⟩, ht⟩

lemma prime_iff (b i : ℕ) (hi : i < size)
    (hn : 10100 < b + 120*i) (hu : b + 120*i ≤ 100000000)
    (hc : Nat.Coprime (b + 120*i) 120) :
    (mark b).testBit i = true ↔ ¬ (b + 120*i).Prime := by
  rw [mark_ok b i hi]
  refine ⟨?_, cover _ hn hu hc⟩
  rintro ⟨l, hl, q, hq, hd⟩ hp
  obtain ⟨hq0,hq1,-⟩ := info l hl q hq
  have := (Nat.dvd_prime hp).mp hd
  omega

def width : ℕ := 92500
def active : ℕ := (1 <<< width) - 1
def struck (k d : ℕ) : ℕ :=
  if Nat.gcd (463-d) 120 = 1 then
    mark (99600 + k*11100000 + (463-d)%120) >>> ((463-d)/120)
  else active

def small : List ℕ := [18,26,30,42,50,54,66,74,78,86,90,98]
def pairs : List (ℕ × ℕ) :=
  [(5,97),(13,97),(5,109),(13,109),(13,113),(37,97),(37,109),(13,137),
   (5,157),(13,157),(17,157),(73,109),(5,181),(13,181),(13,193),(13,197),
   (29,193),(37,193),(5,229),(13,229),(5,241),(13,241),(37,229),(13,257),
   (5,277),(13,277),(13,281),(61,241),(13,293),(37,277),(13,349)]
def shifts := small ++ pairs.map (fun t => t.1+t.2)
def uncovered (k : ℕ) := shifts.foldr (fun d s => struck k d &&& s) active

def check (k : ℕ) : Prop := uncovered k &&& struck k 0 = uncovered k

lemma struck_ok (k i p : ℕ) (hi : i < width) (hp : p ≤ 100000000)
    (he : p = 100063 + k*11100000 + 120*i) (d : ℕ) (hd : d ≤ 463) :
    (struck k d).testBit i = true ↔ ¬ (p - d).Prime := by
  have hn : 10100 < p-d := by omega
  have hc : Nat.gcd (p-d) 120 = Nat.gcd (463-d) 120 := by
    rw [Nat.gcd_comm (p-d), Nat.gcd_comm (463-d), Nat.gcd_rec 120 (p-d),
      Nat.gcd_rec 120 (463-d)]
    rw [show (p-d)%120 = (463-d)%120 by omega]
  unfold struck
  split
  next h =>
    let b := 99600 + k*11100000 + (463-d)%120
    let j := (463-d)/120 + i
    have hj : j < size := by
      unfold j size
      unfold width at hi
      omega
    have heq : b + 120*j = p - d := by unfold b j; omega
    rw [Nat.testBit_shiftRight, ← heq]
    apply prime_iff b j hj
    · omega
    · omega
    · rw [heq]
      exact hc.trans h
  next h =>
    have hv : ¬ (p-d).Prime := by
      intro hp'
      have hnd : ¬ p - d ∣ 120 := by
        intro hdiv
        have := Nat.le_of_dvd (by decide : 0 < 120) hdiv
        omega
      exact h (hc.symm.trans (hp'.coprime_iff_not_dvd.mpr hnd))
    simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi, hv]

lemma testAnd (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < width) :
    (l.foldr (fun q s => f q &&& s) active).testBit i = true ↔
      ∀ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi]
  | cons a l ih => simp [ih]

lemma finish (hall : ∀ k < 9, check k) : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H3 := by
  intro p hprime lo hi r h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 rf
  have hsmall : ∀ d ∈ small, ¬ (p-d).Prime := by
    simp [small, h18,h26,h30,h42,h50,h54,h66,h74,h78,h86,h90,h98]
  change ∃ t ∈ pairs, (p - (t.1 + t.2)).Prime
  by_contra! h
  let k := (p-100063)/11100000
  let i := (p-100063)%11100000 / 120
  have hk : k < 9 := by unfold k; omega
  have hi' : i < width := by unfold width i; omega
  have he : p = 100063 + k*11100000 + 120*i := by
    unfold k i
    omega
  have hu : (uncovered k).testBit i = true := by
    apply (testAnd shifts (struck k) i hi').mpr
    intro d hd
    have hlim : ∀ x ∈ shifts, x ≤ 463 := by decide +kernel
    apply (struck_ok k i p hi' hi he d (hlim d hd)).mpr
    rcases List.mem_append.mp hd with hl | hr
    · exact hsmall d hl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact h t ht
  have hb : (uncovered k &&& struck k 0).testBit i = true := by
    rw [show uncovered k &&& struck k 0 = uncovered k from hall k hk]
    exact hu
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact ((struck_ok k i p hi' hi he 0 (by decide)).mp hb.2) hprime

/- Split the computation to bound the number of large integers held at once. -/
set_option maxHeartbeats 6000000 in
lemma blocks : ∀ k < 9, check k := by
  intro k hk
  interval_cases k <;> unfold check <;> decide +kernel

end Stripe

theorem result : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H3 :=
  Stripe.finish Stripe.blocks

end Child2

-- Adapted from proofs/oeis-a002145.R1.H2.R1.H1.R1.H4.lean.
namespace Child3

/-!
For p congruent to 79 modulo 120, scan all 832500 candidates in nine blocks.
The bit at offset i of a composite mask tests divisibility by trial divisors.
Each divisor contributes a translated geometric sum, with 1s spaced q apart.
All shifts in a common residue class share a single mask up to translation.

Sieve and bit lemmas adapted from the sibling case, with a new table,
residue class and checked covering computation.
Source: https://github.com/lefttosolve2/open-math-agents/blob/02ddc482d65b031bd81722422ec858b9b75a7632/proofs/oeis-a002145.R1.H2.R1.H1.R1.H3.lean
-/

namespace Stripe

def roll (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

lemma roll_ok (q : ℕ) (hq : 0 < q) (k : ℕ) :
    roll q k * (2^q - 1) = 2^(q*k) - 1 ∧
    ∀ i < q*k, (roll q k).testBit i = true ↔ q ∣ i := by
  have hp : 1 < 2^q := Nat.one_lt_two_pow (by omega)
  induction k with
  | zero => simp [roll]
  | succ k ih =>
    have hv : 0 < 2 ^ (q*k) := by positivity
    have eq : 2^(q*(k+1)) - 1 = (2^q * roll q k + 1) * (2^q - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, ih.1, Nat.one_mul, Nat.mul_sub, Nat.mul_one,
        Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (q*k))]
      have := Nat.mul_le_mul_left (2^q) hv
      omega
    have he : roll q (k+1) = 2^q * roll q k + 1 := by
      simp only [roll, Nat.shiftLeft_eq, Nat.one_mul] at eq ⊢
      exact Nat.div_eq_of_eq_mul_left (by omega) eq
    refine ⟨by rw [he, eq], ?_⟩
    intro i hi
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · have h : (1:ℕ) = 2^0 := by decide
      rw [h, Nat.testBit_two_pow, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (by omega)]
      exact eq_comm
    · rw [Nat.mul_add, Nat.mul_one] at hi
      rw [ih.2 _ (by omega)]
      have h : q + (i-q) = i := by omega
      exact (Nat.dvd_add_right (dvd_refl q)).symm.trans (by rw [h])

def ok (q : ℕ) : Bool :=
  decide (7 ≤ q ∧ Nat.gcd q 120 = 1 ∧ (q < 101 ∨ Nat.gcd q 223092870 = 1))
def rows : List (List ℕ) :=
  (List.range 101).map fun i =>
    ((List.range 100).map (fun r => 100*i+r)).filter ok
def inv (q : ℕ) : ℕ := (q * (q^3 % 120) - 1) / 120
def size : ℕ := 92510
def hit (b q : ℕ) : ℕ :=
  roll q (size / q + 1) <<< ((inv q * b) % q)
def mark (b : ℕ) : ℕ := rows.foldr (fun l z =>
  l.foldr (fun q s => hit b q ||| s) 0 ||| z) 0

set_option maxHeartbeats 1500000 in
lemma info (l : List ℕ) (hl : l ∈ rows) (q : ℕ) (hq : q ∈ l) :
    7 ≤ q ∧ q < 10100 ∧ q.gcd 120 = 1 ∧ (120 * inv q + 1) % q = 0 := by
  have v : (rows.all fun s => s.all fun a =>
      decide (7 ≤ a ∧ a < 10100 ∧ a.gcd 120 = 1 ∧ (120 * inv a + 1) % a = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp v l hl) q hq)

lemma hit_ok (b i : ℕ) (hi : i < size)
    {l : List ℕ} (hl : l ∈ rows) {q : ℕ} (hq : q ∈ l) :
    (hit b q).testBit i = true ↔ q ∣ b + 120*i := by
  obtain ⟨hlow, -, hc, hm⟩ := info l hl q hq
  have hq0 : 0 < q := by omega
  let r := inv q * b % q
  have hr : r < q := Nat.mod_lt _ hq0
  have hd : q ∣ b + 120*r := by
    have hu : q ∣ (120 * inv q + 1) * b := dvd_mul_of_dvd_left
      (Nat.dvd_iff_mod_eq_zero.mpr hm) _
    have he : b + 120*r ≡ (120*inv q+1)*b [MOD q] := by
      rw [show (120 * inv q + 1)*b = b + 120*(inv q*b) by ring]
      exact Nat.ModEq.add_left b (Nat.ModEq.mul_left 120 (Nat.mod_mod _ _))
    exact (he.dvd_iff (dvd_refl q)).mpr hu
  have hev : q ∣ b + 120*i ↔ r ≡ i [MOD q] := by
    constructor
    · intro h
      have h1 : b + 120*r ≡ b + 120*i [MOD q] :=
        (Nat.dvd_iff_mod_eq_zero.mp hd).trans (Nat.dvd_iff_mod_eq_zero.mp h).symm
      exact Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h1)
    · intro h
      exact ((h.mul_left 120).add_left b |>.dvd_iff (dvd_refl q)).mp hd
  rw [hev, hit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hb : i-r < q * (size / q + 1) := by
    have := Nat.mod_add_div size q
    have := Nat.mod_lt size hq0
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [(roll_ok q hq0 _).2 _ hb]
  constructor
  · intro h
    exact (Nat.modEq_iff_dvd' h.1).mpr h.2
  · intro h
    have hx : r ≤ i := by
      have he : r % q = i % q := h
      rw [Nat.mod_eq_of_lt hr] at he
      exact he.le.trans (Nat.mod_le _ _)
    exact ⟨hx, (Nat.modEq_iff_dvd' hx).mp h⟩

lemma testOr {α : Type} (l : List α) (f : α → ℕ) (i : ℕ) :
    (l.foldr (fun q s => f q ||| s) 0).testBit i = true ↔ ∃ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma mark_ok (b i : ℕ) (hi : i < size) :
    (mark b).testBit i = true ↔ ∃ l ∈ rows, ∃ q ∈ l, q ∣ b + 120*i := by
  simp only [mark, testOr]
  constructor
  · rintro ⟨l, hl, q, hq, ht⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mp ht⟩
  · rintro ⟨l, hl, q, hq, hd⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mpr hd⟩

lemma cover (n : ℕ) (hn : 10100 < n) (hu : n ≤ 100000000)
    (hc : Nat.Coprime n 120) (h : ¬n.Prime) :
    ∃ l ∈ rows, ∃ q ∈ l, q ∣ n := by
  let q := n.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have hq : q ≤ 10000 := by
    have hh : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    nlinarith
  have co : Nat.Coprime q 120 := Nat.Coprime.of_dvd_left hd hc
  have h7 : 7 ≤ q := by
    by_contra! hq'
    have h2 := hp.two_le
    have ne := hp.coprime_iff_not_dvd.mp co
    interval_cases q <;> norm_num at ne
  have ht : ok q = true := by
    simp only [ok, decide_eq_true_eq]
    refine ⟨h7, co, ?_⟩
    by_cases ha : q < 101
    · exact .inl ha
    right
    apply hp.coprime_iff_not_dvd.mpr
    rw [show (223092870:ℕ) = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [hp.dvd_mul]
    have hn' : ∀ a : ℕ, 0 < a → a < 101 → ¬ q ∣ a :=
      fun a ha ha' hdiv => by have := Nat.le_of_dvd ha hdiv; omega
    push Not
    repeat' first | constructor | exact hn' _ (by decide) (by decide)
  let a := q/100
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_range.mpr (by unfold a; omega), rfl⟩, q, ?_, hd⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨q%100, List.mem_range.mpr (by omega), by unfold a; omega⟩, ht⟩

lemma prime_iff (b i : ℕ) (hi : i < size)
    (hn : 10100 < b + 120*i) (hu : b + 120*i ≤ 100000000)
    (hc : Nat.Coprime (b + 120*i) 120) :
    (mark b).testBit i = true ↔ ¬ (b + 120*i).Prime := by
  rw [mark_ok b i hi]
  refine ⟨?_, cover _ hn hu hc⟩
  rintro ⟨l, hl, q, hq, hd⟩ hp
  obtain ⟨hq0,hq1,-⟩ := info l hl q hq
  have := (Nat.dvd_prime hp).mp hd
  omega

def width : ℕ := 92500
def active : ℕ := (1 <<< width) - 1
def struck (k d : ℕ) : ℕ :=
  if Nat.gcd (559-d) 120 = 1 then
    mark (99480 + k*11100000 + (559-d)%120) >>> ((559-d)/120)
  else active

def small : List ℕ := [18, 26, 30, 42, 50, 54, 66, 74, 78, 86, 90, 98]
def pairs : List (ℕ × ℕ) :=
  [(5, 97), (13, 97), (13, 109), (13, 113), (29, 109), (37, 109), (13, 137), (61, 97), (5, 157), (13, 157), (73, 109), (5, 181), (5, 193), (13, 193), (13, 197), (37, 181), (29, 193), (37, 193), (13, 229), (5, 241), (17, 241), (37, 229), (13, 257), (37, 241), (5, 277), (13, 277), (61, 241), (13, 293), (5, 313), (13, 313), (61, 277), (13, 337), (13, 349), (13, 373)]
def shifts := small ++ pairs.map (fun t => t.1+t.2)
def uncovered (k : ℕ) := shifts.foldr (fun d s => struck k d &&& s) active

def check (k : ℕ) : Prop := uncovered k &&& struck k 0 = uncovered k

lemma struck_ok (k i p : ℕ) (hi : i < width) (hp : p ≤ 100000000)
    (he : p = 100039 + k*11100000 + 120*i) (d : ℕ) (hd : d ≤ 559) :
    (struck k d).testBit i = true ↔ ¬ (p - d).Prime := by
  have hn : 10100 < p-d := by omega
  have hc : Nat.gcd (p-d) 120 = Nat.gcd (559-d) 120 := by
    rw [Nat.gcd_comm (p-d), Nat.gcd_comm (559-d), Nat.gcd_rec 120 (p-d),
      Nat.gcd_rec 120 (559-d)]
    rw [show (p-d)%120 = (559-d)%120 by omega]
  unfold struck
  split
  next h =>
    let b := 99480 + k*11100000 + (559-d)%120
    let j := (559-d)/120 + i
    have hj : j < size := by
      unfold j size
      unfold width at hi
      omega
    have heq : b + 120*j = p - d := by unfold b j; omega
    rw [Nat.testBit_shiftRight, ← heq]
    apply prime_iff b j hj
    · omega
    · omega
    · rw [heq]
      exact hc.trans h
  next h =>
    have hv : ¬ (p-d).Prime := by
      intro hp'
      have hnd : ¬ p - d ∣ 120 := by
        intro hdiv
        have := Nat.le_of_dvd (by decide : 0 < 120) hdiv
        omega
      exact h (hc.symm.trans (hp'.coprime_iff_not_dvd.mpr hnd))
    simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi, hv]

lemma testAnd (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < width) :
    (l.foldr (fun q s => f q &&& s) active).testBit i = true ↔
      ∀ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi]
  | cons a l ih => simp [ih]

lemma finish (hall : ∀ k < 9, check k) : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H4 := by
  intro p hprime lo hi r h18 h26 h30 h42 h50 h54 h66 h74 h78 h86 h90 h98 rf
  have hsmall : ∀ d ∈ small, ¬ (p-d).Prime := by
    simp [small, h18,h26,h30,h42,h50,h54,h66,h74,h78,h86,h90,h98]
  change ∃ t ∈ pairs, (p - (t.1 + t.2)).Prime
  by_contra! h
  let k := (p-100039)/11100000
  let i := (p-100039)%11100000 / 120
  have hk : k < 9 := by unfold k; omega
  have hi' : i < width := by unfold width i; omega
  have he : p = 100039 + k*11100000 + 120*i := by
    unfold k i
    omega
  have hu : (uncovered k).testBit i = true := by
    apply (testAnd shifts (struck k) i hi').mpr
    intro d hd
    have hlim : ∀ x ∈ shifts, x ≤ 559 := by decide +kernel
    apply (struck_ok k i p hi' hi he d (hlim d hd)).mpr
    rcases List.mem_append.mp hd with hl | hr
    · exact hsmall d hl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact h t ht
  have hb : (uncovered k &&& struck k 0).testBit i = true := by
    rw [show uncovered k &&& struck k 0 = uncovered k from hall k hk]
    exact hu
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact ((struck_ok k i p hi' hi he 0 (by decide)).mp hb.2) hprime

/- Split the computation to bound the number of large integers held at once. -/
set_option maxHeartbeats 12000000 in
lemma blocks : ∀ k < 9, check k := by
  intro k hk
  interval_cases k <;> unfold check <;> decide +kernel

end Stripe

theorem result : OMA.R_oeis_a002145_R1_H2_R1_H1_R1.H4 :=
  Stripe.finish Stripe.blocks

end Child3

theorem OMA.solution : OMA.R_oeis_a002145_R1_H2_R1.H1 := OMA.R_oeis_a002145_R1_H2_R1_H1_R1.main Child0.result Child1.result Child2.result Child3.result
