import OMAReductions.R_oeis_a002145_R1_H1_R1
import Mathlib

/-!
For primes congruent to 19 modulo 24 we prove the finite assertion even without
the twelve exclusions. For each of 60 fixed pairs of primes 1 modulo 4,
translate a composite mask by their sum. The simultaneous intersection
has no prime positions. Each of 45 blocks covers 92500 numbers.
A divisor coprime to 24 has square 1 modulo 24, so all strikes use a
fixed modular inverse formula. The representation shares masks across shifts.

Adapted from the sieve in the sibling case
https://github.com/lefttosolve2/open-math-agents/blob/02ddc482d65b031bd81722422ec858b9b75a7632/proofs/oeis-a002145.R1.H2.R1.H1.R1.H3.lean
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
  decide (5 ≤ q ∧ Nat.gcd q 24 = 1 ∧ (q < 101 ∨ Nat.gcd q 223092870 = 1))
def rows : List (List ℕ) :=
  (List.range 101).map fun i =>
    ((List.range 100).map (fun r => 100*i+r)).filter ok
def inv (q : ℕ) : ℕ := (q * (q^3 % 24) - 1) / 24
def size : ℕ := 92536
def hit (b q : ℕ) : ℕ :=
  roll q (size / q + 1) <<< ((inv q * b) % q)
def mark (b : ℕ) : ℕ := rows.foldr (fun l z =>
  l.foldr (fun q s => hit b q ||| s) 0 ||| z) 0

set_option maxHeartbeats 1500000 in
lemma info (l : List ℕ) (hl : l ∈ rows) (q : ℕ) (hq : q ∈ l) :
    5 ≤ q ∧ q < 10100 ∧ q.gcd 24 = 1 ∧ (24 * inv q + 1) % q = 0 := by
  have v : (rows.all fun s => s.all fun a =>
      decide (5 ≤ a ∧ a < 10100 ∧ a.gcd 24 = 1 ∧ (24 * inv a + 1) % a = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp v l hl) q hq)

lemma hit_ok (b i : ℕ) (hi : i < size)
    {l : List ℕ} (hl : l ∈ rows) {q : ℕ} (hq : q ∈ l) :
    (hit b q).testBit i = true ↔ q ∣ b + 24*i := by
  obtain ⟨hlow, -, hc, hm⟩ := info l hl q hq
  have hq0 : 0 < q := by omega
  let r := inv q * b % q
  have hr : r < q := Nat.mod_lt _ hq0
  have hd : q ∣ b + 24*r := by
    have hu : q ∣ (24 * inv q + 1) * b := dvd_mul_of_dvd_left
      (Nat.dvd_iff_mod_eq_zero.mpr hm) _
    have he : b + 24*r ≡ (24*inv q+1)*b [MOD q] := by
      rw [show (24 * inv q + 1)*b = b + 24*(inv q*b) by ring]
      exact Nat.ModEq.add_left b (Nat.ModEq.mul_left 24 (Nat.mod_mod _ _))
    exact (he.dvd_iff (dvd_refl q)).mpr hu
  have hev : q ∣ b + 24*i ↔ r ≡ i [MOD q] := by
    constructor
    · intro h
      have h1 : b + 24*r ≡ b + 24*i [MOD q] :=
        (Nat.dvd_iff_mod_eq_zero.mp hd).trans (Nat.dvd_iff_mod_eq_zero.mp h).symm
      exact Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) h1)
    · intro h
      exact ((h.mul_left 24).add_left b |>.dvd_iff (dvd_refl q)).mp hd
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
    (mark b).testBit i = true ↔ ∃ l ∈ rows, ∃ q ∈ l, q ∣ b + 24*i := by
  simp only [mark, testOr]
  constructor
  · rintro ⟨l, hl, q, hq, ht⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mp ht⟩
  · rintro ⟨l, hl, q, hq, hd⟩
    exact ⟨l, hl, q, hq, (hit_ok b i hi hl hq).mpr hd⟩

lemma cover (n : ℕ) (hn : 10100 < n) (hu : n ≤ 100000000)
    (hc : Nat.Coprime n 24) (h : ¬n.Prime) :
    ∃ l ∈ rows, ∃ q ∈ l, q ∣ n := by
  let q := n.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have hq : q ≤ 10000 := by
    have hh : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    nlinarith
  have co : Nat.Coprime q 24 := Nat.Coprime.of_dvd_left hd hc
  have h7 : 5 ≤ q := by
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
    (hn : 10100 < b + 24*i) (hu : b + 24*i ≤ 100000000)
    (hc : Nat.Coprime (b + 24*i) 24) :
    (mark b).testBit i = true ↔ ¬ (b + 24*i).Prime := by
  rw [mark_ok b i hi]
  refine ⟨?_, cover _ hn hu hc⟩
  rintro ⟨l, hl, q, hq, hd⟩ hp
  obtain ⟨hq0,hq1,-⟩ := info l hl q hq
  have := (Nat.dvd_prime hp).mp hd
  omega

def width : ℕ := 92500
def active : ℕ := (1 <<< width) - 1
-- Use the same expression for the sieve of each residue across all pairs.
def shared (k j : ℕ) : ℕ :=
  if j = 1 then mark (99480 + k*2220000 + 1) else
  if j = 5 then mark (99480 + k*2220000 + 5) else
  if j = 13 then mark (99480 + k*2220000 + 13) else
  if j = 17 then mark (99480 + k*2220000 + 17) else
  if j = 11 then mark (99480 + k*2220000 + 11) else
  if j = 19 then mark (99480 + k*2220000 + 19) else
  mark (99480 + k*2220000 + j)

lemma shared_eq (k j : ℕ) : shared k j = mark (99480 + k*2220000 + j) := by
  unfold shared
  repeat' first | rfl | split | subst j

def struck (k d : ℕ) : ℕ :=
  if Nat.gcd (523-d) 24 = 1 then
    shared k ((523-d)%24) >>> ((523-d)/24)
  else active

def pairs : List (ℕ × ℕ) :=
  [(13, 5), (13, 13), (17, 13), (37, 5), (37, 13), (41, 13), (61, 5),
   (61, 13), (73, 5), (73, 13), (73, 17), (61, 37), (97, 5), (97, 13),
   (109, 5), (109, 13), (113, 13), (97, 37), (109, 29), (109, 37), (137, 13),
   (97, 61), (157, 5), (157, 13), (157, 17), (109, 73), (181, 5), (181, 13),
   (193, 5), (193, 13), (197, 13), (181, 37), (193, 29), (193, 37), (229, 5),
   (229, 13), (241, 5), (241, 13), (241, 17), (229, 37), (257, 13), (241, 37),
   (277, 5), (277, 13), (281, 13), (241, 61), (293, 13), (277, 37), (313, 5),
   (313, 13), (317, 13), (277, 61), (337, 5), (337, 13), (349, 13), (353, 13),
   (337, 37), (373, 5), (373, 13), (337, 61)]
def shifts := pairs.map (fun t => t.1+t.2)
def uncovered (k : ℕ) := shifts.foldr (fun d s => struck k d &&& s) active

def check (k : ℕ) : Prop := uncovered k &&& struck k 0 = uncovered k

lemma struck_ok (k i p : ℕ) (hi : i < width) (hp : p ≤ 100000000)
    (he : p = 100003 + k*2220000 + 24*i) (d : ℕ) (hd : d ≤ 523) :
    (struck k d).testBit i = true ↔ ¬ (p - d).Prime := by
  have hn : 10100 < p-d := by omega
  have hc : Nat.gcd (p-d) 24 = Nat.gcd (523-d) 24 := by
    rw [Nat.gcd_comm (p-d), Nat.gcd_comm (523-d), Nat.gcd_rec 24 (p-d),
      Nat.gcd_rec 24 (523-d)]
    rw [show (p-d)%24 = (523-d)%24 by omega]
  unfold struck
  split
  next h =>
    let b := 99480 + k*2220000 + (523-d)%24
    let j := (523-d)/24 + i
    have hj : j < size := by
      unfold j size
      unfold width at hi
      omega
    have heq : b + 24*j = p - d := by unfold b j; omega
    rw [shared_eq, Nat.testBit_shiftRight, ← heq]
    apply prime_iff b j hj
    · omega
    · omega
    · rw [heq]
      exact hc.trans h
  next h =>
    have hv : ¬ (p-d).Prime := by
      intro hp'
      have hnd : ¬ p - d ∣ 24 := by
        intro hdiv
        have := Nat.le_of_dvd (by decide : 0 < 24) hdiv
        omega
      exact h (hc.symm.trans (hp'.coprime_iff_not_dvd.mpr hnd))
    simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi, hv]

lemma testAnd (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < width) :
    (l.foldr (fun q s => f q &&& s) active).testBit i = true ↔
      ∀ q ∈ l, (f q).testBit i = true := by
  induction l with
  | nil => simp [active, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hi]
  | cons a l ih => simp [ih]

lemma pairs_ok : ∀ t ∈ pairs, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧
    t.1 % 4 = 1 ∧ t.2 % 4 = 1 ∧ t.1 + t.2 ≤ 523 := by decide +kernel

lemma cover_progression (hall : ∀ k < 45, check k) (p : ℕ) (hprime : p.Prime)
    (lo : 100000 < p) (hi : p ≤ 100000000) (r : p % 24 = 19) :
    OMA.S_oeis_a002145.SumOfThreePrimesOneModFour p := by
  let k := (p-100003)/2220000
  let i := (p-100003)%2220000 / 24
  have hk : k < 45 := by unfold k; omega
  have hi' : i < width := by unfold width i; omega
  have he : p = 100003 + k*2220000 + 24*i := by
    unfold k i
    omega
  by_contra fail
  have hu : (uncovered k).testBit i = true := by
    apply (testAnd shifts (struck k) i hi').mpr
    intro d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ha, hb, ha4, hb4, bound⟩ := pairs_ok t ht
    apply (struck_ok k i p hi' hi he (t.1 + t.2) bound).mpr
    intro hq
    apply fail
    exact ⟨t.1, t.2, p - (t.1 + t.2), ha, hb, hq, ha4, hb4, by omega, by omega⟩
  have hb : (uncovered k &&& struck k 0).testBit i = true := by
    rw [show uncovered k &&& struck k 0 = uncovered k from hall k hk]
    exact hu
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  exact ((struck_ok k i p hi' hi he 0 (by decide)).mp hb.2) hprime

set_option maxHeartbeats 10000000 in
lemma b0 : ∀ k < 5, check (5 * 0 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b1 : ∀ k < 5, check (5 * 1 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b2 : ∀ k < 5, check (5 * 2 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b3 : ∀ k < 5, check (5 * 3 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b4 : ∀ k < 5, check (5 * 4 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b5 : ∀ k < 5, check (5 * 5 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b6 : ∀ k < 5, check (5 * 6 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b7 : ∀ k < 5, check (5 * 7 + k) := by unfold check; decide +kernel
set_option maxHeartbeats 10000000 in
lemma b8 : ∀ k < 5, check (5 * 8 + k) := by unfold check; decide +kernel

lemma blocks : ∀ k < 45, check k := by
  have h : ∀ K < 9, ∀ k < 5, check (5 * K + k) := by
    intro K hK; interval_cases K
    exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8]
  intro k hk
  have := h (k / 5) (by omega) (k % 5) (by omega)
  rwa [show 5 * (k / 5) + k % 5 = k by omega] at this

end Stripe

theorem OMA.solution : OMA.R_oeis_a002145_R1_H1_R1.H3 := by
  intro p hp lo hi r
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ => Stripe.cover_progression Stripe.blocks p hp lo hi r
