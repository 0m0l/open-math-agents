import OMAReductions.R_oeis_a269043_R1_H2_R1
import Mathlib

/-!
For Michel Lagneau's A269043, a repeated symmetric prime sum occurs at two
offsets between 1 and 51 for every index strictly between 5000 and 1000000.

This verifies the finite interval in @para1lel's reduction of
@goldjoshua81-dev's large-index step. The prime-index lemma and the conversion
of a duplicate sum to two offsets adapt @para1lel's proof for indices at most
5000 (OMA #222088). The segmented Eratosthenes sieve and its period masks
adapt @tushargupta-hy's OMA #188865 and #168753. The prime-rank method is
also used by @tharunekam in #241056 and in the semiprime-count certificate.

Each interval lists the preceding 51 primes and the following 51 primes.
The overlap proves the prime rank at the next boundary. At each center a
bit represents a signed displacement from twice that prime. Seeing a bit a
second time gives two offsets with exactly the same sum.
-/


section
namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]
def cpat (p depth len : ℕ) : ℕ := Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)
theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]
theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]
def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]
def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))
def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)
theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
end H2Seg
end

section
open Finset
namespace H2Count
open H2Seg
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (_hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd
end H2Count
end

section
open Finset
open H2Seg H2Count
namespace H2Demo
def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1
def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩
theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩
end H2Demo
end

section
namespace H2Bits
noncomputable def bitsDesc (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih b => Bool.rec (Nat.log2 b :: ih (Nat.sub b (Nat.pow 2 (Nat.log2 b)))) []
      (Nat.beq b 0)) fuel
private theorem split_top {b : ℕ} (hb : b ≠ 0) :
    b = 2 ^ b.log2 + (b - 2 ^ b.log2) ∧ b - 2 ^ b.log2 < 2 ^ b.log2 := by
  have h1 := Nat.log2_self_le hb
  have h2 := @Nat.lt_log2_self b
  rw [pow_succ] at h2
  omega
theorem bitsDesc_spec : ∀ (fuel b : ℕ), b < 2 ^ fuel →
    (∀ i, i ∈ bitsDesc fuel b ↔ b.testBit i = true) ∧
    (bitsDesc fuel b).Pairwise (· > ·) ∧ (∀ i ∈ bitsDesc fuel b, i < fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [bitsDesc]
  | succ fuel ih =>
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      simp [bitsDesc]
    · have hbeq : Nat.beq b 0 = false := by
        cases h : Nat.beq b 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      have hdef : bitsDesc (fuel + 1) b = b.log2 :: bitsDesc fuel (b - 2 ^ b.log2) := by
        simp only [bitsDesc, hbeq]; rfl
      obtain ⟨hsplit, hrest⟩ := split_top h0
      have hk : b.log2 < fuel + 1 := (Nat.log2_lt h0).mpr hb
      have hrest' : b - 2 ^ b.log2 < 2 ^ fuel :=
        lt_of_lt_of_le hrest (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨hm, hp, hlt⟩ := ih _ hrest'
      rw [hdef]
      set k := b.log2
      set r := b - 2 ^ k
      have hbits : ∀ i, b.testBit i = (if i = k then true else if i < k then r.testBit i else false) := by
        intro i
        rw [hsplit]
        split_ifs with h1 h2
        · subst h1
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hrest]; rfl
        · exact Nat.testBit_two_pow_add_gt h2 r
        · have : k < i := by omega
          apply Nat.testBit_eq_false_of_lt
          calc 2 ^ k + r < 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) this
      have hr_lt : ∀ i, r.testBit i = true → i < k := by
        intro i hi
        by_contra hc
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrest
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
        exact Bool.false_ne_true hi
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [List.mem_cons, hm, hbits]
        constructor
        · rintro (h | h)
          · simp [h]
          · have := hr_lt i h
            simp [show i ≠ k by omega, this, h]
        · intro h
          split_ifs at h with h1 h2
          · exact Or.inl h1
          · exact Or.inr h
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => hr_lt i ((hm i).mp hi), hp⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · omega
        · have := hlt i h; omega
end H2Bits
end

section
open Finset
namespace H2Glue
open H2Seg H2Count H2Demo H2Bits
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega
noncomputable def primesIn (S k a b : ℕ) : List ℕ :=
  (bitsDesc (Nat.sub (Nat.div b 2) (Nat.div a 2))
      (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
        (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2))))).map
    (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
theorem mem_primesIn {S k a b : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (p : ℕ) :
    p ∈ primesIn S k a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  have hlt : (oddTab S k >>> lo) % 2 ^ len < 2 ^ len := Nat.mod_lt _ (by positivity)
  obtain ⟨hm, _, _⟩ := bitsDesc_spec len _ hlt
  unfold primesIn
  show p ∈ (bitsDesc len ((oddTab S k >>> lo) % 2 ^ len)).map (fun j => 2 * (lo + j) + 1) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)
end H2Glue
end

section
namespace H2Enum
noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d
theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]
theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _
theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _
theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h
theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d → acc.Nodup →
    (∀ a ∈ acc, off + 2 ^ d ≤ a) → (enumAcc d m off acc).Nodup ∧
      ∀ a ∈ enumAcc d m off acc, off ≤ a := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hacc
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨hnd, fun a ha => by have := hacc a ha; omega⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun h => by have := hacc off h; simp at this, hnd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · omega
      · have := hacc a h; omega
  | succ d ih =>
    intro m off acc hm hnd hacc
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨hnd, fun a ha => le_trans (Nat.le_add_right _ _) (hacc a ha)⟩
    · have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨n1, b1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun a ha => by have := hacc a ha; rw [h2] at this; linarith)
      obtain ⟨n2, b2⟩ := ih _ off _ hlo n1 b1
      exact ⟨n2, fun a ha => b2 a ha⟩
end H2Enum
end

section
open Finset
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
end H2Masks
end

section
open Finset
namespace H2Primes
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l
theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]
noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  have hmem := mem_primesIn hk hka hb hS p
  unfold primesIn at hmem
  rw [List.mem_map] at hmem ⊢
  rw [← hmem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mpr hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    have hlt2 : m < 2 ^ len := Nat.mod_lt _ (by positivity)
    obtain ⟨hm', -, -⟩ := H2Bits.bitsDesc_spec len m hlt2
    exact (hm' j).mp hj
theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩
theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 2 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega
theorem toPrimeList {y : ℕ} {l : List ℕ}
    (h : l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 2 ≤ p ∧ p < y + 1) : PrimeList y l :=
  ⟨h.1, fun p => by rw [h.2]; constructor
                    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by omega⟩
                    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.two_le, by omega⟩⟩
end H2Primes
end

section
open Finset
namespace H2SegT
open H2Seg H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmap (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))
    (PL.filter (fun p => Nat.beq (Nat.mod p 2) 1))
theorem mem_primePats {S : ℕ} {PL : List ℕ} {e : ℕ × ℕ} (he : e ∈ primePats S PL) :
    ∃ p ∈ PL, p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold primePats at he
  rw [lmap_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  exact ⟨p, h1, Nat.eq_of_beq_eq_true h2, rfl⟩
theorem primePats_valid {S : ℕ} {PL : List ℕ} : ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  obtain ⟨p, _, hodd, rfl⟩ := mem_primePats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1
theorem primePats_complete {S k : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    obtain ⟨p, hp, hodd, rfl⟩ := mem_primePats he
    have := (hPL.mem p).mp hp
    have h2 := this.1.two_le
    exact ⟨by omega, by omega⟩
  · intro p hp h3 hk'
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmap_eq]
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp, by omega⟩, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    exact Nat.beq_eq.mpr hodd
noncomputable def segTab (A S : ℕ) (PL : List ℕ) : ℕ :=
  sieveSeg A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
end H2SegT
end

section
open Finset
namespace H2P2
open H2Seg H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
noncomputable def primesSeg (S _k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (segTab (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesSeg_spec {S k a b d : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL)
    (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2) (hS : b / 2 - a / 2 ≤ S)
    (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesSeg S k a b d PL).Nodup ∧
      ∀ p, p ∈ primesSeg S k a b d PL ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := segTab lo S PL % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesSeg S k a b d PL = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesSeg; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), fun p => ?_⟩
  rw [List.mem_map]
  have hbit : ∀ j, j < len → (m.testBit j = true ↔ Surv k (2 * (lo + j) + 1)) := by
    intro j hj
    rw [hm, Nat.testBit_mod_two_pow]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hj, true_and]
    unfold segTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg (by omega) _ _ primePats_valid, Nat.testBit_two_pow_sub_one]
    simp only [show j < S by omega, decide_true, true_and]
    exact surv_iff hk (by omega) (primePats_complete hPL hk)
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    have hjl : j < len := by
      by_contra hc
      rw [hm, Nat.testBit_mod_two_pow] at hj; simp at hj; omega
    have hs := (hbit j hjl).mp hj
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hs, by omega, by omega⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    rw [hbit _ (by omega), show 2 * (lo + (p / 2 - lo)) + 1 = p by omega]
    exact (surv_prime (by omega) (by omega) (by omega)).mpr hp
end H2P2
end
section
open H2Seg H2SegT H2Demo H2Masks
namespace H2FastTable
def period (p d : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun k t => Nat.lor t (Nat.shiftLeft t (Nat.mul p (Nat.pow 2 k)))) d
theorem period_eq (p d : ℕ) : period p d = periodic p d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (period p d ||| (period p d <<< _)) = (periodic p d ||| (periodic p d <<< _))
    rw [ih]
def pattern (p S : ℕ) := Nat.xor (period p (depthOf S p)) (Nat.sub (Nat.pow 2 (Nat.add S p)) 1)
def update (A S p m : ℕ) :=
  Nat.land m (Nat.shiftRight (pattern p S) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))
noncomputable def fold (A S : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id (fun p _ ih m =>
    ih (Bool.rec m (update A S p m) (Nat.beq (Nat.mod p 2) 1))) l
theorem fold_eq (A S : ℕ) (l : List ℕ) (m : ℕ) :
    fold A S l m = sieveSeg A S (primePats S l) m := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih =>
    unfold primePats
    rw [List.filter_cons]
    cases h : Nat.beq (Nat.mod p 2) 1 with
    | false =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      exact ih _
    | true =>
      change fold A S l (Bool.rec (motive := fun _ => ℕ) m _ (Nat.beq (Nat.mod p 2) 1)) = _
      rw [h]
      change fold A S l (update A S p m) = sieveSeg A S (primePats S l) (clr A m p (depthOf S p) S)
      rw [ih]
      unfold update pattern clr cpat
      rw [period_eq]
noncomputable def table (A S : ℕ) (l : List ℕ) := fold A S l (Nat.sub (Nat.pow 2 S) 1)
theorem table_eq (A S : ℕ) (l : List ℕ) : table A S l = segTab A S l := fold_eq ..
end H2FastTable
end

open H2Seg H2SegT H2Primes H2P2 H2FastTable H2Glue H2Enum H2Masks
namespace Band.Fast
noncomputable def primesF (S _k a b d : ℕ) (PL : List ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (table (Nat.div a 2) S PL)
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])
theorem primesF_eq : primesF = primesSeg := by
  funext; simp only [primesF, primesSeg, table_eq]
end Band.Fast


/- Local prime ranks from an increasing complete interval sieve.
The prime-index lemma is adapted from @para1lel's OMA proof for n ≤ 5000. -/
namespace PrimeCenterRank

def primesBefore (a : ℕ) := (List.range a).filter (fun n => decide n.Prime)
theorem mem_primesBefore (p a : ℕ) : p ∈ primesBefore a ↔ p < a ∧ p.Prime := by simp [primesBefore]

theorem combine {a b : ℕ} (hab : a ≤ b) {t : List ℕ}
    (hs : t.Pairwise (· < ·)) (ht : ∀ p, p ∈ t ↔ p.Prime ∧ a ≤ p ∧ p < b) :
    primesBefore a ++ t = primesBefore b := by
  have hbefore (j : ℕ) : (primesBefore j).Pairwise (· < ·) :=
    (List.pairwise_lt_range (n:=j)).filter _
  have hf : (primesBefore a ++ t).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨hbefore a,hs,?_⟩
    intro x hx y hy
    exact lt_of_lt_of_le ((mem_primesBefore x a).mp hx).1 ((ht y).mp hy).2.1
  apply List.Perm.eq_of_pairwise' hf (hbefore b)
  apply (List.perm_ext_iff_of_nodup (hf.imp Nat.ne_of_lt) ((hbefore b).imp Nat.ne_of_lt)).mpr
  intro p
  rw [List.mem_append,mem_primesBefore,ht,mem_primesBefore]
  grind

theorem narrow {a a' b : ℕ} (haa : a ≤ a') (hab : a' ≤ b) {t : List ℕ}
    (hs : t.Pairwise (· < ·)) (ht : ∀ p, p ∈ t ↔ p.Prime ∧ a ≤ p ∧ p < b) :
    (primesBefore a').length = (primesBefore a).length + (t.filter fun x => decide (x<a')).length := by
  rw [← List.length_append]; congr 1
  symm; apply combine haa (hs.filter _)
  intro p
  simp only [List.mem_filter,ht,decide_eq_true_eq]
  grind

private theorem primeTable_nth_filter_range (n i : ℕ)
    (hi : i < ((List.range n).filter (fun p => decide p.Prime)).length) :
    ((List.range n).filter (fun p => decide p.Prime))[i] = Nat.nth Nat.Prime i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases hp : n.Prime
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) ++ [n] := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      by_cases hj : i < ((List.range n).filter (fun p => decide p.Prime)).length
      · rw [List.getElem_append_left hj, ih hj]
      · have hi' : i = ((List.range n).filter (fun p => decide p.Prime)).length := by
          rw [he, List.length_append] at hi
          simp only [List.length_singleton] at hi
          omega
        subst i
        rw [List.getElem_append_right (Nat.le_refl _)]
        simpa only [Nat.sub_self, List.getElem_cons_zero, ← List.countP_eq_length_filter, Nat.count]
          using (Nat.nth_count hp).symm
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      exact ih _



theorem ordinal {a b : ℕ} (hab : a ≤ b) {t : List ℕ}
    (hs : t.Pairwise (· < ·)) (ht : ∀ p, p ∈ t ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (i : ℕ) (hi : i < t.length) : t[i]! = Nat.nth Nat.Prime ((primesBefore a).length+i) := by
  have he := combine hab hs ht
  have hidx : (primesBefore a).length+i < (primesBefore b).length := by rw [← he,List.length_append]; omega
  have hval := primeTable_nth_filter_range b ((primesBefore a).length+i) hidx
  change (primesBefore b)[(primesBefore a).length+i] = _ at hval
  have hvalid : (primesBefore a).length+i < (primesBefore a ++ t).length := by simpa [List.length_append] using hi
  have hval' : (primesBefore a ++ t)[(primesBefore a).length + i] = Nat.nth Nat.Prime ((primesBefore a).length+i) := by
    rw [List.getElem_of_eq he]
    exact hval
  rw [List.getElem_append_right (by omega)] at hval'
  simpa only [Nat.add_sub_cancel_left, getElem!_pos t i hi] using hval'

end PrimeCenterRank

namespace PrimeCenter
def offsetCode (c s : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.sub (Nat.shiftLeft (Nat.sub c s) 1) 1)
    (Nat.shiftLeft (Nat.sub s c) 1) (Nat.ble c s)
private theorem offsetCode_eq (c s : ℕ) : offsetCode c s = if c ≤ s then 2*(s-c) else 2*(c-s)-1 := by
  by_cases h : c ≤ s
  · have hb : Nat.ble c s = true := Nat.ble_eq.mpr h
    simp [offsetCode,h,hb,Nat.shiftLeft_eq,Nat.mul_comm]
  · have hb : Nat.ble c s = false := Bool.eq_false_iff.mpr (fun htrue => h (Nat.ble_eq.mp htrue))
    simp [offsetCode,h,hb,Nat.shiftLeft_eq,Nat.mul_comm]
def probe (c : ℕ) : ℕ → List ℕ → List ℕ → ℕ → Bool
  | t+1, x::xs, y::ys, seen =>
    let k := offsetCode c (x+y)
    Bool.rec (motive := fun _ => Bool) (probe c t xs ys (Nat.lor seen (Nat.shiftLeft 1 k))) true (seen.testBit k)
  | _,_,_,_ => false

def scan : ℕ → List ℕ → List ℕ → Bool
  | 0,_,_ => true
  | _+1,_,[] => false
  | t+1,left,c::right => probe (Nat.add c c) 51 left right 0 && scan t (c::left) right

private theorem offsetCode_injective (c : ℕ) : Function.Injective (offsetCode c) := by
  intro x y h
  simp only [offsetCode_eq] at h
  split at h <;> split at h <;> omega

private def sums (fuel : ℕ) (l r : List ℕ) := (r.take fuel).zipWith (· + ·) (l.take fuel)

private theorem probe_false (c : ℕ) (t : ℕ) (left right : List ℕ) (seen : ℕ)
    (hn : (sums t left right).Nodup)
    (hz : ∀ z ∈ sums t left right, seen.testBit (offsetCode c z) = false) :
    probe c t left right seen = false := by
  induction t generalizing left right seen with
  | zero => rfl
  | succ t ih =>
    cases left with
    | nil => rfl
    | cons x xs =>
      cases right with
      | nil => rfl
      | cons y ys =>
        change ((y+x)::sums t xs ys).Nodup at hn
        change ∀ z ∈ (y+x)::sums t xs ys, _ at hz
        obtain ⟨hnot,hrest⟩ := List.nodup_cons.mp hn
        have hhead := hz (y+x) (by simp)
        rw [Nat.add_comm y x] at hhead hnot
        simp only [probe,hhead]
        apply ih _ _ _ hrest
        intro z hzt
        have neq : offsetCode c (x+y) ≠ offsetCode c z :=
          fun he => hnot ((offsetCode_injective c he).symm ▸ hzt)
        have hprev := hz z (List.mem_cons_of_mem _ hzt)
        simp [Nat.one_shiftLeft, neq, hprev]

private def collisionSums (left right : List ℕ) : List ℕ := sums 51 left right

private theorem collisionSums_getElem (left right : List ℕ) (center i : ℕ)
    (hi : i < (collisionSums left right).length) :
    (collisionSums left right)[i] =
      (left.reverse ++ center :: right)[left.length + (i + 1)]! +
      (left.reverse ++ center :: right)[left.length - (i + 1)]! := by
  have hr := List.lt_length_left_of_zipWith hi
  have hl := List.lt_length_right_of_zipWith hi
  simp only [List.length_take, lt_min_iff] at hr hl
  have hRight : (left.reverse ++ center :: right)[left.length + (i + 1)]! = right[i] := by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hLeft : (left.reverse ++ center :: right)[left.length - (i + 1)]! = left[i] := by
    have hidx : left.length - (i + 1) < left.reverse.length := by simp; omega
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hidx,
      List.getElem_reverse]
    congr 1
    omega
  rw [hRight, hLeft]
  simp only [collisionSums, sums, List.getElem_zipWith, List.getElem_take]

private theorem collision_at_center (left right : List ℕ) (center : ℕ)
    (hdup : ¬ (collisionSums left right).Nodup) :
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < left.length + 1 ∧ l ≤ 51 ∧
      (left.reverse ++ center :: right)[left.length + k]! +
      (left.reverse ++ center :: right)[left.length - k]! =
      (left.reverse ++ center :: right)[left.length + l]! +
      (left.reverse ++ center :: right)[left.length - l]! := by
  rw [List.Nodup, List.pairwise_iff_getElem] at hdup
  push Not at hdup
  obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
  have hj' := List.lt_length_right_of_zipWith hj
  simp only [List.length_take, lt_min_iff] at hj'
  refine ⟨i + 1, j + 1, by omega, by omega, by omega, by omega, ?_⟩
  rw [← collisionSums_getElem left right center i hi,
    ← collisionSums_getElem left right center j hj]
  exact heq



theorem fast_sound (fuel n : ℕ) (left rest : List ℕ)
    (h : scan fuel left rest = true)
    (hn : left.length < n) (hn' : n ≤ left.length + fuel) :
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧ l ≤ 51 ∧
      (left.reverse ++ rest)[n + k - 1]! + (left.reverse ++ rest)[n - k - 1]! =
      (left.reverse ++ rest)[n + l - 1]! + (left.reverse ++ rest)[n - l - 1]! := by
  induction fuel generalizing left rest with
  | zero => omega
  | succ fuel ih =>
    cases rest with
    | nil => simp [scan] at h
    | cons center right =>
      have ⟨hcenter,hrest⟩ := Bool.and_eq_true_iff.mp h
      by_cases hnow : n = left.length + 1
      · have hdup : ¬ (sums 51 left right).Nodup := by
          intro hnd
          rw [probe_false _ _ _ _ _ hnd (by simp)] at hcenter
          contradiction
        obtain ⟨k,l,hk,hkl,hl,hmax,heq⟩ := collision_at_center left right center hdup
        refine ⟨k,l,hk,hkl,by omega,hmax,?_⟩
        have h1 : n + k - 1 = left.length + k := by omega
        have h2 : n - k - 1 = left.length - k := by omega
        have h3 : n + l - 1 = left.length + l := by omega
        have h4 : n - l - 1 = left.length - l := by omega
        simpa only [h1,h2,h3,h4] using heq
      · obtain ⟨k,l,hk,hkl,hl,hmax,heq⟩ :=
          ih (center :: left) right hrest (by simp; omega) (by simp; omega)
        exact ⟨k,l,hk,hkl,hl,hmax,by simpa [List.reverse_cons, List.append_assoc] using heq⟩
end PrimeCenter


namespace PrimeCenterBlocks
open PrimeCenterRank

def hit (n : ℕ) : Prop :=
  ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l ≤ 51 ∧
    Nat.nth Nat.Prime (n+k-1) + Nat.nth Nat.Prime (n-k-1) =
    Nat.nth Nat.Prime (n+l-1) + Nat.nth Nat.Prime (n-l-1)

def Window (n₀ n₁ a a' : ℕ) : Prop :=
  (primesBefore a).length = n₀-52 →
  (primesBefore a').length = n₁-52 ∧ ∀ n, n₀ ≤ n → n < n₁ → hit n

def check (t : List ℕ) (size a' : ℕ) : Bool :=
  decide (t.IsChain (· < ·)) && (t.length == size+102) &&
  ((t.filter fun x => decide (x < a')).length == size) &&
  PrimeCenter.scan size (t.take 51).reverse (t.drop 51)

theorem of_list {t : List ℕ} {n₀ n₁ a a' b : ℕ} (hn₀ : 52 ≤ n₀) (hn : n₀ ≤ n₁)
    (ha : a ≤ a') (hb : a' ≤ b)
    (ht : ∀ p, p ∈ t ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h : check t (n₁-n₀) a' = true) : Window n₀ n₁ a a' := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hchain,hlen⟩,hcount⟩,hscan⟩ := h
  have hs := List.isChain_iff_pairwise.mp hchain
  intro hprev
  constructor
  · rw [narrow ha hb hs ht,hprev,hcount]; omega
  · intro n hlo hhi
    let j := n-(n₀-52)
    have hleft : (t.take 51).reverse.length = 51 := by simp; omega
    have hj : 51 < j ∧ j ≤ 51+(n₁-n₀) := by dsimp [j]; omega
    obtain ⟨k,l,hk,hkl,hlj,hl,heq⟩ := PrimeCenter.fast_sound (n₁-n₀) j _ _ hscan
      (by omega) (by omega)
    simp only [List.reverse_reverse,List.take_append_drop] at heq
    have hv (i : ℕ) (hi : i < t.length) : t[i]! = Nat.nth Nat.Prime ((n₀-52)+i) := by
      rw [ordinal (ha.trans hb) hs ht i hi,hprev]
    have hlk : k ≤ 51 := by omega
    rw [hv _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega)] at heq
    refine ⟨k,l,hk,hkl,hl,?_⟩
    have e₁ : n₀-52+(j+k-1)=n+k-1 := by dsimp [j]; omega
    have e₂ : n₀-52+(j-k-1)=n-k-1 := by dsimp [j]; omega
    have e₃ : n₀-52+(j+l-1)=n+l-1 := by dsimp [j]; omega
    have e₄ : n₀-52+(j-l-1)=n-l-1 := by dsimp [j]; omega
    simpa only [e₁,e₂,e₃,e₄] using heq

theorem join {n₀ n₁ n₂ a b c : ℕ} (x : Window n₀ n₁ a b) (y : Window n₁ n₂ b c) :
    Window n₀ n₂ a c := by
  intro h
  obtain ⟨hb,hx⟩ := x h
  obtain ⟨hc,hy⟩ := y hb
  refine ⟨hc,fun n ha hc => ?_⟩
  by_cases hn : n < n₁
  · exact hx n ha hn
  · exact hy n (by omega) hc
end PrimeCenterBlocks

namespace PrimeCenterData
open H2Masks H2Primes PrimeCenterRank
set_option maxRecDepth 5000 in
def factors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989]

private noncomputable def basis (b : ℕ) :=
  ([2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 128 177 177 221 7) ++
    primesE 32768 221 221 b 15

private theorem basis_ok {b : ℕ} (hb₁ : 221 ≤ b) (hb₂ : b ≤ 48048) :
    PrimeList (b-1) (basis b) := by
  apply toPrimeList
  have hb' : b-1+1 = b := by omega
  rw [hb']
  refine range_append (range_append (range_append
    (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by omega) (by omega) (by omega)) (by norm_num) hb₁

set_option maxRecDepth 100000 in
private theorem factors_eq : factors = basis 4000 := by decide +kernel
theorem complete : PrimeList 3999 factors := factors_eq ▸ basis_ok (b:=4000) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem start_length : (basis 48048).length = 4949 := by decide +kernel

theorem initial_count : (primesBefore 48048).length = 4949 := by
  have hh := basis_ok (b:=48048) (by decide) (by decide)
  have hp : (basis 48048).Perm (primesBefore 48048) := by
    apply (List.perm_ext_iff_of_nodup hh.nodup (List.nodup_range.filter _)).mpr
    intro p
    rw [hh.mem]
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨h₁,h₂⟩; exact ⟨by omega,h₁⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨h₂,by omega⟩
  exact hp.length_eq.symm.trans start_length

end PrimeCenterData


namespace PrimeCenterCert
open PrimeCenterRank PrimeCenterBlocks PrimeCenterData

private def bounds (n₀ n₁ a a' b : ℕ) : Prop :=
  52 ≤ n₀ ∧ n₀ ≤ n₁ ∧ a ≤ a' ∧ a' ≤ b ∧ 4000 ≤ a ∧ b ≤ 16000000 ∧ b/2-a/2 ≤ 10000
private instance (n₀ n₁ a a' b : ℕ) : Decidable (bounds n₀ n₁ a a' b) := by
  unfold bounds
  infer_instance

private noncomputable def passes (n₀ n₁ a a' b : ℕ) : Bool :=
  decide (bounds n₀ n₁ a a' b) && check (Band.Fast.primesF 10000 4000 a b 14 factors) (n₁-n₀) a'

private theorem verified {n₀ n₁ a a' b : ℕ} (h : passes n₀ n₁ a a' b = true) :
    Window n₀ n₁ a a' := by
  have ⟨hb,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn₀,hn,haa,hab,ha,hmax,hwidth⟩ := of_decide_eq_true hb
  apply of_list hn₀ hn haa hab _ hh
  rw [Band.Fast.primesF_eq]
  exact (H2P2.primesSeg_spec (S:=10000) (k:=4000) (a:=a) (b:=b) (d:=14)
    complete (by decide) ha hmax hwidth (hwidth.trans (by decide))).2

private structure Done (n a : ℕ) where
  valid : Window 5001 n 48048 a
  endpoint : ℕ

private def start : Done 5001 48048 := ⟨fun h => ⟨h, fun _ hl hg => by omega⟩, 5001⟩
private def advance {n₀ a : ℕ} (acc : Done n₀ a) (n₁ a' b : ℕ)
    (h : passes n₀ n₁ a a' b = true) : Done n₁ a' :=
  ⟨join acc.valid (verified h),n₁⟩


set_option maxRecDepth 100000 in
private noncomputable def r0 : Done 6025 59082 := advance start 6025 59082 60168 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r1 : Done 7049 70626 := advance r0 7049 70626 71712 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r2 : Done 8073 82020 := advance r1 8073 82020 83220 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r3 : Done 9097 93718 := advance r2 9097 93718 94850 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r4 : Done 10121 105532 := advance r3 10121 105532 106722 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r5 : Done 11145 117570 := advance r4 11145 117570 118752 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r6 : Done 12169 129490 := advance r5 12169 129490 130644 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r7 : Done 13193 141538 := advance r6 13193 141538 142734 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r8 : Done 14217 153700 := advance r7 14217 153700 154928 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r9 : Done 15241 166236 := advance r8 15241 166236 167394 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r10 : Done 16265 178612 := advance r9 16265 178612 179720 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r11 : Done 17289 190888 := advance r10 17289 190888 192134 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r12 : Done 18313 203428 := advance r11 18313 203428 204752 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r13 : Done 19337 215980 := advance r12 19337 215980 217310 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r14 : Done 20361 228580 := advance r13 20361 228580 229718 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r15 : Done 21385 241362 := advance r14 21385 241362 242552 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r16 : Done 22409 253950 := advance r15 22409 253950 255194 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r17 : Done 23433 266896 := advance r16 23433 266896 267902 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r18 : Done 24457 279618 := advance r17 24457 279618 280898 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r19 : Done 25481 292572 := advance r18 25481 292572 294000 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r20 : Done 26505 305520 := advance r19 26505 305520 306828 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r21 : Done 27529 318430 := advance r20 27529 318430 319640 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r22 : Done 28553 331230 := advance r21 28553 331230 332474 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r23 : Done 29577 344268 := advance r22 29577 344268 345660 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r24 : Done 30601 357352 := advance r23 30601 357352 358614 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r25 : Done 31625 370662 := advance r24 31625 370662 372068 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r26 : Done 32649 383940 := advance r25 32649 383940 385194 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r27 : Done 33673 396996 := advance r26 33673 396996 398288 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r28 : Done 34697 410410 := advance r27 34697 410410 411710 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r29 : Done 35721 423600 := advance r28 35721 423600 424890 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r30 : Done 36745 436626 := advance r29 36745 436626 438048 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r31 : Done 37769 450126 := advance r30 37769 450126 451310 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r32 : Done 38793 463848 := advance r31 38793 463848 465014 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r33 : Done 39817 476782 := advance r32 39817 476782 478242 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r34 : Done 40841 490276 := advance r33 40841 490276 491612 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r35 : Done 41865 503776 := advance r34 41865 503776 505052 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r36 : Done 42889 517182 := advance r35 42889 517182 518412 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r37 : Done 43913 530446 := advance r36 43913 530446 531858 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r38 : Done 44937 544020 := advance r37 44937 544020 545552 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r39 : Done 45961 557800 := advance r38 45961 557800 559218 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r40 : Done 46985 571398 := advance r39 46985 571398 572684 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r41 : Done 48009 584950 := advance r40 48009 584950 586190 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r42 : Done 49033 598426 := advance r41 49033 598426 599784 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r43 : Done 50057 612010 := advance r42 50057 612010 613298 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r44 : Done 51081 625630 := advance r43 51081 625630 627084 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r45 : Done 52105 639696 := advance r44 52105 639696 641084 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r46 : Done 53129 653502 := advance r45 53129 653502 654744 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r47 : Done 54153 667122 := advance r46 54153 667122 668582 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r48 : Done 55177 680830 := advance r47 55177 680830 682154 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r49 : Done 56201 694558 := advance r48 56201 694558 695880 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r50 : Done 57225 708222 := advance r49 57225 708222 709664 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r51 : Done 58249 722158 := advance r50 58249 722158 723440 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r52 : Done 59273 735852 := advance r51 59273 735852 737280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r53 : Done 60297 750120 := advance r52 60297 750120 751448 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r54 : Done 61321 763878 := advance r53 61321 763878 765182 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r55 : Done 62345 777670 := advance r54 62345 777670 778964 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r56 : Done 63369 791442 := advance r55 63369 791442 792714 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r57 : Done 64393 805248 := advance r56 64393 805248 806582 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r58 : Done 65417 819408 := advance r57 65417 819408 820658 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r59 : Done 66441 832918 := advance r58 66441 832918 834434 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r60 : Done 67465 847168 := advance r59 67465 847168 848612 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r61 : Done 68489 861198 := advance r60 68489 861198 862488 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r62 : Done 69513 875232 := advance r61 69513 875232 876374 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r63 : Done 70537 888988 := advance r62 70537 888988 890502 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r64 : Done 71561 903322 := advance r63 71561 903322 904728 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r65 : Done 72585 917280 := advance r64 72585 917280 918614 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r66 : Done 73609 931212 := advance r65 73609 931212 932594 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r67 : Done 74633 945388 := advance r66 74633 945388 946820 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r68 : Done 75657 959862 := advance r67 75657 959862 961184 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r69 : Done 76681 973786 := advance r68 76681 973786 975072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r70 : Done 77705 988242 := advance r69 77705 988242 989762 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r71 : Done 78729 1002358 := advance r70 78729 1002358 1003680 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r72 : Done 79753 1016220 := advance r71 79753 1016220 1017648 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r73 : Done 80777 1030306 := advance r72 80777 1030306 1031810 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r74 : Done 81801 1044696 := advance r73 81801 1044696 1046070 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r75 : Done 82825 1059136 := advance r74 82825 1059136 1060488 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r76 : Done 83849 1073508 := advance r75 83849 1073508 1074930 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r77 : Done 84873 1087716 := advance r76 84873 1087716 1089048 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r78 : Done 85897 1101810 := advance r77 85897 1101810 1103130 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r79 : Done 86921 1115632 := advance r78 86921 1115632 1117154 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r80 : Done 87945 1130122 := advance r79 87945 1130122 1131510 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r81 : Done 88969 1144518 := advance r80 88969 1144518 1145984 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r82 : Done 89993 1158682 := advance r81 89993 1158682 1160208 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r83 : Done 91017 1172802 := advance r82 91017 1172802 1174308 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r84 : Done 92041 1186812 := advance r83 92041 1186812 1188152 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r85 : Done 93065 1201102 := advance r84 93065 1201102 1202562 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r86 : Done 94089 1215630 := advance r85 94089 1215630 1217072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r87 : Done 95113 1230198 := advance r86 95113 1230198 1231512 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r88 : Done 96137 1244796 := advance r87 96137 1244796 1246314 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r89 : Done 97161 1258966 := advance r88 97161 1258966 1260420 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r90 : Done 98185 1273120 := advance r89 98185 1273120 1274618 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r91 : Done 99209 1287682 := advance r90 99209 1287682 1288940 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r92 : Done 100233 1302208 := advance r91 100233 1302208 1303574 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r93 : Done 101257 1316778 := advance r92 101257 1316778 1318148 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r94 : Done 102281 1331278 := advance r93 102281 1331278 1332632 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r95 : Done 103305 1345620 := advance r94 103305 1345620 1347092 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r96 : Done 104329 1360252 := advance r95 104329 1360252 1361678 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r97 : Done 105353 1374786 := advance r96 105353 1374786 1376198 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r98 : Done 106377 1389208 := advance r97 106377 1389208 1390608 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r99 : Done 107401 1403410 := advance r98 107401 1403410 1404884 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r100 : Done 108425 1418242 := advance r99 108425 1418242 1419810 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r101 : Done 109449 1432678 := advance r100 109449 1432678 1434078 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r102 : Done 110473 1447030 := advance r101 110473 1447030 1448450 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r103 : Done 111497 1461562 := advance r102 111497 1461562 1462820 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r104 : Done 112521 1476252 := advance r103 112521 1476252 1477584 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r105 : Done 113545 1490458 := advance r104 113545 1490458 1491930 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r106 : Done 114569 1504860 := advance r105 114569 1504860 1506200 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r107 : Done 115593 1519312 := advance r106 115593 1519312 1520748 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r108 : Done 116617 1534330 := advance r107 116617 1534330 1535778 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r109 : Done 117641 1548940 := advance r108 117641 1548940 1550364 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r110 : Done 118665 1563570 := advance r109 118665 1563570 1565028 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r111 : Done 119689 1578192 := advance r110 119689 1578192 1579728 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r112 : Done 120713 1593246 := advance r111 120713 1593246 1594694 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r113 : Done 121737 1607578 := advance r112 121737 1607578 1609088 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r114 : Done 122761 1622470 := advance r113 122761 1622470 1623902 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r115 : Done 123785 1636666 := advance r114 123785 1636666 1638252 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r116 : Done 124809 1651746 := advance r115 124809 1651746 1653168 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r117 : Done 125833 1666480 := advance r116 125833 1666480 1667778 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r118 : Done 126857 1680760 := advance r117 126857 1680760 1682250 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r119 : Done 127881 1695750 := advance r118 127881 1695750 1697232 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r120 : Done 128905 1710228 := advance r119 128905 1710228 1711688 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r121 : Done 129929 1725220 := advance r120 129929 1725220 1726652 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r122 : Done 130953 1739980 := advance r121 130953 1739980 1741452 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r123 : Done 131977 1754418 := advance r122 131977 1754418 1755884 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r124 : Done 133001 1769686 := advance r123 133001 1769686 1771104 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r125 : Done 134025 1784256 := advance r124 134025 1784256 1785714 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r126 : Done 135049 1798942 := advance r125 135049 1798942 1800378 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r127 : Done 136073 1813672 := advance r126 136073 1813672 1815084 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r128 : Done 137097 1828318 := advance r127 137097 1828318 1829702 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r129 : Done 138121 1843200 := advance r128 138121 1843200 1844682 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r130 : Done 139145 1857766 := advance r129 139145 1857766 1859204 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r131 : Done 140169 1872336 := advance r130 140169 1872336 1873868 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r132 : Done 141193 1887142 := advance r131 141193 1887142 1888674 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r133 : Done 142217 1902052 := advance r132 142217 1902052 1903530 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r134 : Done 143241 1916646 := advance r133 143241 1916646 1918004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r135 : Done 144265 1931328 := advance r134 144265 1931328 1932824 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r136 : Done 145289 1946032 := advance r135 145289 1946032 1947488 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r137 : Done 146313 1961076 := advance r136 146313 1961076 1962452 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r138 : Done 147337 1976598 := advance r137 147337 1976598 1977954 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r139 : Done 148361 1991238 := advance r138 148361 1991238 1992638 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r140 : Done 149385 2005776 := advance r139 149385 2005776 2007264 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r141 : Done 150409 2020456 := advance r140 150409 2020456 2021784 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r142 : Done 151433 2035066 := advance r141 151433 2035066 2036612 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r143 : Done 152457 2050276 := advance r142 152457 2050276 2051760 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r144 : Done 153481 2065030 := advance r143 153481 2065030 2066550 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r145 : Done 154505 2080150 := advance r144 154505 2080150 2081648 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r146 : Done 155529 2095192 := advance r145 155529 2095192 2096738 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r147 : Done 156553 2109958 := advance r146 156553 2109958 2111412 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r148 : Done 157577 2125068 := advance r147 157577 2125068 2126432 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r149 : Done 158601 2139922 := advance r148 158601 2139922 2141330 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r150 : Done 159625 2154742 := advance r149 159625 2154742 2156124 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r151 : Done 160649 2169510 := advance r150 160649 2169510 2170944 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r152 : Done 161673 2184508 := advance r151 161673 2184508 2186000 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r153 : Done 162697 2199718 := advance r152 162697 2199718 2201184 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r154 : Done 163721 2214730 := advance r153 163721 2214730 2216144 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r155 : Done 164745 2229672 := advance r154 164745 2229672 2231210 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r156 : Done 165769 2244732 := advance r155 165769 2244732 2246148 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r157 : Done 166793 2259538 := advance r156 166793 2259538 2260890 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r158 : Done 167817 2274030 := advance r157 167817 2274030 2275448 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r159 : Done 168841 2289466 := advance r158 168841 2289466 2290934 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r160 : Done 169865 2304316 := advance r159 169865 2304316 2305988 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r161 : Done 170889 2319630 := advance r160 170889 2319630 2321168 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r162 : Done 171913 2334840 := advance r161 171913 2334840 2336288 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r163 : Done 172937 2350156 := advance r162 172937 2350156 2351618 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r164 : Done 173961 2364940 := advance r163 173961 2364940 2366460 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r165 : Done 174985 2380296 := advance r164 174985 2380296 2381574 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r166 : Done 176009 2395188 := advance r165 176009 2395188 2396702 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r167 : Done 177033 2410360 := advance r166 177033 2410360 2411834 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r168 : Done 178057 2425300 := advance r167 178057 2425300 2426732 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r169 : Done 179081 2440560 := advance r168 179081 2440560 2441988 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r170 : Done 180105 2455468 := advance r169 180105 2455468 2456964 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r171 : Done 181129 2470552 := advance r170 181129 2470552 2472024 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r172 : Done 182153 2485800 := advance r171 182153 2485800 2487204 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r173 : Done 183177 2500878 := advance r172 183177 2500878 2502302 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r174 : Done 184201 2515672 := advance r173 184201 2515672 2517440 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r175 : Done 185225 2530680 := advance r174 185225 2530680 2532158 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r176 : Done 186249 2546050 := advance r175 186249 2546050 2547720 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r177 : Done 187273 2561226 := advance r176 187273 2561226 2562642 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r178 : Done 188297 2576226 := advance r177 188297 2576226 2577594 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r179 : Done 189321 2591026 := advance r178 189321 2591026 2592590 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r180 : Done 190345 2606376 := advance r179 190345 2606376 2607992 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r181 : Done 191369 2621578 := advance r180 191369 2621578 2623112 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r182 : Done 192393 2636548 := advance r181 192393 2636548 2638188 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r183 : Done 193417 2651580 := advance r182 193417 2651580 2653098 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r184 : Done 194441 2666518 := advance r183 194441 2666518 2668130 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r185 : Done 195465 2682012 := advance r184 195465 2682012 2683568 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r186 : Done 196489 2697042 := advance r185 196489 2697042 2698388 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r187 : Done 197513 2712076 := advance r186 197513 2712076 2713508 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r188 : Done 198537 2727310 := advance r187 198537 2727310 2728908 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r189 : Done 199561 2742666 := advance r188 199561 2742666 2744118 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r190 : Done 200585 2758108 := advance r189 200585 2758108 2759522 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r191 : Done 201609 2773096 := advance r190 201609 2773096 2774582 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r192 : Done 202633 2788402 := advance r191 202633 2788402 2790090 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r193 : Done 203657 2803638 := advance r192 203657 2803638 2804954 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r194 : Done 204681 2818336 := advance r193 204681 2818336 2819750 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r195 : Done 205705 2833408 := advance r194 205705 2833408 2834708 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r196 : Done 206729 2848470 := advance r195 206729 2848470 2849858 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r197 : Done 207753 2863866 := advance r196 207753 2863866 2865398 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r198 : Done 208777 2879296 := advance r197 208777 2879296 2880828 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r199 : Done 209801 2894578 := advance r198 209801 2894578 2896124 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r200 : Done 210825 2909700 := advance r199 210825 2909700 2911334 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r201 : Done 211849 2925052 := advance r200 211849 2925052 2926488 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r202 : Done 212873 2940238 := advance r201 212873 2940238 2941892 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r203 : Done 213897 2955850 := advance r202 213897 2955850 2957580 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r204 : Done 214921 2971050 := advance r203 214921 2971050 2972730 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r205 : Done 215945 2986222 := advance r204 215945 2986222 2987774 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r206 : Done 216969 3001576 := advance r205 216969 3001576 3003044 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r207 : Done 217993 3016816 := advance r206 217993 3016816 3018318 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r208 : Done 219017 3032356 := advance r207 219017 3032356 3033792 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r209 : Done 220041 3047622 := advance r208 220041 3047622 3049350 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r210 : Done 221065 3063168 := advance r209 221065 3063168 3064980 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r211 : Done 222089 3078258 := advance r210 222089 3078258 3079800 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r212 : Done 223113 3093240 := advance r211 223113 3093240 3094850 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r213 : Done 224137 3108778 := advance r212 224137 3108778 3110300 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r214 : Done 225161 3123930 := advance r213 225161 3123930 3125594 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r215 : Done 226185 3139446 := advance r214 226185 3139446 3141002 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r216 : Done 227209 3154476 := advance r215 227209 3154476 3156122 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r217 : Done 228233 3170050 := advance r216 228233 3170050 3171522 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r218 : Done 229257 3185256 := advance r217 229257 3185256 3186762 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r219 : Done 230281 3200212 := advance r218 230281 3200212 3201714 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r220 : Done 231305 3215290 := advance r219 231305 3215290 3216668 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r221 : Done 232329 3230536 := advance r220 232329 3230536 3232082 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r222 : Done 233353 3245856 := advance r221 233353 3245856 3247332 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r223 : Done 234377 3261130 := advance r222 234377 3261130 3262718 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r224 : Done 235401 3276490 := advance r223 235401 3276490 3277904 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r225 : Done 236425 3291748 := advance r224 236425 3291748 3293310 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r226 : Done 237449 3307488 := advance r225 237449 3307488 3308960 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r227 : Done 238473 3322792 := advance r226 238473 3322792 3324362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r228 : Done 239497 3338428 := advance r227 239497 3338428 3339894 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r229 : Done 240521 3353766 := advance r228 240521 3353766 3355358 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r230 : Done 241545 3369346 := advance r229 241545 3369346 3370818 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r231 : Done 242569 3384742 := advance r230 242569 3384742 3386198 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r232 : Done 243593 3400072 := advance r231 243593 3400072 3401570 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r233 : Done 244617 3415020 := advance r232 244617 3415020 3416702 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r234 : Done 245641 3430618 := advance r233 245641 3430618 3432068 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r235 : Done 246665 3445486 := advance r234 246665 3445486 3447140 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r236 : Done 247689 3461280 := advance r235 247689 3461280 3462912 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r237 : Done 248713 3477138 := advance r236 248713 3477138 3478698 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r238 : Done 249737 3492970 := advance r237 249737 3492970 3494454 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r239 : Done 250761 3508666 := advance r238 250761 3508666 3510204 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r240 : Done 251785 3524280 := advance r239 251785 3524280 3525884 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r241 : Done 252809 3540040 := advance r240 252809 3540040 3541652 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r242 : Done 253833 3555648 := advance r241 253833 3555648 3557042 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r243 : Done 254857 3570816 := advance r242 254857 3570816 3572378 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r244 : Done 255881 3586552 := advance r243 255881 3586552 3587880 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r245 : Done 256905 3601782 := advance r244 256905 3601782 3603402 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r246 : Done 257929 3616830 := advance r245 257929 3616830 3618218 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r247 : Done 258953 3631936 := advance r246 258953 3631936 3633362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r248 : Done 259977 3647712 := advance r247 259977 3647712 3649358 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r249 : Done 261001 3663558 := advance r248 261001 3663558 3665132 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r250 : Done 262025 3678598 := advance r249 262025 3678598 3679968 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r251 : Done 263049 3694192 := advance r250 263049 3694192 3695612 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r252 : Done 264073 3709440 := advance r251 264073 3709440 3711234 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r253 : Done 265097 3724882 := advance r252 265097 3724882 3726348 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r254 : Done 266121 3740038 := advance r253 266121 3740038 3741714 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r255 : Done 267145 3755560 := advance r254 267145 3755560 3757044 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r256 : Done 268169 3771678 := advance r255 268169 3771678 3773318 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r257 : Done 269193 3787056 := advance r256 269193 3787056 3788598 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r258 : Done 270217 3802762 := advance r257 270217 3802762 3804260 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r259 : Done 271241 3817938 := advance r258 271241 3817938 3819380 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r260 : Done 272265 3833280 := advance r259 272265 3833280 3835022 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r261 : Done 273289 3848752 := advance r260 273289 3848752 3850268 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r262 : Done 274313 3864462 := advance r261 274313 3864462 3865992 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r263 : Done 275337 3880180 := advance r262 275337 3880180 3881724 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r264 : Done 276361 3895426 := advance r263 276361 3895426 3896942 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r265 : Done 277385 3910992 := advance r264 277385 3910992 3912608 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r266 : Done 278409 3926632 := advance r265 278409 3926632 3928070 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r267 : Done 279433 3942066 := advance r266 279433 3942066 3943532 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r268 : Done 280457 3957508 := advance r267 280457 3957508 3959144 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r269 : Done 281481 3973428 := advance r268 281481 3973428 3974882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r270 : Done 282505 3989242 := advance r269 282505 3989242 3990864 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r271 : Done 283529 4005018 := advance r270 283529 4005018 4006592 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r272 : Done 284553 4020622 := advance r271 284553 4020622 4022100 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r273 : Done 285577 4035826 := advance r272 285577 4035826 4037334 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r274 : Done 286601 4050852 := advance r273 286601 4050852 4052514 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r275 : Done 287625 4066846 := advance r274 287625 4066846 4068330 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r276 : Done 288649 4082236 := advance r275 288649 4082236 4083882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r277 : Done 289673 4097682 := advance r276 289673 4097682 4099094 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r278 : Done 290697 4113232 := advance r277 290697 4113232 4114998 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r279 : Done 291721 4129198 := advance r278 291721 4129198 4130850 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r280 : Done 292745 4145190 := advance r279 292745 4145190 4146950 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r281 : Done 293769 4160590 := advance r280 293769 4160590 4162028 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r282 : Done 294793 4176186 := advance r281 294793 4176186 4177868 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r283 : Done 295817 4191460 := advance r282 295817 4191460 4192998 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r284 : Done 296841 4206928 := advance r283 296841 4206928 4208580 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r285 : Done 297865 4222702 := advance r284 297865 4222702 4224230 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r286 : Done 298889 4238752 := advance r285 298889 4238752 4240278 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r287 : Done 299913 4254048 := advance r286 299913 4254048 4255598 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r288 : Done 300937 4269960 := advance r287 300937 4269960 4271402 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r289 : Done 301961 4285768 := advance r288 301961 4285768 4287380 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r290 : Done 302985 4301586 := advance r289 302985 4301586 4303112 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r291 : Done 304009 4317262 := advance r290 304009 4317262 4318662 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r292 : Done 305033 4332850 := advance r291 305033 4332850 4334564 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r293 : Done 306057 4348758 := advance r292 306057 4348758 4350342 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r294 : Done 307081 4364680 := advance r293 307081 4364680 4366284 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r295 : Done 308105 4380156 := advance r294 308105 4380156 4381740 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r296 : Done 309129 4396002 := advance r295 309129 4396002 4397502 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r297 : Done 310153 4411816 := advance r296 310153 4411816 4413288 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r298 : Done 311177 4426998 := advance r297 311177 4426998 4428422 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r299 : Done 312201 4442170 := advance r298 312201 4442170 4443632 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r300 : Done 313225 4457692 := advance r299 313225 4457692 4459304 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r301 : Done 314249 4473448 := advance r300 314249 4473448 4474970 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r302 : Done 315273 4488642 := advance r301 315273 4488642 4490208 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r303 : Done 316297 4504410 := advance r302 316297 4504410 4505850 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r304 : Done 317321 4520430 := advance r303 317321 4520430 4522070 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r305 : Done 318345 4536522 := advance r304 318345 4536522 4538138 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r306 : Done 319369 4552356 := advance r305 319369 4552356 4553724 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r307 : Done 320393 4567668 := advance r306 320393 4567668 4569044 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r308 : Done 321417 4583470 := advance r307 321417 4583470 4584860 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r309 : Done 322441 4599070 := advance r308 322441 4599070 4600658 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r310 : Done 323465 4614712 := advance r309 323465 4614712 4616462 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r311 : Done 324489 4630518 := advance r310 324489 4630518 4632152 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r312 : Done 325513 4646412 := advance r311 325513 4646412 4647780 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r313 : Done 326537 4662372 := advance r312 326537 4662372 4663932 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r314 : Done 327561 4677922 := advance r313 327561 4677922 4679450 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r315 : Done 328585 4693498 := advance r314 328585 4693498 4695012 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r316 : Done 329609 4709142 := advance r315 329609 4709142 4710702 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r317 : Done 330633 4724916 := advance r316 330633 4724916 4726388 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r318 : Done 331657 4740408 := advance r317 331657 4740408 4742028 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r319 : Done 332681 4756522 := advance r318 332681 4756522 4758072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r320 : Done 333705 4772280 := advance r319 333705 4772280 4773962 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r321 : Done 334729 4788108 := advance r320 334729 4788108 4789638 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r322 : Done 335753 4803870 := advance r321 335753 4803870 4805402 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r323 : Done 336777 4819642 := advance r322 336777 4819642 4821200 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r324 : Done 337801 4835568 := advance r323 337801 4835568 4836930 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r325 : Done 338825 4851162 := advance r324 338825 4851162 4852592 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r326 : Done 339849 4866862 := advance r325 339849 4866862 4868330 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r327 : Done 340873 4882546 := advance r326 340873 4882546 4884180 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r328 : Done 341897 4897810 := advance r327 341897 4897810 4899318 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r329 : Done 342921 4913602 := advance r328 342921 4913602 4915110 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r330 : Done 343945 4929360 := advance r329 343945 4929360 4930874 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r331 : Done 344969 4945032 := advance r330 344969 4945032 4946520 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r332 : Done 345993 4960930 := advance r331 345993 4960930 4962344 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r333 : Done 347017 4976436 := advance r332 347017 4976436 4977758 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r334 : Done 348041 4991662 := advance r333 348041 4991662 4993238 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r335 : Done 349065 5007790 := advance r334 349065 5007790 5009528 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r336 : Done 350089 5023956 := advance r335 350089 5023956 5025338 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r337 : Done 351113 5039580 := advance r336 351113 5039580 5041208 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r338 : Done 352137 5055502 := advance r337 352137 5055502 5056952 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r339 : Done 353161 5071210 := advance r338 353161 5071210 5072864 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r340 : Done 354185 5087056 := advance r339 354185 5087056 5088540 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r341 : Done 355209 5103036 := advance r340 355209 5103036 5104434 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r342 : Done 356233 5119062 := advance r341 356233 5119062 5120568 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r343 : Done 357257 5134566 := advance r342 357257 5134566 5136042 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r344 : Done 358281 5150488 := advance r343 358281 5150488 5151998 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r345 : Done 359305 5166352 := advance r344 359305 5166352 5167938 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r346 : Done 360329 5182450 := advance r345 360329 5182450 5184062 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r347 : Done 361353 5198428 := advance r346 361353 5198428 5199912 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r348 : Done 362377 5213992 := advance r347 362377 5213992 5215434 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r349 : Done 363401 5229780 := advance r348 363401 5229780 5231208 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r350 : Done 364425 5245458 := advance r349 364425 5245458 5246994 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r351 : Done 365449 5261172 := advance r350 365449 5261172 5262722 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r352 : Done 366473 5276910 := advance r351 366473 5276910 5278572 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r353 : Done 367497 5292906 := advance r352 367497 5292906 5294480 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r354 : Done 368521 5308578 := advance r353 368521 5308578 5310290 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r355 : Done 369545 5324826 := advance r354 369545 5324826 5326230 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r356 : Done 370569 5340450 := advance r355 370569 5340450 5342040 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r357 : Done 371593 5356302 := advance r356 371593 5356302 5357972 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r358 : Done 372617 5372482 := advance r357 372617 5372482 5374010 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r359 : Done 373641 5387790 := advance r358 373641 5387790 5389428 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r360 : Done 374665 5404072 := advance r359 374665 5404072 5405784 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r361 : Done 375689 5420056 := advance r360 375689 5420056 5421588 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r362 : Done 376713 5435896 := advance r361 376713 5435896 5437340 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r363 : Done 377737 5451546 := advance r362 377737 5451546 5453168 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r364 : Done 378761 5467372 := advance r363 378761 5467372 5468978 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r365 : Done 379785 5483508 := advance r364 379785 5483508 5485164 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r366 : Done 380809 5499396 := advance r365 380809 5499396 5501004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r367 : Done 381833 5515396 := advance r366 381833 5515396 5517014 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r368 : Done 382857 5531808 := advance r367 382857 5531808 5533392 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r369 : Done 383881 5547732 := advance r368 383881 5547732 5549144 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r370 : Done 384905 5563672 := advance r369 384905 5563672 5565320 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r371 : Done 385929 5579668 := advance r370 385929 5579668 5581062 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r372 : Done 386953 5595448 := advance r371 386953 5595448 5596992 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r373 : Done 387977 5611350 := advance r372 387977 5611350 5612858 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r374 : Done 389001 5627508 := advance r373 389001 5627508 5629004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r375 : Done 390025 5643586 := advance r374 390025 5643586 5645120 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r376 : Done 391049 5659722 := advance r375 391049 5659722 5661248 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r377 : Done 392073 5675652 := advance r376 392073 5675652 5677224 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r378 : Done 393097 5691532 := advance r377 393097 5691532 5693174 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r379 : Done 394121 5707236 := advance r378 394121 5707236 5708904 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r380 : Done 395145 5722858 := advance r379 395145 5722858 5724534 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r381 : Done 396169 5739190 := advance r380 396169 5739190 5740644 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r382 : Done 397193 5754810 := advance r381 397193 5754810 5756460 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r383 : Done 398217 5771298 := advance r382 398217 5771298 5772632 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r384 : Done 399241 5787426 := advance r383 399241 5787426 5789082 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r385 : Done 400265 5803516 := advance r384 400265 5803516 5804984 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r386 : Done 401289 5819326 := advance r385 401289 5819326 5820848 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r387 : Done 402313 5835370 := advance r386 402313 5835370 5837082 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r388 : Done 403337 5851368 := advance r387 403337 5851368 5852684 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r389 : Done 404361 5867488 := advance r388 404361 5867488 5869122 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r390 : Done 405385 5883108 := advance r389 405385 5883108 5884688 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r391 : Done 406409 5898972 := advance r390 406409 5898972 5900474 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r392 : Done 407433 5914422 := advance r391 407433 5914422 5916048 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r393 : Done 408457 5930226 := advance r392 408457 5930226 5931900 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r394 : Done 409481 5946088 := advance r393 409481 5946088 5947694 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r395 : Done 410505 5962152 := advance r394 410505 5962152 5963792 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r396 : Done 411529 5978416 := advance r395 411529 5978416 5979984 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r397 : Done 412553 5994490 := advance r396 412553 5994490 5996102 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r398 : Done 413577 6010228 := advance r397 413577 6010228 6011700 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r399 : Done 414601 6025990 := advance r398 414601 6025990 6027608 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r400 : Done 415625 6042478 := advance r399 415625 6042478 6043982 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r401 : Done 416649 6058420 := advance r400 416649 6058420 6059892 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r402 : Done 417673 6074538 := advance r401 417673 6074538 6076070 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r403 : Done 418697 6090660 := advance r402 418697 6090660 6092190 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r404 : Done 419721 6106480 := advance r403 419721 6106480 6108170 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r405 : Done 420745 6122520 := advance r404 420745 6122520 6124110 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r406 : Done 421769 6138610 := advance r405 421769 6138610 6140130 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r407 : Done 422793 6154452 := advance r406 422793 6154452 6156090 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r408 : Done 423817 6170326 := advance r407 423817 6170326 6171882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r409 : Done 424841 6186708 := advance r408 424841 6186708 6188298 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r410 : Done 425865 6202518 := advance r409 425865 6202518 6204098 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r411 : Done 426889 6219000 := advance r410 426889 6219000 6220634 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r412 : Done 427913 6234888 := advance r411 427913 6234888 6236444 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r413 : Done 428937 6250998 := advance r412 428937 6250998 6252558 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r414 : Done 429961 6266848 := advance r413 429961 6266848 6268440 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r415 : Done 430985 6282612 := advance r414 430985 6282612 6284094 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r416 : Done 432009 6298230 := advance r415 432009 6298230 6299772 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r417 : Done 433033 6314298 := advance r416 433033 6314298 6315900 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r418 : Done 434057 6330040 := advance r417 434057 6330040 6331520 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r419 : Done 435081 6346236 := advance r418 435081 6346236 6348060 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r420 : Done 436105 6362592 := advance r419 436105 6362592 6364160 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r421 : Done 437129 6379080 := advance r420 437129 6379080 6380624 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r422 : Done 438153 6395358 := advance r421 438153 6395358 6396962 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r423 : Done 439177 6411190 := advance r422 439177 6411190 6412994 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r424 : Done 440201 6427272 := advance r423 440201 6427272 6428970 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r425 : Done 441225 6443838 := advance r424 441225 6443838 6445320 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r426 : Done 442249 6459658 := advance r425 442249 6459658 6461234 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r427 : Done 443273 6475912 := advance r426 443273 6475912 6477372 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r428 : Done 444297 6491922 := advance r427 444297 6491922 6493550 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r429 : Done 445321 6507958 := advance r428 445321 6507958 6509564 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r430 : Done 446345 6524026 := advance r429 446345 6524026 6525588 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r431 : Done 447369 6540066 := advance r430 447369 6540066 6541694 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r432 : Done 448393 6556110 := advance r431 448393 6556110 6557840 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r433 : Done 449417 6572128 := advance r432 449417 6572128 6573710 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r434 : Done 450441 6587782 := advance r433 450441 6587782 6589328 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r435 : Done 451465 6603990 := advance r434 451465 6603990 6605514 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r436 : Done 452489 6619608 := advance r435 452489 6619608 6621290 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r437 : Done 453513 6636172 := advance r436 453513 6636172 6637812 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r438 : Done 454537 6652350 := advance r437 454537 6652350 6654008 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r439 : Done 455561 6668706 := advance r438 455561 6668706 6670244 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r440 : Done 456585 6684982 := advance r439 456585 6684982 6686570 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r441 : Done 457609 6700972 := advance r440 457609 6700972 6702504 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r442 : Done 458633 6716638 := advance r441 458633 6716638 6718254 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r443 : Done 459657 6732700 := advance r442 459657 6732700 6734214 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r444 : Done 460681 6748770 := advance r443 460681 6748770 6750438 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r445 : Done 461705 6764586 := advance r444 461705 6764586 6766238 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r446 : Done 462729 6780930 := advance r445 462729 6780930 6782628 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r447 : Done 463753 6797476 := advance r446 463753 6797476 6798992 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r448 : Done 464777 6813292 := advance r447 464777 6813292 6814784 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r449 : Done 465801 6829336 := advance r448 465801 6829336 6830960 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r450 : Done 466825 6845340 := advance r449 466825 6845340 6846900 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r451 : Done 467849 6861240 := advance r450 467849 6861240 6862614 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r452 : Done 468873 6877050 := advance r451 468873 6877050 6878658 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r453 : Done 469897 6892936 := advance r452 469897 6892936 6894624 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r454 : Done 470921 6909280 := advance r453 470921 6909280 6910922 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r455 : Done 471945 6925482 := advance r454 471945 6925482 6927092 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r456 : Done 472969 6941442 := advance r455 472969 6941442 6943004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r457 : Done 473993 6957178 := advance r456 473993 6957178 6959004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r458 : Done 475017 6973440 := advance r457 475017 6973440 6974900 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r459 : Done 476041 6989650 := advance r458 476041 6989650 6991364 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r460 : Done 477065 7005916 := advance r459 477065 7005916 7007424 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r461 : Done 478089 7022062 := advance r460 478089 7022062 7023552 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r462 : Done 479113 7037860 := advance r461 479113 7037860 7039274 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r463 : Done 480137 7053550 := advance r462 480137 7053550 7055118 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r464 : Done 481161 7070226 := advance r463 481161 7070226 7071720 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r465 : Done 482185 7086168 := advance r464 482185 7086168 7087800 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r466 : Done 483209 7102032 := advance r465 483209 7102032 7103508 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r467 : Done 484233 7118116 := advance r466 484233 7118116 7119930 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r468 : Done 485257 7134948 := advance r467 485257 7134948 7136430 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r469 : Done 486281 7151020 := advance r468 486281 7151020 7152500 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r470 : Done 487305 7167102 := advance r469 487305 7167102 7168742 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r471 : Done 488329 7183680 := advance r470 488329 7183680 7185120 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r472 : Done 489353 7199682 := advance r471 489353 7199682 7201212 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r473 : Done 490377 7215918 := advance r472 490377 7215918 7217570 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r474 : Done 491401 7232248 := advance r473 491401 7232248 7233774 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r475 : Done 492425 7248178 := advance r474 492425 7248178 7249728 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r476 : Done 493449 7264276 := advance r475 493449 7264276 7265888 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r477 : Done 494473 7280392 := advance r476 494473 7280392 7282124 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r478 : Done 495497 7296426 := advance r477 495497 7296426 7297968 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r479 : Done 496521 7312956 := advance r478 496521 7312956 7314650 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r480 : Done 497545 7328898 := advance r479 497545 7328898 7330608 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r481 : Done 498569 7345606 := advance r480 498569 7345606 7347204 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r482 : Done 499593 7361502 := advance r481 499593 7361502 7363184 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r483 : Done 500617 7377606 := advance r482 500617 7377606 7379108 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r484 : Done 501641 7394080 := advance r483 501641 7394080 7395678 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r485 : Done 502665 7410492 := advance r484 502665 7410492 7412180 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r486 : Done 503689 7426410 := advance r485 503689 7426410 7428068 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r487 : Done 504713 7442748 := advance r486 504713 7442748 7444244 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r488 : Done 505737 7458796 := advance r487 505737 7458796 7460438 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r489 : Done 506761 7475326 := advance r488 506761 7475326 7476768 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r490 : Done 507785 7491360 := advance r489 507785 7491360 7493100 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r491 : Done 508809 7507936 := advance r490 508809 7507936 7509350 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r492 : Done 509833 7524408 := advance r491 509833 7524408 7526042 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r493 : Done 510857 7540650 := advance r492 510857 7540650 7541984 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r494 : Done 511881 7556512 := advance r493 511881 7556512 7557974 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r495 : Done 512905 7572898 := advance r494 512905 7572898 7574570 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r496 : Done 513929 7589316 := advance r495 513929 7589316 7590942 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r497 : Done 514953 7605150 := advance r496 514953 7605150 7606604 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r498 : Done 515977 7621608 := advance r497 515977 7621608 7623258 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r499 : Done 517001 7637548 := advance r498 517001 7637548 7639250 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r500 : Done 518025 7653690 := advance r499 518025 7653690 7655280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r501 : Done 519049 7669978 := advance r500 519049 7669978 7671542 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r502 : Done 520073 7686138 := advance r501 520073 7686138 7687742 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r503 : Done 521097 7702126 := advance r502 521097 7702126 7703768 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r504 : Done 522121 7718482 := advance r503 522121 7718482 7720050 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r505 : Done 523145 7734912 := advance r504 523145 7734912 7736474 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r506 : Done 524169 7751542 := advance r505 524169 7751542 7752924 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r507 : Done 525193 7767786 := advance r506 525193 7767786 7769580 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r508 : Done 526217 7783848 := advance r507 526217 7783848 7785672 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r509 : Done 527241 7800546 := advance r508 527241 7800546 7802060 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r510 : Done 528265 7816518 := advance r509 528265 7816518 7818222 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r511 : Done 529289 7833120 := advance r510 529289 7833120 7834770 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r512 : Done 530313 7848718 := advance r511 530313 7848718 7850444 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r513 : Done 531337 7864938 := advance r512 531337 7864938 7866644 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r514 : Done 532361 7881058 := advance r513 532361 7881058 7882692 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r515 : Done 533385 7897260 := advance r514 533385 7897260 7898900 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r516 : Done 534409 7913626 := advance r515 534409 7913626 7915148 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r517 : Done 535433 7929952 := advance r516 535433 7929952 7931622 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r518 : Done 536457 7946040 := advance r517 536457 7946040 7947632 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r519 : Done 537481 7962592 := advance r518 537481 7962592 7964162 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r520 : Done 538505 7978756 := advance r519 538505 7978756 7980392 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r521 : Done 539529 7995156 := advance r520 539529 7995156 7996742 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r522 : Done 540553 8011516 := advance r521 540553 8011516 8013108 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r523 : Done 541577 8027868 := advance r522 541577 8027868 8029538 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r524 : Done 542601 8044372 := advance r523 542601 8044372 8045858 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r525 : Done 543625 8060400 := advance r524 543625 8060400 8061998 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r526 : Done 544649 8076778 := advance r525 544649 8076778 8078432 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r527 : Done 545673 8093550 := advance r526 545673 8093550 8095188 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r528 : Done 546697 8110042 := advance r527 546697 8110042 8111658 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r529 : Done 547721 8125882 := advance r528 547721 8125882 8127342 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r530 : Done 548745 8142652 := advance r529 548745 8142652 8144264 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r531 : Done 549769 8158620 := advance r530 549769 8158620 8160248 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r532 : Done 550793 8175136 := advance r531 550793 8175136 8176850 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r533 : Done 551817 8191132 := advance r532 551817 8191132 8192924 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r534 : Done 552841 8207358 := advance r533 552841 8207358 8208948 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r535 : Done 553865 8223652 := advance r534 553865 8223652 8225378 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r536 : Done 554889 8239800 := advance r535 554889 8239800 8241372 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r537 : Done 555913 8256138 := advance r536 555913 8256138 8257860 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r538 : Done 556937 8272710 := advance r537 556937 8272710 8274284 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r539 : Done 557961 8288830 := advance r538 557961 8288830 8290562 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r540 : Done 558985 8305158 := advance r539 558985 8305158 8306688 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r541 : Done 560009 8321428 := advance r540 560009 8321428 8323070 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r542 : Done 561033 8338020 := advance r541 561033 8338020 8339624 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r543 : Done 562057 8353836 := advance r542 562057 8353836 8355402 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r544 : Done 563081 8370552 := advance r543 563081 8370552 8372318 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r545 : Done 564105 8386722 := advance r544 564105 8386722 8388452 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r546 : Done 565129 8403052 := advance r545 565129 8403052 8404902 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r547 : Done 566153 8419428 := advance r546 566153 8419428 8421072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r548 : Done 567177 8436142 := advance r547 567177 8436142 8437728 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r549 : Done 568201 8452906 := advance r548 568201 8452906 8454432 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r550 : Done 569225 8469342 := advance r549 569225 8469342 8470874 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r551 : Done 570249 8485230 := advance r550 570249 8485230 8486810 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r552 : Done 571273 8501578 := advance r551 571273 8501578 8503134 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r553 : Done 572297 8517660 := advance r552 572297 8517660 8519300 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r554 : Done 573321 8533852 := advance r553 573321 8533852 8535338 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r555 : Done 574345 8550348 := advance r554 574345 8550348 8551760 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r556 : Done 575369 8566626 := advance r555 575369 8566626 8568252 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r557 : Done 576393 8582208 := advance r556 576393 8582208 8583978 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r558 : Done 577417 8598850 := advance r557 577417 8598850 8600468 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r559 : Done 578441 8614848 := advance r558 578441 8614848 8616432 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r560 : Done 579465 8631400 := advance r559 579465 8631400 8633138 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r561 : Done 580489 8647978 := advance r560 580489 8647978 8649624 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r562 : Done 581513 8663796 := advance r561 581513 8663796 8665562 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r563 : Done 582537 8680732 := advance r562 582537 8680732 8682252 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r564 : Done 583561 8696692 := advance r563 583561 8696692 8698364 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r565 : Done 584585 8713008 := advance r564 584585 8713008 8714468 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r566 : Done 585609 8729106 := advance r565 585609 8729106 8730798 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r567 : Done 586633 8745546 := advance r566 586633 8745546 8747328 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r568 : Done 587657 8761842 := advance r567 587657 8761842 8763368 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r569 : Done 588681 8778042 := advance r568 588681 8778042 8779878 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r570 : Done 589705 8794350 := advance r569 589705 8794350 8796072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r571 : Done 590729 8810860 := advance r570 590729 8810860 8812680 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r572 : Done 591753 8827078 := advance r571 591753 8827078 8828720 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r573 : Done 592777 8844052 := advance r572 592777 8844052 8845568 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r574 : Done 593801 8860462 := advance r573 593801 8860462 8861988 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r575 : Done 594825 8876938 := advance r574 594825 8876938 8878394 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r576 : Done 595849 8893326 := advance r575 595849 8893326 8894820 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r577 : Done 596873 8909866 := advance r576 596873 8909866 8911434 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r578 : Done 597897 8925792 := advance r577 597897 8925792 8927354 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r579 : Done 598921 8942080 := advance r578 598921 8942080 8943770 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r580 : Done 599945 8958726 := advance r579 599945 8958726 8960354 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r581 : Done 600969 8975388 := advance r580 600969 8975388 8976908 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r582 : Done 601993 8991442 := advance r581 601993 8991442 8993054 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r583 : Done 603017 9008058 := advance r582 603017 9008058 9009942 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r584 : Done 604041 9024778 := advance r583 604041 9024778 9026514 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r585 : Done 605065 9041338 := advance r584 605065 9041338 9043088 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r586 : Done 606089 9058000 := advance r585 606089 9058000 9059690 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r587 : Done 607113 9074356 := advance r586 607113 9074356 9076154 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r588 : Done 608137 9090508 := advance r587 608137 9090508 9092114 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r589 : Done 609161 9106770 := advance r588 609161 9106770 9108500 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r590 : Done 610185 9123796 := advance r589 610185 9123796 9125462 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r591 : Done 611209 9139972 := advance r590 611209 9139972 9141534 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r592 : Done 612233 9156480 := advance r591 612233 9156480 9158214 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r593 : Done 613257 9172980 := advance r592 613257 9172980 9174624 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r594 : Done 614281 9189106 := advance r593 614281 9189106 9190752 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r595 : Done 615305 9205648 := advance r594 615305 9205648 9207174 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r596 : Done 616329 9221788 := advance r595 616329 9221788 9223290 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r597 : Done 617353 9237958 := advance r596 617353 9237958 9239514 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r598 : Done 618377 9254242 := advance r597 618377 9254242 9255972 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r599 : Done 619401 9270732 := advance r598 619401 9270732 9272280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r600 : Done 620425 9287166 := advance r599 620425 9287166 9288972 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r601 : Done 621449 9303352 := advance r600 621449 9303352 9305090 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r602 : Done 622473 9320122 := advance r601 622473 9320122 9321780 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r603 : Done 623497 9336588 := advance r602 623497 9336588 9338138 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r604 : Done 624521 9352798 := advance r603 624521 9352798 9354494 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r605 : Done 625545 9369208 := advance r604 625545 9369208 9370610 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r606 : Done 626569 9385806 := advance r605 626569 9385806 9387380 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r607 : Done 627593 9402372 := advance r606 627593 9402372 9404012 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r608 : Done 628617 9418906 := advance r607 628617 9418906 9420392 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r609 : Done 629641 9435720 := advance r608 629641 9435720 9437270 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r610 : Done 630665 9451866 := advance r609 630665 9451866 9453750 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r611 : Done 631689 9468786 := advance r610 631689 9468786 9470298 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r612 : Done 632713 9485296 := advance r611 632713 9485296 9486908 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r613 : Done 633737 9501628 := advance r612 633737 9501628 9503232 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r614 : Done 634761 9517950 := advance r613 634761 9517950 9519638 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r615 : Done 635785 9534366 := advance r614 635785 9534366 9536030 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r616 : Done 636809 9551038 := advance r615 636809 9551038 9552618 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r617 : Done 637833 9567660 := advance r616 637833 9567660 9569252 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r618 : Done 638857 9583338 := advance r617 638857 9583338 9584918 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r619 : Done 639881 9599682 := advance r618 639881 9599682 9601298 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r620 : Done 640905 9616282 := advance r619 640905 9616282 9617894 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r621 : Done 641929 9632772 := advance r620 641929 9632772 9634512 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r622 : Done 642953 9649060 := advance r621 642953 9649060 9650624 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r623 : Done 643977 9665526 := advance r622 643977 9665526 9667202 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r624 : Done 645001 9681802 := advance r623 645001 9681802 9683450 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r625 : Done 646025 9698760 := advance r624 646025 9698760 9700430 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r626 : Done 647049 9715296 := advance r625 647049 9715296 9716952 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r627 : Done 648073 9731466 := advance r626 648073 9731466 9733280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r628 : Done 649097 9747976 := advance r627 649097 9747976 9749498 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r629 : Done 650121 9764620 := advance r628 650121 9764620 9766308 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r630 : Done 651145 9781348 := advance r629 651145 9781348 9783048 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r631 : Done 652169 9797686 := advance r630 652169 9797686 9799320 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r632 : Done 653193 9814246 := advance r631 653193 9814246 9815804 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r633 : Done 654217 9830350 := advance r632 654217 9830350 9832020 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r634 : Done 655241 9847296 := advance r633 655241 9847296 9848858 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r635 : Done 656265 9863836 := advance r634 656265 9863836 9865512 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r636 : Done 657289 9880528 := advance r635 657289 9880528 9882140 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r637 : Done 658313 9896862 := advance r636 658313 9896862 9898598 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r638 : Done 659337 9913878 := advance r637 659337 9913878 9915468 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r639 : Done 660361 9930460 := advance r638 660361 9930460 9932108 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r640 : Done 661385 9946890 := advance r639 661385 9946890 9948570 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r641 : Done 662409 9963552 := advance r640 662409 9963552 9965340 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r642 : Done 663433 9980152 := advance r641 663433 9980152 9982058 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r643 : Done 664457 9997176 := advance r642 664457 9997176 9998702 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r644 : Done 665481 10013748 := advance r643 665481 10013748 10015280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r645 : Done 666505 10030048 := advance r644 666505 10030048 10031810 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r646 : Done 667529 10046206 := advance r645 667529 10046206 10047882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r647 : Done 668553 10062582 := advance r646 668553 10062582 10064124 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r648 : Done 669577 10079272 := advance r647 669577 10079272 10080804 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r649 : Done 670601 10095640 := advance r648 670601 10095640 10097294 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r650 : Done 671625 10112196 := advance r649 671625 10112196 10113908 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r651 : Done 672649 10128750 := advance r650 672649 10128750 10130294 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r652 : Done 673673 10144968 := advance r651 673673 10144968 10146714 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r653 : Done 674697 10161498 := advance r652 674697 10161498 10163304 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r654 : Done 675721 10178458 := advance r653 675721 10178458 10179978 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r655 : Done 676745 10195468 := advance r654 676745 10195468 10197024 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r656 : Done 677769 10211982 := advance r655 677769 10211982 10213704 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r657 : Done 678793 10228488 := advance r656 678793 10228488 10230080 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r658 : Done 679817 10245076 := advance r657 679817 10245076 10246730 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r659 : Done 680841 10261450 := advance r658 680841 10261450 10262930 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r660 : Done 681865 10277580 := advance r659 681865 10277580 10279278 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r661 : Done 682889 10294368 := advance r660 682889 10294368 10296048 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r662 : Done 683913 10311228 := advance r661 683913 10311228 10313118 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r663 : Done 684937 10327626 := advance r662 684937 10327626 10329350 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r664 : Done 685961 10344070 := advance r663 685961 10344070 10345860 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r665 : Done 686985 10360798 := advance r664 686985 10360798 10362362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r666 : Done 688009 10377306 := advance r665 688009 10377306 10379042 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r667 : Done 689033 10393758 := advance r666 689033 10393758 10395378 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r668 : Done 690057 10410166 := advance r667 690057 10410166 10411782 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r669 : Done 691081 10426552 := advance r668 691081 10426552 10428092 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r670 : Done 692105 10443136 := advance r669 692105 10443136 10444758 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r671 : Done 693129 10459522 := advance r670 693129 10459522 10461234 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r672 : Done 694153 10475770 := advance r671 694153 10475770 10477320 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r673 : Done 695177 10492066 := advance r672 695177 10492066 10493690 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r674 : Done 696201 10508502 := advance r673 696201 10508502 10510232 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r675 : Done 697225 10525246 := advance r674 697225 10525246 10526864 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r676 : Done 698249 10542096 := advance r675 698249 10542096 10544004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r677 : Done 699273 10558476 := advance r676 699273 10558476 10560104 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r678 : Done 700297 10574910 := advance r677 700297 10574910 10576664 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r679 : Done 701321 10591746 := advance r678 701321 10591746 10593224 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r680 : Done 702345 10608280 := advance r679 702345 10608280 10609982 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r681 : Done 703369 10624770 := advance r680 703369 10624770 10626440 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r682 : Done 704393 10641360 := advance r681 704393 10641360 10643034 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r683 : Done 705417 10657882 := advance r682 705417 10657882 10659464 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r684 : Done 706441 10673938 := advance r683 706441 10673938 10675598 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r685 : Done 707465 10690288 := advance r684 707465 10690288 10692030 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r686 : Done 708489 10706806 := advance r685 708489 10706806 10708262 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r687 : Done 709513 10723050 := advance r686 709513 10723050 10724720 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r688 : Done 710537 10739880 := advance r687 710537 10739880 10741362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r689 : Done 711561 10756762 := advance r688 711561 10756762 10758282 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r690 : Done 712585 10773738 := advance r689 712585 10773738 10775358 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r691 : Done 713609 10790466 := advance r690 713609 10790466 10791984 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r692 : Done 714633 10806792 := advance r691 714633 10806792 10808532 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r693 : Done 715657 10823652 := advance r692 715657 10823652 10825314 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r694 : Done 716681 10840008 := advance r693 716681 10840008 10841550 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r695 : Done 717705 10856470 := advance r694 717705 10856470 10858250 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r696 : Done 718729 10872946 := advance r695 718729 10872946 10874750 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r697 : Done 719753 10889890 := advance r696 719753 10889890 10891524 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r698 : Done 720777 10906068 := advance r697 720777 10906068 10907868 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r699 : Done 721801 10922826 := advance r698 721801 10922826 10924542 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r700 : Done 722825 10939336 := advance r699 722825 10939336 10940928 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r701 : Done 723849 10955670 := advance r700 723849 10955670 10957280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r702 : Done 724873 10972578 := advance r701 724873 10972578 10974200 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r703 : Done 725897 10989108 := advance r702 725897 10989108 10990854 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r704 : Done 726921 11005570 := advance r703 726921 11005570 11007414 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r705 : Done 727945 11022658 := advance r704 727945 11022658 11024268 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r706 : Done 728969 11039268 := advance r705 728969 11039268 11040948 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r707 : Done 729993 11055672 := advance r706 729993 11055672 11057244 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r708 : Done 731017 11072206 := advance r707 731017 11072206 11073764 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r709 : Done 732041 11088652 := advance r708 732041 11088652 11090238 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r710 : Done 733065 11105046 := advance r709 733065 11105046 11106582 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r711 : Done 734089 11121546 := advance r710 734089 11121546 11123222 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r712 : Done 735113 11138832 := advance r711 735113 11138832 11140362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r713 : Done 736137 11155278 := advance r712 736137 11155278 11156838 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r714 : Done 737161 11171662 := advance r713 737161 11171662 11173230 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r715 : Done 738185 11187898 := advance r714 738185 11187898 11189670 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r716 : Done 739209 11204382 := advance r715 739209 11204382 11206172 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r717 : Done 740233 11221302 := advance r716 740233 11221302 11223110 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r718 : Done 741257 11238262 := advance r717 741257 11238262 11239860 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r719 : Done 742281 11254542 := advance r718 742281 11254542 11256072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r720 : Done 743305 11271592 := advance r719 743305 11271592 11273234 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r721 : Done 744329 11288268 := advance r720 744329 11288268 11289980 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r722 : Done 745353 11304972 := advance r721 745353 11304972 11306580 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r723 : Done 746377 11321520 := advance r722 746377 11321520 11323244 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r724 : Done 747401 11338198 := advance r723 747401 11338198 11339922 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r725 : Done 748425 11354866 := advance r724 748425 11354866 11356622 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r726 : Done 749449 11371726 := advance r725 749449 11371726 11373362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r727 : Done 750473 11388568 := advance r726 750473 11388568 11390412 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r728 : Done 751497 11405062 := advance r727 751497 11405062 11406824 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r729 : Done 752521 11421672 := advance r728 752521 11421672 11423354 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r730 : Done 753545 11438836 := advance r729 753545 11438836 11440340 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r731 : Done 754569 11455186 := advance r730 754569 11455186 11456778 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r732 : Done 755593 11471532 := advance r731 755593 11471532 11472872 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r733 : Done 756617 11488192 := advance r732 756617 11488192 11489994 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r734 : Done 757641 11504818 := advance r733 757641 11504818 11506472 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r735 : Done 758665 11521948 := advance r734 758665 11521948 11523362 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r736 : Done 759689 11538040 := advance r735 759689 11538040 11539700 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r737 : Done 760713 11554380 := advance r736 760713 11554380 11556020 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r738 : Done 761737 11571088 := advance r737 761737 11571088 11572794 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r739 : Done 762761 11587656 := advance r738 762761 11587656 11589338 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r740 : Done 763785 11604450 := advance r739 763785 11604450 11605982 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r741 : Done 764809 11620198 := advance r740 764809 11620198 11621724 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r742 : Done 765833 11637256 := advance r741 765833 11637256 11638962 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r743 : Done 766857 11653786 := advance r742 766857 11653786 11655374 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r744 : Done 767881 11670508 := advance r743 767881 11670508 11672072 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r745 : Done 768905 11687326 := advance r744 768905 11687326 11689128 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r746 : Done 769929 11703706 := advance r745 769929 11703706 11705568 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r747 : Done 770953 11720706 := advance r746 770953 11720706 11722332 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r748 : Done 771977 11737300 := advance r747 771977 11737300 11739108 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r749 : Done 773001 11754058 := advance r748 773001 11754058 11755874 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r750 : Done 774025 11770950 := advance r749 774025 11770950 11772690 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r751 : Done 775049 11787318 := advance r750 775049 11787318 11788980 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r752 : Done 776073 11803860 := advance r751 776073 11803860 11805434 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r753 : Done 777097 11820562 := advance r752 777097 11820562 11822222 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r754 : Done 778121 11837536 := advance r753 778121 11837536 11839170 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r755 : Done 779145 11854690 := advance r754 779145 11854690 11856344 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r756 : Done 780169 11870868 := advance r755 780169 11870868 11872650 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r757 : Done 781193 11887456 := advance r756 781193 11887456 11889258 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r758 : Done 782217 11904288 := advance r757 782217 11904288 11905808 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r759 : Done 783241 11920948 := advance r758 783241 11920948 11922620 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r760 : Done 784265 11937502 := advance r759 784265 11937502 11939070 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r761 : Done 785289 11953740 := advance r760 785289 11953740 11955342 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r762 : Done 786313 11970520 := advance r761 786313 11970520 11972250 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r763 : Done 787337 11987202 := advance r762 787337 11987202 11988870 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r764 : Done 788361 12004318 := advance r763 788361 12004318 12005882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r765 : Done 789385 12020626 := advance r764 789385 12020626 12022482 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r766 : Done 790409 12037788 := advance r765 790409 12037788 12039488 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r767 : Done 791433 12054462 := advance r766 791433 12054462 12056082 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r768 : Done 792457 12071082 := advance r767 792457 12071082 12072660 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r769 : Done 793481 12087876 := advance r768 793481 12087876 12089502 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r770 : Done 794505 12104680 := advance r769 794505 12104680 12106418 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r771 : Done 795529 12121320 := advance r770 795529 12121320 12122814 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r772 : Done 796553 12138126 := advance r771 796553 12138126 12139710 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r773 : Done 797577 12154552 := advance r772 797577 12154552 12156162 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r774 : Done 798601 12171588 := advance r773 798601 12171588 12173060 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r775 : Done 799625 12188122 := advance r774 799625 12188122 12189950 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r776 : Done 800649 12205180 := advance r775 800649 12205180 12207012 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r777 : Done 801673 12221526 := advance r776 801673 12221526 12223382 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r778 : Done 802697 12238116 := advance r777 802697 12238116 12239912 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r779 : Done 803721 12255178 := advance r778 803721 12255178 12256928 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r780 : Done 804745 12271768 := advance r779 804745 12271768 12273344 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r781 : Done 805769 12288538 := advance r780 805769 12288538 12290210 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r782 : Done 806793 12304986 := advance r781 806793 12304986 12306564 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r783 : Done 807817 12321186 := advance r782 807817 12321186 12322862 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r784 : Done 808841 12338436 := advance r783 808841 12338436 12340310 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r785 : Done 809865 12355278 := advance r784 809865 12355278 12356844 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r786 : Done 810889 12370978 := advance r785 810889 12370978 12372818 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r787 : Done 811913 12388036 := advance r786 811913 12388036 12389694 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r788 : Done 812937 12404676 := advance r787 812937 12404676 12406452 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r789 : Done 813961 12420916 := advance r788 813961 12420916 12422604 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r790 : Done 814985 12437968 := advance r789 814985 12437968 12439674 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r791 : Done 816009 12454578 := advance r790 816009 12454578 12456320 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r792 : Done 817033 12471586 := advance r791 817033 12471586 12473184 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r793 : Done 818057 12488170 := advance r792 818057 12488170 12489780 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r794 : Done 819081 12505642 := advance r793 819081 12505642 12507404 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r795 : Done 820105 12521890 := advance r794 820105 12521890 12523482 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r796 : Done 821129 12539038 := advance r795 821129 12539038 12540734 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r797 : Done 822153 12555628 := advance r796 822153 12555628 12557198 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r798 : Done 823177 12572628 := advance r797 823177 12572628 12574512 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r799 : Done 824201 12589260 := advance r798 824201 12589260 12590882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r800 : Done 825225 12606016 := advance r799 825225 12606016 12607454 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r801 : Done 826249 12622506 := advance r800 826249 12622506 12624222 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r802 : Done 827273 12639096 := advance r801 827273 12639096 12640820 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r803 : Done 828297 12656242 := advance r802 828297 12656242 12657804 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r804 : Done 829321 12673098 := advance r803 829321 12673098 12674778 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r805 : Done 830345 12689680 := advance r804 830345 12689680 12691220 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r806 : Done 831369 12706470 := advance r805 831369 12706470 12708278 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r807 : Done 832393 12722902 := advance r806 832393 12722902 12724490 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r808 : Done 833417 12739182 := advance r807 833417 12739182 12740870 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r809 : Done 834441 12755838 := advance r808 834441 12755838 12757502 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r810 : Done 835465 12772452 := advance r809 835465 12772452 12774228 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r811 : Done 836489 12789346 := advance r810 836489 12789346 12790998 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r812 : Done 837513 12805798 := advance r811 837513 12805798 12807564 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r813 : Done 838537 12823008 := advance r812 838537 12823008 12824454 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r814 : Done 839561 12839400 := advance r813 839561 12839400 12841044 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r815 : Done 840585 12856068 := advance r814 840585 12856068 12857792 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r816 : Done 841609 12872596 := advance r815 841609 12872596 12874292 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r817 : Done 842633 12889956 := advance r816 842633 12889956 12891548 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r818 : Done 843657 12906966 := advance r817 843657 12906966 12908640 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r819 : Done 844681 12923872 := advance r818 844681 12923872 12925710 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r820 : Done 845705 12940908 := advance r819 845705 12940908 12942618 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r821 : Done 846729 12957760 := advance r820 846729 12957760 12959468 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r822 : Done 847753 12974538 := advance r821 847753 12974538 12976238 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r823 : Done 848777 12991728 := advance r822 848777 12991728 12993312 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r824 : Done 849801 13007986 := advance r823 849801 13007986 13009640 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r825 : Done 850825 13024698 := advance r824 850825 13024698 13026470 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r826 : Done 851849 13041880 := advance r825 851849 13041880 13043670 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r827 : Done 852873 13058892 := advance r826 852873 13058892 13060550 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r828 : Done 853897 13076052 := advance r827 853897 13076052 13077662 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r829 : Done 854921 13093236 := advance r828 854921 13093236 13095012 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r830 : Done 855945 13109842 := advance r829 855945 13109842 13111520 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r831 : Done 856969 13126800 := advance r830 856969 13126800 13128462 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r832 : Done 857993 13143240 := advance r831 857993 13143240 13144950 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r833 : Done 859017 13160382 := advance r832 859017 13160382 13162212 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r834 : Done 860041 13177246 := advance r833 860041 13177246 13178934 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r835 : Done 861065 13193776 := advance r834 861065 13193776 13195448 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r836 : Done 862089 13210506 := advance r835 862089 13210506 13212152 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r837 : Done 863113 13227328 := advance r836 863113 13227328 13228794 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r838 : Done 864137 13244232 := advance r837 864137 13244232 13245932 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r839 : Done 865161 13261186 := advance r838 865161 13261186 13262862 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r840 : Done 866185 13277752 := advance r839 866185 13277752 13279298 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r841 : Done 867209 13295026 := advance r840 867209 13295026 13296618 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r842 : Done 868233 13311436 := advance r841 868233 13311436 13313034 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r843 : Done 869257 13328260 := advance r842 869257 13328260 13329992 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r844 : Done 870281 13344912 := advance r843 870281 13344912 13346610 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r845 : Done 871305 13361860 := advance r844 871305 13361860 13363272 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r846 : Done 872329 13378356 := advance r845 872329 13378356 13379940 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r847 : Done 873353 13395226 := advance r846 873353 13395226 13396770 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r848 : Done 874377 13412136 := advance r847 874377 13412136 13413780 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r849 : Done 875401 13429266 := advance r848 875401 13429266 13430832 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r850 : Done 876425 13446118 := advance r849 876425 13446118 13447830 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r851 : Done 877449 13463116 := advance r850 877449 13463116 13464878 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r852 : Done 878473 13480038 := advance r851 878473 13480038 13481754 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r853 : Done 879497 13496752 := advance r852 879497 13496752 13498560 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r854 : Done 880521 13513960 := advance r853 880521 13513960 13515600 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r855 : Done 881545 13530756 := advance r854 881545 13530756 13532490 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r856 : Done 882569 13547950 := advance r855 882569 13547950 13549484 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r857 : Done 883593 13564518 := advance r856 883593 13564518 13566338 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r858 : Done 884617 13581396 := advance r857 884617 13581396 13583078 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r859 : Done 885641 13598110 := advance r858 885641 13598110 13599770 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r860 : Done 886665 13614246 := advance r859 886665 13614246 13616082 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r861 : Done 887689 13631376 := advance r860 887689 13631376 13633002 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r862 : Done 888713 13648302 := advance r861 888713 13648302 13650002 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r863 : Done 889737 13664998 := advance r862 889737 13664998 13666484 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r864 : Done 890761 13681318 := advance r863 890761 13681318 13682924 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r865 : Done 891785 13698282 := advance r864 891785 13698282 13700018 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r866 : Done 892809 13715188 := advance r865 892809 13715188 13716714 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r867 : Done 893833 13731820 := advance r866 893833 13731820 13733438 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r868 : Done 894857 13748938 := advance r867 894857 13748938 13750440 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r869 : Done 895881 13765756 := advance r868 895881 13765756 13767278 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r870 : Done 896905 13782550 := advance r869 896905 13782550 13784204 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r871 : Done 897929 13798876 := advance r870 897929 13798876 13800672 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r872 : Done 898953 13815898 := advance r871 898953 13815898 13817520 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r873 : Done 899977 13832772 := advance r872 899977 13832772 13834574 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r874 : Done 901001 13849320 := advance r873 901001 13849320 13850940 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r875 : Done 902025 13866388 := advance r874 902025 13866388 13868078 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r876 : Done 903049 13882866 := advance r875 903049 13882866 13884582 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r877 : Done 904073 13899502 := advance r876 904073 13899502 13901058 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r878 : Done 905097 13916130 := advance r877 905097 13916130 13917770 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r879 : Done 906121 13932880 := advance r878 906121 13932880 13934520 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r880 : Done 907145 13949908 := advance r879 907145 13949908 13951574 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r881 : Done 908169 13967268 := advance r880 908169 13967268 13968854 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r882 : Done 909193 13984300 := advance r881 909193 13984300 13986024 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r883 : Done 910217 14001432 := advance r882 910217 14001432 14003204 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r884 : Done 911241 14018490 := advance r883 911241 14018490 14020188 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r885 : Done 912265 14035008 := advance r884 912265 14035008 14036754 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r886 : Done 913289 14052256 := advance r885 913289 14052256 14053910 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r887 : Done 914313 14069350 := advance r886 914313 14069350 14070942 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r888 : Done 915337 14085648 := advance r887 915337 14085648 14087604 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r889 : Done 916361 14102688 := advance r888 916361 14102688 14104400 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r890 : Done 917385 14119138 := advance r889 917385 14119138 14120868 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r891 : Done 918409 14135950 := advance r890 918409 14135950 14137808 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r892 : Done 919433 14153032 := advance r891 919433 14153032 14154732 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r893 : Done 920457 14169930 := advance r892 920457 14169930 14171544 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r894 : Done 921481 14187082 := advance r893 921481 14187082 14188730 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r895 : Done 922505 14204542 := advance r894 922505 14204542 14206010 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r896 : Done 923529 14221170 := advance r895 923529 14221170 14222868 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r897 : Done 924553 14237848 := advance r896 924553 14237848 14239472 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r898 : Done 925577 14254816 := advance r897 925577 14254816 14256392 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r899 : Done 926601 14271622 := advance r898 926601 14271622 14273280 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r900 : Done 927625 14287962 := advance r899 927625 14287962 14289492 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r901 : Done 928649 14305012 := advance r900 928649 14305012 14306862 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r902 : Done 929673 14321872 := advance r901 929673 14321872 14323578 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r903 : Done 930697 14338668 := advance r902 930697 14338668 14340302 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r904 : Done 931721 14354868 := advance r903 931721 14354868 14356524 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r905 : Done 932745 14371896 := advance r904 932745 14371896 14373662 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r906 : Done 933769 14388330 := advance r905 933769 14388330 14389934 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r907 : Done 934793 14405176 := advance r906 934793 14405176 14406788 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r908 : Done 935817 14422188 := advance r907 935817 14422188 14423798 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r909 : Done 936841 14439288 := advance r908 936841 14439288 14440890 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r910 : Done 937865 14456046 := advance r909 937865 14456046 14457882 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r911 : Done 938889 14473126 := advance r910 938889 14473126 14474918 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r912 : Done 939913 14489962 := advance r911 939913 14489962 14491554 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r913 : Done 940937 14506990 := advance r912 940937 14506990 14508758 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r914 : Done 941961 14524186 := advance r913 941961 14524186 14525690 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r915 : Done 942985 14540916 := advance r914 942985 14540916 14542458 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r916 : Done 944009 14557786 := advance r915 944009 14557786 14559452 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r917 : Done 945033 14574436 := advance r916 945033 14574436 14576148 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r918 : Done 946057 14591118 := advance r917 946057 14591118 14592794 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r919 : Done 947081 14608066 := advance r918 947081 14608066 14609840 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r920 : Done 948105 14625528 := advance r919 948105 14625528 14627358 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r921 : Done 949129 14642538 := advance r920 949129 14642538 14644142 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r922 : Done 950153 14659738 := advance r921 950153 14659738 14661360 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r923 : Done 951177 14676420 := advance r922 951177 14676420 14677968 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r924 : Done 952201 14692990 := advance r923 952201 14692990 14694644 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r925 : Done 953225 14710152 := advance r924 953225 14710152 14711792 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r926 : Done 954249 14727016 := advance r925 954249 14727016 14728562 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r927 : Done 955273 14743720 := advance r926 955273 14743720 14745414 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r928 : Done 956297 14760582 := advance r927 956297 14760582 14762292 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r929 : Done 957321 14776828 := advance r928 957321 14776828 14778672 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r930 : Done 958345 14794000 := advance r929 958345 14794000 14795778 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r931 : Done 959369 14810890 := advance r930 959369 14810890 14812658 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r932 : Done 960393 14827932 := advance r931 960393 14827932 14829548 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r933 : Done 961417 14844372 := advance r932 961417 14844372 14845850 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r934 : Done 962441 14861502 := advance r933 962441 14861502 14863182 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r935 : Done 963465 14878398 := advance r934 963465 14878398 14880302 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r936 : Done 964489 14895538 := advance r935 964489 14895538 14897460 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r937 : Done 965513 14913010 := advance r936 965513 14913010 14914644 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r938 : Done 966537 14930052 := advance r937 966537 14930052 14931552 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r939 : Done 967561 14946738 := advance r938 967561 14946738 14948252 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r940 : Done 968585 14963938 := advance r939 968585 14963938 14965748 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r941 : Done 969609 14981058 := advance r940 969609 14981058 14982830 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r942 : Done 970633 14997846 := advance r941 970633 14997846 14999640 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r943 : Done 971657 15015102 := advance r942 971657 15015102 15016788 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r944 : Done 972681 15031618 := advance r943 972681 15031618 15033452 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r945 : Done 973705 15048636 := advance r944 973705 15048636 15050324 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r946 : Done 974729 15065526 := advance r945 974729 15065526 15067268 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r947 : Done 975753 15082896 := advance r946 975753 15082896 15084600 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r948 : Done 976777 15099436 := advance r947 976777 15099436 15101130 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r949 : Done 977801 15116536 := advance r948 977801 15116536 15118284 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r950 : Done 978825 15133606 := advance r949 978825 15133606 15135182 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r951 : Done 979849 15150522 := advance r950 979849 15150522 15152184 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r952 : Done 980873 15167122 := advance r951 980873 15167122 15168758 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r953 : Done 981897 15184452 := advance r952 981897 15184452 15186048 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r954 : Done 982921 15201628 := advance r953 982921 15201628 15203348 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r955 : Done 983945 15218596 := advance r954 983945 15218596 15220194 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r956 : Done 984969 15235308 := advance r955 984969 15235308 15237030 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r957 : Done 985993 15252186 := advance r956 985993 15252186 15253842 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r958 : Done 987017 15269002 := advance r957 987017 15269002 15270554 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r959 : Done 988041 15285790 := advance r958 988041 15285790 15287414 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r960 : Done 989065 15302640 := advance r959 989065 15302640 15304398 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r961 : Done 990089 15319428 := advance r960 990089 15319428 15321080 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r962 : Done 991113 15336486 := advance r961 991113 15336486 15338502 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r963 : Done 992137 15353508 := advance r962 992137 15353508 15355080 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r964 : Done 993161 15370800 := advance r963 993161 15370800 15372324 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r965 : Done 994185 15387946 := advance r964 994185 15387946 15389568 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r966 : Done 995209 15405316 := advance r965 995209 15405316 15407180 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r967 : Done 996233 15422118 := advance r966 996233 15422118 15424002 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r968 : Done 997257 15439498 := advance r967 997257 15439498 15441188 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r969 : Done 998281 15456456 := advance r968 998281 15456456 15458172 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r970 : Done 999305 15473430 := advance r969 999305 15473430 15475004 (by decide +kernel)
set_option maxRecDepth 100000 in
private noncomputable def r971 : Done 1000000 15485242 := advance r970 1000000 15485242 15486720 (by decide +kernel)


theorem finite_conclusion (n : ℕ) (hlo : 5000 < n) (hhi : n < 1000000) : hit n :=
  (r971.valid PrimeCenterData.initial_count).2 n (by omega) hhi
end PrimeCenterCert

theorem OMA.solution : OMA.R_oeis_a269043_R1_H2_R1.H1 :=
  PrimeCenterCert.finite_conclusion
