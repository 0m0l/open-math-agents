import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting

/-!
The exact 352 strict prime ranks in this file certify the original 850-step
forward bounds for slopes 16 and 17. The segmented sieve and popcount are
due to @tushargupta-hy. @tharunekam certified all query ranks and both
trajectories for @Wrosoly's reduction of the counterexample found by
Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

/-!
# Certified lower trajectories for the four smallest forward slopes

The forward map and the 850-step target are @Wrosoly's reduction of the
counterexample of Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

namespace W854.Forward

/-- The forward map in the upstream statement. -/
def step (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1))

theorem step_mono (k : ℕ) : Monotone (step k) := by
  intro a b hab
  apply max_le_max hab
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473))

theorem step_grows (k a : ℕ) : a ≤ step k a := le_max_left _ _

theorem rank_step {k a b : ℕ} (cap : b ≤ 1748116320732)
    (rank : b ≤ Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1) :
    b ≤ step k a := (le_min cap rank).trans (le_max_right _ _)

/-- Successive lower bounds for the values of a monotone forward iteration. -/
def Valid (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, b :: tail => b ≤ step k a ∧ Valid k b tail

/-- The last lower bound in a certificate, including the empty one. -/
def lastFrom : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: tail => lastFrom b tail

theorem follow (k : ℕ) (values : List ℕ) {a start : ℕ} (lower : a ≤ start)
    (valid : Valid k a values) : lastFrom a values ≤ (step k)^[values.length] start := by
  induction values generalizing a start with
  | nil => exact lower
  | cons b tail ih =>
    obtain ⟨next, rest⟩ := valid
    simpa only [lastFrom, List.length_cons, Function.iterate_succ_apply] using
      ih (a := b) (start := step k start) (next.trans (step_mono k lower)) rest

theorem pad (k start n extra : ℕ) : (step k)^[n] start ≤ (step k)^[n+extra] start := by
  induction extra with
  | zero => exact le_rfl
  | succ extra ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact ih.trans (step_grows k _)

theorem certified {k target : ℕ} (values : List ℕ) (valid : Valid k 1 values)
    (length : values.length ≤ 850) (terminal : target ≤ lastFrom 1 values) :
    target ≤ (step k)^[850] 1 := by
  have h := pad k 1 values.length (850 - values.length)
  rw [Nat.add_sub_of_le length] at h
  exact terminal.trans ((follow k values (a := 1) (start := 1) le_rfl valid).trans h)

end W854.Forward

/-!
# Turn a finite list of prime-count lower bounds into an 850-step trajectory

The signed proof uses the strict prime-count convention of the original forward reduction.
-/

namespace W854.Forward

/-- Each consecutive pair contributes one required lower bound on a strict prime count. -/
def requirements (k : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | a, b :: tail => (k * (a + 1322164) - 20868473, b - 1) :: requirements k b tail

/-- A pointwise lower bound supplied by a certified rank table. -/
def LowerRanks (pairs : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ pairs, q.2 ≤ Nat.primeCounting' q.1

/-- Conjunction form of the lower-rank table, suitable for assembling concrete kernel proofs. -/
def AllRanks : List (ℕ × ℕ) → Prop
  | [] => True
  | q :: tail => q.2 ≤ Nat.primeCounting' q.1 ∧ AllRanks tail

theorem allRanks_sound {pairs : List (ℕ × ℕ)} (checked : AllRanks pairs) : LowerRanks pairs := by
  induction pairs with
  | nil => simp [LowerRanks]
  | cons q tail ih =>
    intro row hr
    obtain rfl | hm := List.mem_cons.mp hr
    · exact checked.1
    · exact ih checked.2 row hm

theorem fromRanks (k : ℕ) (values : List ℕ) {a : ℕ}
    (bounded : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (counts : LowerRanks (requirements k a values)) : Valid k a values := by
  induction values generalizing a with
  | nil => trivial
  | cons b tail ih =>
    have cap : b ≤ 1748116320732 :=
      of_decide_eq_true (List.all_eq_true.mp bounded b (List.mem_cons_self ..))
    have sub : b - 1 ≤ Nat.primeCounting' (k * (a + 1322164) - 20868473) := by
      exact counts _ (List.mem_cons_self ..)
    refine ⟨rank_step cap (by omega), ih ?_ ?_⟩
    · apply List.all_eq_true.mpr
      intro j hj
      exact List.all_eq_true.mp bounded j (List.mem_cons_of_mem _ hj)
    · intro q hq
      exact counts q (List.mem_cons_of_mem _ hq)

theorem certifiedRanks {k target : ℕ} (values : List ℕ) (pairs : List (ℕ × ℕ))
    (shape : requirements k 1 values = pairs)
    (bounded : values.all (fun b => decide (b ≤ 1748116320732)) = true)
    (length : values.length ≤ 850) (terminal : target ≤ lastFrom 1 values)
    (counts : LowerRanks pairs) : target ≤ (step k)^[850] 1 := by
  rw [← shape] at counts
  exact certified values (fromRanks k values bounded counts) length terminal

end W854.Forward

-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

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
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by
          by_contra hlt
          exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        have := Nat.minFac_le (show 0 < n by omega)
        rw [hprime.minFac_eq] at hge
        omega
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h
        refine ⟨⟨le_rfl, by omega⟩, fun m hm h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd
        omega
      · have hkn : k ≤ n := by
          by_contra hlt
          exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega
end H2Phi
end

section
open Finset
open H2Seg H2Enum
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
namespace H2Pop
def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card
theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2
theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (H2Seg.periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    H2Seg.testBit_periodic hg]
  simp [show r ≤ i + r by omega]
  rw [add_comm r i]
theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true <;> simp [hb] <;> omega
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart
theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩
end H2Pop
end

section
open Finset
open H2Phi H2Seg H2Pop
namespace H2Count
def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance
def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)
theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hn : n % 2 = 1)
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
theorem phi_odd {z k : ℕ} (hk : 3 ≤ k) :
    Φ z k = ((range ((z + 1) / 2)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold Φ
  symm
  apply card_bij (fun i _ => 2 * i + 1)
  · intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro a _ b _ h; omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact h3 2 (by omega) le_rfl (Nat.dvd_of_mod_eq_zero (by omega))
    refine ⟨n / 2, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have : 2 * (n / 2) + 1 = n := by omega
    rw [this]; exact h3
theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) (N : ℕ) (hN : S ≤ N) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) N =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2Count
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count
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
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
namespace H2Glue
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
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
open Finset
open H2Glue H2Enum H2Seg H2Count H2Demo H2Masks
namespace H2Primes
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
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
namespace H2SegT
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
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem Fc_seg {A S t k W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc k (A + t) ≡ Fc k A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsplit : Fc k (A + t) = Fc k A +
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
theorem surv_eq_of_prime_range {k Y m : ℕ} (hk : 2 ≤ k) (hkY : k ≤ Y) (hYm : Y ≤ m) (hm : m < k ^ 2) :
    Surv k m ↔ Surv Y m := by
  constructor
  · intro h
    have hp := (H2Glue.surv_prime hk (by omega) hm).mp h
    intro d hd h2 hdd
    rcases (Nat.dvd_prime hp).mp hdd with c | c <;> omega
  · exact surv_mono hkY
end H2SegT
end

section
open H2Glue H2Enum H2Masks H2Primes
namespace H2TargetOrd
noncomputable def primes (y : ℕ) : List ℕ :=
  [2,3,5,7,11,13] ++ primesE 128 14 14 177 7 ++ primesE 16384 177 177 (y+1) 14
theorem primes_ok {y : ℕ} (ha : 177 ≤ y + 1) (hb : y ≤ 31110) : PrimeList y (primes y) := by
  apply toPrimeList
  refine range_append (range_append (small_primes 14 _ (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
    (primesE_spec (by norm_num) le_rfl (by norm_num; omega) (by omega) (by norm_num; omega)) (by norm_num) ha
end H2TargetOrd
end

section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
theorem primeCount_list {y : ℕ} {l : List ℕ} (h : PrimeList y l) :
    Nat.primeCounting y = l.length := by
  have hs : Nat.primesLE y = l.toFinset := by
    ext p
    rw [Nat.mem_primesLE, List.mem_toFinset, h.mem]
    exact and_comm
  rw [← Nat.primesLE_card_eq_primeCounting, hs, List.toFinset_card_of_nodup h.nodup]
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
end H2TargetRank
end

section
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H1P2E
theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]
theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)
def Lv (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  0 < e.2.1 ∧ 2 ^ e.2.1 ≡ 1 [MOD e.2.2.2] ∧ e.1 < e.2.2.2 ∧ e.1 ≤ e.2.1 * 2 ^ e.2.2.1
instance (e : ℕ × ℕ × ℕ × ℕ) : Decidable (Lv e) := by unfold Lv; infer_instance
theorem lvl {u l N : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (he : Lv e) (hu : u < 2 ^ l) (hl : l ≤ e.1)
    (hN : l ≤ N) : classSum u e.2.1 e.2.2.1 e.2.1 % e.2.2.2 = cntBits u N := by
  obtain ⟨hg, hgM, hlt, hW⟩ := he
  have h := classSum_count (s := u) (W := e.2.2.1) hg hgM
  have hc : cntBits u (e.2.1 * 2 ^ e.2.2.1) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
def levels : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14,4,2,15), (62,6,4,63), (254,8,5,255), (1022,10,7,1023), (4094,12,9,4095),
   (16382,14,11,16383), (65534,16,13,65535), (524286,19,15,524287)]
def ecntL (u l : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ ih => Bool.rec ih (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2) (Nat.ble l e.1))
theorem ecntL_spec {u l N : ℕ} (hu : u < 2 ^ l) (hN : l ≤ N) :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, Lv e) → (∃ e ∈ L, l ≤ e.1) → ecntL u l L = cntBits u N := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e t ih =>
    intro hv hex
    show Bool.rec (motive := fun _ => ℕ) (ecntL u l t) (Nat.mod (classSum u e.2.1 e.2.2.1 e.2.1) e.2.2.2)
      (Nat.ble l e.1) = _
    cases hb : Nat.ble l e.1 with
    | true => exact lvl (hv e (by simp)) hu (Nat.ble_eq.mp hb) hN
    | false =>
      have hlt : ¬ l ≤ e.1 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      apply ih (fun e' he' => hv e' (by simp [he']))
      obtain ⟨e', he', hle⟩ := hex
      rcases List.mem_cons.mp he' with rfl | h
      · exact absurd hle hlt
      · exact ⟨e', h, hle⟩
set_option maxRecDepth 10000 in
theorem levels_ok : ∀ e ∈ levels, Lv e := by decide
noncomputable def ecnt (u l : ℕ) : ℕ := ecntL u l levels
theorem ecnt_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 524286) (hN : l ≤ N) :
    ecnt u l = cntBits u N :=
  ecntL_spec hu hN levels levels_ok ⟨(524286,19,15,524287), by simp [levels], hl⟩
theorem Fc_exact {A S t k Y : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2)) (ht : t ≤ S) :
    Fc Y (A + t) = Fc Y A + cntBits (segTab A S PL % 2 ^ t) S := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) S le_rfl
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    rcases hcase with rfl | ⟨hkY, hA, hend⟩
    · rfl
    · apply filter_congr
      intro i hi
      simp only [mem_Ico] at hi
      exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit, ← hsame, ← hc]
  rfl
end H1P2E
end

/-!
# Simultaneous prime-rank certificates inside a segmented sieve block

The segmented sieve, bit population count and Legendre identity are due to
@tushargupta-hy. The W854 certificate computes every requested strict rank
from a common sieved bitmap and a kernel-checked previous boundary.
-/

namespace W854.RankBlocks

open H2Masks H2SegT H2Pop H1P2E H2TargetRank

/-- Check all odd-prefix cutoffs and their prescribed cumulative counts. -/
noncomputable def validRows (size mask base : ℕ) (queries : List (ℕ × ℕ)) : Bool :=
  queries.all fun q => decide (q.1 ≤ size) &&
    decide (base + ecnt (mask &&& (2 ^ q.1 - 1)) q.1 = q.2)

theorem readBlock {k start size base : ℕ} {primes : List ℕ}
    (valid : PrimeList (k - 1) primes) (hk : 3 ≤ k) (small : size ≤ 524286)
    (anchor : Fc k start = base) {queries : List (ℕ × ℕ)}
    (checked : validRows size (segTab start size primes) base queries = true)
    (q : ℕ × ℕ) (present : q ∈ queries) : Fc k (start + q.1) = q.2 := by
  have both := List.all_eq_true.mp checked q present
  change (decide (q.1 ≤ size) &&
    decide (base + ecnt (segTab start size primes &&& (2 ^ q.1 - 1)) q.1 = q.2)) = true at both
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  obtain ⟨within, value⟩ := both
  rw [Nat.and_two_pow_sub_one_eq_mod,
      ecnt_spec (N := size) (Nat.mod_lt _ (Nat.two_pow_pos _)) (within.trans small) within] at value
  rw [Fc_exact (A := start) (S := size) (t := q.1) (Y := k) valid hk (Or.inl rfl) within, anchor]
  exact value

theorem strictRank {k arg r n : ℕ} (hk : 3 ≤ k) (pos : 0 < arg)
    (upper : arg - 1 < k ^ 2) (lower : k ≤ arg) (hf : Fc k (arg / 2) = r)
    (hp : Nat.primeCounting (k - 1) = n) : Nat.primeCounting' arg = r + n - 1 := by
  rw [← Nat.primeCounting_sub_one]
  exact pi_from_fc (z := arg - 1) (k := k) hk upper (by omega) (by congr 1 <;> omega)
    rfl hf hp

end W854.RankBlocks

/-!
# Verified odd-sieve rank table for the first two forward slopes

The rank block primitive is based on @tushargupta-hy's segmented sieve.
These are W854's independent strict-rank certificates for the four-slope
forward reduction by @Wrosoly.
-/

namespace W854.SmallRanks
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primesTable_eq : primesTable = primes 9700 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeList : PrimeList (9701 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePrimes : Nat.primeCounting (9701-1) = 1197 :=
  (primeCount_list primeList).trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 9701 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 9701 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 9701 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 9701 ≤ arg := by decide) (upper : arg - 1 < 9701^2 := by decide)
    (count : f + 1197 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 9701 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 9701) (by decide) pos upper lower hf basePrimes).trans count

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary0 : Fc 9701 0 = 0 := by simp [Fc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q0 : List (ℕ × ℕ) := [(143083,23735),(262144,42194)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok0 : PLift (Checked 0 0 q0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0 : Checked 0 0 q0 := certificate_ok0.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary1 : Fc 9701 262144 = 42194 := boundary boundary0 ok0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q1 : List (ℕ × ℕ) := [(80387,54242),(262144,80829)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok1 : PLift (Checked 262144 42194 q1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1 : Checked 262144 42194 q1 := certificate_ok1.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary2 : Fc 9701 524288 = 80829 := boundary boundary1 ok1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q2 : List (ℕ × ℕ) := [(62299,89795),(262144,118072)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok2 : PLift (Checked 524288 80829 q2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2 : Checked 524288 80829 q2 := certificate_ok2.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary3 : Fc 9701 786432 = 118072 := boundary boundary2 ok2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q3 : List (ℕ × ℕ) := [(17734,120537),(84579,129843),(262144,154415)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok3 : PLift (Checked 786432 118072 q3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3 : Checked 786432 118072 q3 := certificate_ok3.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary4 : Fc 9701 1048576 = 154415 := boundary boundary3 ok3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q4 : List (ℕ × ℕ) := [(142819,173925),(262144,190112)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok4 : PLift (Checked 1048576 154415 q4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok4 : Checked 1048576 154415 q4 := certificate_ok4.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary5 : Fc 9701 1310720 = 190112 := boundary boundary4 ok4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q5 : List (ℕ × ℕ) := [(233331,221508),(262144,225353)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok5 : PLift (Checked 1310720 190112 q5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok5 : Checked 1310720 190112 q5 := certificate_ok5.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary6 : Fc 9701 1572864 = 225353 := boundary boundary5 ok5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q6 : List (ℕ × ℕ) := [(262144,260182)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok6 : PLift (Checked 1572864 225353 q6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok6 : Checked 1572864 225353 q6 := certificate_ok6.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary7 : Fc 9701 1835008 = 260182 := boundary boundary6 ok6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q7 : List (ℕ × ℕ) := [(3888,260717),(89707,272090),(262144,294751)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok7 : PLift (Checked 1835008 260182 q7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok7 : Checked 1835008 260182 q7 := certificate_ok7.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary8 : Fc 9701 2097152 = 294751 := boundary boundary7 ok7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q8 : List (ℕ × ℕ) := [(232219,325050),(262144,328981)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok8 : PLift (Checked 2097152 294751 q8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok8 : Checked 2097152 294751 q8 := certificate_ok8.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary9 : Fc 9701 2359296 = 328981 := boundary boundary8 ok8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q9 : List (ℕ × ℕ) := [(262144,362999)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok9 : PLift (Checked 2359296 328981 q9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok9 : Checked 2359296 328981 q9 := certificate_ok9.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary10 : Fc 9701 2621440 = 362999 := boundary boundary9 ok9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q10 : List (ℕ × ℕ) := [(131611,380000),(262144,396710)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok10 : PLift (Checked 2621440 362999 q10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok10 : Checked 2621440 362999 q10 := certificate_ok10.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary11 : Fc 9701 2883584 = 396710 := boundary boundary10 ok10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q11 : List (ℕ × ℕ) := [(146842,415554),(262144,430306)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok11 : PLift (Checked 2883584 396710 q11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok11 : Checked 2883584 396710 q11 := certificate_ok11.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary12 : Fc 9701 3145728 = 430306 := boundary boundary11 ok11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q12 : List (ℕ × ℕ) := [(46923,436282),(262144,463685)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok12 : PLift (Checked 3145728 430306 q12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok12 : Checked 3145728 430306 q12 := certificate_ok12.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary13 : Fc 9701 3407872 = 463685 := boundary boundary12 ok12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q13 : List (ℕ × ℕ) := [(235035,493563),(262144,496981)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok13 : PLift (Checked 3407872 463685 q13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok13 : Checked 3407872 463685 q13 := certificate_ok13.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary14 : Fc 9701 3670016 = 496981 := boundary boundary13 ok13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q14 : List (ℕ × ℕ) := [(262144,530056)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok14 : PLift (Checked 3670016 496981 q14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok14 : Checked 3670016 496981 q14 := certificate_ok14.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary15 : Fc 9701 3932160 = 530056 := boundary boundary14 ok14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q15 : List (ℕ × ℕ) := [(168995,551264),(262144,562967)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok15 : PLift (Checked 3932160 530056 q15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok15 : Checked 3932160 530056 q15 := certificate_ok15.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary16 : Fc 9701 4194304 = 562967 := boundary boundary15 ok15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q16 : List (ℕ × ℕ) := [(152237,582086),(262144,595820)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok16 : PLift (Checked 4194304 562967 q16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok16 : Checked 4194304 562967 q16 := certificate_ok16.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary17 : Fc 9701 4456448 = 595820 := boundary boundary16 ok16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q17 : List (ℕ × ℕ) := [(106315,609045),(262144,628490)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok17 : PLift (Checked 4456448 595820 q17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok17 : Checked 4456448 595820 q17 := certificate_ok17.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary18 : Fc 9701 4718592 = 628490 := boundary boundary17 ok17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q18 : List (ℕ × ℕ) := [(262144,661030)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok18 : PLift (Checked 4718592 628490 q18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok18 : Checked 4718592 628490 q18 := certificate_ok18.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary19 : Fc 9701 4980736 = 661030 := boundary boundary18 ok18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q19 : List (ℕ × ℕ) := [(44275,666515),(262144,693520)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok19 : PLift (Checked 4980736 661030 q19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok19 : Checked 4980736 661030 q19 := certificate_ok19.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary20 : Fc 9701 5242880 = 693520 := boundary boundary19 ok19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q20 : List (ℕ × ℕ) := [(241891,723460),(262144,725932)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok20 : PLift (Checked 5242880 693520 q20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok20 : Checked 5242880 693520 q20 := certificate_ok20.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary21 : Fc 9701 5505024 = 725932 := boundary boundary20 ok20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q21 : List (ℕ × ℕ) := [(257039,757559),(262144,758205)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok21 : PLift (Checked 5505024 725932 q21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok21 : Checked 5505024 725932 q21 := certificate_ok21.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary22 : Fc 9701 5767168 = 758205 := boundary boundary21 ok21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q22 : List (ℕ × ℕ) := [(173163,779535),(262144,790456)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok22 : PLift (Checked 5767168 758205 q22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok22 : Checked 5767168 758205 q22 := certificate_ok22.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary23 : Fc 9701 6029312 = 790456 := boundary boundary22 ok22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q23 : List (ℕ × ℕ) := [(262144,822553)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok23 : PLift (Checked 6029312 790456 q23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok23 : Checked 6029312 790456 q23 := certificate_ok23.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary24 : Fc 9701 6291456 = 822553 := boundary boundary23 ok23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q24 : List (ℕ × ℕ) := [(97475,834544),(262144,854536)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok24 : PLift (Checked 6291456 822553 q24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok24 : Checked 6291456 822553 q24 := certificate_ok24.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary25 : Fc 9701 6553600 = 854536 := boundary boundary24 ok24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q25 : List (ℕ × ℕ) := [(262144,886446)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok25 : PLift (Checked 6553600 854536 q25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok25 : Checked 6553600 854536 q25 := certificate_ok25.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary26 : Fc 9701 6815744 = 886446 := boundary boundary25 ok25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q26 : List (ℕ × ℕ) := [(13259,888070),(262144,918356)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok26 : PLift (Checked 6815744 886446 q26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok26 : Checked 6815744 886446 q26 := certificate_ok26.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary27 : Fc 9701 7077888 = 918356 := boundary boundary26 ok26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q27 : List (ℕ × ℕ) := [(175695,939700),(179323,940137),(262144,950155)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok27 : PLift (Checked 7077888 918356 q27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok27 : Checked 7077888 918356 q27 := certificate_ok27.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary28 : Fc 9701 7340032 = 950155 := boundary boundary27 ok27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q28 : List (ℕ × ℕ) := [(262144,981833)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok28 : PLift (Checked 7340032 950155 q28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok28 : Checked 7340032 950155 q28 := certificate_ok28.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary29 : Fc 9701 7602176 = 981833 := boundary boundary28 ok28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q29 : List (ℕ × ℕ) := [(71571,990525),(262144,1013537)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok29 : PLift (Checked 7602176 981833 q29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok29 : Checked 7602176 981833 q29 := certificate_ok29.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary30 : Fc 9701 7864320 = 1013537 := boundary boundary29 ok29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q30 : List (ℕ × ℕ) := [(212531,1039158),(262144,1045128)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok30 : PLift (Checked 7864320 1013537 q30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok30 : Checked 7864320 1013537 q30 := certificate_ok30.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary31 : Fc 9701 8126464 = 1045128 := boundary boundary30 ok30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q31 : List (ℕ × ℕ) := [(262144,1076675)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok31 : PLift (Checked 8126464 1045128 q31) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok31 : Checked 8126464 1045128 q31 := certificate_ok31.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary32 : Fc 9701 8388608 = 1076675 := boundary boundary31 ok31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q32 : List (ℕ × ℕ) := [(77307,1085958),(262144,1108180)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok32 : PLift (Checked 8388608 1076675 q32) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok32 : Checked 8388608 1076675 q32 := certificate_ok32.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary33 : Fc 9701 8650752 = 1108180 := boundary boundary32 ok32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q33 : List (ℕ × ℕ) := [(151030,1126406),(189563,1130995),(262144,1139683)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok33 : PLift (Checked 8650752 1108180 q33) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok33 : Checked 8650752 1108180 q33 := certificate_ok33.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary34 : Fc 9701 8912896 = 1139683 := boundary boundary33 ok33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q34 : List (ℕ × ℕ) := [(262144,1171071)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok34 : PLift (Checked 8912896 1139683 q34) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok34 : Checked 8912896 1139683 q34 := certificate_ok34.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary35 : Fc 9701 9175040 = 1171071 := boundary boundary34 ok34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q35 : List (ℕ × ℕ) := [(25571,1174094),(262144,1202373)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok35 : PLift (Checked 9175040 1171071 q35) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok35 : Checked 9175040 1171071 q35 := certificate_ok35.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary36 : Fc 9701 9437184 = 1202373 := boundary boundary35 ok35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q36 : List (ℕ × ℕ) := [(108219,1215255),(262144,1233602)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok36 : PLift (Checked 9437184 1202373 q36) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok36 : Checked 9437184 1202373 q36 := certificate_ok36.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary37 : Fc 9701 9699328 = 1233602 := boundary boundary36 ok36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q37 : List (ℕ × ℕ) := [(175363,1254444),(262144,1264815)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok37 : PLift (Checked 9699328 1233602 q37) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok37 : Checked 9699328 1233602 q37 := certificate_ok37.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary38 : Fc 9701 9961472 = 1264815 := boundary boundary37 ok37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q38 : List (ℕ × ℕ) := [(226731,1291767),(262144,1295910)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok38 : PLift (Checked 9961472 1264815 q38) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok38 : Checked 9961472 1264815 q38 := certificate_ok38.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary39 : Fc 9701 10223616 = 1295910 := boundary boundary38 ok38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q39 : List (ℕ × ℕ) := [(165167,1315611),(262144,1327034)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok39 : PLift (Checked 10223616 1295910 q39) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok39 : Checked 10223616 1295910 q39 := certificate_ok39.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary40 : Fc 9701 10485760 = 1327034 := boundary boundary39 ok39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q40 : List (ℕ × ℕ) := [(1027,1327162),(262144,1358186)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok40 : PLift (Checked 10485760 1327034 q40) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok40 : Checked 10485760 1327034 q40 := certificate_ok40.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary41 : Fc 9701 10747904 = 1358186 := boundary boundary40 ok40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q41 : List (ℕ × ℕ) := [(22043,1360743),(262144,1389243)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok41 : PLift (Checked 10747904 1358186 q41) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok41 : Checked 10747904 1358186 q41 := certificate_ok41.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary42 : Fc 9701 11010048 = 1389243 := boundary boundary41 ok41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q42 : List (ℕ × ℕ) := [(28547,1392651),(262144,1420088)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok42 : PLift (Checked 11010048 1389243 q42) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok42 : Checked 11010048 1389243 q42 := certificate_ok42.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary43 : Fc 9701 11272192 = 1420088 := boundary boundary42 ok42

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q43 : List (ℕ × ℕ) := [(21667,1422692),(261995,1451101),(262144,1451117)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok43 : PLift (Checked 11272192 1420088 q43) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok43 : Checked 11272192 1420088 q43 := certificate_ok43.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary44 : Fc 9701 11534336 = 1451117 := boundary boundary43 ok43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q44 : List (ℕ × ℕ) := [(227123,1477861),(262144,1481977)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok44 : PLift (Checked 11534336 1451117 q44) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok44 : Checked 11534336 1451117 q44 := certificate_ok44.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary45 : Fc 9701 11796480 = 1481977 := boundary boundary44 ok44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q45 : List (ℕ × ℕ) := [(179059,1503052),(200545,1505572),(262144,1512826)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok45 : PLift (Checked 11796480 1481977 q45) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok45 : Checked 11796480 1481977 q45 := certificate_ok45.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary46 : Fc 9701 12058624 = 1512826 := boundary boundary45 ok45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q46 : List (ℕ × ℕ) := [(118443,1526817),(262144,1543682)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok46 : PLift (Checked 12058624 1512826 q46) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok46 : Checked 12058624 1512826 q46 := certificate_ok46.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary47 : Fc 9701 12320768 = 1543682 := boundary boundary46 ok46

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q47 : List (ℕ × ℕ) := [(46419,1549211),(225571,1570185),(262144,1574465)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok47 : PLift (Checked 12320768 1543682 q47) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok47 : Checked 12320768 1543682 q47 := certificate_ok47.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary48 : Fc 9701 12582912 = 1574465 := boundary boundary47 ok47

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q48 : List (ℕ × ℕ) := [(131219,1589744),(262144,1605114)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok48 : PLift (Checked 12582912 1574465 q48) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok48 : Checked 12582912 1574465 q48 := certificate_ok48.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary49 : Fc 9701 12845056 = 1605114 := boundary boundary48 ok48

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q49 : List (ℕ × ℕ) := [(25547,1608113),(172499,1625372),(262144,1635858)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok49 : PLift (Checked 12845056 1605114 q49) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok49 : Checked 12845056 1605114 q49 := certificate_ok49.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary50 : Fc 9701 13107200 = 1635858 := boundary boundary49 ok49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q50 : List (ℕ × ℕ) := [(48427,1641503),(177475,1656694),(262144,1666580)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok50 : PLift (Checked 13107200 1635858 q50) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok50 : Checked 13107200 1635858 q50 := certificate_ok50.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary51 : Fc 9701 13369344 = 1666580 := boundary boundary50 ok50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q51 : List (ℕ × ℕ) := [(36859,1670850),(150107,1684125),(242350,1694928),(256307,1696551),(262144,1697220)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok51 : PLift (Checked 13369344 1666580 q51) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok51 : Checked 13369344 1666580 q51 := certificate_ok51.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary52 : Fc 9701 13631488 = 1697220 := boundary boundary51 ok51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q52 : List (ℕ × ℕ) := [(93571,1708151),(186371,1719012),(262144,1727844)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok52 : PLift (Checked 13631488 1697220 q52) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok52 : Checked 13631488 1697220 q52 := certificate_ok52.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary53 : Fc 9701 13893632 = 1727844 := boundary boundary52 ok52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q53 : List (ℕ × ℕ) := [(11115,1729140),(92139,1738603),(167843,1747400),(238219,1755619),(262144,1758455)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok53 : PLift (Checked 13893632 1727844 q53) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok53 : Checked 13893632 1727844 q53 := certificate_ok53.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary54 : Fc 9701 14155776 = 1758455 := boundary boundary53 ok53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q54 : List (ℕ × ℕ) := [(41827,1763297),(103251,1770478),(160699,1777177),(214291,1783405),(262144,1788912)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok54 : PLift (Checked 14155776 1758455 q54) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok54 : Checked 14155776 1758455 q54 := certificate_ok54.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary55 : Fc 9701 14417920 = 1788912 := boundary boundary54 ok54

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q55 : List (ℕ × ℕ) := [(1971,1789144),(47883,1794524),(90923,1799508),(130795,1804127),(167747,1808393),(201875,1812326),(233339,1816044),(262144,1819449)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok55 : PLift (Checked 14417920 1788912 q55) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok55 : Checked 14417920 1788912 q55 := certificate_ok55.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary56 : Fc 9701 14680064 = 1819449 := boundary boundary55 ok55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q56 : List (ℕ × ℕ) := [(939,1819561),(29075,1822790),(54907,1825743),(78531,1828497),(100563,1831061),(121075,1833460),(140267,1835681),(158035,1837763),(174691,1839711),(190275,1841563),(205091,1843212),(218283,1844733),(230451,1846134),(241659,1847440),(252107,1848699),(262144,1849884)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok56 : PLift (Checked 14680064 1819449 q56) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok56 : Checked 14680064 1819449 q56 := certificate_ok56.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary57 : Fc 9701 14942208 = 1849884 := boundary boundary56 ok56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q57 : List (ℕ × ℕ) := [(35,1849887),(9539,1851005),(18483,1852038),(26747,1853012),(34539,1853955),(42083,1854816),(48971,1855614),(55355,1856377),(61459,1857097),(67219,1857786),(72731,1858424),(77835,1859015),(82563,1859568),(86987,1860075),(91043,1860554),(94875,1860998),(98427,1861426),(101851,1861849),(105235,1862237),(108339,1862587),(111139,1862900),(113643,1863188),(115947,1863441),(117971,1863695),(120003,1863916),(121771,1864132),(123499,1864344),(125195,1864547),(126819,1864736),(128331,1864903),(129667,1865078),(131067,1865248),(132427,1865413),(133747,1865557),(134899,1865686),(135931,1865802),(136859,1865921),(137811,1866024),(138635,1866110),(139323,1866186),(139931,1866253),(140467,1866309),(140915,1866357),(141299,1866404),(141675,1866449),(142035,1866488),(142347,1866515),(142563,1866547),(142819,1866580),(143083,1866611),(143331,1866638),(143547,1866665),(143763,1866690),(143963,1866718),(144187,1866748),(144427,1866765),(144563,1866780),(144683,1866798),(144827,1866818),(144987,1866837),(145139,1866856),(145291,1866870),(145403,1866883),(145507,1866895),(145603,1866903),(145667,1866911),(145731,1866919),(145795,1866928),(145867,1866939),(145955,1866946),(146011,1866956),(146091,1866968),(146187,1866980),(146283,1866987),(146339,1866994),(146395,1866999),(146435,1867005),(146483,1867009),(146515,1867013),(146547,1867021),(146611,1867031),(146691,1867040),(146763,1867048),(146827,1867056),(146891,1867059),(146915,1867061),(146931,1867063),(146947,1867065),(146963,1867067),(146979,1867069),(146995,1867071),(147011,1867074),(147035,1867079),(147075,1867084),(147115,1867089),(147155,1867095),(147203,1867102),(147259,1867108),(147307,1867112),(147339,1867114),(147355,1867116),(147371,1867119),(147395,1867122),(147419,1867123),(147427,1867124),(147435,1867125),(262144,1880524)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok57 : PLift (Checked 14942208 1849884 q57) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok57 : Checked 14942208 1849884 q57 := certificate_ok57.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary58 : Fc 9701 15204352 = 1880524 := boundary boundary57 ok57

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q58 : List (ℕ × ℕ) := [(16868,1882394),(262144,1910958)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok58 : PLift (Checked 15204352 1880524 q58) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok58 : Checked 15204352 1880524 q58 := certificate_ok58.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary59 : Fc 9701 15466496 = 1910958 := boundary boundary58 ok58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q59 : List (ℕ × ℕ) := [(262144,1941188)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok59 : PLift (Checked 15466496 1910958 q59) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok59 : Checked 15466496 1910958 q59 := certificate_ok59.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary60 : Fc 9701 15728640 = 1941188 := boundary boundary59 ok59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q60 : List (ℕ × ℕ) := [(262144,1971545)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok60 : PLift (Checked 15728640 1941188 q60) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok60 : Checked 15728640 1941188 q60 := certificate_ok60.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary61 : Fc 9701 15990784 = 1971545 := boundary boundary60 ok60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q61 : List (ℕ × ℕ) := [(262144,2001895)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok61 : PLift (Checked 15990784 1971545 q61) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok61 : Checked 15990784 1971545 q61 := certificate_ok61.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary62 : Fc 9701 16252928 = 2001895 := boundary boundary61 ok61

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q62 : List (ℕ × ℕ) := [(262144,2032203)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok62 : PLift (Checked 16252928 2001895 q62) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok62 : Checked 16252928 2001895 q62 := certificate_ok62.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary63 : Fc 9701 16515072 = 2032203 := boundary boundary62 ok62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q63 : List (ℕ × ℕ) := [(262144,2062493)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok63 : PLift (Checked 16515072 2032203 q63) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok63 : Checked 16515072 2032203 q63 := certificate_ok63.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary64 : Fc 9701 16777216 = 2062493 := boundary boundary63 ok63

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q64 : List (ℕ × ℕ) := [(37465,2066793),(262144,2092666)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok64 : PLift (Checked 16777216 2062493 q64) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok64 : Checked 16777216 2062493 q64 := certificate_ok64.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary65 : Fc 9701 17039360 = 2092666 := boundary boundary64 ok64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q65 : List (ℕ × ℕ) := [(262144,2122776)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok65 : PLift (Checked 17039360 2092666 q65) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok65 : Checked 17039360 2092666 q65 := certificate_ok65.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary66 : Fc 9701 17301504 = 2122776 := boundary boundary65 ok65

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q66 : List (ℕ × ℕ) := [(262144,2152856)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok66 : PLift (Checked 17301504 2122776 q66) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok66 : Checked 17301504 2122776 q66 := certificate_ok66.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary67 : Fc 9701 17563648 = 2152856 := boundary boundary66 ok66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q67 : List (ℕ × ℕ) := [(262144,2183059)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok67 : PLift (Checked 17563648 2152856 q67) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok67 : Checked 17563648 2152856 q67 := certificate_ok67.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary68 : Fc 9701 17825792 = 2183059 := boundary boundary67 ok67

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q68 : List (ℕ × ℕ) := [(262144,2213159)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok68 : PLift (Checked 17825792 2183059 q68) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok68 : Checked 17825792 2183059 q68 := certificate_ok68.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary69 : Fc 9701 18087936 = 2213159 := boundary boundary68 ok68

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q69 : List (ℕ × ℕ) := [(262144,2243285)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok69 : PLift (Checked 18087936 2213159 q69) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok69 : Checked 18087936 2213159 q69 := certificate_ok69.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary70 : Fc 9701 18350080 = 2243285 := boundary boundary69 ok69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q70 : List (ℕ × ℕ) := [(31992,2246960),(262144,2273387)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok70 : PLift (Checked 18350080 2243285 q70) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok70 : Checked 18350080 2243285 q70 := certificate_ok70.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary71 : Fc 9701 18612224 = 2273387 := boundary boundary70 ok70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q71 : List (ℕ × ℕ) := [(262144,2303459)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok71 : PLift (Checked 18612224 2273387 q71) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok71 : Checked 18612224 2273387 q71 := certificate_ok71.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary72 : Fc 9701 18874368 = 2303459 := boundary boundary71 ok71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q72 : List (ℕ × ℕ) := [(262144,2333522)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok72 : PLift (Checked 18874368 2303459 q72) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok72 : Checked 18874368 2303459 q72 := certificate_ok72.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary73 : Fc 9701 19136512 = 2333522 := boundary boundary72 ok72

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q73 : List (ℕ × ℕ) := [(262144,2363593)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok73 : PLift (Checked 19136512 2333522 q73) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok73 : Checked 19136512 2333522 q73 := certificate_ok73.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary74 : Fc 9701 19398656 = 2363593 := boundary boundary73 ok73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q74 : List (ℕ × ℕ) := [(262144,2393694)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok74 : PLift (Checked 19398656 2363593 q74) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok74 : Checked 19398656 2363593 q74 := certificate_ok74.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary75 : Fc 9701 19660800 = 2393694 := boundary boundary74 ok74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q75 : List (ℕ × ℕ) := [(252692,2422626),(262144,2423711)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok75 : PLift (Checked 19660800 2393694 q75) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok75 : Checked 19660800 2393694 q75 := certificate_ok75.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary76 : Fc 9701 19922944 = 2423711 := boundary boundary75 ok75

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q76 : List (ℕ × ℕ) := [(262144,2453662)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok76 : PLift (Checked 19922944 2423711 q76) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok76 : Checked 19922944 2423711 q76 := certificate_ok76.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary77 : Fc 9701 20185088 = 2453662 := boundary boundary76 ok76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q77 : List (ℕ × ℕ) := [(262144,2483579)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok77 : PLift (Checked 20185088 2453662 q77) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok77 : Checked 20185088 2453662 q77 := certificate_ok77.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary78 : Fc 9701 20447232 = 2483579 := boundary boundary77 ok77

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q78 : List (ℕ × ℕ) := [(262144,2513398)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok78 : PLift (Checked 20447232 2483579 q78) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok78 : Checked 20447232 2483579 q78 := certificate_ok78.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary79 : Fc 9701 20709376 = 2513398 := boundary boundary78 ok78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q79 : List (ℕ × ℕ) := [(262144,2543205)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok79 : PLift (Checked 20709376 2513398 q79) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok79 : Checked 20709376 2513398 q79 := certificate_ok79.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary80 : Fc 9701 20971520 = 2543205 := boundary boundary79 ok79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q80 : List (ℕ × ℕ) := [(262144,2573101)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok80 : PLift (Checked 20971520 2543205 q80) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok80 : Checked 20971520 2543205 q80 := certificate_ok80.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary81 : Fc 9701 21233664 = 2573101 := boundary boundary80 ok80

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q81 : List (ℕ × ℕ) := [(172989,2592813),(262144,2602857)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok81 : PLift (Checked 21233664 2573101 q81) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok81 : Checked 21233664 2573101 q81 := certificate_ok81.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary82 : Fc 9701 21495808 = 2602857 := boundary boundary81 ok81

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q82 : List (ℕ × ℕ) := [(262144,2632709)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok82 : PLift (Checked 21495808 2602857 q82) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok82 : Checked 21495808 2602857 q82 := certificate_ok82.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary83 : Fc 9701 21757952 = 2632709 := boundary boundary82 ok82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q83 : List (ℕ × ℕ) := [(262144,2662459)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok83 : PLift (Checked 21757952 2632709 q83) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok83 : Checked 21757952 2632709 q83 := certificate_ok83.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary84 : Fc 9701 22020096 = 2662459 := boundary boundary83 ok83

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q84 : List (ℕ × ℕ) := [(262144,2692197)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok84 : PLift (Checked 22020096 2662459 q84) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok84 : Checked 22020096 2662459 q84 := certificate_ok84.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary85 : Fc 9701 22282240 = 2692197 := boundary boundary84 ok84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q85 : List (ℕ × ℕ) := [(262144,2722066)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok85 : PLift (Checked 22282240 2692197 q85) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok85 : Checked 22282240 2692197 q85 := certificate_ok85.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary86 : Fc 9701 22544384 = 2722066 := boundary boundary85 ok85

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q86 : List (ℕ × ℕ) := [(262144,2751928)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok86 : PLift (Checked 22544384 2722066 q86) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok86 : Checked 22544384 2722066 q86 := certificate_ok86.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary87 : Fc 9701 22806528 = 2751928 := boundary boundary86 ok86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q87 : List (ℕ × ℕ) := [(46714,2757213),(262144,2781609)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok87 : PLift (Checked 22806528 2751928 q87) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok87 : Checked 22806528 2751928 q87 := certificate_ok87.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary88 : Fc 9701 23068672 = 2781609 := boundary boundary87 ok87

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q88 : List (ℕ × ℕ) := [(262144,2811313)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok88 : PLift (Checked 23068672 2781609 q88) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok88 : Checked 23068672 2781609 q88 := certificate_ok88.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary89 : Fc 9701 23330816 = 2811313 := boundary boundary88 ok88

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q89 : List (ℕ × ℕ) := [(262144,2840995)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok89 : PLift (Checked 23330816 2811313 q89) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok89 : Checked 23330816 2811313 q89 := certificate_ok89.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary90 : Fc 9701 23592960 = 2840995 := boundary boundary89 ok89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q90 : List (ℕ × ℕ) := [(262144,2870574)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok90 : PLift (Checked 23592960 2840995 q90) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok90 : Checked 23592960 2840995 q90 := certificate_ok90.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary91 : Fc 9701 23855104 = 2870574 := boundary boundary90 ok90

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q91 : List (ℕ × ℕ) := [(262144,2900111)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok91 : PLift (Checked 23855104 2870574 q91) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok91 : Checked 23855104 2870574 q91 := certificate_ok91.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary92 : Fc 9701 24117248 = 2900111 := boundary boundary91 ok91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q92 : List (ℕ × ℕ) := [(133394,2915220),(262144,2929687)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok92 : PLift (Checked 24117248 2900111 q92) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok92 : Checked 24117248 2900111 q92 := certificate_ok92.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary93 : Fc 9701 24379392 = 2929687 := boundary boundary92 ok92

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q93 : List (ℕ × ℕ) := [(262144,2959342)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok93 : PLift (Checked 24379392 2929687 q93) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok93 : Checked 24379392 2929687 q93 := certificate_ok93.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary94 : Fc 9701 24641536 = 2959342 := boundary boundary93 ok93

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q94 : List (ℕ × ℕ) := [(262144,2989039)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok94 : PLift (Checked 24641536 2959342 q94) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok94 : Checked 24641536 2959342 q94 := certificate_ok94.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary95 : Fc 9701 24903680 = 2989039 := boundary boundary94 ok94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q95 : List (ℕ × ℕ) := [(262144,3018619)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok95 : PLift (Checked 24903680 2989039 q95) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok95 : Checked 24903680 2989039 q95 := certificate_ok95.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary96 : Fc 9701 25165824 = 3018619 := boundary boundary95 ok95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q96 : List (ℕ × ℕ) := [(262144,3048229)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok96 : PLift (Checked 25165824 3018619 q96) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok96 : Checked 25165824 3018619 q96 := certificate_ok96.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary97 : Fc 9701 25427968 = 3048229 := boundary boundary96 ok96

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q97 : List (ℕ × ℕ) := [(165734,3066812),(262144,3077706)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok97 : PLift (Checked 25427968 3048229 q97) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok97 : Checked 25427968 3048229 q97 := certificate_ok97.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary98 : Fc 9701 25690112 = 3077706 := boundary boundary97 ok97

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q98 : List (ℕ × ℕ) := [(262144,3107274)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok98 : PLift (Checked 25690112 3077706 q98) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok98 : Checked 25690112 3077706 q98 := certificate_ok98.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary99 : Fc 9701 25952256 = 3107274 := boundary boundary98 ok98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q99 : List (ℕ × ℕ) := [(262144,3136716)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok99 : PLift (Checked 25952256 3107274 q99) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok99 : Checked 25952256 3107274 q99 := certificate_ok99.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary100 : Fc 9701 26214400 = 3136716 := boundary boundary99 ok99

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q100 : List (ℕ × ℕ) := [(262144,3166215)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok100 : PLift (Checked 26214400 3136716 q100) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok100 : Checked 26214400 3136716 q100 := certificate_ok100.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary101 : Fc 9701 26476544 = 3166215 := boundary boundary100 ok100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q101 : List (ℕ × ℕ) := [(262144,3195681)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok101 : PLift (Checked 26476544 3166215 q101) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok101 : Checked 26476544 3166215 q101 := certificate_ok101.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary102 : Fc 9701 26738688 = 3195681 := boundary boundary101 ok101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q102 : List (ℕ × ℕ) := [(143546,3211765),(262144,3225093)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok102 : PLift (Checked 26738688 3195681 q102) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok102 : Checked 26738688 3195681 q102 := certificate_ok102.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary103 : Fc 9701 27000832 = 3225093 := boundary boundary102 ok102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q103 : List (ℕ × ℕ) := [(262144,3254406)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok103 : PLift (Checked 27000832 3225093 q103) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok103 : Checked 27000832 3225093 q103 := certificate_ok103.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary104 : Fc 9701 27262976 = 3254406 := boundary boundary103 ok103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q104 : List (ℕ × ℕ) := [(262144,3283835)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok104 : PLift (Checked 27262976 3254406 q104) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok104 : Checked 27262976 3254406 q104 := certificate_ok104.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary105 : Fc 9701 27525120 = 3283835 := boundary boundary104 ok104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q105 : List (ℕ × ℕ) := [(262144,3313211)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok105 : PLift (Checked 27525120 3283835 q105) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok105 : Checked 27525120 3283835 q105 := certificate_ok105.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary106 : Fc 9701 27787264 = 3313211 := boundary boundary105 ok105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q106 : List (ℕ × ℕ) := [(262144,3342689)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok106 : PLift (Checked 27787264 3313211 q106) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok106 : Checked 27787264 3313211 q106 := certificate_ok106.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary107 : Fc 9701 28049408 = 3342689 := boundary boundary106 ok106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q107 : List (ℕ × ℕ) := [(64926,3350048),(262144,3372047)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok107 : PLift (Checked 28049408 3342689 q107) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok107 : Checked 28049408 3342689 q107 := certificate_ok107.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary108 : Fc 9701 28311552 = 3372047 := boundary boundary107 ok107

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q108 : List (ℕ × ℕ) := [(262144,3401508)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok108 : PLift (Checked 28311552 3372047 q108) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok108 : Checked 28311552 3372047 q108 := certificate_ok108.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary109 : Fc 9701 28573696 = 3401508 := boundary boundary108 ok108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q109 : List (ℕ × ℕ) := [(262144,3430883)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok109 : PLift (Checked 28573696 3401508 q109) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok109 : Checked 28573696 3401508 q109 := certificate_ok109.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary110 : Fc 9701 28835840 = 3430883 := boundary boundary109 ok109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q110 : List (ℕ × ℕ) := [(262144,3460107)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok110 : PLift (Checked 28835840 3430883 q110) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok110 : Checked 28835840 3430883 q110 := certificate_ok110.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary111 : Fc 9701 29097984 = 3460107 := boundary boundary110 ok110

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q111 : List (ℕ × ℕ) := [(191756,3481591),(262144,3489458)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok111 : PLift (Checked 29097984 3460107 q111) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok111 : Checked 29097984 3460107 q111 := certificate_ok111.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary112 : Fc 9701 29360128 = 3489458 := boundary boundary111 ok111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q112 : List (ℕ × ℕ) := [(262144,3518720)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok112 : PLift (Checked 29360128 3489458 q112) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok112 : Checked 29360128 3489458 q112 := certificate_ok112.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary113 : Fc 9701 29622272 = 3518720 := boundary boundary112 ok112

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q113 : List (ℕ × ℕ) := [(262144,3547991)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok113 : PLift (Checked 29622272 3518720 q113) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok113 : Checked 29622272 3518720 q113 := certificate_ok113.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary114 : Fc 9701 29884416 = 3547991 := boundary boundary113 ok113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q114 : List (ℕ × ℕ) := [(262144,3577240)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok114 : PLift (Checked 29884416 3547991 q114) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok114 : Checked 29884416 3547991 q114 := certificate_ok114.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary115 : Fc 9701 30146560 = 3577240 := boundary boundary114 ok114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q115 : List (ℕ × ℕ) := [(261295,3606501),(262144,3606595)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok115 : PLift (Checked 30146560 3577240 q115) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok115 : Checked 30146560 3577240 q115 := certificate_ok115.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary116 : Fc 9701 30408704 = 3606595 := boundary boundary115 ok115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q116 : List (ℕ × ℕ) := [(262144,3635744)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok116 : PLift (Checked 30408704 3606595 q116) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok116 : Checked 30408704 3606595 q116 := certificate_ok116.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary117 : Fc 9701 30670848 = 3635744 := boundary boundary116 ok116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q117 : List (ℕ × ℕ) := [(262144,3664937)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok117 : PLift (Checked 30670848 3635744 q117) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok117 : Checked 30670848 3635744 q117 := certificate_ok117.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary118 : Fc 9701 30932992 = 3664937 := boundary boundary117 ok117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q118 : List (ℕ × ℕ) := [(262144,3694200)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok118 : PLift (Checked 30932992 3664937 q118) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok118 : Checked 30932992 3664937 q118 := certificate_ok118.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary119 : Fc 9701 31195136 = 3694200 := boundary boundary118 ok118

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q119 : List (ℕ × ℕ) := [(262144,3723382)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok119 : PLift (Checked 31195136 3694200 q119) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok119 : Checked 31195136 3694200 q119 := certificate_ok119.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary120 : Fc 9701 31457280 = 3723382 := boundary boundary119 ok119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q120 : List (ℕ × ℕ) := [(12310,3724737),(262144,3752560)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok120 : PLift (Checked 31457280 3723382 q120) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok120 : Checked 31457280 3723382 q120 := certificate_ok120.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary121 : Fc 9701 31719424 = 3752560 := boundary boundary120 ok120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q121 : List (ℕ × ℕ) := [(262144,3781844)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok121 : PLift (Checked 31719424 3752560 q121) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok121 : Checked 31719424 3752560 q121 := certificate_ok121.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary122 : Fc 9701 31981568 = 3781844 := boundary boundary121 ok121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q122 : List (ℕ × ℕ) := [(262144,3810982)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok122 : PLift (Checked 31981568 3781844 q122) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok122 : Checked 31981568 3781844 q122 := certificate_ok122.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary123 : Fc 9701 32243712 = 3810982 := boundary boundary122 ok122

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q123 : List (ℕ × ℕ) := [(230884,3836536),(262144,3839999)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok123 : PLift (Checked 32243712 3810982 q123) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok123 : Checked 32243712 3810982 q123 := certificate_ok123.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary124 : Fc 9701 32505856 = 3839999 := boundary boundary123 ok123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q124 : List (ℕ × ℕ) := [(262144,3869170)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok124 : PLift (Checked 32505856 3839999 q124) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok124 : Checked 32505856 3839999 q124 := certificate_ok124.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary125 : Fc 9701 32768000 = 3869170 := boundary boundary124 ok124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q125 : List (ℕ × ℕ) := [(262144,3898313)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok125 : PLift (Checked 32768000 3869170 q125) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok125 : Checked 32768000 3869170 q125 := certificate_ok125.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary126 : Fc 9701 33030144 = 3898313 := boundary boundary125 ok125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q126 : List (ℕ × ℕ) := [(262144,3927502)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok126 : PLift (Checked 33030144 3898313 q126) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok126 : Checked 33030144 3898313 q126 := certificate_ok126.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary127 : Fc 9701 33292288 = 3927502 := boundary boundary126 ok126

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q127 : List (ℕ × ℕ) := [(132600,3942216),(262144,3956613)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok127 : PLift (Checked 33292288 3927502 q127) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok127 : Checked 33292288 3927502 q127 := certificate_ok127.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary128 : Fc 9701 33554432 = 3956613 := boundary boundary127 ok127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q128 : List (ℕ × ℕ) := [(262144,3985746)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok128 : PLift (Checked 33554432 3956613 q128) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok128 : Checked 33554432 3956613 q128 := certificate_ok128.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary129 : Fc 9701 33816576 = 3985746 := boundary boundary128 ok128

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q129 : List (ℕ × ℕ) := [(262144,4014847)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok129 : PLift (Checked 33816576 3985746 q129) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok129 : Checked 33816576 3985746 q129 := certificate_ok129.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary130 : Fc 9701 34078720 = 4014847 := boundary boundary129 ok129

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q130 : List (ℕ × ℕ) := [(244448,4041893),(262144,4043865)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok130 : PLift (Checked 34078720 4014847 q130) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok130 : Checked 34078720 4014847 q130 := certificate_ok130.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary131 : Fc 9701 34340864 = 4043865 := boundary boundary130 ok130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q131 : List (ℕ × ℕ) := [(262144,4072847)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok131 : PLift (Checked 34340864 4043865 q131) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok131 : Checked 34340864 4043865 q131 := certificate_ok131.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary132 : Fc 9701 34603008 = 4072847 := boundary boundary131 ok131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q132 : List (ℕ × ℕ) := [(262144,4102006)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok132 : PLift (Checked 34603008 4072847 q132) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok132 : Checked 34603008 4072847 q132 := certificate_ok132.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary133 : Fc 9701 34865152 = 4102006 := boundary boundary132 ok132

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q133 : List (ℕ × ℕ) := [(262144,4130962)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok133 : PLift (Checked 34865152 4102006 q133) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok133 : Checked 34865152 4102006 q133 := certificate_ok133.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary134 : Fc 9701 35127296 = 4130962 := boundary boundary133 ok133

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q134 : List (ℕ × ℕ) := [(43126,4135745),(262144,4159952)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok134 : PLift (Checked 35127296 4130962 q134) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok134 : Checked 35127296 4130962 q134 := certificate_ok134.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary135 : Fc 9701 35389440 = 4159952 := boundary boundary134 ok134

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q135 : List (ℕ × ℕ) := [(262144,4188955)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok135 : PLift (Checked 35389440 4159952 q135) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok135 : Checked 35389440 4159952 q135 := certificate_ok135.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary136 : Fc 9701 35651584 = 4188955 := boundary boundary135 ok135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q136 : List (ℕ × ℕ) := [(262144,4217953)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok136 : PLift (Checked 35651584 4188955 q136) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok136 : Checked 35651584 4188955 q136 := certificate_ok136.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary137 : Fc 9701 35913728 = 4217953 := boundary boundary136 ok136

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q137 : List (ℕ × ℕ) := [(54436,4223999),(262144,4247073)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok137 : PLift (Checked 35913728 4217953 q137) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok137 : Checked 35913728 4217953 q137 := certificate_ok137.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary138 : Fc 9701 36175872 = 4247073 := boundary boundary137 ok137

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q138 : List (ℕ × ℕ) := [(262144,4275990)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok138 : PLift (Checked 36175872 4247073 q138) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok138 : Checked 36175872 4247073 q138 := certificate_ok138.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary139 : Fc 9701 36438016 = 4275990 := boundary boundary138 ok138

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q139 : List (ℕ × ℕ) := [(262144,4304943)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok139 : PLift (Checked 36438016 4275990 q139) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok139 : Checked 36438016 4275990 q139 := certificate_ok139.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary140 : Fc 9701 36700160 = 4304943 := boundary boundary139 ok139

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q140 : List (ℕ × ℕ) := [(18163,4306907),(262144,4333915)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok140 : PLift (Checked 36700160 4304943 q140) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok140 : Checked 36700160 4304943 q140 := certificate_ok140.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary141 : Fc 9701 36962304 = 4333915 := boundary boundary140 ok140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q141 : List (ℕ × ℕ) := [(262144,4362748)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok141 : PLift (Checked 36962304 4333915 q141) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok141 : Checked 36962304 4333915 q141 := certificate_ok141.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary142 : Fc 9701 37224448 = 4362748 := boundary boundary141 ok141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q142 : List (ℕ × ℕ) := [(198593,4384628),(262144,4391644)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok142 : PLift (Checked 37224448 4362748 q142) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok142 : Checked 37224448 4362748 q142 := certificate_ok142.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary143 : Fc 9701 37486592 = 4391644 := boundary boundary142 ok142

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q143 : List (ℕ × ℕ) := [(262144,4420622)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok143 : PLift (Checked 37486592 4391644 q143) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok143 : Checked 37486592 4391644 q143 := certificate_ok143.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary144 : Fc 9701 37748736 = 4420622 := boundary boundary143 ok143

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q144 : List (ℕ × ℕ) := [(262144,4449626)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok144 : PLift (Checked 37748736 4420622 q144) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok144 : Checked 37748736 4420622 q144 := certificate_ok144.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary145 : Fc 9701 38010880 = 4449626 := boundary boundary144 ok144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q145 : List (ℕ × ℕ) := [(72790,4457614),(262144,4478384)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok145 : PLift (Checked 38010880 4449626 q145) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok145 : Checked 38010880 4449626 q145 := certificate_ok145.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary146 : Fc 9701 38273024 = 4478384 := boundary boundary145 ok145

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q146 : List (ℕ × ℕ) := [(262144,4507209)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok146 : PLift (Checked 38273024 4478384 q146) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok146 : Checked 38273024 4478384 q146 := certificate_ok146.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary147 : Fc 9701 38535168 = 4507209 := boundary boundary146 ok146

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q147 : List (ℕ × ℕ) := [(168883,4525817),(262144,4536080)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok147 : PLift (Checked 38535168 4507209 q147) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok147 : Checked 38535168 4507209 q147 := certificate_ok147.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary148 : Fc 9701 38797312 = 4536080 := boundary boundary147 ok147

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q148 : List (ℕ × ℕ) := [(262144,4564911)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok148 : PLift (Checked 38797312 4536080 q148) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok148 : Checked 38797312 4536080 q148 := certificate_ok148.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary149 : Fc 9701 39059456 = 4564911 := boundary boundary148 ok148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q149 : List (ℕ × ℕ) := [(224320,4589491),(262144,4593637)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok149 : PLift (Checked 39059456 4564911 q149) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok149 : Checked 39059456 4564911 q149 := certificate_ok149.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary150 : Fc 9701 39321600 = 4593637 := boundary boundary149 ok149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q150 : List (ℕ × ℕ) := [(262144,4622489)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok150 : PLift (Checked 39321600 4593637 q150) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok150 : Checked 39321600 4593637 q150 := certificate_ok150.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary151 : Fc 9701 39583744 = 4622489 := boundary boundary150 ok150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q151 : List (ℕ × ℕ) := [(241261,4649023),(262144,4651292)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok151 : PLift (Checked 39583744 4622489 q151) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok151 : Checked 39583744 4622489 q151 := certificate_ok151.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary152 : Fc 9701 39845888 = 4651292 := boundary boundary151 ok151

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q152 : List (ℕ × ℕ) := [(262144,4679998)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok152 : PLift (Checked 39845888 4651292 q152) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok152 : Checked 39845888 4651292 q152 := certificate_ok152.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary153 : Fc 9701 40108032 = 4679998 := boundary boundary152 ok152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q153 : List (ℕ × ℕ) := [(222995,4704583),(262144,4708865)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok153 : PLift (Checked 40108032 4679998 q153) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok153 : Checked 40108032 4679998 q153 := certificate_ok153.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary154 : Fc 9701 40370176 = 4708865 := boundary boundary153 ok153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q154 : List (ℕ × ℕ) := [(262144,4737882)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok154 : PLift (Checked 40370176 4708865 q154) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok154 : Checked 40370176 4708865 q154 := certificate_ok154.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary155 : Fc 9701 40632320 = 4737882 := boundary boundary154 ok154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q155 : List (ℕ × ℕ) := [(170967,4756613),(262144,4766608)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok155 : PLift (Checked 40632320 4737882 q155) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok155 : Checked 40632320 4737882 q155 := certificate_ok155.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary156 : Fc 9701 40894464 = 4766608 := boundary boundary155 ok155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q156 : List (ℕ × ℕ) := [(262144,4795329)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok156 : PLift (Checked 40894464 4766608 q156) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok156 : Checked 40894464 4766608 q156 := certificate_ok156.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary157 : Fc 9701 41156608 = 4795329 := boundary boundary156 ok156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q157 : List (ℕ × ℕ) := [(88934,4805105),(262144,4824182)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok157 : PLift (Checked 41156608 4795329 q157) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok157 : Checked 41156608 4795329 q157 := certificate_ok157.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary158 : Fc 9701 41418752 = 4824182 := boundary boundary157 ok157

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q158 : List (ℕ × ℕ) := [(238972,4850296),(262144,4852834)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok158 : PLift (Checked 41418752 4824182 q158) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok158 : Checked 41418752 4824182 q158 := certificate_ok158.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary159 : Fc 9701 41680896 = 4852834 := boundary boundary158 ok158

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q159 : List (ℕ × ℕ) := [(262144,4881610)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok159 : PLift (Checked 41680896 4852834 q159) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok159 : Checked 41680896 4852834 q159 := certificate_ok159.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary160 : Fc 9701 41943040 = 4881610 := boundary boundary159 ok159

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q160 : List (ℕ × ℕ) := [(98808,4892452),(262144,4910273)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok160 : PLift (Checked 41943040 4881610 q160) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok160 : Checked 41943040 4881610 q160 := certificate_ok160.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary161 : Fc 9701 42205184 = 4910273 := boundary boundary160 ok160

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q161 : List (ℕ × ℕ) := [(194990,4931650),(262144,4938919)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok161 : PLift (Checked 42205184 4910273 q161) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok161 : Checked 42205184 4910273 q161 := certificate_ok161.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary162 : Fc 9701 42467328 = 4938919 := boundary boundary161 ok161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q162 : List (ℕ × ℕ) := [(262144,4967667)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok162 : PLift (Checked 42467328 4938919 q162) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok162 : Checked 42467328 4938919 q162 := certificate_ok162.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary163 : Fc 9701 42729472 = 4967667 := boundary boundary162 ok162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q163 : List (ℕ × ℕ) := [(3885,4968098),(262144,4996368)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok163 : PLift (Checked 42729472 4967667 q163) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok163 : Checked 42729472 4967667 q163 := certificate_ok163.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary164 : Fc 9701 42991616 = 4996368 := boundary boundary163 ok163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q164 : List (ℕ × ℕ) := [(51549,5002061),(262144,5025047)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok164 : PLift (Checked 42991616 4996368 q164) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok164 : Checked 42991616 4996368 q164 := certificate_ok164.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary165 : Fc 9701 43253760 = 5025047 := boundary boundary164 ok164

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q165 : List (ℕ × ℕ) := [(78090,5033605),(262144,5053764)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok165 : PLift (Checked 43253760 5025047 q165) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok165 : Checked 43253760 5025047 q165 := certificate_ok165.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary166 : Fc 9701 43515904 = 5053764 := boundary boundary165 ok165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q166 : List (ℕ × ℕ) := [(84070,5062922),(262144,5082373)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok166 : PLift (Checked 43515904 5053764 q166) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok166 : Checked 43515904 5053764 q166 := certificate_ok166.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary167 : Fc 9701 43778048 = 5082373 := boundary boundary166 ok166

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q167 : List (ℕ × ℕ) := [(71121,5090121),(262144,5111082)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok167 : PLift (Checked 43778048 5082373 q167) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok167 : Checked 43778048 5082373 q167 := certificate_ok167.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary168 : Fc 9701 44040192 = 5111082 := boundary boundary167 ok167

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q168 : List (ℕ × ℕ) := [(40168,5115441),(255388,5138906),(262144,5139662)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok168 : PLift (Checked 44040192 5111082 q168) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok168 : Checked 44040192 5111082 q168 := certificate_ok168.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary169 : Fc 9701 44302336 = 5139662 := boundary boundary168 ok168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q169 : List (ℕ × ℕ) := [(192697,5160826),(262144,5168389)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok169 : PLift (Checked 44302336 5139662 q169) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok169 : Checked 44302336 5139662 q169 := certificate_ok169.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary170 : Fc 9701 44564480 = 5168389 := boundary boundary169 ok169

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q170 : List (ℕ × ℕ) := [(116873,5181187),(262144,5196936)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok170 : PLift (Checked 44564480 5168389 q170) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok170 : Checked 44564480 5168389 q170 := certificate_ok170.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary171 : Fc 9701 44826624 = 5196936 := boundary boundary170 ok170

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q171 : List (ℕ × ℕ) := [(27797,5199936),(187164,5217295),(262144,5225540)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok171 : PLift (Checked 44826624 5196936 q171) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok171 : Checked 44826624 5196936 q171 := certificate_ok171.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary172 : Fc 9701 45088768 = 5225540 := boundary boundary171 ok171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q172 : List (ℕ × ℕ) := [(72571,5233495),(210271,5248523),(262144,5254175)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok172 : PLift (Checked 45088768 5225540 q172) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok172 : Checked 45088768 5225540 q172 := certificate_ok172.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary173 : Fc 9701 45350912 = 5254175 := boundary boundary172 ok172

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q173 : List (ℕ × ℕ) := [(75865,5262453),(194270,5275396),(262144,5282840)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok173 : PLift (Checked 45350912 5254175 q173) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok173 : Checked 45350912 5254175 q173 := certificate_ok173.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary174 : Fc 9701 45613056 = 5282840 := boundary boundary173 ok173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q174 : List (ℕ × ℕ) := [(42142,5287508),(145094,5298657),(239860,5309049),(262144,5311485)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok174 : PLift (Checked 45613056 5282840 q174) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok174 : Checked 45613056 5282840 q174 := certificate_ok174.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary175 : Fc 9701 45875200 = 5311485 := boundary boundary174 ok174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q175 : List (ℕ × ℕ) := [(66048,5318603),(147257,5327474),(222661,5335709),(262144,5340000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok175 : PLift (Checked 45875200 5311485 q175) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok175 : Checked 45875200 5311485 q175 := certificate_ok175.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary176 : Fc 9701 46137344 = 5340000 := boundary boundary175 ok175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q176 : List (ℕ × ℕ) := [(30514,5343303),(95063,5350348),(154946,5356871),(210391,5362940),(261978,5368564),(262144,5368586)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok176 : PLift (Checked 46137344 5340000 q176) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok176 : Checked 46137344 5340000 q176 := certificate_ok176.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary177 : Fc 9701 46399488 = 5368586 := boundary boundary176 ok176

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q177 : List (ℕ × ℕ) := [(47638,5373804),(92178,5378612),(133046,5382997),(170318,5387029),(204590,5390826),(236865,5394323),(262144,5397048)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok177 : PLift (Checked 46399488 5368586 q177) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok177 : Checked 46399488 5368586 q177 := certificate_ok177.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary178 : Fc 9701 46661632 = 5397048 := boundary boundary177 ok177

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q178 : List (ℕ × ℕ) := [(4445,5397557),(31934,5400590),(57715,5403363),(81285,5405977),(103504,5408386),(123981,5410601),(142808,5412620),(159970,5414504),(175984,5416243),(190765,5417815),(204127,5419274),(216529,5420636),(228106,5421876),(238646,5422996),(248166,5424080),(257380,5425073),(262144,5425591)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok178 : PLift (Checked 46661632 5397048 q178) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok178 : Checked 46661632 5397048 q178 := certificate_ok178.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary179 : Fc 9701 46923776 = 5425591 := boundary boundary178 ok178

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def q179 : List (ℕ × ℕ) := [(3676,5425990),(11471,5426836),(18662,5427634),(25445,5428392),(31888,5429099),(37897,5429770),(43601,5430397),(48930,5430962),(53733,5431466),(58017,5431956),(62182,5432399),(65947,5432804),(69390,5433171),(72509,5433516),(75442,5433825),(78068,5434125),(80618,5434401),(82964,5434641),(85004,5434872),(86968,5435091),(88829,5435322),(90793,5435548),(92714,5435759),(94507,5435963),(96241,5436150),(97831,5436316),(99242,5436468),(100534,5436614),(101775,5436735),(102803,5436855),(103823,5436969),(104792,5437079),(105727,5437183),(106611,5437292),(107538,5437401),(108464,5437500),(109306,5437586),(110037,5437667),(110725,5437748),(111414,5437829),(112102,5437901),(112714,5437959),(113207,5438021),(113734,5438080),(114236,5438125),(114618,5438167),(114975,5438216),(115392,5438265),(115808,5438306),(116157,5438340),(116446,5438372),(116718,5438409),(117032,5438446),(117347,5438475),(117593,5438500),(117806,5438523),(118001,5438537),(118120,5438550),(118231,5438561),(118324,5438570),(118401,5438581),(118494,5438588),(118554,5438592),(118588,5438595),(118613,5438597),(118630,5438599),(118647,5438600),(118656,5438602),(118673,5438605),(118698,5438609),(118732,5438611),(118749,5438613),(118766,5438618),(118809,5438622),(118843,5438625),(118868,5438626),(118877,5438628),(118894,5438631),(118919,5438632),(118928,5438633),(118936,5438634),(262144,5454183)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def certificate_ok179 : PLift (Checked 46923776 5425591 q179) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok179 : Checked 46923776 5425591 q179 := certificate_ok179.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem boundary180 : Fc 9701 47185920 = 5454183 := boundary boundary179 ok179

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_1 : Nat.primeCounting' 286167 = 24931 := point 143083 23735 boundary0 ok0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_2 : Nat.primeCounting' 685063 = 55438 := point 80387 54242 boundary1 ok1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_3 : Nat.primeCounting' 1173175 = 90991 := point 62299 89795 boundary2 ok2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_1 : Nat.primeCounting' 1608332 = 121733 := point 17734 120537 boundary3 ok3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_4 : Nat.primeCounting' 1742023 = 131039 := point 84579 129843 boundary3 ok3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_5 : Nat.primeCounting' 2382791 = 175121 := point 142819 173925 boundary4 ok4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_6 : Nat.primeCounting' 3088103 = 222704 := point 233331 221508 boundary5 ok5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_2 : Nat.primeCounting' 3677793 = 261913 := point 3888 260717 boundary7 ok7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_7 : Nat.primeCounting' 3849431 = 273286 := point 89707 272090 boundary7 ok7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_8 : Nat.primeCounting' 4658743 = 326246 := point 232219 325050 boundary8 ok8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_9 : Nat.primeCounting' 5506103 = 381196 := point 131611 380000 boundary10 ok10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_3 : Nat.primeCounting' 6060853 = 416750 := point 146842 415554 boundary11 ok11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_10 : Nat.primeCounting' 6385303 = 437478 := point 46923 436282 boundary12 ok12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_11 : Nat.primeCounting' 7285815 = 494759 := point 235035 493563 boundary13 ok13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_12 : Nat.primeCounting' 8202311 = 552460 := point 168995 551264 boundary15 ok15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_4 : Nat.primeCounting' 8693082 = 583282 := point 152237 582086 boundary16 ok16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_13 : Nat.primeCounting' 9125527 = 610241 := point 106315 609045 boundary17 ok17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_14 : Nat.primeCounting' 10050023 = 667711 := point 44275 666515 boundary19 ok19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_15 : Nat.primeCounting' 10969543 = 724656 := point 241891 723460 boundary20 ok20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_5 : Nat.primeCounting' 11524126 = 758755 := point 257039 757559 boundary21 ok21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_16 : Nat.primeCounting' 11880663 = 780731 := point 173163 779535 boundary22 ok22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_17 : Nat.primeCounting' 12777863 = 835740 := point 97475 834544 boundary24 ok24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_18 : Nat.primeCounting' 13658007 = 889266 := point 13259 888070 boundary26 ok26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_6 : Nat.primeCounting' 14507167 = 940896 := point 175695 939700 boundary27 ok27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_19 : Nat.primeCounting' 14514423 = 941333 := point 179323 940137 boundary27 ok27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_20 : Nat.primeCounting' 15347495 = 991721 := point 71571 990525 boundary29 ok29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_21 : Nat.primeCounting' 16153703 = 1040354 := point 212531 1039158 boundary30 ok30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_22 : Nat.primeCounting' 16931831 = 1087154 := point 77307 1085958 boundary32 ok32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_7 : Nat.primeCounting' 17603564 = 1127602 := point 151030 1126406 boundary33 ok33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_23 : Nat.primeCounting' 17680631 = 1132191 := point 189563 1130995 boundary33 ok33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_24 : Nat.primeCounting' 18401223 = 1175290 := point 25571 1174094 boundary35 ok35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_25 : Nat.primeCounting' 19090807 = 1216451 := point 108219 1215255 boundary36 ok36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_26 : Nat.primeCounting' 19749383 = 1255640 := point 175363 1254444 boundary37 ok37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_27 : Nat.primeCounting' 20376407 = 1292963 := point 226731 1291767 boundary38 ok38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_8 : Nat.primeCounting' 20777566 = 1316807 := point 165167 1315611 boundary39 ok39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_28 : Nat.primeCounting' 20973575 = 1328358 := point 1027 1327162 boundary40 ok40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_29 : Nat.primeCounting' 21539895 = 1361939 := point 22043 1360743 boundary41 ok41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_30 : Nat.primeCounting' 22077191 = 1393847 := point 28547 1392651 boundary42 ok42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_31 : Nat.primeCounting' 22587719 = 1423888 := point 21667 1422692 boundary43 ok43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_32 : Nat.primeCounting' 23068375 = 1452297 := point 261995 1451101 boundary43 ok43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_33 : Nat.primeCounting' 23522919 = 1479057 := point 227123 1477861 boundary44 ok44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_34 : Nat.primeCounting' 23951079 = 1504248 := point 179059 1503052 boundary45 ok45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_9 : Nat.primeCounting' 23994051 = 1506768 := point 200545 1505572 boundary45 ok45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_35 : Nat.primeCounting' 24354135 = 1528013 := point 118443 1526817 boundary46 ok46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_36 : Nat.primeCounting' 24734375 = 1550407 := point 46419 1549211 boundary47 ok47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_37 : Nat.primeCounting' 25092679 = 1571381 := point 225571 1570185 boundary47 ok47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_38 : Nat.primeCounting' 25428263 = 1590940 := point 131219 1589744 boundary48 ok48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_39 : Nat.primeCounting' 25741207 = 1609309 := point 25547 1608113 boundary49 ok49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_40 : Nat.primeCounting' 26035111 = 1626568 := point 172499 1625372 boundary49 ok49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_41 : Nat.primeCounting' 26311255 = 1642699 := point 48427 1641503 boundary50 ok50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_42 : Nat.primeCounting' 26569351 = 1657890 := point 177475 1656694 boundary50 ok50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_43 : Nat.primeCounting' 26812407 = 1672046 := point 36859 1670850 boundary51 ok51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_44 : Nat.primeCounting' 27038903 = 1685321 := point 150107 1684125 boundary51 ok51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_10 : Nat.primeCounting' 27223388 = 1696124 := point 242350 1694928 boundary51 ok51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_45 : Nat.primeCounting' 27251303 = 1697747 := point 256307 1696551 boundary51 ok51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_46 : Nat.primeCounting' 27450119 = 1709347 := point 93571 1708151 boundary52 ok52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_47 : Nat.primeCounting' 27635719 = 1720208 := point 186371 1719012 boundary52 ok52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_48 : Nat.primeCounting' 27809495 = 1730336 := point 11115 1729140 boundary53 ok53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_49 : Nat.primeCounting' 27971543 = 1739799 := point 92139 1738603 boundary53 ok53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_50 : Nat.primeCounting' 28122951 = 1748596 := point 167843 1747400 boundary53 ok53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_51 : Nat.primeCounting' 28263703 = 1756815 := point 238219 1755619 boundary53 ok53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_52 : Nat.primeCounting' 28395207 = 1764493 := point 41827 1763297 boundary54 ok54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_53 : Nat.primeCounting' 28518055 = 1771674 := point 103251 1770478 boundary54 ok54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_54 : Nat.primeCounting' 28632951 = 1778373 := point 160699 1777177 boundary54 ok54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_55 : Nat.primeCounting' 28740135 = 1784601 := point 214291 1783405 boundary54 ok54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_56 : Nat.primeCounting' 28839783 = 1790340 := point 1971 1789144 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_57 : Nat.primeCounting' 28931607 = 1795720 := point 47883 1794524 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_58 : Nat.primeCounting' 29017687 = 1800704 := point 90923 1799508 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_59 : Nat.primeCounting' 29097431 = 1805323 := point 130795 1804127 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_60 : Nat.primeCounting' 29171335 = 1809589 := point 167747 1808393 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_61 : Nat.primeCounting' 29239591 = 1813522 := point 201875 1812326 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_62 : Nat.primeCounting' 29302519 = 1817240 := point 233339 1816044 boundary55 ok55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_63 : Nat.primeCounting' 29362007 = 1820757 := point 939 1819561 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_64 : Nat.primeCounting' 29418279 = 1823986 := point 29075 1822790 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_65 : Nat.primeCounting' 29469943 = 1826939 := point 54907 1825743 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_66 : Nat.primeCounting' 29517191 = 1829693 := point 78531 1828497 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_67 : Nat.primeCounting' 29561255 = 1832257 := point 100563 1831061 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_68 : Nat.primeCounting' 29602279 = 1834656 := point 121075 1833460 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_69 : Nat.primeCounting' 29640663 = 1836877 := point 140267 1835681 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_70 : Nat.primeCounting' 29676199 = 1838959 := point 158035 1837763 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_71 : Nat.primeCounting' 29709511 = 1840907 := point 174691 1839711 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_72 : Nat.primeCounting' 29740679 = 1842759 := point 190275 1841563 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_73 : Nat.primeCounting' 29770311 = 1844408 := point 205091 1843212 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_74 : Nat.primeCounting' 29796695 = 1845929 := point 218283 1844733 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_75 : Nat.primeCounting' 29821031 = 1847330 := point 230451 1846134 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_76 : Nat.primeCounting' 29843447 = 1848636 := point 241659 1847440 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_77 : Nat.primeCounting' 29864343 = 1849895 := point 252107 1848699 boundary56 ok56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_78 : Nat.primeCounting' 29884487 = 1851083 := point 35 1849887 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_79 : Nat.primeCounting' 29903495 = 1852201 := point 9539 1851005 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_80 : Nat.primeCounting' 29921383 = 1853234 := point 18483 1852038 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_81 : Nat.primeCounting' 29937911 = 1854208 := point 26747 1853012 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_82 : Nat.primeCounting' 29953495 = 1855151 := point 34539 1853955 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_83 : Nat.primeCounting' 29968583 = 1856012 := point 42083 1854816 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_84 : Nat.primeCounting' 29982359 = 1856810 := point 48971 1855614 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_85 : Nat.primeCounting' 29995127 = 1857573 := point 55355 1856377 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_86 : Nat.primeCounting' 30007335 = 1858293 := point 61459 1857097 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_87 : Nat.primeCounting' 30018855 = 1858982 := point 67219 1857786 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_88 : Nat.primeCounting' 30029879 = 1859620 := point 72731 1858424 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_89 : Nat.primeCounting' 30040087 = 1860211 := point 77835 1859015 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_90 : Nat.primeCounting' 30049543 = 1860764 := point 82563 1859568 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_91 : Nat.primeCounting' 30058391 = 1861271 := point 86987 1860075 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_92 : Nat.primeCounting' 30066503 = 1861750 := point 91043 1860554 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_93 : Nat.primeCounting' 30074167 = 1862194 := point 94875 1860998 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_94 : Nat.primeCounting' 30081271 = 1862622 := point 98427 1861426 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_95 : Nat.primeCounting' 30088119 = 1863045 := point 101851 1861849 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_96 : Nat.primeCounting' 30094887 = 1863433 := point 105235 1862237 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_97 : Nat.primeCounting' 30101095 = 1863783 := point 108339 1862587 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_98 : Nat.primeCounting' 30106695 = 1864096 := point 111139 1862900 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_99 : Nat.primeCounting' 30111703 = 1864384 := point 113643 1863188 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_100 : Nat.primeCounting' 30116311 = 1864637 := point 115947 1863441 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_101 : Nat.primeCounting' 30120359 = 1864891 := point 117971 1863695 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_102 : Nat.primeCounting' 30124423 = 1865112 := point 120003 1863916 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_103 : Nat.primeCounting' 30127959 = 1865328 := point 121771 1864132 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_104 : Nat.primeCounting' 30131415 = 1865540 := point 123499 1864344 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_105 : Nat.primeCounting' 30134807 = 1865743 := point 125195 1864547 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_106 : Nat.primeCounting' 30138055 = 1865932 := point 126819 1864736 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_107 : Nat.primeCounting' 30141079 = 1866099 := point 128331 1864903 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_108 : Nat.primeCounting' 30143751 = 1866274 := point 129667 1865078 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_109 : Nat.primeCounting' 30146551 = 1866444 := point 131067 1865248 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_110 : Nat.primeCounting' 30149271 = 1866609 := point 132427 1865413 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_111 : Nat.primeCounting' 30151911 = 1866753 := point 133747 1865557 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_112 : Nat.primeCounting' 30154215 = 1866882 := point 134899 1865686 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_113 : Nat.primeCounting' 30156279 = 1866998 := point 135931 1865802 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_114 : Nat.primeCounting' 30158135 = 1867117 := point 136859 1865921 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_115 : Nat.primeCounting' 30160039 = 1867220 := point 137811 1866024 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_116 : Nat.primeCounting' 30161687 = 1867306 := point 138635 1866110 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_117 : Nat.primeCounting' 30163063 = 1867382 := point 139323 1866186 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_118 : Nat.primeCounting' 30164279 = 1867449 := point 139931 1866253 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_119 : Nat.primeCounting' 30165351 = 1867505 := point 140467 1866309 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_120 : Nat.primeCounting' 30166247 = 1867553 := point 140915 1866357 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_121 : Nat.primeCounting' 30167015 = 1867600 := point 141299 1866404 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_122 : Nat.primeCounting' 30167767 = 1867645 := point 141675 1866449 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_123 : Nat.primeCounting' 30168487 = 1867684 := point 142035 1866488 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_124 : Nat.primeCounting' 30169111 = 1867711 := point 142347 1866515 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_125 : Nat.primeCounting' 30169543 = 1867743 := point 142563 1866547 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_126 : Nat.primeCounting' 30170055 = 1867776 := point 142819 1866580 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_127 : Nat.primeCounting' 30170583 = 1867807 := point 143083 1866611 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_128 : Nat.primeCounting' 30171079 = 1867834 := point 143331 1866638 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_129 : Nat.primeCounting' 30171511 = 1867861 := point 143547 1866665 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_130 : Nat.primeCounting' 30171943 = 1867886 := point 143763 1866690 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_131 : Nat.primeCounting' 30172343 = 1867914 := point 143963 1866718 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_132 : Nat.primeCounting' 30172791 = 1867944 := point 144187 1866748 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_133 : Nat.primeCounting' 30173271 = 1867961 := point 144427 1866765 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_134 : Nat.primeCounting' 30173543 = 1867976 := point 144563 1866780 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_135 : Nat.primeCounting' 30173783 = 1867994 := point 144683 1866798 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_136 : Nat.primeCounting' 30174071 = 1868014 := point 144827 1866818 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_137 : Nat.primeCounting' 30174391 = 1868033 := point 144987 1866837 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_138 : Nat.primeCounting' 30174695 = 1868052 := point 145139 1866856 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_139 : Nat.primeCounting' 30174999 = 1868066 := point 145291 1866870 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_140 : Nat.primeCounting' 30175223 = 1868079 := point 145403 1866883 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_141 : Nat.primeCounting' 30175431 = 1868091 := point 145507 1866895 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_142 : Nat.primeCounting' 30175623 = 1868099 := point 145603 1866903 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_143 : Nat.primeCounting' 30175751 = 1868107 := point 145667 1866911 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_144 : Nat.primeCounting' 30175879 = 1868115 := point 145731 1866919 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_145 : Nat.primeCounting' 30176007 = 1868124 := point 145795 1866928 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_146 : Nat.primeCounting' 30176151 = 1868135 := point 145867 1866939 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_147 : Nat.primeCounting' 30176327 = 1868142 := point 145955 1866946 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_148 : Nat.primeCounting' 30176439 = 1868152 := point 146011 1866956 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_149 : Nat.primeCounting' 30176599 = 1868164 := point 146091 1866968 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_150 : Nat.primeCounting' 30176791 = 1868176 := point 146187 1866980 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_151 : Nat.primeCounting' 30176983 = 1868183 := point 146283 1866987 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_152 : Nat.primeCounting' 30177095 = 1868190 := point 146339 1866994 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_153 : Nat.primeCounting' 30177207 = 1868195 := point 146395 1866999 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_154 : Nat.primeCounting' 30177287 = 1868201 := point 146435 1867005 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_155 : Nat.primeCounting' 30177383 = 1868205 := point 146483 1867009 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_156 : Nat.primeCounting' 30177447 = 1868209 := point 146515 1867013 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_157 : Nat.primeCounting' 30177511 = 1868217 := point 146547 1867021 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_158 : Nat.primeCounting' 30177639 = 1868227 := point 146611 1867031 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_159 : Nat.primeCounting' 30177799 = 1868236 := point 146691 1867040 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_160 : Nat.primeCounting' 30177943 = 1868244 := point 146763 1867048 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_161 : Nat.primeCounting' 30178071 = 1868252 := point 146827 1867056 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_162 : Nat.primeCounting' 30178199 = 1868255 := point 146891 1867059 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_163 : Nat.primeCounting' 30178247 = 1868257 := point 146915 1867061 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_164 : Nat.primeCounting' 30178279 = 1868259 := point 146931 1867063 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_165 : Nat.primeCounting' 30178311 = 1868261 := point 146947 1867065 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_166 : Nat.primeCounting' 30178343 = 1868263 := point 146963 1867067 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_167 : Nat.primeCounting' 30178375 = 1868265 := point 146979 1867069 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_168 : Nat.primeCounting' 30178407 = 1868267 := point 146995 1867071 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_169 : Nat.primeCounting' 30178439 = 1868270 := point 147011 1867074 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_170 : Nat.primeCounting' 30178487 = 1868275 := point 147035 1867079 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_171 : Nat.primeCounting' 30178567 = 1868280 := point 147075 1867084 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_172 : Nat.primeCounting' 30178647 = 1868285 := point 147115 1867089 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_173 : Nat.primeCounting' 30178727 = 1868291 := point 147155 1867095 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_174 : Nat.primeCounting' 30178823 = 1868298 := point 147203 1867102 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_175 : Nat.primeCounting' 30178935 = 1868304 := point 147259 1867108 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_176 : Nat.primeCounting' 30179031 = 1868308 := point 147307 1867112 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_177 : Nat.primeCounting' 30179095 = 1868310 := point 147339 1867114 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_178 : Nat.primeCounting' 30179127 = 1868312 := point 147355 1867116 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_179 : Nat.primeCounting' 30179159 = 1868315 := point 147371 1867119 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_180 : Nat.primeCounting' 30179207 = 1868318 := point 147395 1867122 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_181 : Nat.primeCounting' 30179255 = 1868319 := point 147419 1867123 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_182 : Nat.primeCounting' 30179271 = 1868320 := point 147427 1867124 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank16_183 : Nat.primeCounting' 30179287 = 1868321 := point 147435 1867125 boundary57 ok57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_11 : Nat.primeCounting' 30442440 = 1883590 := point 16868 1882394 boundary58 ok58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_12 : Nat.primeCounting' 33629362 = 2067989 := point 37465 2066793 boundary64 ok64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_13 : Nat.primeCounting' 36764145 = 2248156 := point 31992 2246960 boundary70 ok70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_14 : Nat.primeCounting' 39826984 = 2423822 := point 252692 2422626 boundary75 ok75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_15 : Nat.primeCounting' 42813306 = 2594009 := point 172989 2592813 boundary81 ok81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_16 : Nat.primeCounting' 45706485 = 2758409 := point 46714 2757213 boundary87 ok87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_17 : Nat.primeCounting' 48501285 = 2916416 := point 133394 2915220 boundary92 ok92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_18 : Nat.primeCounting' 51187404 = 3068008 := point 165734 3066812 boundary97 ok97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_19 : Nat.primeCounting' 53764468 = 3212961 := point 143546 3211765 boundary102 ok102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_20 : Nat.primeCounting' 56228669 = 3351244 := point 64926 3350048 boundary107 ok107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_21 : Nat.primeCounting' 58579480 = 3482787 := point 191756 3481591 boundary111 ok111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_22 : Nat.primeCounting' 60815711 = 3607697 := point 261295 3606501 boundary115 ok115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_23 : Nat.primeCounting' 62939181 = 3725933 := point 12310 3724737 boundary120 ok120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_24 : Nat.primeCounting' 64949193 = 3837732 := point 230884 3836536 boundary123 ok123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_25 : Nat.primeCounting' 66849776 = 3943412 := point 132600 3942216 boundary127 ok127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_26 : Nat.primeCounting' 68646336 = 4043089 := point 244448 4041893 boundary130 ok130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_27 : Nat.primeCounting' 70340845 = 4136941 := point 43126 4135745 boundary134 ok134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_28 : Nat.primeCounting' 71936329 = 4225195 := point 54436 4223999 boundary137 ok137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_29 : Nat.primeCounting' 73436647 = 4308103 := point 18163 4306907 boundary140 ok140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_30 : Nat.primeCounting' 74846083 = 4385824 := point 198593 4384628 boundary142 ok142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_31 : Nat.primeCounting' 76167340 = 4458810 := point 72790 4457614 boundary145 ok145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_32 : Nat.primeCounting' 77408102 = 4527013 := point 168883 4525817 boundary147 ok147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_33 : Nat.primeCounting' 78567553 = 4590687 := point 224320 4589491 boundary149 ok149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_34 : Nat.primeCounting' 79650011 = 4650219 := point 241261 4649023 boundary151 ok151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_35 : Nat.primeCounting' 80662055 = 4705779 := point 222995 4704583 boundary153 ok153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_36 : Nat.primeCounting' 81606575 = 4757809 := point 170967 4756613 boundary155 ok155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_37 : Nat.primeCounting' 82491085 = 4806301 := point 88934 4805105 boundary157 ok157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_38 : Nat.primeCounting' 83315449 = 4851492 := point 238972 4850296 boundary158 ok158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_39 : Nat.primeCounting' 84083696 = 4893648 := point 98808 4892452 boundary160 ok160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_40 : Nat.primeCounting' 84800348 = 4932846 := point 194990 4931650 boundary161 ok161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_41 : Nat.primeCounting' 85466714 = 4969294 := point 3885 4968098 boundary163 ok163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_42 : Nat.primeCounting' 86086330 = 5003257 := point 51549 5002061 boundary164 ok164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_43 : Nat.primeCounting' 86663701 = 5034801 := point 78090 5033605 boundary165 ok165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_44 : Nat.primeCounting' 87199949 = 5064118 := point 84070 5062922 boundary166 ok166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_45 : Nat.primeCounting' 87698338 = 5091317 := point 71121 5090121 boundary167 ok167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_46 : Nat.primeCounting' 88160721 = 5116637 := point 40168 5115441 boundary168 ok168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_47 : Nat.primeCounting' 88591161 = 5140102 := point 255388 5138906 boundary168 ok168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_48 : Nat.primeCounting' 88990066 = 5162022 := point 192697 5160826 boundary169 ok169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_49 : Nat.primeCounting' 89362706 = 5182383 := point 116873 5181187 boundary170 ok170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_50 : Nat.primeCounting' 89708843 = 5201132 := point 27797 5199936 boundary171 ok171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_51 : Nat.primeCounting' 90027576 = 5218491 := point 187164 5217295 boundary171 ok171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_52 : Nat.primeCounting' 90322679 = 5234691 := point 72571 5233495 boundary172 ok172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_53 : Nat.primeCounting' 90598079 = 5249719 := point 210271 5248523 boundary172 ok172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_54 : Nat.primeCounting' 90853555 = 5263649 := point 75865 5262453 boundary173 ok173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_55 : Nat.primeCounting' 91090365 = 5276592 := point 194270 5275396 boundary173 ok173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_56 : Nat.primeCounting' 91310396 = 5288704 := point 42142 5287508 boundary174 ok174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_57 : Nat.primeCounting' 91516300 = 5299853 := point 145094 5298657 boundary174 ok174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_58 : Nat.primeCounting' 91705833 = 5310245 := point 239860 5309049 boundary174 ok174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_59 : Nat.primeCounting' 91882497 = 5319799 := point 66048 5318603 boundary175 ok175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_60 : Nat.primeCounting' 92044915 = 5328670 := point 147257 5327474 boundary175 ok175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_61 : Nat.primeCounting' 92195722 = 5336905 := point 222661 5335709 boundary175 ok175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_62 : Nat.primeCounting' 92335717 = 5344499 := point 30514 5343303 boundary176 ok176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_63 : Nat.primeCounting' 92464815 = 5351544 := point 95063 5350348 boundary176 ok176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_64 : Nat.primeCounting' 92584580 = 5358067 := point 154946 5356871 boundary176 ok176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_65 : Nat.primeCounting' 92695471 = 5364136 := point 210391 5362940 boundary176 ok176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_66 : Nat.primeCounting' 92798644 = 5369760 := point 261978 5368564 boundary176 ok176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_67 : Nat.primeCounting' 92894252 = 5375000 := point 47638 5373804 boundary177 ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_68 : Nat.primeCounting' 92983332 = 5379808 := point 92178 5378612 boundary177 ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_69 : Nat.primeCounting' 93065068 = 5384193 := point 133046 5382997 boundary177 ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_70 : Nat.primeCounting' 93139613 = 5388225 := point 170318 5387029 boundary177 ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_71 : Nat.primeCounting' 93208157 = 5392022 := point 204590 5390826 boundary177 ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_72 : Nat.primeCounting' 93272706 = 5395519 := point 236865 5394323 boundary177 ok177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_73 : Nat.primeCounting' 93332155 = 5398753 := point 4445 5397557 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_74 : Nat.primeCounting' 93387133 = 5401786 := point 31934 5400590 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_75 : Nat.primeCounting' 93438694 = 5404559 := point 57715 5403363 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_76 : Nat.primeCounting' 93485835 = 5407173 := point 81285 5405977 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_77 : Nat.primeCounting' 93530273 = 5409582 := point 103504 5408386 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_78 : Nat.primeCounting' 93571226 = 5411797 := point 123981 5410601 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_79 : Nat.primeCounting' 93608881 = 5413816 := point 142808 5412620 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_80 : Nat.primeCounting' 93643204 = 5415700 := point 159970 5414504 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_81 : Nat.primeCounting' 93675232 = 5417439 := point 175984 5416243 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_82 : Nat.primeCounting' 93704795 = 5419011 := point 190765 5417815 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_83 : Nat.primeCounting' 93731519 = 5420470 := point 204127 5419274 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_84 : Nat.primeCounting' 93756322 = 5421832 := point 216529 5420636 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_85 : Nat.primeCounting' 93779476 = 5423072 := point 228106 5421876 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_86 : Nat.primeCounting' 93800556 = 5424192 := point 238646 5422996 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_87 : Nat.primeCounting' 93819596 = 5425276 := point 248166 5424080 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_88 : Nat.primeCounting' 93838024 = 5426269 := point 257380 5425073 boundary178 ok178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_89 : Nat.primeCounting' 93854905 = 5427186 := point 3676 5425990 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_90 : Nat.primeCounting' 93870494 = 5428032 := point 11471 5426836 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_91 : Nat.primeCounting' 93884876 = 5428830 := point 18662 5427634 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_92 : Nat.primeCounting' 93898442 = 5429588 := point 25445 5428392 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_93 : Nat.primeCounting' 93911328 = 5430295 := point 31888 5429099 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_94 : Nat.primeCounting' 93923347 = 5430966 := point 37897 5429770 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_95 : Nat.primeCounting' 93934754 = 5431593 := point 43601 5430397 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_96 : Nat.primeCounting' 93945413 = 5432158 := point 48930 5430962 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_97 : Nat.primeCounting' 93955018 = 5432662 := point 53733 5431466 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_98 : Nat.primeCounting' 93963586 = 5433152 := point 58017 5431956 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_99 : Nat.primeCounting' 93971916 = 5433595 := point 62182 5432399 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_100 : Nat.primeCounting' 93979447 = 5434000 := point 65947 5432804 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_101 : Nat.primeCounting' 93986332 = 5434367 := point 69390 5433171 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_102 : Nat.primeCounting' 93992571 = 5434712 := point 72509 5433516 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_103 : Nat.primeCounting' 93998436 = 5435021 := point 75442 5433825 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_104 : Nat.primeCounting' 94003689 = 5435321 := point 78068 5434125 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_105 : Nat.primeCounting' 94008789 = 5435597 := point 80618 5434401 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_106 : Nat.primeCounting' 94013481 = 5435837 := point 82964 5434641 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_107 : Nat.primeCounting' 94017561 = 5436068 := point 85004 5434872 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_108 : Nat.primeCounting' 94021488 = 5436287 := point 86968 5435091 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_109 : Nat.primeCounting' 94025211 = 5436518 := point 88829 5435322 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_110 : Nat.primeCounting' 94029138 = 5436744 := point 90793 5435548 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_111 : Nat.primeCounting' 94032980 = 5436955 := point 92714 5435759 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_112 : Nat.primeCounting' 94036567 = 5437159 := point 94507 5435963 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_113 : Nat.primeCounting' 94040035 = 5437346 := point 96241 5436150 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_114 : Nat.primeCounting' 94043214 = 5437512 := point 97831 5436316 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_115 : Nat.primeCounting' 94046036 = 5437664 := point 99242 5436468 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_116 : Nat.primeCounting' 94048620 = 5437810 := point 100534 5436614 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_117 : Nat.primeCounting' 94051102 = 5437931 := point 101775 5436735 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_118 : Nat.primeCounting' 94053159 = 5438051 := point 102803 5436855 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_119 : Nat.primeCounting' 94055199 = 5438165 := point 103823 5436969 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_120 : Nat.primeCounting' 94057137 = 5438275 := point 104792 5437079 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_121 : Nat.primeCounting' 94059007 = 5438379 := point 105727 5437183 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_122 : Nat.primeCounting' 94060775 = 5438488 := point 106611 5437292 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_123 : Nat.primeCounting' 94062628 = 5438597 := point 107538 5437401 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_124 : Nat.primeCounting' 94064481 = 5438696 := point 108464 5437500 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_125 : Nat.primeCounting' 94066164 = 5438782 := point 109306 5437586 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_126 : Nat.primeCounting' 94067626 = 5438863 := point 110037 5437667 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_127 : Nat.primeCounting' 94069003 = 5438944 := point 110725 5437748 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_128 : Nat.primeCounting' 94070380 = 5439025 := point 111414 5437829 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_129 : Nat.primeCounting' 94071757 = 5439097 := point 112102 5437901 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_130 : Nat.primeCounting' 94072981 = 5439155 := point 112714 5437959 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_131 : Nat.primeCounting' 94073967 = 5439217 := point 113207 5438021 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_132 : Nat.primeCounting' 94075021 = 5439276 := point 113734 5438080 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_133 : Nat.primeCounting' 94076024 = 5439321 := point 114236 5438125 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_134 : Nat.primeCounting' 94076789 = 5439363 := point 114618 5438167 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_135 : Nat.primeCounting' 94077503 = 5439412 := point 114975 5438216 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_136 : Nat.primeCounting' 94078336 = 5439461 := point 115392 5438265 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_137 : Nat.primeCounting' 94079169 = 5439502 := point 115808 5438306 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_138 : Nat.primeCounting' 94079866 = 5439536 := point 116157 5438340 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_139 : Nat.primeCounting' 94080444 = 5439568 := point 116446 5438372 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_140 : Nat.primeCounting' 94080988 = 5439605 := point 116718 5438409 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_141 : Nat.primeCounting' 94081617 = 5439642 := point 117032 5438446 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_142 : Nat.primeCounting' 94082246 = 5439671 := point 117347 5438475 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_143 : Nat.primeCounting' 94082739 = 5439696 := point 117593 5438500 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_144 : Nat.primeCounting' 94083164 = 5439719 := point 117806 5438523 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_145 : Nat.primeCounting' 94083555 = 5439733 := point 118001 5438537 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_146 : Nat.primeCounting' 94083793 = 5439746 := point 118120 5438550 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_147 : Nat.primeCounting' 94084014 = 5439757 := point 118231 5438561 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_148 : Nat.primeCounting' 94084201 = 5439766 := point 118324 5438570 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_149 : Nat.primeCounting' 94084354 = 5439777 := point 118401 5438581 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_150 : Nat.primeCounting' 94084541 = 5439784 := point 118494 5438588 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_151 : Nat.primeCounting' 94084660 = 5439788 := point 118554 5438592 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_152 : Nat.primeCounting' 94084728 = 5439791 := point 118588 5438595 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_153 : Nat.primeCounting' 94084779 = 5439793 := point 118613 5438597 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_154 : Nat.primeCounting' 94084813 = 5439795 := point 118630 5438599 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_155 : Nat.primeCounting' 94084847 = 5439796 := point 118647 5438600 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_156 : Nat.primeCounting' 94084864 = 5439798 := point 118656 5438602 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_157 : Nat.primeCounting' 94084898 = 5439801 := point 118673 5438605 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_158 : Nat.primeCounting' 94084949 = 5439805 := point 118698 5438609 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_159 : Nat.primeCounting' 94085017 = 5439807 := point 118732 5438611 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_160 : Nat.primeCounting' 94085051 = 5439809 := point 118749 5438613 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_161 : Nat.primeCounting' 94085085 = 5439814 := point 118766 5438618 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_162 : Nat.primeCounting' 94085170 = 5439818 := point 118809 5438622 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_163 : Nat.primeCounting' 94085238 = 5439821 := point 118843 5438625 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_164 : Nat.primeCounting' 94085289 = 5439822 := point 118868 5438626 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_165 : Nat.primeCounting' 94085306 = 5439824 := point 118877 5438628 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_166 : Nat.primeCounting' 94085340 = 5439827 := point 118894 5438631 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_167 : Nat.primeCounting' 94085391 = 5439828 := point 118919 5438632 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_168 : Nat.primeCounting' 94085408 = 5439829 := point 118928 5438633 boundary179 ok179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank17_169 : Nat.primeCounting' 94085425 = 5439830 := point 118936 5438634 boundary179 ok179

end W854.SmallRanks

/-!
# The 850-step lower bounds for forward slopes 16 and 17

Each strict prime rank was proved using the preceding W854 segmented sieve certificate.
-/

namespace W854.SmallTrajectories
open W854.Forward W854.SmallRanks


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values16 : List ℕ := [24932,55439,90992,131040,175122,222705,273287,326247,381197,437479,494760,552461,610242,667712,724657,780732,835741,889267,941334,991722,1040355,1087155,1132192,1175291,1216452,1255641,1292964,1328359,1361940,1393848,1423889,1452298,1479058,1504249,1528014,1550408,1571382,1590941,1609310,1626569,1642700,1657891,1672047,1685322,1697748,1709348,1720209,1730337,1739800,1748597,1756816,1764494,1771675,1778374,1784602,1790341,1795721,1800705,1805324,1809590,1813523,1817241,1820758,1823987,1826940,1829694,1832258,1834657,1836878,1838960,1840908,1842760,1844409,1845930,1847331,1848637,1849896,1851084,1852202,1853235,1854209,1855152,1856013,1856811,1857574,1858294,1858983,1859621,1860212,1860765,1861272,1861751,1862195,1862623,1863046,1863434,1863784,1864097,1864385,1864638,1864892,1865113,1865329,1865541,1865744,1865933,1866100,1866275,1866445,1866610,1866754,1866883,1866999,1867118,1867221,1867307,1867383,1867450,1867506,1867554,1867601,1867646,1867685,1867712,1867744,1867777,1867808,1867835,1867862,1867887,1867915,1867945,1867962,1867977,1867995,1868015,1868034,1868053,1868067,1868080,1868092,1868100,1868108,1868116,1868125,1868136,1868143,1868153,1868165,1868177,1868184,1868191,1868196,1868202,1868206,1868210,1868218,1868228,1868237,1868245,1868253,1868256,1868258,1868260,1868262,1868264,1868266,1868268,1868271,1868276,1868281,1868286,1868292,1868299,1868305,1868309,1868311,1868313,1868316,1868319,1868320,1868321,1868322]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ranks16 : List (ℕ × ℕ) := [(286167,24931),(685063,55438),(1173175,90991),(1742023,131039),(2382791,175121),(3088103,222704),(3849431,273286),(4658743,326246),(5506103,381196),(6385303,437478),(7285815,494759),(8202311,552460),(9125527,610241),(10050023,667711),(10969543,724656),(11880663,780731),(12777863,835740),(13658007,889266),(14514423,941333),(15347495,991721),(16153703,1040354),(16931831,1087154),(17680631,1132191),(18401223,1175290),(19090807,1216451),(19749383,1255640),(20376407,1292963),(20973575,1328358),(21539895,1361939),(22077191,1393847),(22587719,1423888),(23068375,1452297),(23522919,1479057),(23951079,1504248),(24354135,1528013),(24734375,1550407),(25092679,1571381),(25428263,1590940),(25741207,1609309),(26035111,1626568),(26311255,1642699),(26569351,1657890),(26812407,1672046),(27038903,1685321),(27251303,1697747),(27450119,1709347),(27635719,1720208),(27809495,1730336),(27971543,1739799),(28122951,1748596),(28263703,1756815),(28395207,1764493),(28518055,1771674),(28632951,1778373),(28740135,1784601),(28839783,1790340),(28931607,1795720),(29017687,1800704),(29097431,1805323),(29171335,1809589),(29239591,1813522),(29302519,1817240),(29362007,1820757),(29418279,1823986),(29469943,1826939),(29517191,1829693),(29561255,1832257),(29602279,1834656),(29640663,1836877),(29676199,1838959),(29709511,1840907),(29740679,1842759),(29770311,1844408),(29796695,1845929),(29821031,1847330),(29843447,1848636),(29864343,1849895),(29884487,1851083),(29903495,1852201),(29921383,1853234),(29937911,1854208),(29953495,1855151),(29968583,1856012),(29982359,1856810),(29995127,1857573),(30007335,1858293),(30018855,1858982),(30029879,1859620),(30040087,1860211),(30049543,1860764),(30058391,1861271),(30066503,1861750),(30074167,1862194),(30081271,1862622),(30088119,1863045),(30094887,1863433),(30101095,1863783),(30106695,1864096),(30111703,1864384),(30116311,1864637),(30120359,1864891),(30124423,1865112),(30127959,1865328),(30131415,1865540),(30134807,1865743),(30138055,1865932),(30141079,1866099),(30143751,1866274),(30146551,1866444),(30149271,1866609),(30151911,1866753),(30154215,1866882),(30156279,1866998),(30158135,1867117),(30160039,1867220),(30161687,1867306),(30163063,1867382),(30164279,1867449),(30165351,1867505),(30166247,1867553),(30167015,1867600),(30167767,1867645),(30168487,1867684),(30169111,1867711),(30169543,1867743),(30170055,1867776),(30170583,1867807),(30171079,1867834),(30171511,1867861),(30171943,1867886),(30172343,1867914),(30172791,1867944),(30173271,1867961),(30173543,1867976),(30173783,1867994),(30174071,1868014),(30174391,1868033),(30174695,1868052),(30174999,1868066),(30175223,1868079),(30175431,1868091),(30175623,1868099),(30175751,1868107),(30175879,1868115),(30176007,1868124),(30176151,1868135),(30176327,1868142),(30176439,1868152),(30176599,1868164),(30176791,1868176),(30176983,1868183),(30177095,1868190),(30177207,1868195),(30177287,1868201),(30177383,1868205),(30177447,1868209),(30177511,1868217),(30177639,1868227),(30177799,1868236),(30177943,1868244),(30178071,1868252),(30178199,1868255),(30178247,1868257),(30178279,1868259),(30178311,1868261),(30178343,1868263),(30178375,1868265),(30178407,1868267),(30178439,1868270),(30178487,1868275),(30178567,1868280),(30178647,1868285),(30178727,1868291),(30178823,1868298),(30178935,1868304),(30179031,1868308),(30179095,1868310),(30179127,1868312),(30179159,1868315),(30179207,1868318),(30179255,1868319),(30179271,1868320),(30179287,1868321)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked16 : AllRanks ranks16 :=
  ⟨rank16_1.ge, rank16_2.ge, rank16_3.ge, rank16_4.ge, rank16_5.ge, rank16_6.ge, rank16_7.ge, rank16_8.ge, rank16_9.ge, rank16_10.ge, rank16_11.ge, rank16_12.ge, rank16_13.ge, rank16_14.ge, rank16_15.ge, rank16_16.ge, rank16_17.ge, rank16_18.ge, rank16_19.ge, rank16_20.ge, rank16_21.ge, rank16_22.ge, rank16_23.ge, rank16_24.ge, rank16_25.ge, rank16_26.ge, rank16_27.ge, rank16_28.ge, rank16_29.ge, rank16_30.ge, rank16_31.ge, rank16_32.ge, rank16_33.ge, rank16_34.ge, rank16_35.ge, rank16_36.ge, rank16_37.ge, rank16_38.ge, rank16_39.ge, rank16_40.ge, rank16_41.ge, rank16_42.ge, rank16_43.ge, rank16_44.ge, rank16_45.ge, rank16_46.ge, rank16_47.ge, rank16_48.ge, rank16_49.ge, rank16_50.ge, rank16_51.ge, rank16_52.ge, rank16_53.ge, rank16_54.ge, rank16_55.ge, rank16_56.ge, rank16_57.ge, rank16_58.ge, rank16_59.ge, rank16_60.ge, rank16_61.ge, rank16_62.ge, rank16_63.ge, rank16_64.ge, rank16_65.ge, rank16_66.ge, rank16_67.ge, rank16_68.ge, rank16_69.ge, rank16_70.ge, rank16_71.ge, rank16_72.ge, rank16_73.ge, rank16_74.ge, rank16_75.ge, rank16_76.ge, rank16_77.ge, rank16_78.ge, rank16_79.ge, rank16_80.ge, rank16_81.ge, rank16_82.ge, rank16_83.ge, rank16_84.ge, rank16_85.ge, rank16_86.ge, rank16_87.ge, rank16_88.ge, rank16_89.ge, rank16_90.ge, rank16_91.ge, rank16_92.ge, rank16_93.ge, rank16_94.ge, rank16_95.ge, rank16_96.ge, rank16_97.ge, rank16_98.ge, rank16_99.ge, rank16_100.ge, rank16_101.ge, rank16_102.ge, rank16_103.ge, rank16_104.ge, rank16_105.ge, rank16_106.ge, rank16_107.ge, rank16_108.ge, rank16_109.ge, rank16_110.ge, rank16_111.ge, rank16_112.ge, rank16_113.ge, rank16_114.ge, rank16_115.ge, rank16_116.ge, rank16_117.ge, rank16_118.ge, rank16_119.ge, rank16_120.ge, rank16_121.ge, rank16_122.ge, rank16_123.ge, rank16_124.ge, rank16_125.ge, rank16_126.ge, rank16_127.ge, rank16_128.ge, rank16_129.ge, rank16_130.ge, rank16_131.ge, rank16_132.ge, rank16_133.ge, rank16_134.ge, rank16_135.ge, rank16_136.ge, rank16_137.ge, rank16_138.ge, rank16_139.ge, rank16_140.ge, rank16_141.ge, rank16_142.ge, rank16_143.ge, rank16_144.ge, rank16_145.ge, rank16_146.ge, rank16_147.ge, rank16_148.ge, rank16_149.ge, rank16_150.ge, rank16_151.ge, rank16_152.ge, rank16_153.ge, rank16_154.ge, rank16_155.ge, rank16_156.ge, rank16_157.ge, rank16_158.ge, rank16_159.ge, rank16_160.ge, rank16_161.ge, rank16_162.ge, rank16_163.ge, rank16_164.ge, rank16_165.ge, rank16_166.ge, rank16_167.ge, rank16_168.ge, rank16_169.ge, rank16_170.ge, rank16_171.ge, rank16_172.ge, rank16_173.ge, rank16_174.ge, rank16_175.ge, rank16_176.ge, rank16_177.ge, rank16_178.ge, rank16_179.ge, rank16_180.ge, rank16_181.ge, rank16_182.ge, rank16_183.ge, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope16 : 1868322 ≤ (step 16)^[850] 1 :=
  certifiedRanks values16 ranks16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (allRanks_sound checked16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values17 : List ℕ := [121734,261914,416751,583283,758756,940897,1127603,1316808,1506769,1696125,1883591,2067990,2248157,2423823,2594010,2758410,2916417,3068009,3212962,3351245,3482788,3607698,3725934,3837733,3943413,4043090,4136942,4225196,4308104,4385825,4458811,4527014,4590688,4650220,4705780,4757810,4806302,4851493,4893649,4932847,4969295,5003258,5034802,5064119,5091318,5116638,5140103,5162023,5182384,5201133,5218492,5234692,5249720,5263650,5276593,5288705,5299854,5310246,5319800,5328671,5336906,5344500,5351545,5358068,5364137,5369761,5375001,5379809,5384194,5388226,5392023,5395520,5398754,5401787,5404560,5407174,5409583,5411798,5413817,5415701,5417440,5419012,5420471,5421833,5423073,5424193,5425277,5426270,5427187,5428033,5428831,5429589,5430296,5430967,5431594,5432159,5432663,5433153,5433596,5434001,5434368,5434713,5435022,5435322,5435598,5435838,5436069,5436288,5436519,5436745,5436956,5437160,5437347,5437513,5437665,5437811,5437932,5438052,5438166,5438276,5438380,5438489,5438598,5438697,5438783,5438864,5438945,5439026,5439098,5439156,5439218,5439277,5439322,5439364,5439413,5439462,5439503,5439537,5439569,5439606,5439643,5439672,5439697,5439720,5439734,5439747,5439758,5439767,5439778,5439785,5439789,5439792,5439794,5439796,5439797,5439799,5439802,5439806,5439808,5439810,5439815,5439819,5439822,5439823,5439825,5439828,5439829,5439830,5439831]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ranks17 : List (ℕ × ℕ) := [(1608332,121733),(3677793,261913),(6060853,416750),(8693082,583282),(11524126,758755),(14507167,940896),(17603564,1127602),(20777566,1316807),(23994051,1506768),(27223388,1696124),(30442440,1883590),(33629362,2067989),(36764145,2248156),(39826984,2423822),(42813306,2594009),(45706485,2758409),(48501285,2916416),(51187404,3068008),(53764468,3212961),(56228669,3351244),(58579480,3482787),(60815711,3607697),(62939181,3725933),(64949193,3837732),(66849776,3943412),(68646336,4043089),(70340845,4136941),(71936329,4225195),(73436647,4308103),(74846083,4385824),(76167340,4458810),(77408102,4527013),(78567553,4590687),(79650011,4650219),(80662055,4705779),(81606575,4757809),(82491085,4806301),(83315449,4851492),(84083696,4893648),(84800348,4932846),(85466714,4969294),(86086330,5003257),(86663701,5034801),(87199949,5064118),(87698338,5091317),(88160721,5116637),(88591161,5140102),(88990066,5162022),(89362706,5182383),(89708843,5201132),(90027576,5218491),(90322679,5234691),(90598079,5249719),(90853555,5263649),(91090365,5276592),(91310396,5288704),(91516300,5299853),(91705833,5310245),(91882497,5319799),(92044915,5328670),(92195722,5336905),(92335717,5344499),(92464815,5351544),(92584580,5358067),(92695471,5364136),(92798644,5369760),(92894252,5375000),(92983332,5379808),(93065068,5384193),(93139613,5388225),(93208157,5392022),(93272706,5395519),(93332155,5398753),(93387133,5401786),(93438694,5404559),(93485835,5407173),(93530273,5409582),(93571226,5411797),(93608881,5413816),(93643204,5415700),(93675232,5417439),(93704795,5419011),(93731519,5420470),(93756322,5421832),(93779476,5423072),(93800556,5424192),(93819596,5425276),(93838024,5426269),(93854905,5427186),(93870494,5428032),(93884876,5428830),(93898442,5429588),(93911328,5430295),(93923347,5430966),(93934754,5431593),(93945413,5432158),(93955018,5432662),(93963586,5433152),(93971916,5433595),(93979447,5434000),(93986332,5434367),(93992571,5434712),(93998436,5435021),(94003689,5435321),(94008789,5435597),(94013481,5435837),(94017561,5436068),(94021488,5436287),(94025211,5436518),(94029138,5436744),(94032980,5436955),(94036567,5437159),(94040035,5437346),(94043214,5437512),(94046036,5437664),(94048620,5437810),(94051102,5437931),(94053159,5438051),(94055199,5438165),(94057137,5438275),(94059007,5438379),(94060775,5438488),(94062628,5438597),(94064481,5438696),(94066164,5438782),(94067626,5438863),(94069003,5438944),(94070380,5439025),(94071757,5439097),(94072981,5439155),(94073967,5439217),(94075021,5439276),(94076024,5439321),(94076789,5439363),(94077503,5439412),(94078336,5439461),(94079169,5439502),(94079866,5439536),(94080444,5439568),(94080988,5439605),(94081617,5439642),(94082246,5439671),(94082739,5439696),(94083164,5439719),(94083555,5439733),(94083793,5439746),(94084014,5439757),(94084201,5439766),(94084354,5439777),(94084541,5439784),(94084660,5439788),(94084728,5439791),(94084779,5439793),(94084813,5439795),(94084847,5439796),(94084864,5439798),(94084898,5439801),(94084949,5439805),(94085017,5439807),(94085051,5439809),(94085085,5439814),(94085170,5439818),(94085238,5439821),(94085289,5439822),(94085306,5439824),(94085340,5439827),(94085391,5439828),(94085408,5439829),(94085425,5439830)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked17 : AllRanks ranks17 :=
  ⟨rank17_1.ge, rank17_2.ge, rank17_3.ge, rank17_4.ge, rank17_5.ge, rank17_6.ge, rank17_7.ge, rank17_8.ge, rank17_9.ge, rank17_10.ge, rank17_11.ge, rank17_12.ge, rank17_13.ge, rank17_14.ge, rank17_15.ge, rank17_16.ge, rank17_17.ge, rank17_18.ge, rank17_19.ge, rank17_20.ge, rank17_21.ge, rank17_22.ge, rank17_23.ge, rank17_24.ge, rank17_25.ge, rank17_26.ge, rank17_27.ge, rank17_28.ge, rank17_29.ge, rank17_30.ge, rank17_31.ge, rank17_32.ge, rank17_33.ge, rank17_34.ge, rank17_35.ge, rank17_36.ge, rank17_37.ge, rank17_38.ge, rank17_39.ge, rank17_40.ge, rank17_41.ge, rank17_42.ge, rank17_43.ge, rank17_44.ge, rank17_45.ge, rank17_46.ge, rank17_47.ge, rank17_48.ge, rank17_49.ge, rank17_50.ge, rank17_51.ge, rank17_52.ge, rank17_53.ge, rank17_54.ge, rank17_55.ge, rank17_56.ge, rank17_57.ge, rank17_58.ge, rank17_59.ge, rank17_60.ge, rank17_61.ge, rank17_62.ge, rank17_63.ge, rank17_64.ge, rank17_65.ge, rank17_66.ge, rank17_67.ge, rank17_68.ge, rank17_69.ge, rank17_70.ge, rank17_71.ge, rank17_72.ge, rank17_73.ge, rank17_74.ge, rank17_75.ge, rank17_76.ge, rank17_77.ge, rank17_78.ge, rank17_79.ge, rank17_80.ge, rank17_81.ge, rank17_82.ge, rank17_83.ge, rank17_84.ge, rank17_85.ge, rank17_86.ge, rank17_87.ge, rank17_88.ge, rank17_89.ge, rank17_90.ge, rank17_91.ge, rank17_92.ge, rank17_93.ge, rank17_94.ge, rank17_95.ge, rank17_96.ge, rank17_97.ge, rank17_98.ge, rank17_99.ge, rank17_100.ge, rank17_101.ge, rank17_102.ge, rank17_103.ge, rank17_104.ge, rank17_105.ge, rank17_106.ge, rank17_107.ge, rank17_108.ge, rank17_109.ge, rank17_110.ge, rank17_111.ge, rank17_112.ge, rank17_113.ge, rank17_114.ge, rank17_115.ge, rank17_116.ge, rank17_117.ge, rank17_118.ge, rank17_119.ge, rank17_120.ge, rank17_121.ge, rank17_122.ge, rank17_123.ge, rank17_124.ge, rank17_125.ge, rank17_126.ge, rank17_127.ge, rank17_128.ge, rank17_129.ge, rank17_130.ge, rank17_131.ge, rank17_132.ge, rank17_133.ge, rank17_134.ge, rank17_135.ge, rank17_136.ge, rank17_137.ge, rank17_138.ge, rank17_139.ge, rank17_140.ge, rank17_141.ge, rank17_142.ge, rank17_143.ge, rank17_144.ge, rank17_145.ge, rank17_146.ge, rank17_147.ge, rank17_148.ge, rank17_149.ge, rank17_150.ge, rank17_151.ge, rank17_152.ge, rank17_153.ge, rank17_154.ge, rank17_155.ge, rank17_156.ge, rank17_157.ge, rank17_158.ge, rank17_159.ge, rank17_160.ge, rank17_161.ge, rank17_162.ge, rank17_163.ge, rank17_164.ge, rank17_165.ge, rank17_166.ge, rank17_167.ge, rank17_168.ge, rank17_169.ge, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem slope17 : 5439831 ≤ (step 17)^[850] 1 :=
  certifiedRanks values17 ranks17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (allRanks_sound checked17)

end W854.SmallTrajectories

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2.H1 :=
  ⟨W854.SmallTrajectories.slope16, W854.SmallTrajectories.slope17⟩
