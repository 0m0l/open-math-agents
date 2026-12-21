import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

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
open Finset
open H2Pop
namespace H2Query
theorem cnt_split {T o t C N1 N2 N3 : ℕ} (hot : o ≤ t) (htC : t ≤ o + C) (h1 : t ≤ N1) (h2 : o ≤ N2)
    (h3 : t - o ≤ N3) :
    cntBits (T % 2 ^ t) N1 = cntBits (T % 2 ^ o) N2 + cntBits ((T >>> o) % 2 ^ C % 2 ^ (t - o)) N3 := by
  unfold cntBits
  have e1 : ((range N1).filter (fun i => (T % 2 ^ t).testBit i)) =
      ((range N1).filter (fun i => i < o ∧ T.testBit i)) ∪
        ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    ext i; simp only [mem_filter, mem_union, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h, hb⟩; by_cases hio : i < o
      · exact Or.inl ⟨hi, hio, hb⟩
      · exact Or.inr ⟨hi, by omega, h, hb⟩
    · rintro (⟨hi, hio, hb⟩ | ⟨hi, _, hit, hb⟩)
      · exact ⟨hi, by omega, hb⟩
      · exact ⟨hi, hit, hb⟩
  have hd : Disjoint ((range N1).filter (fun i => i < o ∧ T.testBit i))
      ((range N1).filter (fun i => o ≤ i ∧ i < t ∧ T.testBit i)) := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  rw [e1, card_union_of_disjoint hd]
  congr 1
  · congr 1; ext i
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
    · rintro ⟨_, hio, hb⟩; exact ⟨by omega, hio, hb⟩
  · apply card_bij (fun i _ => i - o)
    · intro i hi
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hi ⊢
      obtain ⟨_, hoi, hit, hb⟩ := hi
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show o + (i - o) = i by omega]; exact hb
    · intro a ha b hb h
      simp only [mem_filter] at ha hb; omega
    · intro j hj
      simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight] at hj
      obtain ⟨_, hjt, hjC, hb⟩ := hj
      refine ⟨o + j, ?_, by omega⟩
      simp only [mem_filter, mem_range]
      exact ⟨by omega, by omega, by omega, hb⟩
end H2Query
end

section
open H2Pop
namespace H2Query
def mkC (T g W w C o : ℕ) : ℕ × ℕ × ℕ :=
  (o, classSum (Nat.mod T (Nat.pow 2 o)) g W g, Nat.mod (Nat.shiftRight T o) (Nat.pow 2 C))
noncomputable def chunksD (T g W w C o0 : ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun k ih => mkC T g W w C (Nat.add o0 (Nat.mul k C)) :: ih) n
noncomputable def walkD (T g W w C : ℕ) (fuel : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ) → List ℕ → ℕ)
    (fun _ qs => List.rec (motive := fun _ => ℕ) 0
      (fun t _ ih => Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) ih) qs)
    (fun _ ih cs qs => List.rec (motive := fun _ => ℕ) 0
      (fun t qs' _ => List.rec (motive := fun _ => ℕ)
        (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
        (fun e cs' _ => Bool.rec (ih cs' qs)
          (Bool.rec (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (ih cs qs'))
            (Nat.add (Nat.add e.2.1 (classSum (Nat.mod e.2.2 (Nat.pow 2 (Nat.sub t e.1))) g w g)) (ih cs qs'))
            (Nat.blt t (Nat.add e.1 C)))
          (Nat.ble e.1 t)) cs) qs) fuel
end H2Query
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H2P2
noncomputable def primesSeg (S k a b d : ℕ) (PL : List ℕ) : List ℕ :=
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
theorem lt_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : (x / p + 1) / 2 < c ↔ x / (2 * c - 1) < p := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  constructor
  · intro h; have : x / p < 2 * c - 1 := by omega
    rw [Nat.div_lt_iff_lt_mul hp] at this
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm p (2 * c - 1)])
  · intro h
    have : x < p * (2 * c - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have : x / p < 2 * c - 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith [mul_comm p (2 * c - 1)])
    omega
theorem le_seg {x p c : ℕ} (hp : 0 < p) (hc : 1 ≤ c) : c ≤ (x / p + 1) / 2 ↔ p ≤ x / (2 * c - 1) := by
  have := lt_seg (x := x) hp hc
  constructor
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mpr hc') (by omega)
  · intro h; by_contra hc'; push Not at hc'; exact absurd (this.mp hc') (by omega)
def pLo (x Y S s : ℕ) : ℕ := max Y (x / (2 * ((s + 1) * S) - 1) + 1)
def pHi (x K S s : ℕ) : ℕ := if s = 0 then K else min K (x / (2 * (s * S) - 1) + 1)
theorem mem_seg_iff {x Y K S s p : ℕ} (hS : 1 ≤ S) (hp : 0 < p) :
    (Y ≤ p ∧ p < K ∧ ((x / p + 1) / 2) / S = s) ↔ (pLo x Y S s ≤ p ∧ p < pHi x K S s) := by
  have hdiv : ((x / p + 1) / 2) / S = s ↔ s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < (s + 1) * S := by
    constructor
    · intro h; subst h
      exact ⟨Nat.div_mul_le_self _ _, by
        have := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
        nlinarith⟩
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv]
  have hc1 : 1 ≤ (s + 1) * S := by nlinarith
  rw [lt_seg (x := x) hp hc1]
  unfold pLo pHi
  by_cases hs : s = 0
  · subst hs; simp only [zero_mul, zero_le, true_and, if_true, ge_iff_le]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨max_le h1 (by omega), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨le_of_max_le_left h1, h2, by have := le_of_max_le_right h1; omega⟩
  · rw [if_neg hs, le_seg (x := x) hp (by nlinarith [Nat.pos_of_ne_zero hs])]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨max_le h1 (by omega), lt_min h2 (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_max_le_left h1, lt_of_lt_of_le h2 (min_le_left _ _),
        by have := le_of_max_le_right h1; omega,
        by have := lt_of_lt_of_le h2 (min_le_right _ _); omega⟩
noncomputable def p2list (x Y K S kp s : ℕ) (PLp : List ℕ) : ℕ → List ℕ := fun _ =>
  let a := pLo x Y S s
  let b := pHi x K S s
  let len := Nat.sub (Nat.div b 2) (Nat.div a 2)
  let dp := Nat.add (Nat.log2 len) 1
  primesSeg (Nat.pow 2 dp) kp a b dp PLp
def P2set (Y K : ℕ) : Finset ℕ := (Ico Y K).filter Nat.Prime
def Q (x Y K S M : ℕ) (s : ℕ) (v : ℕ × ℕ) : Prop :=
  (Fc Y (s * S) : ℤ) ≡ v.1 [ZMOD M] ∧
  ∑ p ∈ (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s),
      ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M]
theorem Q_zero (x Y K S M : ℕ) : Q x Y K S M 0 (0, 0) := by
  constructor
  · simp [Fc]
  · simp
theorem sieveSeg_le (A S : ℕ) : ∀ (L : List (ℕ × ℕ)) (s : ℕ), sieveSeg A S L s ≤ s := by
  intro L; induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem segTab_lt (A S : ℕ) (PL : List ℕ) : segTab A S PL < 2 ^ S := by
  unfold segTab
  have := sieveSeg_le A S (primePats S PL) (Nat.sub (Nat.pow 2 S) 1)
  have h : Nat.sub (Nat.pow 2 S) 1 < 2 ^ S := by
    show 2 ^ S - 1 < 2 ^ S
    have : 0 < 2 ^ S := by positivity
    omega
  omega
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
noncomputable def p2stepW (x Y K S W g M kp c C nC w : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (H2Query.walkD T g W w C 1000000 (H2Query.chunksD T g W w C 0 nC)
        (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))) M)
end H2P2
end

section
open Finset
namespace H2Rank
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
end H2Rank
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
def size2399 : (primes 2399).length = 357 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi2399 : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size2399
set_option maxRecDepth 100000 in
def size31110 : (primes 31110).length = 3350 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi31110 : Nat.primeCounting 31110 = 3350 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size31110
set_option maxRecDepth 100000 in
theorem step {a t c d : ℕ} (ha : Fc 2400 a = c) (ht : t ≤ 131072)
    (hn : a+t < 16777215) (hd : d < 16777215)
    (h : (c + classSum (segTab a 131072 (primes 2399) % 2^t) 24 13 24) % 16777215 = d) :
    Fc 2400 (a+t) = d := by
  have he := Fc_seg (A := a) (k := 2400) (W := 13) (g := 24) (M := 16777215)
    (primes_ok (y := 2399) (by decide) (by decide)) (by decide) ht
    (by decide) (by decide) (by decide)
  have hb : Fc 2400 (a+t) ≤ a+t := by
    unfold Fc
    exact (card_filter_le _ _).trans_eq (card_range _)
  unfold Nat.ModEq at he
  rw [ha, Nat.mod_eq_of_lt (lt_of_le_of_lt hb hn), h] at he
  exact he
set_option maxRecDepth 100000 in
theorem fc0 : Fc 2400 0 = 0 := by simp [Fc]
set_option maxRecDepth 100000 in
def seg131072 : (0 + classSum (segTab 0 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 22644 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc131072 : Fc 2400 131072 = 22644 :=
  step (t := 131072) fc0 (by decide) (by decide) (by decide) seg131072
set_option maxRecDepth 100000 in
def seg262144 : (22644 + classSum (segTab 131072 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 43034 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc262144 : Fc 2400 262144 = 43034 :=
  step (t := 131072) fc131072 (by decide) (by decide) (by decide) seg262144
set_option maxRecDepth 100000 in
def seg393216 : (43034 + classSum (segTab 262144 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 62590 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc393216 : Fc 2400 393216 = 62590 :=
  step (t := 131072) fc262144 (by decide) (by decide) (by decide) seg393216
set_option maxRecDepth 100000 in
def seg524288 : (62590 + classSum (segTab 393216 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 81669 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc524288 : Fc 2400 524288 = 81669 :=
  step (t := 131072) fc393216 (by decide) (by decide) (by decide) seg524288
set_option maxRecDepth 100000 in
def seg655360 : (81669 + classSum (segTab 524288 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 100430 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc655360 : Fc 2400 655360 = 100430 :=
  step (t := 131072) fc524288 (by decide) (by decide) (by decide) seg655360
set_option maxRecDepth 100000 in
def seg786432 : (100430 + classSum (segTab 655360 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 118912 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc786432 : Fc 2400 786432 = 118912 :=
  step (t := 131072) fc655360 (by decide) (by decide) (by decide) seg786432
set_option maxRecDepth 100000 in
def seg917504 : (118912 + classSum (segTab 786432 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 137168 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc917504 : Fc 2400 917504 = 137168 :=
  step (t := 131072) fc786432 (by decide) (by decide) (by decide) seg917504
set_option maxRecDepth 100000 in
def seg1048576 : (137168 + classSum (segTab 917504 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 155255 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1048576 : Fc 2400 1048576 = 155255 :=
  step (t := 131072) fc917504 (by decide) (by decide) (by decide) seg1048576
set_option maxRecDepth 100000 in
def seg1179648 : (155255 + classSum (segTab 1048576 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 173158 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1179648 : Fc 2400 1179648 = 173158 :=
  step (t := 131072) fc1048576 (by decide) (by decide) (by decide) seg1179648
set_option maxRecDepth 100000 in
def seg1310720 : (173158 + classSum (segTab 1179648 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 190952 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1310720 : Fc 2400 1310720 = 190952 :=
  step (t := 131072) fc1179648 (by decide) (by decide) (by decide) seg1310720
set_option maxRecDepth 100000 in
def seg1441792 : (190952 + classSum (segTab 1310720 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 208658 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1441792 : Fc 2400 1441792 = 208658 :=
  step (t := 131072) fc1310720 (by decide) (by decide) (by decide) seg1441792
set_option maxRecDepth 100000 in
def seg1572864 : (208658 + classSum (segTab 1441792 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 226193 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1572864 : Fc 2400 1572864 = 226193 :=
  step (t := 131072) fc1441792 (by decide) (by decide) (by decide) seg1572864
set_option maxRecDepth 100000 in
def seg1665233 : (226193 + classSum (segTab 1572864 131072 (primes 2399) % 2^92369) 24 13 24) % 16777215 = 238579 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1665233 : Fc 2400 1665233 = 238579 :=
  step (t := 92369) fc1572864 (by decide) (by decide) (by decide) seg1665233
set_option maxRecDepth 100000 in
def seg1703936 : (238579 + classSum (segTab 1665233 131072 (primes 2399) % 2^38703) 24 13 24) % 16777215 = 243713 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1703936 : Fc 2400 1703936 = 243713 :=
  step (t := 38703) fc1665233 (by decide) (by decide) (by decide) seg1703936
set_option maxRecDepth 100000 in
def seg1835008 : (243713 + classSum (segTab 1703936 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 261022 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1835008 : Fc 2400 1835008 = 261022 :=
  step (t := 131072) fc1703936 (by decide) (by decide) (by decide) seg1835008
set_option maxRecDepth 100000 in
def seg1966080 : (261022 + classSum (segTab 1835008 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 278381 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1966080 : Fc 2400 1966080 = 278381 :=
  step (t := 131072) fc1835008 (by decide) (by decide) (by decide) seg1966080
set_option maxRecDepth 100000 in
def seg2097152 : (278381 + classSum (segTab 1966080 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 295591 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2097152 : Fc 2400 2097152 = 295591 :=
  step (t := 131072) fc1966080 (by decide) (by decide) (by decide) seg2097152
set_option maxRecDepth 100000 in
def seg2228224 : (295591 + classSum (segTab 2097152 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 312729 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2228224 : Fc 2400 2228224 = 312729 :=
  step (t := 131072) fc2097152 (by decide) (by decide) (by decide) seg2228224
set_option maxRecDepth 100000 in
def seg2359296 : (312729 + classSum (segTab 2228224 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 329821 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2359296 : Fc 2400 2359296 = 329821 :=
  step (t := 131072) fc2228224 (by decide) (by decide) (by decide) seg2359296
set_option maxRecDepth 100000 in
def seg2490368 : (329821 + classSum (segTab 2359296 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 346903 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2490368 : Fc 2400 2490368 = 346903 :=
  step (t := 131072) fc2359296 (by decide) (by decide) (by decide) seg2490368
set_option maxRecDepth 100000 in
def seg2621440 : (346903 + classSum (segTab 2490368 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 363839 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2621440 : Fc 2400 2621440 = 363839 :=
  step (t := 131072) fc2490368 (by decide) (by decide) (by decide) seg2621440
set_option maxRecDepth 100000 in
def seg2743635 : (363839 + classSum (segTab 2621440 131072 (primes 2399) % 2^122195) 24 13 24) % 16777215 = 379618 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2743635 : Fc 2400 2743635 = 379618 :=
  step (t := 122195) fc2621440 (by decide) (by decide) (by decide) seg2743635
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi5487270 : Nat.primeCounting 5487270 = 379974 :=
  pi_from_fc (z := 5487270) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc2743635 pi2399
end H2TargetRank
end

section
open H2P2 H2TargetOrd H2TargetRank H2Primes H2Masks
namespace H2Blocks
abbrev V := ℕ × ℕ
def run (f : V → ℕ → V) (s : ℕ) (v : V) : ℕ → V
  | 0 => v
  | n+1 => f (run f s v n) (Nat.add s n)
theorem run_ind {f : V → ℕ → V} {I : ℕ → V → Prop} {s n : ℕ} {v : V}
    (h : I s v) (hf : ∀ j, j < n → ∀ u, I (s+j) u → I (s+j+1) (f u (s+j))) :
    I (s+n) (run f s v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hf n (by omega) _ (ih (fun j hj => hf j (by omega)))
noncomputable def trans (x Y K M g c kt : ℕ) : V → ℕ → V :=
  p2stepW x Y K 262144 16 g M 2400 c 512 512 7 (primes (kt-1)) (primes 2399)
end H2Blocks
end

section
open H2Blocks H2P2 H2Glue H2Pop H2Demo
open H2Primes H2Enum H2Masks
namespace H2WheelF
def filt (k : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p _ ih => Bool.rec ih (p :: ih) (Nat.blt p k)) l
theorem filt_eq (k : ℕ) (l : List ℕ) : filt k l = l.filter (fun p => decide (p < k)) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    show Bool.rec (motive := fun _ => List ℕ) (filt k t) (p :: filt k t) (Nat.blt p k) = _
    rw [ih, List.filter_cons]
    by_cases h : p < k
    · simp [h, Nat.blt_eq.mpr h]
    · have : Nat.blt p k = false := by
        cases hb : Nat.blt p k
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) h
      simp [h, this]
theorem filt_ok {y k : ℕ} {l : List ℕ} (hl : PrimeList y l) (hk : k - 1 ≤ y) (k1 : 1 ≤ k) :
    PrimeList (k-1) (filt k l) := by
  rw [filt_eq]
  refine ⟨hl.nodup.filter _, fun p => ?_⟩
  rw [List.mem_filter, hl.mem]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
end H2WheelF
end

section
open H2WheelF H2Masks H2TargetOrd
namespace H2FL
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 31110 := by decide +kernel
theorem FLok : PrimeList 31110 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 31111) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
end H2FL
end

section
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2 H2Blocks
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
noncomputable def walkE (T M : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun a _ ih o r acc =>
      Bool.rec
        ((fun r' => ih a r' (Nat.mod (Nat.add acc r') M)) (ecnt (Nat.mod T (Nat.pow 2 a)) a))
        ((fun r' => ih a r' (Nat.mod (Nat.add acc r') M))
          (Nat.add r (ecnt (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.sub a o))) (Nat.sub a o))))
        (Nat.ble o a))
theorem walkE_spec {T M N : ℕ} (hN : N ≤ 524286) :
    ∀ (qs : List ℕ) (o r acc : ℕ), r = cntBits (T % 2 ^ o) N → o ≤ N → (∀ a ∈ qs, a ≤ N) →
      walkE T M qs o r acc ≡ acc + (qs.map (fun a => cntBits (T % 2 ^ a) N)).sum [MOD M] := by
  intro qs
  induction qs with
  | nil => intro o r acc _ _ _; simp [walkE]; rfl
  | cons a t ih =>
    intro o r acc hr ho hq
    have ha : a ≤ N := hq a (by simp)
    have ht : ∀ b ∈ t, b ≤ N := fun b hb => hq b (by simp [hb])
    have hstep : ∀ r', r' = cntBits (T % 2 ^ a) N →
        walkE T M t a r' (Nat.mod (Nat.add acc r') M) ≡
          acc + ((a :: t).map (fun a => cntBits (T % 2 ^ a) N)).sum [MOD M] := by
      intro r' hr'
      refine (ih a r' _ hr' ha ht).trans ?_
      simp only [List.map_cons, List.sum_cons]
      rw [← hr', ← add_assoc]
      exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    show Bool.rec (motive := fun _ => ℕ)
        ((fun r' => walkE T M t a r' (Nat.mod (Nat.add acc r') M)) (ecnt (Nat.mod T (Nat.pow 2 a)) a))
        ((fun r' => walkE T M t a r' (Nat.mod (Nat.add acc r') M))
          (Nat.add r (ecnt (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.sub a o))) (Nat.sub a o))))
        (Nat.ble o a) ≡ _ [MOD M]
    cases hb : Nat.ble o a with
    | false =>
      apply hstep
      exact ecnt_spec (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) ha
    | true =>
      have hoa : o ≤ a := Nat.le_of_ble_eq_true hb
      apply hstep
      show r + ecnt ((T >>> o) % 2 ^ (a - o)) (a - o) = _
      rw [ecnt_spec (N := N) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) (by omega), hr]
      have e := H2Query.cnt_split (T := T) (o := o) (t := a) (C := a - o) (N1 := N) (N2 := N)
        (N3 := N) hoa (by omega) ha ho (by omega)
      rw [Nat.mod_mod] at e
      exact e.symm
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
theorem terms_exact {x k A S kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2)) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => 1 + Nat.primeCounting (x / p))).sum =
      lp.length * (Fc k A + Nat.primeCounting (k - 1)) +
        (lp.map (fun p => cntBits (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) S)).sum := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_exact (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) hPL hkt hcase (by omega)
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    rw [iht, ← he, hf]
    ring
noncomputable def p2stepE (x Y K S M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (ecnt T S)) M,
   walkE T M (List.reverse (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))
     0 0 (Nat.mod (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c))) M))
theorem p2_stepE {x Y K S M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hS : S ≤ 524286)
    (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2stepE x Y K S M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  obtain ⟨hb, ha⟩ := hQ
  subst hstep
  set T := segTab (s * S) S PLt with hT
  set ps := p2list x Y K S kp s PLp 0 with hps
  have hlen : (pHi x K S s) / 2 - (pLo x Y S s) / 2 ≤ 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) :=
    le_of_lt Nat.lt_log2_self
  have hpLo : Y ≤ pLo x Y S s := le_max_left _ _
  have hpHi : pHi x K S s ≤ K := by unfold pHi; split_ifs <;> simp
  have hspec := primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp (by omega)
    (le_trans hpHi hKk) hlen hlen
  have hpsdef : ps = primesSeg (2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1)) kp
      (pLo x Y S s) (pHi x K S s) (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) PLp := rfl
  rw [← hpsdef] at hspec
  have hfib : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) = ps.toFinset := by
    ext p
    simp only [P2set, mem_filter, mem_Ico, List.mem_toFinset, hspec.2]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mp ⟨h1, h2, h4⟩
      exact ⟨h3, this⟩
    · rintro ⟨h3, h1, h2⟩
      have := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 h3.pos).mpr ⟨h1, h2⟩
      exact ⟨⟨⟨this.1, this.2.1⟩, h3⟩, this.2.2⟩
  have hmem : ∀ p ∈ ps, s * S ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < s * S + S ∧ x / p < Y ^ 2 ∧
      Y ≤ x / p + 1 := by
    intro p hp
    obtain ⟨hpr, h1, h2⟩ := (hspec.2 p).mp hp
    have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1, h2⟩
    obtain ⟨hYp, hpK, hidx⟩ := hseg
    have hd1 := Nat.div_mul_le_self ((x / p + 1) / 2) S
    have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
    rw [hidx] at hd1 hd2
    have hpp : p * p ≤ x := by
      have : p ≤ K - 1 := by omega
      nlinarith [Nat.pow_le_pow_left this 2]
    have hxp : p ≤ x / p := (Nat.le_div_iff_mul_le hpr.pos).mpr hpp
    refine ⟨by nlinarith, by nlinarith, ?_, by omega⟩
    have : x / p * p ≤ x := Nat.div_mul_le_self x p
    have hY3 : Y ^ 3 ≤ p * Y ^ 2 := by nlinarith [Nat.mul_le_mul_right (Y ^ 2) hYp]
    by_contra hc'; push Not at hc'
    nlinarith [Nat.mul_le_mul_right p hc']
  have hterms := terms_exact (x := x) (A := s * S) (S := S) hPLt hY hkt hcase ps hmem
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  have hTlt : T < 2 ^ S := segTab_lt _ _ _
  constructor
  · -- base
    have hf := Fc_exact (A := s * S) (S := S) (t := S) (Y := Y) hPLt hkt hcase le_rfl
    rw [Nat.mod_eq_of_lt hTlt, show s * S + S = (s + 1) * S by ring] at hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (ecnt T S)) M : ℕ) : ℤ) [ZMOD M]
    rw [ecnt_spec hTlt hS le_rfl, hf]
    show _ ≡ (((v.1 + cntBits T S) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    push_cast
    exact hb.add_right _
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    have hw := walkE_spec (T := T) (M := M) (N := S) hS
      ((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse) 0 0
      ((v.2 + lsum (fun _ => 1) ps * (v.1 + c)) % M) (by simp [cntBits, Nat.mod_one]) (by omega) (by
        intro a ha
        rw [List.mem_reverse, lmapN_eq, List.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        have := hmem p hp
        show (x / p + 1) / 2 - s * S ≤ S
        omega)
    have hsum : (((lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps).reverse).map
        (fun a => cntBits (T % 2 ^ a) S)).sum =
        (ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum := by
      rw [List.map_reverse, List.sum_reverse, lmapN_eq, List.map_map]; rfl
    rw [hsum] at hw
    have hw' := (Int.natCast_modEq_iff).mpr hw
    refine Int.ModEq.trans ?_ hw'.symm
    have e1 : (ps.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum =
        (((ps.map (fun p => 1 + Nat.primeCounting (x / p))).sum : ℕ) : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [e1, hterms, lsum_one]
    have hl := ha.add ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have hr : ((((v.2 + ps.length * (v.1 + c)) % M : ℕ) : ℤ)) ≡
        (v.2 : ℤ) + ps.length * ((v.1 : ℤ) + c) [ZMOD M] := by
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    have key := (hl.add_right ((ps.map (fun p => cntBits (T % 2 ^ ((x / p + 1) / 2 - s * S)) S)).sum : ℕ)).trans
      (hr.add_right _).symm
    rw [Nat.cast_add (((v.2 + ps.length * (v.1 + c)) % M)), Nat.cast_add, Nat.cast_mul, ← add_assoc]
    rw [hT] at key
    push_cast at key ⊢
    exact key
theorem blockE {x Y K M c kt kp s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList (kp-1) lp)
    (hkt : 3 ≤ kt) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y) (hK : K ≤ kp^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (p2stepE x Y K 262144 M kp c lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [← hv]
  apply run_ind hu
  intro j hj z hz
  apply p2_stepE (kt := kt) ht hkt (by omega) (by decide) (by decide) hp hkp hkpY hK hc hx hxK hz _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
end H1P2E
end

section
open Finset H2P2 H2Blocks H2TargetRank H2Rank H2WheelF H2FL
namespace W844Large4
abbrev C := Q 30110134441897 31111 5487271 262144 0
theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _
private theorem cut : (3350:ℤ) ≡ (Nat.primeCounting 31110 : ℤ) [ZMOD 0] := by rw [pi31110] <;> rfl
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 31111 := by decide)
    (ht : t = 31111 ∨ (t ≤ 31111 ∧ 31111 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 30110134441897 31111 5487271 262144 0 2400 3350 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) : C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he
def state4 : C 4 (152262,0) := advance 0 4 31111 (0,0) (152262,0) state0
def state8 : C 8 (292598,0) := advance 4 4 2049 (152262,0) (292598,0) state4
def state12 : C 12 (428153,18388094295) := advance 8 4 2509 (292598,0) (428153,18388094295) state8
def state16 : C 16 (560814,57011961503) := advance 12 4 2897 (428153,18388094295) (560814,57011961503) state12
def state20 : C 20 (691367,86889270476) := advance 16 4 3239 (560814,57011961503) (691367,86889270476) state16
def state24 : C 24 (820400,111367363758) := advance 20 4 3548 (691367,86889270476) (820400,111367363758) state20
def state28 : C 28 (948002,132026867589) := advance 24 4 3832 (820400,111367363758) (948002,132026867589) state24
def state32 : C 32 (1074522,150004879589) := advance 28 4 4097 (948002,132026867589) (1074522,150004879589) state28
def state36 : C 36 (1200220,165815556518) := advance 32 4 4345 (1074522,150004879589) (1200220,165815556518) state32
def state40 : C 40 (1324881,179947703759) := advance 36 4 4580 (1200220,165815556518) (1324881,179947703759) state36
def state44 : C 44 (1448964,192770196357) := advance 40 4 4803 (1324881,179947703759) (1448964,192770196357) state40
def state48 : C 48 (1572312,204430441961) := advance 44 4 5017 (1448964,192770196357) (1572312,204430441961) state44
def state52 : C 52 (1695067,215297570581) := advance 48 4 5222 (1572312,204430441961) (1695067,215297570581) state48
def state56 : C 56 (1817296,225238016153) := advance 52 4 5419 (1695067,215297570581) (1817296,225238016153) state52
def state60 : C 60 (1939035,234570186625) := advance 56 4 5609 (1817296,225238016153) (1939035,234570186625) state56
def state64 : C 64 (2060340,243232864453) := advance 60 4 5793 (1939035,234570186625) (2060340,243232864453) state60
def state68 : C 68 (2180906,251428283557) := advance 64 4 5971 (2060340,243232864453) (2180906,251428283557) state64
def state72 : C 72 (2301306,259153861559) := advance 68 4 6145 (2180906,251428283557) (2301306,259153861559) state68
def state76 : C 76 (2421558,266525546772) := advance 72 4 6313 (2301306,259153861559) (2421558,266525546772) state72
def state80 : C 80 (2541052,273448043596) := advance 76 4 6477 (2421558,266525546772) (2541052,273448043596) state76
def state84 : C 84 (2660306,280086764495) := advance 80 4 6637 (2541052,273448043596) (2660306,280086764495) state80
def state88 : C 88 (2779456,286383810714) := advance 84 4 6793 (2660306,280086764495) (2779456,286383810714) state84
def state92 : C 92 (2897958,292318304969) := advance 88 4 6946 (2779456,286383810714) (2897958,292318304969) state88
def state96 : C 96 (3016466,298110454196) := advance 92 4 7095 (2897958,292318304969) (3016466,298110454196) state92
def state100 : C 100 (3134563,303700291051) := advance 96 4 7241 (3016466,298110454196) (3134563,303700291051) state96
def state104 : C 104 (3252253,309014718332) := advance 100 4 7385 (3134563,303700291051) (3252253,309014718332) state100
def state108 : C 108 (3369894,314111187687) := advance 104 4 7525 (3252253,309014718332) (3369894,314111187687) state104
def state112 : C 112 (3487305,319111402496) := advance 108 4 7663 (3369894,314111187687) (3487305,319111402496) state108
def state116 : C 116 (3604442,323874270267) := advance 112 4 7799 (3487305,319111402496) (3604442,323874270267) state112
def state120 : C 120 (3721229,328489063366) := advance 116 4 7932 (3604442,323874270267) (3721229,328489063366) state116
def state124 : C 124 (3837846,333077624679) := advance 120 4 8063 (3721229,328489063366) (3837846,333077624679) state120
def state128 : C 128 (3954460,337301662580) := advance 124 4 8193 (3837846,333077624679) (3954460,337301662580) state124
def state132 : C 132 (4070694,341442413945) := advance 128 4 8320 (3954460,337301662580) (4070694,341442413945) state128
def state136 : C 136 (4186802,345602260711) := advance 132 4 8445 (4070694,341442413945) (4186802,345602260711) state132
def state140 : C 140 (4302790,349573993180) := advance 136 4 8568 (4186802,345602260711) (4302790,349573993180) state136
def state144 : C 144 (4418469,353326018133) := advance 140 4 8689 (4302790,349573993180) (4418469,353326018133) state140
def state148 : C 148 (4533927,357169613695) := advance 144 4 8809 (4418469,353326018133) (4533927,357169613695) state144
def state152 : C 152 (4649139,360739627320) := advance 148 4 8928 (4533927,357169613695) (4649139,360739627320) state148
def state156 : C 156 (4764455,364209354920) := advance 152 4 9044 (4649139,360739627320) (4764455,364209354920) state152
def state160 : C 160 (4879457,367658155316) := advance 156 4 9159 (4764455,364209354920) (4879457,367658155316) state156
def state164 : C 164 (4994215,371071597402) := advance 160 4 9273 (4879457,367658155316) (4994215,371071597402) state160
def state168 : C 168 (5108929,374397378166) := advance 164 4 9386 (4994215,371071597402) (5108929,374397378166) state164
def state172 : C 172 (5223387,377602334450) := advance 168 4 9497 (5108929,374397378166) (5223387,377602334450) state168
def state176 : C 176 (5337847,380761959605) := advance 172 4 9606 (5223387,377602334450) (5337847,380761959605) state172
def state180 : C 180 (5452030,383919828955) := advance 176 4 9715 (5337847,380761959605) (5452030,383919828955) state176
def state184 : C 184 (5566279,387045120885) := advance 180 4 9822 (5452030,383919828955) (5566279,387045120885) state180
def state188 : C 188 (5680403,389920398435) := advance 184 4 9929 (5566279,387045120885) (5680403,389920398435) state184
def state192 : C 192 (5794057,392904624329) := advance 188 4 10034 (5680403,389920398435) (5794057,392904624329) state188
def state196 : C 196 (5908001,395638350714) := advance 192 4 10138 (5794057,392904624329) (5908001,395638350714) state192
def state200 : C 200 (6021660,398383357479) := advance 196 4 10241 (5908001,395638350714) (6021660,398383357479) state196
def state204 : C 204 (6135010,401108559601) := advance 200 4 10342 (6021660,398383357479) (6135010,401108559601) state200
def state208 : C 208 (6248634,403728964774) := advance 204 4 10443 (6135010,401108559601) (6248634,403728964774) state204
def state212 : C 212 (6361888,406346687323) := advance 208 4 10543 (6248634,403728964774) (6361888,406346687323) state208
def state216 : C 216 (6475043,409011786844) := advance 212 4 10642 (6361888,406346687323) (6475043,409011786844) state212
def state220 : C 220 (6587798,411514009309) := advance 216 4 10740 (6475043,409011786844) (6587798,411514009309) state216
def state224 : C 224 (6700746,413940046921) := advance 220 4 10837 (6587798,411514009309) (6700746,413940046921) state220
def state228 : C 228 (6813400,416380190412) := advance 224 4 10934 (6700746,413940046921) (6813400,416380190412) state224
def state232 : C 232 (6926078,418841006864) := advance 228 4 11029 (6813400,416380190412) (6926078,418841006864) state228
def state236 : C 236 (7038674,421230300956) := advance 232 4 11124 (6926078,418841006864) (7038674,421230300956) state232
def state240 : C 240 (7151283,423565765493) := advance 236 4 11218 (7038674,421230300956) (7151283,423565765493) state236
def state244 : C 244 (7263659,425750109203) := advance 240 4 11311 (7151283,423565765493) (7263659,425750109203) state240
def state248 : C 248 (7376065,427895325840) := advance 244 4 11403 (7263659,425750109203) (7376065,427895325840) state244
def state252 : C 252 (7488233,430222506359) := advance 248 4 11495 (7376065,427895325840) (7488233,430222506359) state248
def state256 : C 256 (7600204,432388553831) := advance 252 4 11586 (7488233,430222506359) (7600204,432388553831) state252
def state260 : C 260 (7712136,434548452788) := advance 256 4 11676 (7600204,432388553831) (7712136,434548452788) state256
def state264 : C 264 (7824067,436693034221) := advance 260 4 11765 (7712136,434548452788) (7824067,436693034221) state260
def state268 : C 268 (7935914,438718831343) := advance 264 4 11854 (7824067,436693034221) (7935914,438718831343) state264
def state272 : C 272 (8047684,440725553358) := advance 268 4 11942 (7935914,438718831343) (8047684,440725553358) state268
def state276 : C 276 (8159585,442833421357) := advance 272 4 12030 (8047684,440725553358) (8159585,442833421357) state272
def state280 : C 280 (8271079,444904411141) := advance 276 4 12117 (8159585,442833421357) (8271079,444904411141) state276
def state284 : C 284 (8382587,446778556197) := advance 280 4 12203 (8271079,444904411141) (8382587,446778556197) state280
def state288 : C 288 (8493772,448719850334) := advance 284 4 12289 (8382587,446778556197) (8493772,448719850334) state284
def state292 : C 292 (8605028,450652921840) := advance 288 4 12374 (8493772,448719850334) (8605028,450652921840) state288
def state296 : C 296 (8716275,452454807660) := advance 292 4 12458 (8605028,450652921840) (8716275,452454807660) state292
def state300 : C 300 (8827500,454446980352) := advance 296 4 12542 (8716275,452454807660) (8827500,454446980352) state296
def state304 : C 304 (8938451,456224688670) := advance 300 4 12625 (8827500,454446980352) (8938451,456224688670) state300
def state308 : C 308 (9049451,458006106168) := advance 304 4 12708 (8938451,456224688670) (9049451,458006106168) state304
def state312 : C 312 (9160482,459891232522) := advance 308 4 12790 (9049451,458006106168) (9160482,459891232522) state308
def state316 : C 316 (9271107,461735347213) := advance 312 4 12872 (9160482,459891232522) (9271107,461735347213) state312
def state320 : C 320 (9382051,463415403670) := advance 316 4 12953 (9271107,461735347213) (9382051,463415403670) state316
def state324 : C 324 (9492872,465161409877) := advance 320 4 13034 (9382051,463415403670) (9492872,465161409877) state320
def state328 : C 328 (9603594,466880207275) := advance 324 4 13114 (9492872,465161409877) (9603594,466880207275) state324
def state332 : C 332 (9714224,468551653564) := advance 328 4 13194 (9603594,466880207275) (9714224,468551653564) state328
def state336 : C 336 (9824680,470222549983) := advance 332 4 13273 (9714224,468551653564) (9824680,470222549983) state332
def state340 : C 340 (9935334,471941903091) := advance 336 4 13352 (9824680,470222549983) (9935334,471941903091) state336
def state344 : C 344 (10045688,473501292147) := advance 340 4 13430 (9935334,471941903091) (10045688,473501292147) state340
def state348 : C 348 (10155593,475077455686) := advance 344 4 13508 (10045688,473501292147) (10155593,475077455686) state344
def state352 : C 352 (10265862,476599641419) := advance 348 4 13585 (10155593,475077455686) (10265862,476599641419) state348
def state356 : C 356 (10376140,478168823343) := advance 352 4 13662 (10265862,476599641419) (10376140,478168823343) state352
def state360 : C 360 (10486131,479755103609) := advance 356 4 13739 (10376140,478168823343) (10486131,479755103609) state356
def state364 : C 364 (10596170,481210169935) := advance 360 4 13815 (10486131,479755103609) (10596170,481210169935) state360
def state368 : C 368 (10705926,482701481350) := advance 364 4 13891 (10596170,481210169935) (10705926,482701481350) state364
def state372 : C 372 (10816077,484208367944) := advance 368 4 13966 (10705926,482701481350) (10816077,484208367944) state368
def state376 : C 376 (10925652,485708986704) := advance 372 4 14041 (10816077,484208367944) (10925652,485708986704) state372
def state380 : C 380 (11035206,487279987517) := advance 376 4 14115 (10925652,485708986704) (11035206,487279987517) state376
def state384 : C 384 (11145031,488711060091) := advance 380 4 14189 (11035206,487279987517) (11145031,488711060091) state380
def state388 : C 388 (11254706,490256639643) := advance 384 4 14263 (11145031,488711060091) (11254706,490256639643) state384
def state392 : C 392 (11364303,491682188462) := advance 388 4 14337 (11254706,490256639643) (11364303,491682188462) state388
def state396 : C 396 (11473889,493098542703) := advance 392 4 14409 (11364303,491682188462) (11473889,493098542703) state392
def state400 : C 400 (11583409,494424540870) := advance 396 4 14482 (11473889,493098542703) (11583409,494424540870) state396
def state404 : C 404 (11692753,495739873034) := advance 400 4 14554 (11583409,494424540870) (11692753,495739873034) state400
def state408 : C 408 (11801923,497149838891) := advance 404 4 14626 (11692753,495739873034) (11801923,497149838891) state404
def state412 : C 412 (11911385,498572794251) := advance 408 4 14698 (11801923,497149838891) (11911385,498572794251) state408
def state416 : C 416 (12020541,499925477822) := advance 412 4 14769 (11911385,498572794251) (12020541,499925477822) state412
def state420 : C 420 (12129650,501217917045) := advance 416 4 14840 (12020541,499925477822) (12129650,501217917045) state416
def state424 : C 424 (12238842,502680236882) := advance 420 4 14910 (12129650,501217917045) (12238842,502680236882) state420
def state428 : C 428 (12348145,503983576826) := advance 424 4 14980 (12238842,502680236882) (12348145,503983576826) state424
def state432 : C 432 (12457028,505273977140) := advance 428 4 15050 (12348145,503983576826) (12457028,505273977140) state428
def state436 : C 436 (12565882,506575463864) := advance 432 4 15120 (12457028,505273977140) (12565882,506575463864) state432
def state440 : C 440 (12674957,507774611289) := advance 436 4 15189 (12565882,506575463864) (12674957,507774611289) state436
def state444 : C 444 (12783815,509073205128) := advance 440 4 15258 (12674957,507774611289) (12783815,509073205128) state440
def state448 : C 448 (12892506,510434502897) := advance 444 4 15326 (12783815,509073205128) (12892506,510434502897) state444
def state452 : C 452 (13001432,511664810582) := advance 448 4 15395 (12892506,510434502897) (13001432,511664810582) state448
def state456 : C 456 (13110302,512827268801) := advance 452 4 15463 (13001432,511664810582) (13110302,512827268801) state452
def state460 : C 460 (13219152,514038483564) := advance 456 4 15530 (13110302,512827268801) (13219152,514038483564) state456
def state464 : C 464 (13327568,515273025606) := advance 460 4 15598 (13219152,514038483564) (13327568,515273025606) state460
def state468 : C 468 (13436334,516504310825) := advance 464 4 15665 (13327568,515273025606) (13436334,516504310825) state464
def state472 : C 472 (13544732,517678146766) := advance 468 4 15731 (13436334,516504310825) (13544732,517678146766) state468
def state476 : C 476 (13653296,519024831887) := advance 472 4 15798 (13544732,517678146766) (13653296,519024831887) state472
def state480 : C 480 (13761824,520231720254) := advance 476 4 15864 (13653296,519024831887) (13761824,520231720254) state476
def state484 : C 484 (13870022,521351319603) := advance 480 4 15930 (13761824,520231720254) (13870022,521351319603) state480
def state488 : C 488 (13978558,522493746791) := advance 484 4 15996 (13870022,521351319603) (13978558,522493746791) state484
def state492 : C 492 (14086753,523644759617) := advance 488 4 16061 (13978558,522493746791) (14086753,523644759617) state488
def state496 : C 496 (14194972,524762468968) := advance 492 4 16126 (14086753,523644759617) (14194972,524762468968) state492
def state500 : C 500 (14303334,525873827550) := advance 496 4 16191 (14194972,524762468968) (14303334,525873827550) state496
def state504 : C 504 (14411319,527008228106) := advance 500 4 16256 (14303334,525873827550) (14411319,527008228106) state500
def state508 : C 508 (14519649,528093672962) := advance 504 4 16320 (14411319,527008228106) (14519649,528093672962) state504
def state512 : C 512 (14627494,529186889750) := advance 508 4 16385 (14519649,528093672962) (14627494,529186889750) state508
def state516 : C 516 (14735469,530288168418) := advance 512 4 16448 (14627494,529186889750) (14735469,530288168418) state512
def state520 : C 520 (14843415,531412577251) := advance 516 4 16512 (14735469,530288168418) (14843415,531412577251) state516
def state524 : C 524 (14951466,532351445957) := advance 520 4 16575 (14843415,531412577251) (14951466,532351445957) state520
def state528 : C 528 (15059401,533552157011) := advance 524 4 16639 (14951466,532351445957) (15059401,533552157011) state524
def state532 : C 532 (15167146,534595317191) := advance 528 4 16701 (15059401,533552157011) (15167146,534595317191) state528
def state536 : C 536 (15275061,535508515867) := advance 532 4 16764 (15167146,534595317191) (15275061,535508515867) state532
def state540 : C 540 (15382869,536643102121) := advance 536 4 16827 (15275061,535508515867) (15382869,536643102121) state536
def state544 : C 544 (15490318,537630979496) := advance 540 4 16889 (15382869,536643102121) (15490318,537630979496) state540
def state548 : C 548 (15598099,538672464393) := advance 544 4 16951 (15490318,537630979496) (15598099,538672464393) state544
def state552 : C 552 (15705729,539752545512) := advance 548 4 17012 (15598099,538672464393) (15705729,539752545512) state548
def state556 : C 556 (15813331,540745436268) := advance 552 4 17074 (15705729,539752545512) (15813331,540745436268) state552
def state560 : C 560 (15920989,541602559474) := advance 556 4 17135 (15813331,540745436268) (15920989,541602559474) state556
def state564 : C 564 (16028521,542737119236) := advance 560 4 17196 (15920989,541602559474) (16028521,542737119236) state560
def state568 : C 568 (16136036,543831153833) := advance 564 4 17257 (16028521,542737119236) (16136036,543831153833) state564
def state572 : C 572 (16243497,544738025965) := advance 568 4 17318 (16136036,543831153833) (16243497,544738025965) state568
def state576 : C 576 (16351026,545732445767) := advance 572 4 17378 (16243497,544738025965) (16351026,545732445767) state572
def state580 : C 580 (16458113,546667763949) := advance 576 4 17439 (16351026,545732445767) (16458113,546667763949) state576
def state584 : C 584 (16565696,547724585403) := advance 580 4 17499 (16458113,546667763949) (16565696,547724585403) state580
def state588 : C 588 (16673163,548588946180) := advance 584 4 17558 (16565696,547724585403) (16673163,548588946180) state584
def state592 : C 592 (16780521,549458722749) := advance 588 4 17618 (16673163,548588946180) (16780521,549458722749) state588
def state596 : C 596 (16887697,550418236082) := advance 592 4 17677 (16780521,549458722749) (16887697,550418236082) state592
def state600 : C 600 (16994937,551384123713) := advance 596 4 17737 (16887697,550418236082) (16994937,551384123713) state596
def state604 : C 604 (17101977,552424444455) := advance 600 4 17796 (16994937,551384123713) (17101977,552424444455) state600
def state608 : C 608 (17209015,553351073779) := advance 604 4 17855 (17101977,552424444455) (17209015,553351073779) state604
def state612 : C 612 (17316082,554335230957) := advance 608 4 17913 (17209015,553351073779) (17316082,554335230957) state608
def state616 : C 616 (17422963,555204202116) := advance 612 4 17972 (17316082,554335230957) (17422963,555204202116) state612
def state620 : C 620 (17530014,556218300390) := advance 616 4 18030 (17422963,555204202116) (17530014,556218300390) state616
def state624 : C 624 (17637018,557185561647) := advance 620 4 18088 (17530014,556218300390) (17637018,557185561647) state620
def state628 : C 628 (17743891,558034836499) := advance 624 4 18146 (17637018,557185561647) (17743891,558034836499) state624
def state632 : C 632 (17850773,558942595697) := advance 628 4 18204 (17743891,558034836499) (17850773,558942595697) state628
def state636 : C 636 (17957612,559766309204) := advance 632 4 18261 (17850773,558942595697) (17957612,559766309204) state632
def state640 : C 640 (18064579,560793105525) := advance 636 4 18318 (17957612,559766309204) (18064579,560793105525) state636
def state644 : C 644 (18171285,561717302708) := advance 640 4 18376 (18064579,560793105525) (18171285,561717302708) state640
def state648 : C 648 (18277983,562683406038) := advance 644 4 18433 (18171285,561717302708) (18277983,562683406038) state644
def state652 : C 652 (18384928,563306715972) := advance 648 4 18489 (18277983,562683406038) (18384928,563306715972) state648
def state656 : C 656 (18491633,564265919314) := advance 652 4 18546 (18384928,563306715972) (18491633,564265919314) state652
def state660 : C 660 (18598336,565119039884) := advance 656 4 18602 (18491633,564265919314) (18598336,565119039884) state656
def state664 : C 664 (18704798,565883804384) := advance 660 4 18659 (18598336,565119039884) (18704798,565883804384) state660
def state668 : C 668 (18811583,566840480468) := advance 664 4 18715 (18704798,565883804384) (18811583,566840480468) state664
def state672 : C 672 (18917958,567614199730) := advance 668 4 18771 (18811583,566840480468) (18917958,567614199730) state668
def state676 : C 676 (19024675,568506063920) := advance 672 4 18827 (18917958,567614199730) (19024675,568506063920) state672
def state680 : C 680 (19131163,569269512519) := advance 676 4 18882 (19024675,568506063920) (19131163,569269512519) state676
def state684 : C 684 (19237538,570132845459) := advance 680 4 18938 (19131163,569269512519) (19237538,570132845459) state680
def state688 : C 688 (19343726,570846708879) := advance 684 4 18993 (19237538,570132845459) (19343726,570846708879) state684
def state692 : C 692 (19450185,571719596397) := advance 688 4 19048 (19343726,570846708879) (19450185,571719596397) state688
def state696 : C 696 (19556572,572480546529) := advance 692 4 19103 (19450185,571719596397) (19556572,572480546529) state692
def state700 : C 700 (19663170,573284575707) := advance 696 4 19158 (19556572,572480546529) (19663170,573284575707) state696
def state704 : C 704 (19769397,574171719930) := advance 700 4 19212 (19663170,573284575707) (19769397,574171719930) state700
def state708 : C 708 (19875488,574964679489) := advance 704 4 19267 (19769397,574171719930) (19875488,574964679489) state704
def state712 : C 712 (19981651,575921457700) := advance 708 4 19321 (19875488,574964679489) (19981651,575921457700) state708
def state716 : C 716 (20088227,576682945897) := advance 712 4 19375 (19981651,575921457700) (20088227,576682945897) state712
def state720 : C 720 (20194554,577549240121) := advance 716 4 19430 (20088227,576682945897) (20194554,577549240121) state716
def state724 : C 724 (20300966,578318893479) := advance 720 4 19483 (20194554,577549240121) (20300966,578318893479) state720
def state728 : C 728 (20407328,579051652304) := advance 724 4 19537 (20300966,578318893479) (20407328,579051652304) state724
def state732 : C 732 (20513420,579849760498) := advance 728 4 19591 (20407328,579051652304) (20513420,579849760498) state728
def state736 : C 736 (20619337,580549273368) := advance 732 4 19644 (20513420,579849760498) (20619337,580549273368) state732
def state740 : C 740 (20725454,581335149018) := advance 736 4 19698 (20619337,580549273368) (20725454,581335149018) state736
def state744 : C 744 (20831364,582228700731) := advance 740 4 19751 (20725454,581335149018) (20831364,582228700731) state740
def state748 : C 748 (20937379,582938905894) := advance 744 4 19804 (20831364,582228700731) (20937379,582938905894) state744
def state752 : C 752 (21043305,583673681259) := advance 748 4 19857 (20937379,582938905894) (21043305,583673681259) state748
def state756 : C 756 (21149054,584433406137) := advance 752 4 19909 (21043305,583673681259) (21149054,584433406137) state752
def state760 : C 760 (21255109,585154613222) := advance 756 4 19962 (21149054,584433406137) (21255109,585154613222) state756
def state764 : C 764 (21360950,585943126968) := advance 760 4 20014 (21255109,585154613222) (21360950,585943126968) state760
def state768 : C 768 (21466776,586628518263) := advance 764 4 20067 (21360950,585943126968) (21466776,586628518263) state764
def state772 : C 772 (21572623,587403206225) := advance 768 4 20119 (21466776,586628518263) (21572623,587403206225) state768
def state776 : C 776 (21678448,588225071629) := advance 772 4 20171 (21572623,587403206225) (21678448,588225071629) state772
def state780 : C 780 (21784215,588898958565) := advance 776 4 20223 (21678448,588225071629) (21784215,588898958565) state776
def state784 : C 784 (21889944,589641436838) := advance 780 4 20275 (21784215,588898958565) (21889944,589641436838) state780
def state788 : C 788 (21995666,590366057744) := advance 784 4 20326 (21889944,589641436838) (21995666,590366057744) state784
def state792 : C 792 (22101432,591027639020) := advance 788 4 20378 (21995666,590366057744) (22101432,591027639020) state788
def state796 : C 796 (22207152,591736738498) := advance 792 4 20429 (22101432,591027639020) (22207152,591736738498) state792
def state800 : C 800 (22312569,592560559638) := advance 796 4 20481 (22207152,591736738498) (22312569,592560559638) state796
def state804 : C 804 (22418105,593209341190) := advance 800 4 20532 (22312569,592560559638) (22418105,593209341190) state800
def state808 : C 808 (22523816,594040680546) := advance 804 4 20583 (22418105,593209341190) (22523816,594040680546) state804
def state812 : C 812 (22629609,594785714853) := advance 808 4 20634 (22523816,594040680546) (22629609,594785714853) state808
def state816 : C 816 (22734989,595489005108) := advance 812 4 20684 (22629609,594785714853) (22734989,595489005108) state812
def state820 : C 820 (22840464,596286778660) := advance 816 4 20735 (22734989,595489005108) (22840464,596286778660) state816
def state824 : C 824 (22945904,596927842139) := advance 820 4 20785 (22840464,596286778660) (22945904,596927842139) state820
def state828 : C 828 (23051186,597549092223) := advance 824 4 20836 (22945904,596927842139) (23051186,597549092223) state824
def state832 : C 832 (23156610,598173051032) := advance 828 4 20886 (23051186,597549092223) (23156610,598173051032) state828
def state836 : C 836 (23262038,598869531923) := advance 832 4 20936 (23156610,598173051032) (23262038,598869531923) state832
def state840 : C 840 (23367397,599522474405) := advance 836 4 20986 (23262038,598869531923) (23367397,599522474405) state836
def state844 : C 844 (23472966,600061357619) := advance 840 4 21036 (23367397,599522474405) (23472966,600061357619) state840
def state848 : C 848 (23578420,600814416761) := advance 844 4 21086 (23472966,600061357619) (23578420,600814416761) state844
def state852 : C 852 (23683657,601570975929) := advance 848 4 21136 (23578420,600814416761) (23683657,601570975929) state848
def state856 : C 856 (23788907,602235811731) := advance 852 4 21185 (23683657,601570975929) (23788907,602235811731) state852
def state860 : C 860 (23894111,602927285216) := advance 856 4 21235 (23788907,602235811731) (23894111,602927285216) state856
def state864 : C 864 (23999357,603573932279) := advance 860 4 21284 (23894111,602927285216) (23999357,603573932279) state860
def state868 : C 868 (24104541,604151126822) := advance 864 4 21333 (23999357,603573932279) (24104541,604151126822) state864
def state872 : C 872 (24209934,604755134289) := advance 868 4 21382 (24104541,604151126822) (24209934,604755134289) state868
def state876 : C 876 (24314963,605531682984) := advance 872 4 21431 (24209934,604755134289) (24314963,605531682984) state872
def state880 : C 880 (24420022,606214007097) := advance 876 4 21480 (24314963,605531682984) (24420022,606214007097) state876
def state884 : C 884 (24525238,606899366876) := advance 880 4 21529 (24420022,606214007097) (24525238,606899366876) state880
def state888 : C 888 (24630290,607464659038) := advance 884 4 21578 (24525238,606899366876) (24630290,607464659038) state884
def state892 : C 892 (24735532,608056972205) := advance 888 4 21626 (24630290,607464659038) (24735532,608056972205) state888
def state896 : C 896 (24840462,608602369322) := advance 892 4 21674 (24735532,608056972205) (24840462,608602369322) state892
def state900 : C 900 (24945557,609150062046) := advance 896 4 21723 (24840462,608602369322) (24945557,609150062046) state896
def state904 : C 904 (25050325,609975047408) := advance 900 4 21771 (24945557,609150062046) (25050325,609975047408) state900
def state908 : C 908 (25155202,610703039974) := advance 904 4 21819 (25050325,609975047408) (25155202,610703039974) state904
def state912 : C 912 (25260384,611257744895) := advance 908 4 21867 (25155202,610703039974) (25260384,611257744895) state908
def state916 : C 916 (25365538,611839964813) := advance 912 4 21915 (25260384,611257744895) (25365538,611839964813) state912
def state920 : C 920 (25470292,612450011376) := advance 916 4 21963 (25365538,611839964813) (25470292,612450011376) state916
def state924 : C 924 (25575219,612986056807) := advance 920 4 22011 (25470292,612450011376) (25575219,612986056807) state920
def state928 : C 928 (25680079,613652329031) := advance 924 4 22058 (25575219,612986056807) (25680079,613652329031) state924
def state932 : C 932 (25784769,614270162568) := advance 928 4 22106 (25680079,613652329031) (25784769,614270162568) state928
def state936 : C 936 (25889648,614916118342) := advance 932 4 22153 (25784769,614270162568) (25889648,614916118342) state932
def state940 : C 940 (25994404,615434952865) := advance 936 4 22200 (25889648,614916118342) (25994404,615434952865) state936
def state944 : C 944 (26099148,616008131535) := advance 940 4 22247 (25994404,615434952865) (26099148,616008131535) state940
def state948 : C 948 (26204045,616714464528) := advance 944 4 22295 (26099148,616008131535) (26204045,616714464528) state944
def state952 : C 952 (26308702,617187291533) := advance 948 4 22342 (26204045,616714464528) (26308702,617187291533) state948
def state956 : C 956 (26413321,617820250431) := advance 952 4 22388 (26308702,617187291533) (26413321,617820250431) state952
def state960 : C 960 (26517672,618243695719) := advance 956 4 22435 (26413321,617820250431) (26517672,618243695719) state956
def state964 : C 964 (26622153,618881473121) := advance 960 4 22482 (26517672,618243695719) (26622153,618881473121) state960
def state968 : C 968 (26726764,619601927409) := advance 964 4 22529 (26622153,618881473121) (26726764,619601927409) state964
def state972 : C 972 (26831518,620164531892) := advance 968 4 22575 (26726764,619601927409) (26831518,620164531892) state968
def state976 : C 976 (26935635,620836483507) := advance 972 4 22621 (26831518,620164531892) (26935635,620836483507) state972
def state980 : C 980 (27040281,621349404377) := advance 976 4 22668 (26935635,620836483507) (27040281,621349404377) state976
def state984 : C 984 (27144601,621972763234) := advance 980 4 22714 (27040281,621349404377) (27144601,621972763234) state980
def state988 : C 988 (27249454,622571358722) := advance 984 4 22760 (27144601,621972763234) (27249454,622571358722) state984
def state992 : C 992 (27354010,623144771205) := advance 988 4 22806 (27249454,622571358722) (27354010,623144771205) state988
def state996 : C 996 (27458289,623802683209) := advance 992 4 22852 (27354010,623144771205) (27458289,623802683209) state992
def state1000 : C 1000 (27562797,624270313528) := advance 996 4 22898 (27458289,623802683209) (27562797,624270313528) state996
def state1004 : C 1004 (27667170,624877934094) := advance 1000 4 22944 (27562797,624270313528) (27667170,624877934094) state1000
def state1008 : C 1008 (27771809,625515492331) := advance 1004 4 22989 (27667170,624877934094) (27771809,625515492331) state1004
def state1012 : C 1012 (27876251,626183278768) := advance 1008 4 23035 (27771809,625515492331) (27876251,626183278768) state1008
def state1016 : C 1016 (27980500,626797759177) := advance 1012 4 23080 (27876251,626183278768) (27980500,626797759177) state1012
def state1020 : C 1020 (28084852,627414368083) := advance 1016 4 23126 (27980500,626797759177) (28084852,627414368083) state1016
def state1024 : C 1024 (28189401,628005429239) := advance 1020 4 23171 (28084852,627414368083) (28189401,628005429239) state1020
def state1028 : C 1028 (28293637,628542192404) := advance 1024 4 23216 (28189401,628005429239) (28293637,628542192404) state1024
def state1032 : C 1032 (28398047,629222571359) := advance 1028 4 23261 (28293637,628542192404) (28398047,629222571359) state1028
def state1036 : C 1036 (28502123,629763116812) := advance 1032 4 23306 (28398047,629222571359) (28502123,629763116812) state1032
def state1040 : C 1040 (28606230,630220069434) := advance 1036 4 23351 (28502123,629763116812) (28606230,630220069434) state1036
def state1044 : C 1044 (28710544,630764550025) := advance 1040 4 23396 (28606230,630220069434) (28710544,630764550025) state1040
def state1048 : C 1048 (28814806,631253427508) := advance 1044 4 23441 (28710544,630764550025) (28814806,631253427508) state1044
def state1052 : C 1052 (28919225,631801929112) := advance 1048 4 23486 (28814806,631253427508) (28919225,631801929112) state1048
def state1056 : C 1056 (29023640,632497290859) := advance 1052 4 23530 (28919225,631801929112) (29023640,632497290859) state1052
def state1060 : C 1060 (29127664,632991492971) := advance 1056 4 23575 (29023640,632497290859) (29127664,632991492971) state1056
def state1064 : C 1064 (29231718,633487616364) := advance 1060 4 23619 (29127664,632991492971) (29231718,633487616364) state1060
def state1068 : C 1068 (29335830,634073383207) := advance 1064 4 23664 (29231718,633487616364) (29335830,634073383207) state1064
def state1072 : C 1072 (29439944,634661333831) := advance 1068 4 23708 (29335830,634073383207) (29439944,634661333831) state1068
def state1076 : C 1076 (29544073,635133346061) := advance 1072 4 23752 (29439944,634661333831) (29544073,635133346061) state1072
def state1080 : C 1080 (29648044,635606960376) := advance 1076 4 23796 (29544073,635133346061) (29648044,635606960376) state1076
def state1084 : C 1084 (29752156,636200916824) := advance 1080 4 23840 (29648044,635606960376) (29752156,636200916824) state1080
def state1088 : C 1088 (29856052,636737329558) := advance 1084 4 23884 (29752156,636200916824) (29856052,636737329558) state1084
def state1092 : C 1092 (29960059,637245723284) := advance 1088 4 23928 (29856052,636737329558) (29960059,637245723284) state1088
def state1096 : C 1096 (30063963,637725725067) := advance 1092 4 23972 (29960059,637245723284) (30063963,637725725067) state1092
def state1100 : C 1100 (30168051,638237714703) := advance 1096 4 24015 (30063963,637725725067) (30168051,638237714703) state1096
def state1104 : C 1104 (30271918,638781707879) := advance 1100 4 24059 (30168051,638237714703) (30271918,638781707879) state1100
def state1108 : C 1108 (30375981,639297330871) := advance 1104 4 24103 (30271918,638781707879) (30375981,639297330871) state1104
def state1112 : C 1112 (30479989,639845080542) := advance 1108 4 24146 (30375981,639297330871) (30479989,639845080542) state1108
def state1116 : C 1116 (30583772,640425280411) := advance 1112 4 24189 (30479989,639845080542) (30583772,640425280411) state1112
def state1120 : C 1120 (30687560,641037917837) := advance 1116 4 24233 (30583772,640425280411) (30687560,641037917837) state1116
def state1124 : C 1124 (30791373,641560507923) := advance 1120 4 24276 (30687560,641037917837) (30791373,641560507923) state1120
def state1128 : C 1128 (30895562,642023247835) := advance 1124 4 24319 (30791373,641560507923) (30895562,642023247835) state1124
def state1132 : C 1132 (30999204,642518428814) := advance 1128 4 24362 (30895562,642023247835) (30999204,642518428814) state1128
def state1136 : C 1136 (31103236,642891125377) := advance 1132 4 24405 (30999204,642518428814) (31103236,642891125377) state1132
def state1140 : C 1140 (31207184,643389579908) := advance 1136 4 24448 (31103236,642891125377) (31207184,643389579908) state1136
def state1144 : C 1144 (31310734,643920996105) := advance 1140 4 24491 (31207184,643389579908) (31310734,643920996105) state1140
def state1148 : C 1148 (31414657,644485698687) := advance 1144 4 24534 (31310734,643920996105) (31414657,644485698687) state1144
def state1152 : C 1152 (31518650,644989200785) := advance 1148 4 24577 (31414657,644485698687) (31518650,644989200785) state1148
def state1156 : C 1156 (31622182,645525930155) := advance 1152 4 24619 (31518650,644989200785) (31622182,645525930155) state1152
def state1160 : C 1160 (31725954,646032785850) := advance 1156 4 24662 (31622182,645525930155) (31725954,646032785850) state1156
def state1164 : C 1164 (31829508,646573097384) := advance 1160 4 24704 (31725954,646032785850) (31829508,646573097384) state1160
def state1168 : C 1168 (31933202,647083343662) := advance 1164 4 24747 (31829508,646573097384) (31933202,647083343662) state1164
def state1172 : C 1172 (32036829,647659213750) := advance 1168 4 24789 (31933202,647083343662) (32036829,647659213750) state1168
def state1176 : C 1176 (32140483,648076477788) := advance 1172 4 24831 (32036829,647659213750) (32140483,648076477788) state1172
def state1180 : C 1180 (32243860,648623706199) := advance 1176 4 24873 (32140483,648076477788) (32243860,648623706199) state1176
def state1184 : C 1184 (32347441,649108206374) := advance 1180 4 24915 (32243860,648623706199) (32347441,649108206374) state1180
def state1188 : C 1188 (32450907,649626514093) := advance 1184 4 24958 (32347441,649108206374) (32450907,649626514093) state1184
def state1192 : C 1192 (32554623,650081572057) := advance 1188 4 25000 (32450907,649626514093) (32554623,650081572057) state1188
def state1196 : C 1196 (32658034,650505476562) := advance 1192 4 25041 (32554623,650081572057) (32658034,650505476562) state1192
def state1200 : C 1200 (32761792,650963452733) := advance 1196 4 25083 (32658034,650505476562) (32761792,650963452733) state1196
def state1204 : C 1204 (32865181,651521382403) := advance 1200 4 25125 (32761792,650963452733) (32865181,651521382403) state1200
def state1208 : C 1208 (32968554,652015196769) := advance 1204 4 25167 (32865181,651521382403) (32968554,652015196769) state1204
def state1212 : C 1212 (33071954,652543555937) := advance 1208 4 25208 (32968554,652015196769) (33071954,652543555937) state1208
def state1216 : C 1216 (33175692,653040445893) := advance 1212 4 25250 (33071954,652543555937) (33175692,653040445893) state1212
def state1220 : C 1220 (33278950,653505745260) := advance 1216 4 25291 (33175692,653040445893) (33278950,653505745260) state1216
def state1224 : C 1224 (33382536,653805664519) := advance 1220 4 25333 (33278950,653505745260) (33382536,653805664519) state1220
def state1228 : C 1228 (33485761,654307251379) := advance 1224 4 25374 (33382536,653805664519) (33485761,654307251379) state1224
def state1232 : C 1232 (33589073,654843950949) := advance 1228 4 25416 (33485761,654307251379) (33589073,654843950949) state1228
def state1236 : C 1236 (33692508,655315007493) := advance 1232 4 25457 (33589073,654843950949) (33692508,655315007493) state1232
def state1240 : C 1240 (33795908,655719900250) := advance 1236 4 25498 (33692508,655315007493) (33795908,655719900250) state1236
def state1244 : C 1244 (33899220,656227664012) := advance 1240 4 25539 (33795908,655719900250) (33899220,656227664012) state1240
def state1248 : C 1248 (34002690,656703054865) := advance 1244 4 25580 (33899220,656227664012) (34002690,656703054865) state1244
def state1252 : C 1252 (34105837,657009556614) := advance 1248 4 25621 (34002690,656703054865) (34105837,657009556614) state1248
def state1256 : C 1256 (34209154,657521875890) := advance 1252 4 25662 (34105837,657009556614) (34209154,657521875890) state1252
def state1260 : C 1260 (34312503,657967345276) := advance 1256 4 25703 (34209154,657521875890) (34312503,657967345276) state1256
def state1264 : C 1264 (34415944,658345314557) := advance 1260 4 25743 (34312503,657967345276) (34415944,658345314557) state1260
def state1268 : C 1268 (34519096,658862427125) := advance 1264 4 25784 (34415944,658345314557) (34519096,658862427125) state1264
def state1272 : C 1272 (34622272,659242704611) := advance 1268 4 25825 (34519096,658862427125) (34622272,659242704611) state1268
def state1276 : C 1276 (34725400,659624013624) := advance 1272 4 25865 (34622272,659242704611) (34725400,659624013624) state1272
def state1280 : C 1280 (34828678,660110906232) := advance 1276 4 25906 (34725400,659624013624) (34828678,660110906232) state1276
def state1284 : C 1284 (34931856,660599282043) := advance 1280 4 25946 (34828678,660110906232) (34931856,660599282043) state1280
def state1288 : C 1288 (35034834,661054099341) := advance 1284 4 25987 (34931856,660599282043) (35034834,661054099341) state1284
def state1292 : C 1292 (35137784,661580387906) := advance 1288 4 26027 (35034834,661054099341) (35137784,661580387906) state1288
def state1296 : C 1296 (35241057,661861899337) := advance 1292 4 26067 (35137784,661580387906) (35241057,661861899337) state1292
def state1300 : C 1300 (35344047,662391375649) := advance 1296 4 26107 (35241057,661861899337) (35344047,662391375649) state1296
def state1304 : C 1304 (35446931,662851574963) := advance 1300 4 26148 (35344047,662391375649) (35446931,662851574963) state1300
def state1308 : C 1308 (35550214,663419508993) := advance 1304 4 26188 (35446931,662851574963) (35550214,663419508993) state1304
def state1312 : C 1312 (35653419,663811344070) := advance 1308 4 26228 (35550214,663419508993) (35653419,663811344070) state1308
def state1316 : C 1316 (35756574,664168493192) := advance 1312 4 26268 (35653419,663811344070) (35756574,664168493192) state1312
def state1320 : C 1320 (35859686,664633931129) := advance 1316 4 26308 (35756574,664168493192) (35859686,664633931129) state1316
def state1324 : C 1324 (35962626,665064953369) := advance 1320 4 26347 (35859686,664633931129) (35962626,665064953369) state1320
def state1328 : C 1328 (36065935,665353172511) := advance 1324 4 26387 (35962626,665064953369) (36065935,665353172511) state1324
def state1332 : C 1332 (36168614,665714390492) := advance 1328 4 26427 (36065935,665353172511) (36168614,665714390492) state1328
def state1336 : C 1336 (36271609,666112911321) := advance 1332 4 26466 (36168614,665714390492) (36271609,666112911321) state1332
def state1340 : C 1340 (36374707,666548795734) := advance 1336 4 26506 (36271609,666112911321) (36374707,666548795734) state1336
def state1344 : C 1344 (36477742,667022379835) := advance 1340 4 26546 (36374707,666548795734) (36477742,667022379835) state1340
def state1348 : C 1348 (36580507,667533695497) := advance 1344 4 26585 (36477742,667022379835) (36580507,667533695497) state1344
def state1352 : C 1352 (36683489,667900073189) := advance 1348 4 26625 (36580507,667533695497) (36683489,667900073189) state1348
def state1356 : C 1356 (36786252,668524509113) := advance 1352 4 26664 (36683489,667900073189) (36786252,668524509113) state1352
def state1360 : C 1360 (36889278,668929676283) := advance 1356 4 26703 (36786252,668524509113) (36889278,668929676283) state1356
def state1364 : C 1364 (36991906,669409740597) := advance 1360 4 26742 (36889278,668929676283) (36991906,669409740597) state1360
def state1368 : C 1368 (37094692,669891331957) := advance 1364 4 26782 (36991906,669409740597) (37094692,669891331957) state1364
def state1372 : C 1372 (37197596,670448519261) := advance 1368 4 26821 (37094692,669891331957) (37197596,670448519261) state1368
def state1376 : C 1376 (37300400,670820997650) := advance 1372 4 26860 (37197596,670448519261) (37300400,670820997650) state1372
def state1380 : C 1380 (37403382,671306712028) := advance 1376 4 26899 (37300400,670820997650) (37403382,671306712028) state1376
def state1384 : C 1384 (37506220,671793622613) := advance 1380 4 26938 (37403382,671306712028) (37506220,671793622613) state1380
def state1388 : C 1388 (37609042,672206865833) := advance 1384 4 26977 (37506220,671793622613) (37609042,672206865833) state1384
def state1392 : C 1392 (37711495,672508210779) := advance 1388 4 27015 (37609042,672206865833) (37711495,672508210779) state1388
def state1396 : C 1396 (37814206,673150254333) := advance 1392 4 27054 (37711495,672508210779) (37814206,673150254333) state1392
def state1400 : C 1400 (37916900,673529003655) := advance 1396 4 27093 (37814206,673150254333) (37916900,673529003655) state1396
def state1404 : C 1404 (38019600,673870718242) := advance 1400 4 27132 (37916900,673529003655) (38019600,673870718242) state1400
def state1408 : C 1408 (38122239,674403713711) := advance 1404 4 27170 (38019600,673870718242) (38122239,674403713711) state1404
def state1412 : C 1412 (38225069,674785430851) := advance 1408 4 27209 (38122239,674403713711) (38225069,674785430851) state1408
def state1416 : C 1416 (38328031,675130059398) := advance 1412 4 27247 (38225069,674785430851) (38328031,675130059398) state1412
def state1420 : C 1420 (38430479,675552259679) := advance 1416 4 27286 (38328031,675130059398) (38430479,675552259679) state1416
def state1424 : C 1424 (38532946,675898601628) := advance 1420 4 27324 (38430479,675552259679) (38532946,675898601628) state1420
def state1428 : C 1428 (38635398,676168810778) := advance 1424 4 27363 (38532946,675898601628) (38635398,676168810778) state1424
def state1432 : C 1432 (38737981,676633124192) := advance 1428 4 27401 (38635398,676168810778) (38737981,676633124192) state1428
def state1436 : C 1436 (38840631,676982231760) := advance 1432 4 27439 (38737981,676633124192) (38840631,676982231760) state1432
def state1440 : C 1440 (38943006,677371151485) := advance 1436 4 27477 (38840631,676982231760) (38943006,677371151485) state1436
def state1444 : C 1444 (39045903,677878042368) := advance 1440 4 27515 (38943006,677371151485) (39045903,677878042368) state1440
def state1448 : C 1448 (39148211,678308144856) := advance 1444 4 27554 (39045903,677878042368) (39148211,678308144856) state1444
def state1452 : C 1452 (39250748,678621773559) := advance 1448 4 27592 (39148211,678308144856) (39250748,678621773559) state1448
def state1456 : C 1456 (39353423,678975464367) := advance 1452 4 27630 (39250748,678621773559) (39353423,678975464367) state1452
def state1460 : C 1460 (39455527,679448392016) := advance 1456 4 27667 (39353423,678975464367) (39455527,679448392016) state1456
def state1464 : C 1464 (39558052,679843571537) := advance 1460 4 27705 (39455527,679448392016) (39558052,679843571537) state1460
def state1468 : C 1468 (39660737,680279261597) := advance 1464 4 27743 (39558052,679843571537) (39660737,680279261597) state1464
def state1472 : C 1472 (39763340,680755789559) := advance 1468 4 27781 (39660737,680279261597) (39763340,680755789559) state1468
def state1476 : C 1476 (39865745,681114262184) := advance 1472 4 27819 (39763340,680755789559) (39865745,681114262184) state1472
def state1480 : C 1480 (39968130,681473519713) := advance 1476 4 27856 (39865745,681114262184) (39968130,681473519713) state1476
def state1484 : C 1484 (40070646,681953855787) := advance 1480 4 27894 (39968130,681473519713) (40070646,681953855787) state1480
def state1488 : C 1488 (40172959,682435326673) := advance 1484 4 27931 (40070646,681953855787) (40172959,682435326673) state1484
def state1492 : C 1492 (40275451,682716837443) := advance 1488 4 27969 (40172959,682435326673) (40275451,682716837443) state1488
def state1496 : C 1496 (40378007,682999140972) := advance 1492 4 28006 (40275451,682716837443) (40378007,682999140972) state1492
def state1500 : C 1500 (40480651,683403520848) := advance 1496 4 28044 (40378007,682999140972) (40480651,683403520848) state1496
def state1504 : C 1504 (40582740,683849388161) := advance 1500 4 28081 (40480651,683403520848) (40582740,683849388161) state1500
def state1508 : C 1508 (40685552,684133729851) := advance 1504 4 28119 (40582740,683849388161) (40685552,684133729851) state1504
def state1512 : C 1512 (40787807,684541196145) := advance 1508 4 28156 (40685552,684133729851) (40787807,684541196145) state1508
def state1516 : C 1516 (40890054,684827092755) := advance 1512 4 28193 (40787807,684541196145) (40890054,684827092755) state1512
def state1520 : C 1520 (40992499,685195524544) := advance 1516 4 28230 (40890054,684827092755) (40992499,685195524544) state1516
def state1524 : C 1524 (41095096,685482880246) := advance 1520 4 28267 (40992499,685195524544) (41095096,685482880246) state1520
def state1528 : C 1528 (41197085,685853287851) := advance 1524 4 28304 (41095096,685482880246) (41197085,685853287851) state1524
def state1532 : C 1532 (41299310,686472077258) := advance 1528 4 28341 (41197085,685853287851) (41299310,686472077258) state1528
def state1536 : C 1536 (41401790,686761560598) := advance 1532 4 28378 (41299310,686472077258) (41401790,686761560598) state1532
def state1540 : C 1540 (41504278,687217577358) := advance 1536 4 28415 (41401790,686761560598) (41504278,687217577358) state1536
def state1544 : C 1544 (41606572,687550118190) := advance 1540 4 28452 (41504278,687217577358) (41606572,687550118190) state1540
def state1548 : C 1548 (41708712,687841698186) := advance 1544 4 28489 (41606572,687550118190) (41708712,687841698186) state1544
def state1552 : C 1552 (41810815,688217592322) := advance 1548 4 28526 (41708712,687841698186) (41810815,688217592322) state1548
def state1556 : C 1556 (41913104,688678180288) := advance 1552 4 28563 (41810815,688217592322) (41913104,688678180288) state1552
def state1560 : C 1560 (42015439,689055848330) := advance 1556 4 28599 (41913104,688678180288) (42015439,689055848330) state1556
def state1564 : C 1564 (42117480,689518576254) := advance 1560 4 28636 (42015439,689055848330) (42117480,689518576254) state1560
def state1568 : C 1568 (42219559,689982472422) := advance 1564 4 28673 (42117480,689518576254) (42219559,689982472422) state1564
def state1572 : C 1572 (42321833,690363003528) := advance 1568 4 28709 (42219559,689982472422) (42321833,690363003528) state1568
def state1576 : C 1576 (42423806,690829132062) := advance 1572 4 28746 (42321833,690363003528) (42423806,690829132062) state1572
def state1580 : C 1580 (42525937,691041569363) := advance 1576 4 28782 (42423806,690829132062) (42525937,691041569363) state1576
def state1584 : C 1584 (42628082,691467374386) := advance 1580 4 28818 (42525937,691041569363) (42628082,691467374386) state1580
def state1588 : C 1588 (42730113,691766097598) := advance 1584 4 28855 (42628082,691467374386) (42730113,691766097598) state1584
def state1592 : C 1592 (42832394,692108354867) := advance 1588 4 28891 (42730113,691766097598) (42832394,692108354867) state1588
def state1596 : C 1596 (42934481,692537238261) := advance 1592 4 28927 (42832394,692108354867) (42934481,692537238261) state1592
def state1600 : C 1600 (43036581,692967108892) := advance 1596 4 28964 (42934481,692537238261) (43036581,692967108892) state1596
def state1604 : C 1604 (43138697,693311854978) := advance 1600 4 29000 (43036581,692967108892) (43138697,693311854978) state1600
def state1608 : C 1608 (43240780,693700533762) := advance 1604 4 29036 (43138697,693311854978) (43240780,693700533762) state1604
def state1612 : C 1612 (43342816,693787117632) := advance 1608 4 29072 (43240780,693700533762) (43342816,693787117632) state1608
def state1616 : C 1616 (43444637,694134266616) := advance 1612 4 29108 (43342816,693787117632) (43444637,694134266616) state1612
def state1620 : C 1620 (43546733,694525566813) := advance 1616 4 29144 (43444637,694134266616) (43546733,694525566813) state1616
def state1624 : C 1624 (43648717,694917869444) := advance 1620 4 29180 (43546733,694525566813) (43648717,694917869444) state1620
def state1628 : C 1628 (43750680,695354919941) := advance 1624 4 29216 (43648717,694917869444) (43750680,695354919941) state1624
def state1632 : C 1632 (43852730,695617722903) := advance 1628 4 29252 (43750680,695354919941) (43852730,695617722903) state1628
def state1636 : C 1636 (43954571,696012990202) := advance 1632 4 29288 (43852730,695617722903) (43954571,696012990202) state1632
def state1640 : C 1640 (44056365,696453055475) := advance 1636 4 29323 (43954571,696012990202) (44056365,696453055475) state1636
def state1644 : C 1644 (44158096,696673712160) := advance 1640 4 29359 (44056365,696453055475) (44158096,696673712160) state1640
def state1648 : C 1648 (44260087,696983232935) := advance 1644 4 29395 (44158096,696673712160) (44260087,696983232935) state1644
def state1652 : C 1652 (44362054,697248999482) := advance 1648 4 29430 (44260087,696983232935) (44362054,697248999482) state1648
def state1656 : C 1656 (44464060,697693071349) := advance 1652 4 29466 (44362054,697248999482) (44464060,697693071349) state1652
def state1660 : C 1660 (44566007,698093704018) := advance 1656 4 29502 (44464060,697693071349) (44566007,698093704018) state1656
def state1664 : C 1664 (44667804,698406014577) := advance 1660 4 29537 (44566007,698093704018) (44667804,698406014577) state1660
def state1668 : C 1668 (44769699,698853101765) := advance 1664 4 29573 (44667804,698406014577) (44769699,698853101765) state1664
def state1672 : C 1672 (44871379,699211735654) := advance 1668 4 29608 (44769699,698853101765) (44871379,699211735654) state1668
def state1676 : C 1676 (44973090,699661057639) := advance 1672 4 29643 (44871379,699211735654) (44973090,699661057639) state1672
def state1680 : C 1680 (45074803,699976167613) := advance 1676 4 29679 (44973090,699661057639) (45074803,699976167613) state1676
def state1684 : C 1684 (45176786,700382280348) := advance 1680 4 29714 (45074803,699976167613) (45176786,700382280348) state1680
def state1688 : C 1688 (45278426,700608554900) := advance 1684 4 29749 (45176786,700382280348) (45278426,700608554900) state1684
def state1692 : C 1692 (45380120,700789867983) := advance 1688 4 29785 (45278426,700608554900) (45380120,700789867983) state1688
def state1696 : C 1696 (45481959,701198729361) := advance 1692 4 29820 (45380120,700789867983) (45481959,701198729361) state1692
def state1700 : C 1700 (45583584,701563028604) := advance 1696 4 29855 (45481959,701198729361) (45583584,701563028604) state1696
def state1704 : C 1704 (45685464,701973701189) := advance 1700 4 29890 (45583584,701563028604) (45685464,701973701189) state1700
def state1708 : C 1708 (45787033,702248199708) := advance 1704 4 29925 (45685464,701973701189) (45787033,702248199708) state1704
def state1712 : C 1712 (45888649,702844033843) := advance 1708 4 29960 (45787033,702248199708) (45888649,702844033843) state1708
def state1716 : C 1716 (45990322,703211628559) := advance 1712 4 29995 (45888649,702844033843) (45990322,703211628559) state1712
def state1720 : C 1720 (46092207,703533993073) := advance 1716 4 30030 (45990322,703211628559) (46092207,703533993073) state1716
def state1724 : C 1724 (46193704,703949380294) := advance 1720 4 30065 (46092207,703533993073) (46193704,703949380294) state1720
def state1728 : C 1728 (46295399,704180532598) := advance 1724 4 30100 (46193704,703949380294) (46295399,704180532598) state1724
def state1732 : C 1732 (46397269,704551365509) := advance 1728 4 30135 (46295399,704180532598) (46397269,704551365509) state1728
def state1736 : C 1736 (46499204,704876564523) := advance 1732 4 30169 (46397269,704551365509) (46499204,704876564523) state1732
def state1740 : C 1740 (46600992,705248997384) := advance 1736 4 30204 (46499204,704876564523) (46600992,705248997384) state1736
def state1744 : C 1744 (46702605,705715562151) := advance 1740 4 30239 (46600992,705248997384) (46702605,705715562151) state1740
def state1748 : C 1748 (46804484,705949306209) := advance 1744 4 30274 (46702605,705715562151) (46804484,705949306209) state1744
def state1752 : C 1752 (46905906,706371084176) := advance 1748 4 30308 (46804484,705949306209) (46905906,706371084176) state1748
def state1756 : C 1756 (47007742,706699864501) := advance 1752 4 30343 (46905906,706371084176) (47007742,706699864501) state1752
def state1760 : C 1760 (47109193,706935211891) := advance 1756 4 30377 (47007742,706699864501) (47109193,706935211891) state1756
def state1764 : C 1764 (47210778,707406932545) := advance 1760 4 30412 (47109193,706935211891) (47210778,707406932545) state1760
def state1768 : C 1768 (47312382,707737844837) := advance 1764 4 30446 (47210778,707406932545) (47312382,707737844837) state1764
def state1772 : C 1772 (47413640,708116868814) := advance 1768 4 30481 (47312382,707737844837) (47413640,708116868814) state1768
def state1776 : C 1776 (47515078,708544142243) := advance 1772 4 30515 (47413640,708116868814) (47515078,708544142243) state1772
def state1780 : C 1780 (47616733,708877022871) := advance 1776 4 30549 (47515078,708544142243) (47616733,708877022871) state1776
def state1784 : C 1784 (47718372,709210637549) := advance 1780 4 30584 (47616733,708877022871) (47718372,709210637549) state1780
def state1788 : C 1788 (47819830,709544922249) := advance 1784 4 30618 (47718372,709210637549) (47819830,709544922249) state1784
def state1792 : C 1792 (47921222,710071594699) := advance 1788 4 30652 (47819830,709544922249) (47921222,710071594699) state1788
def state1796 : C 1796 (48022727,710359496367) := advance 1792 4 30686 (47921222,710071594699) (48022727,710359496367) state1792
def state1800 : C 1800 (48124020,710551753804) := advance 1796 4 30721 (48022727,710359496367) (48124020,710551753804) state1796
def state1804 : C 1804 (48225541,710840852582) := advance 1800 4 30755 (48124020,710551753804) (48225541,710840852582) state1800
def state1808 : C 1808 (48327202,711082323706) := advance 1804 4 30789 (48225541,710840852582) (48327202,711082323706) state1804
def state1812 : C 1812 (48428585,711421015616) := advance 1808 4 30823 (48327202,711082323706) (48428585,711421015616) state1808
def state1816 : C 1816 (48529900,711760428829) := advance 1812 4 30857 (48428585,711421015616) (48529900,711760428829) state1812
def state1820 : C 1820 (48631461,712003376147) := advance 1816 4 30891 (48529900,711760428829) (48631461,712003376147) state1816
def state1824 : C 1824 (48732802,712392820657) := advance 1820 4 30925 (48631461,712003376147) (48732802,712392820657) state1820
def state1828 : C 1828 (48834344,712539074747) := advance 1824 4 30959 (48732802,712392820657) (48834344,712539074747) state1824
def state1832 : C 1832 (48936114,712832395551) := advance 1828 4 30992 (48834344,712539074747) (48936114,712832395551) state1828
def state1836 : C 1836 (49037422,713126250456) := advance 1832 4 31026 (48936114,712832395551) (49037422,713126250456) state1832
def state1840 : C 1840 (49138884,713666220505) := advance 1836 4 31060 (49037422,713126250456) (49138884,713666220505) state1836
def state1844 : C 1844 (49240154,714109064366) := advance 1840 4 31094 (49138884,713666220505) (49240154,714109064366) state1840
def state1846 : C 1846 (49290820,714256870649) := advance 1844 2 31111 (49240154,714109064366) (49290820,714256870649) state1844
theorem quotient : (∑ p ∈ (Ico (31110+1) 5487271).filter Nat.Prime,
    (Nat.primeCounting (30110134441897/p) : ℤ)) = 714256494025 := by
  have h := p2_final state1846 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 30110134441897) hp.1.1 (by decide : 0 < 31111)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 31110) (p := 5487271) (by decide)
  change Nat.primeCounting 5487270 = Nat.primeCounting 31110 + _ at hc
  rw [pi5487270, pi31110] at hc
  have hn : ((Ico (31110+1) 5487271).filter Nat.Prime).card = 376624 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (376624+w) % 0 = 714256870649) : w = 714256494025 := by
    simp only [Int.emod_zero] at h
    omega
  exact drop _ h
end W844Large4
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  exact W844Large4.quotient
