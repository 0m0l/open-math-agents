import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
Credit: @tharunekam computed the absolute prime-count certificates.
The segmented sieve and modular identities are due to @tushargupta-hy
(#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
for the counterexample found by Khai-Hoan Nguyen-Dang.
-/

namespace W844MiddleSlice4_2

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
open H2Seg
namespace H2Small
def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L
  induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by
      rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto
def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv
    obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by
      rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd, List.length_cons]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;>
        simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, List.filter_cons, hd]
end H2Small
end

section
open ArithmeticFunction
namespace H2Mu
theorem mu_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    moebius n = (-1) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hsq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hn).mpr hsq,
    cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
theorem card_pf_eq {n y : ℕ} {PL : List ℕ} (hnd : PL.Nodup)
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y) (h1 : 1 ≤ n) (hy : n ≤ y) :
    n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩
  · rintro ⟨⟨hp, _⟩, hd⟩
    exact ⟨hp, hd, by omega⟩
theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd
    have := hs m hd
    rw [Nat.isUnit_iff] at this
    omega
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx
end H2Mu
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
theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext i
  rw [List.mem_toFinset, enumAcc_spec d m off [] hm, hs]
  simp
end H2Enum
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
end H2Phi
end

section
open Finset ArithmeticFunction
open H2Phi
namespace H2Lmo
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
end H2Lmo
end

section
open Finset
open H2Seg H2Small H2Mu H2Enum
namespace H2Masks
noncomputable def lmap (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l
theorem lmap_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmap] at ih ⊢; rw [List.map_cons, ← ih]
def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m)
  have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) :=
  ⟨hm, depthC N m, depthC_spec hm, rfl⟩
noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero =>
    show e ∈ ([] : List (ℕ × ℕ)) ↔ _
    simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨s + 2, by omega, by omega, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with h | h
      · left; rw [h3, h]
      · right; exact ⟨m, h1, h, h3⟩
noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by
    obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he
    exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
      omega
    rw [this]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.testBit_two_pow_sub_one]
      simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    have := hs m (by omega)
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, this, rfl⟩) hd
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    have := (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1
    exact this (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd
noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmap (mEntry N) PL) 0
theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact mEntry_valid (hpos p hp)), Nat.zero_testBit, Bool.false_xor, lmap_eq]
  congr 3
  rw [List.filter_map, List.length_map]
  rfl
noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)
structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y
theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    ArithmeticFunction.moebius n =
      if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  rw [mu_eq (by omega) hsq, card_pf_eq hPL.nodup hPL.mem h1 hy]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow
theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs,
    testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3
    by_contra hc; rw [if_neg hc] at h3; norm_num at h3
theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔
      (1 ≤ n ∧ Squarefree n ∧ ArithmeticFunction.moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq
    rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq
    obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1
    · simp [hc]
    · simp [hc, h1, h2]
theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L
  induction L with
  | nil => intro s; exact le_rfl
  | cons e t ih => intro s; exact le_trans (ih _) Nat.and_le_left
theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask
  have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) :=
  lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) :=
  Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h
noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by
    rw [lmap_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact cEntry_valid (hpos p hp))]
  rw [show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmap_eq]
  simp [hn, cEntry]
theorem roughMask_lt (N : ℕ) (L : List ℕ) : roughMask N L < 2 ^ N := by
  unfold roughMask
  have := landFold_le (lmap (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
  have h2 : Nat.sub (Nat.pow 2 N) 1 < 2 ^ N := by
    show 2 ^ N - 1 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
theorem sum_modEq {M : ℤ} (t : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ t, f i ≡ g i [ZMOD M]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD M] := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a t)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))
noncomputable def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)
theorem inner_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime) (hry : r ≤ y)
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    H2Lmo.Inner r (y + 1) y x ≡
      ((enumAcc d (leafMask (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) r y)
          (y / r + 1) []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
  set R := roughMask (y + 1) (PL.filter (· ≤ r)) with hR
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  have hRbit : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
    intro n h1 hn
    rw [hR, testBit_roughMask (by generalize y / r = Q at *; omega) hpos]
    constructor
    · intro h q hq
      by_contra hc
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by generalize y / r = Q at *; omega) hqd) hn
      exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
    · intro h p hp hpd
      obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
      have hpp := ((hPL.mem p).mp hpl).1
      have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by generalize y / r = Q at *; omega⟩)
      simp at hpr; omega
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg
    unfold leafMask
    show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) =
      (sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMask
    show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by
      rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold H2Lmo.Inner
  rw [← sum_filter]
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    have hsq := ((hmem n).mp hn).2.2.1
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _ (posMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (posMask_lt y s PL) h2.1
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · rw [← sum_enum (hlt _ (negMask_lt y s PL)) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => y < n * r)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n (by generalize y / r = Q at *; omega) h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hRbit n (by generalize y / r = Q at *; omega) h2]
        exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true] at h2
        have hny := mask_bit_le (negMask_lt y s PL) h2.1
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
        exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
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
def Fc (k n : ℕ) : ℕ := ((range n).filter (fun i => Surv k (2 * i + 1))).card
theorem phi_Fc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = Fc k ((z + 1) / 2) := phi_odd hk
theorem surv_mono {k k' n : ℕ} (hkk : k ≤ k') (h : Surv k' n) : Surv k n :=
  fun m hm h2 => h m (by omega) h2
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
open Finset H2Count H2Seg H2Pop H2Phi H2SegT H2Masks H2Glue H2Enum H2Demo
namespace H2Middle
def Matches (T A S r : ℕ) : Prop :=
  ∀ j < S, T.testBit j = true ↔ Surv r (2*(A+j)+1)
theorem clear_spec {T A S p : ℕ} (ht : Matches T A S p) (hp : p.Prime) (h3 : 3 ≤ p) :
    Matches (clr A T p (depthOf S p) S) A S (p+1) := by
  intro j hj
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hlen : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  rw [testBit_clr hodd hlen hj, Bool.and_eq_true, decide_eq_true_eq, ht j hj]
  constructor
  · rintro ⟨h,hp'⟩ m hm h2
    by_cases he : m = p
    · simpa [he] using hp'
    · exact h m (by omega) h2
  · intro h
    exact ⟨fun m hm => h m (by omega), h p (by omega) (by omega)⟩
theorem skip_spec {T A S a b : ℕ} (ht : Matches T A S a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hgap : ∀ p, a ≤ p → p < b → ¬p.Prime) : Matches T A S b := by
  intro j hj
  rw [ht j hj]
  constructor
  · intro h m hm h2 hd
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < m by omega)
    have hlt : m.minFac < a := by
      by_contra! hma
      exact hgap _ hma (by omega) hpr
    exact h _ hlt hpr.two_le ((Nat.minFac_dvd m).trans hd)
  · exact surv_mono hab
theorem initial (A S : ℕ) : Matches (2^S-1) A S 3 := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one]
  simp only [hj, decide_true, true_iff]
  intro m hm h2 hd
  have : m = 2 := by omega
  subst m
  omega
def clip (A S t : ℕ) := min S (t-A)
end H2Middle
end

section
open Finset
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
namespace H2P2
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
end H2P2
end

section
open Finset
open H2Enum H2Glue H2P2 H2SegT
namespace H2EasyI
noncomputable def ival (B a b dd : ℕ) : List ℕ :=
  enumAcc dd (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) a []
theorem ival_spec {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) :
    (ival B a b dd).Nodup ∧ ∀ i, i ∈ ival B a b dd ↔ a ≤ i ∧ i < b ∧ B.testBit i = true := by
  have hlt : (B >>> a) % 2 ^ (b - a) < 2 ^ 2 ^ dd :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) h)
  refine ⟨(enumAcc_nodup dd _ a [] hlt List.nodup_nil (by simp)).1, fun i => ?_⟩
  show i ∈ enumAcc dd ((B >>> a) % 2 ^ (b - a)) a [] ↔ _
  rw [enumAcc_spec dd _ a [] hlt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by rwa [show a + (i - a) = i by omega]⟩
theorem sum_ival {B a b dd : ℕ} (h : b - a ≤ 2 ^ dd) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ a ≤ i ∧ i < b ∧ B.testBit i = true) (f : ℕ → ℕ) :
    ∑ i ∈ s, f i = lsum f (ival B a b dd) := by
  obtain ⟨hnd, hm⟩ := ival_spec (B := B) h
  rw [lsum_eq, ← List.sum_toFinset f hnd]
  congr 1; ext i; rw [List.mem_toFinset, hm, hs]
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
end H2EasyI
end

section
open Finset H2Middle H2SegT H2EasyI H2Glue H2P2 H2Pop
namespace H2MiddleRange
def bits (B a b : ℕ) := (Ico a b).filter (fun i => B.testBit i)
def cut (w a b t : ℕ) := max a (min b (w / (2*t+1)+1))
def target (w n : ℕ) := (w/n+1)/2
theorem before {w a b n t : ℕ} (ha : a ≤ n) (hb : n < b) (hn : 0 < n) :
    n < cut w a b t ↔ t < target w n := by
  have h := le_seg (x := w) (c := t+1) hn (by omega)
  rw [show 2*(t+1)-1 = 2*t+1 by omega] at h
  unfold target cut
  omega
theorem bits_split {a b c B : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ n ∈ bits B a c, f n = (∑ n ∈ bits B a b, f n) + ∑ n ∈ bits B b c, f n := by
  have hu : bits B a c = bits B a b ∪ bits B b c := by
    ext n
    simp only [bits, mem_union, mem_filter, mem_Ico]
    by_cases h : n < b
    · simp [h, show ¬b ≤ n by omega, and_assoc, show n < c by omega]
    · simp [h, show b ≤ n by omega, show a ≤ n by omega]
  have hd : Disjoint (bits B a b) (bits B b c) := by
    rw [disjoint_left]
    intro n h1 h2
    exact (mem_Ico.mp (mem_filter.mp h1).1).2.not_ge (mem_Ico.mp (mem_filter.mp h2).1).1
  rw [hu,sum_union hd]
def prefixTotal (B w a b k A : ℕ) := ∑ n ∈ bits B a b, Fc k (min (target w n) A)
end H2MiddleRange
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2SegT H2Phi H2Masks H2Enum
namespace H2MiddleTotal
noncomputable def rough (y r : ℕ) (PL : List ℕ) := roughMask (y+1) (PL.filter (· ≤ r))
def signTotal (x y r A sg R : ℕ) :=
  prefixTotal (sg &&& R) (x/r) (y/r+1) (y+1) r A
def level (x y r A P N R : ℕ) : ℤ :=
  (signTotal x y r A P R : ℤ) - signTotal x y r A N R
theorem evalSign {x y r A sg R d : ℕ} (hr : 3 ≤ r) (hs : sg < 2^(y+1))
    (hd : y+1 ≤ 2^d) (hA : (x/(y+1)+1)/2 ≤ A) :
    ((enumAcc d (leafMask sg R r y) (y/r+1) []).map
      (fun n => (Φ (x/(n*r)) r : ℤ))).sum = (signTotal x y r A sg R : ℤ) := by
  have hlt : leafMask sg R r y < 2 ^ 2^d := by
    change ((sg &&& R) >>> (y/r+1)) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt ((Nat.and_le_left.trans_lt hs).trans_le
      (Nat.pow_le_pow_right (by decide) hd))
  rw [← sum_enum hlt (s := bits (sg &&& R) (y/r+1) (y+1))]
  · unfold signTotal prefixTotal
    push_cast
    apply sum_congr rfl
    intro n hn
    obtain ⟨hl,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnr := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (show y/r < n by omega)
    have hw := Nat.div_le_div_left (a := x) (show y+1 ≤ n*r by omega) (by omega)
    have he : (x/r)/n = x/(n*r) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm r n]
    rw [phi_Fc hr]
    simp only [target, he, min_eq_left (show (x/(n*r)+1)/2 ≤ A by omega)]
  · intro n
    simp only [bits, mem_filter, mem_Ico]
    change ((y/r+1 ≤ n ∧ n < y+1) ∧ (sg &&& R).testBit n = true) ↔
      y/r+1 ≤ n ∧ ((sg &&& R) >>> (y/r+1)).testBit (n-(y/r+1)) = true
    by_cases h : y/r+1 ≤ n
    · rw [Nat.testBit_shiftRight, Nat.add_sub_of_le h]
      have hh := mask_bit_le (Nat.and_le_left.trans_lt hs) (n := n) (m := sg &&& R)
      tauto
    · simp [h]
theorem level_final {x y r s d M A : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hr : r.Prime) (h3 : 3 ≤ r) (hy : r ≤ y) (hA : (x/(y+1)+1)/2 ≤ A) :
    Inner r (y+1) y x ≡ level x y r A (posMask y s PL) (negMask y s PL) (rough y r PL) [ZMOD M] := by
  have he := inner_eq (x := x) (M := M) hPL hs hd hr hy (fun n => Φ (x/(n*r)) r) (fun _ _ _ => rfl)
  rw [evalSign (A := A) h3 (posMask_lt ..) hd hA, evalSign (A := A) h3 (negMask_lt ..) hd hA] at he
  exact he
theorem level_zero (x y r P N R : ℕ) : level x y r 0 P N R = 0 := by
  simp [level, signTotal, prefixTotal, Fc]
end H2MiddleTotal
end

section
open Finset H2Middle H2MiddleRange H2MiddleTotal H2Masks H2Seg H2Demo
namespace H2MiddleSweep
noncomputable def prior (y k : ℕ) (PL : List ℕ) :=
  roughMask (y+1) (PL.filter (· < k))
def nextR (R y p : ℕ) := Nat.land R (cEntry (Nat.add y 1) p).2
theorem nextR_ok {y p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hp : p.Prime) (hy : p ≤ y) :
    nextR (prior y p PL) y p = rough y p PL := by
  have hpos (f : ℕ → Bool) : ∀ n ∈ PL.filter f, 0 < n :=
    fun n hn => ((hPL.mem n).mp (List.mem_filter.mp hn).1).1.pos
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < y+1
  · apply Bool.eq_iff_iff.mpr
    change ((prior y p PL &&& cpat p (depthC (y+1) p) (y+1)).testBit j = true) ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_cpat hp.pos (depthC_spec hp.pos) hj,
      decide_eq_true_eq, prior, rough, testBit_roughMask hj (hpos _), testBit_roughMask hj (hpos _)]
    constructor
    · rintro ⟨h1,h2⟩ q hq
      have ⟨hm,hb⟩ := List.mem_filter.mp hq
      have hle : q ≤ p := of_decide_eq_true hb
      by_cases he : q = p
      · simpa [he] using h2
      · exact h1 q (List.mem_filter.mpr ⟨hm,decide_eq_true (by omega : q < p)⟩)
    · intro h
      refine ⟨fun q hq => ?_, h p (List.mem_filter.mpr ⟨(hPL.mem p).mpr ⟨hp,hy⟩,by simp⟩)⟩
      have ⟨hq,hb⟩ := List.mem_filter.mp hq
      have hlt : q < p := of_decide_eq_true hb
      exact h q (List.mem_filter.mpr ⟨hq,decide_eq_true hlt.le⟩)
  · have hb := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ j by omega)
    have h1 : nextR (prior y p PL) y p < 2^j :=
      (Nat.and_le_left.trans_lt (roughMask_lt _ _)).trans_le hb
    have h2 : rough y p PL < 2^j := (roughMask_lt _ _).trans_le hb
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
theorem gap {y a p : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hap : a ≤ p)
    (hn : ∀ q, a ≤ q → q < p → ¬q.Prime) : prior y a PL = prior y p PL := by
  unfold prior
  congr 1
  apply List.filter_congr
  intro q hq
  have hp := ((hPL.mem q).mp hq).1
  have h : q < a ↔ q < p := ⟨fun h => by omega, fun h => by
    by_contra! h'
    exact hn q h' h hp⟩
  simp [h]
theorem succ_prior (y p : ℕ) (PL : List ℕ) : prior y (p+1) PL = rough y p PL := by
  unfold prior rough
  congr 1
  apply List.filter_congr
  intro q _
  simp [Nat.lt_succ_iff]
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
end H2MiddleSweep
end

section
open H2TargetOrd
namespace W844Order
noncomputable def incFrom (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun p _ ih a => Bool.rec false (ih p) (Nat.blt a p)) l
theorem incFrom_spec : ∀ (l : List ℕ) (a : ℕ), incFrom l a = true →
    (∀ q ∈ l, a < q) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro a h
    have h' : Bool.rec (motive := fun _ => Bool) false (incFrom t p) (Nat.blt a p) = true := h
    cases hb : Nat.blt a p with
    | false => rw [hb] at h'; exact absurd h' (by simp)
    | true =>
      rw [hb] at h'
      have hap := Nat.blt_eq.mp hb
      obtain ⟨h1, h2⟩ := ih p h'
      refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hap
      · exact lt_trans hap (h1 q hq)
set_option maxRecDepth 200000 in
def sortedB31110 : incFrom (primes 31110) 0 = true := by decide +kernel
theorem sorted31110 : (primes 31110).Pairwise (· < ·) := (incFrom_spec _ _ sortedB31110).2
end W844Order
end

section
open W844Order
open Finset H2Middle H2MiddleTotal H2MiddleSweep H2Masks H2TargetOrd
namespace H2MiddleChain
def primesIn (PL : List ℕ) (Re : ℕ) := PL.filter (fun p => decide (3 ≤ p ∧ p < Re))
theorem covers {y Re : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : PL.Pairwise (· < ·)) (hRe : Re ≤ y+1) : Covers 3 Re (primesIn PL Re) := by
  refine ⟨hs.filter _,fun p => ?_⟩
  simp only [primesIn, List.mem_filter, hPL.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
noncomputable def state (x y Re s A : ℕ) :=
  total x y A (posMask y s (primes y)) (negMask y s (primes y)) (primes y) (primesIn (primes y) Re)
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem finish {x y Re s d A M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y+1) (hs : ∀ m, m*m < y+1 → m < s+2) (hd : y+1 ≤ 2^d)
    (hA : (x/(y+1)+1)/2 ≤ A) :
    (∑ p ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner p (y+1) y x) ≡ state x y Re s A [ZMOD M] := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply H2Masks.sum_modEq
  intro p hp
  change p ∈ l.toFinset at hp
  obtain ⟨⟨hpr,hpy⟩,h3,_⟩ := (hl p).mp (List.mem_toFinset.mp hp)
  by_cases h : 17 ≤ p
  · simp only [if_pos h]
    exact level_final hPL hs hd hpr h3 hpy hA
  · simp [h, Int.ModEq]
end H2MiddleChain
end

section
open W844Order
open Finset H2Middle H2MiddleTotal H2MiddleRange H2MiddleSweep H2Masks H2Seg H2Demo
namespace H2MiddlePrune
theorem frozen {x y r A S P N : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hr : 0 < r) (hy : r ≤ y) (h : x/r/(2*A+1) ≤ r) :
    level x y r (A+S) P N (rough y r PL) = level x y r A P N (rough y r PL) := by
  have hsign (sg : ℕ) : signTotal x y r (A+S) sg (rough y r PL) = signTotal x y r A sg (rough y r PL) := by
    unfold signTotal prefixTotal
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn,hbit⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    have h1 := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ y by simpa)
    have h2 : n ≠ 1 := by omega
    rw [Nat.testBit_and,Bool.and_eq_true] at hbit
    have hb := (testBit_roughMask hn2 (L := PL.filter (· ≤ r))
      (fun p hp => ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos)).mp hbit.2
    have hgt : r < n := by
      by_contra! hnr
      have hp := Nat.minFac_prime h2
      have hsmall := Nat.minFac_le (show 0 < n by omega)
      exact hb n.minFac (List.mem_filter.mpr ⟨(hPL.mem _).mpr ⟨hp,by omega⟩,
        decide_eq_true (by omega : n.minFac ≤ r)⟩) (Nat.minFac_dvd _)
    have he := H2P2.le_seg (x := x/r) (p := n) (c := A+1) (by omega) (by omega)
    rw [show 2*(A+1)-1 = 2*A+1 by omega] at he
    have hA : target (x/r) n ≤ A := by unfold target; omega
    rw [min_eq_left (by omega), min_eq_left hA]
  unfold level
  rw [hsign,hsign]
theorem frozen_total {x y A S P N q : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hq : 0 < q) (h : x/q/(2*A+1) ≤ q) (l : List ℕ) (hl : ∀ r ∈ l, q ≤ r ∧ r ≤ y) :
    total x y (A+S) P N PL l = total x y A P N PL l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hqr,hry⟩ := hl r hr
  have hx := Nat.div_le_div_right (c := 2*A+1) (Nat.div_le_div_left (a := x) hqr hq)
  rw [frozen hPL (by omega) hry (by omega)]
end H2MiddlePrune
end

section
open W844Order
open Finset H2Lmo H2EasyI
namespace H2Finish
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
end H2Finish
end

section
open W844Order
open Finset H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT H2P2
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
   (16382,14,11,16383), (16384,16,10,65535), (32768,16,11,65535),
   (65534,16,12,65535), (65536,17,12,131071), (131072,18,13,262143),
   (262144,19,14,524287), (524286,19,15,524287)]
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
end H1P2E
end

section
open W844Order
open Finset H2Lmo H2Middle H2MiddleRange H2MiddleTotal H2MiddleSweep H2MiddlePrune H2MiddleChain
open H2SegT H2Phi H2Masks H2Enum H2Seg H2Demo H2Pop H2EasyI H2TargetOrd H2Glue H2Count
namespace W844MiddleExact
noncomputable def chunkExact (T u : ℕ) : ℕ :=
  Bool.rec (H1P2E.ecnt (Nat.mod T (Nat.pow 2 u)) u) 0 (Nat.beq u 0)
theorem chunkExact_spec {T A S r u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) (hS : S ≤ 524286) :
    Fc r (A+u) ≡ Fc r A + chunkExact T u [MOD 0] := by
  have he : cntBits (T % 2^u) u = ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hj, _, hb⟩; exact ⟨hj, (ht j (by omega)).mp hb⟩
    · rintro ⟨hj, hs⟩; exact ⟨hj, hj, (ht j (by omega)).mpr hs⟩
  have hc : Fc r (A+u) = Fc r A + ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  apply Nat.ModEq.add_left
  unfold chunkExact
  cases hb : Nat.beq u 0 with
  | true =>
    have : u = 0 := Nat.eq_of_beq_eq_true hb
    subst u
    simp [Nat.ModEq]
  | false =>
    have e := H1P2E.ecnt_spec (u := T % 2^u) (l := u) (N := u)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (hu.trans hS) le_rfl
    show _ ≡ H1P2E.ecnt (T % 2^u) u [MOD 0]
    rw [e,he]
theorem chunkExact_zero (T : ℕ) : chunkExact T 0 = 0 := rfl
theorem chunkExact_clip {T A S r : ℕ} (ht : Matches T A S r) (hS : S ≤ 524286) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunkExact T (clip A S t) [MOD 0] := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le],
      chunkExact_zero, Nat.add_zero]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunkExact_spec ht (min_le_left ..) hS
noncomputable def cutCountE (B a b : ℕ) :=
  H1P2E.ecnt (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a)
theorem cutCountE_ok {B a b : ℕ} (hb : b - a ≤ 524286) : cutCountE B a b = (bits B a b).card := by
  unfold cutCountE
  show H1P2E.ecnt ((B >>> a) % 2^(b-a)) (b-a) = _
  rw [H1P2E.ecnt_spec (N := b - a) (Nat.mod_lt _ (Nat.two_pow_pos _)) hb le_rfl]
  unfold cntBits bits
  apply card_bij (fun j _ => a+j)
  · intro j hj
    simp only [mem_filter,mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hj.2.2⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hab,hbit⟩ := mem_filter.mp hn
    obtain ⟨han,hnb⟩ := mem_Ico.mp hab
    refine ⟨n-a, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight]
    exact ⟨by omega, by omega, by simpa [Nat.add_sub_of_le han] using hbit⟩
noncomputable def pieceExact (T B w a b A S : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountE B a u) (chunkExact T S))
    (lsum (fun n => chunkExact T (Nat.sub (target w n) A)) (ivalA B u v))
theorem pieceExact_ok {T B w a b A S k : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ 524286) (hS : S ≤ 524286) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + pieceExact T B w a b A S [MOD 0] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunkExact T (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD 0] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunkExact_clip ht hS _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunkExact T S := by
    trans ∑ _n ∈ bits B a u, chunkExact T S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunkExact T _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunkExact T _ = _
    rw [hz, chunkExact_zero]
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunkExact T (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunkExact T (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunkExact T _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  rw [cutCountE_ok (B := B) (a := a) (b := u) (by omega)]
  exact Nat.ModEq.refl _
noncomputable def incrementExact (x y r A S T P N R : ℕ) : ℤ :=
  (pieceExact T (P &&& R) (x/r) (y/r+1) (y+1) A S : ℤ) -
   pieceExact T (N &&& R) (x/r) (y/r+1) (y+1) A S
theorem level_stepExact {x y r A S T P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ 524286) (hS : S ≤ 524286) :
    level x y r (A+S) P N R ≡ level x y r A P N R + incrementExact x y r A S T P N R [ZMOD 0] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := pieceExact_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, incrementExact, signTotal] <;> ring
noncomputable def sweepExact (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then incrementExact x y p A S T P N R' else 0
    val + sweepExact x y A S P N ps (clr A T p (depthOf S p) S) R'
theorem sweep_stepExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      have hmem := (he q).mpr ⟨hq,hqa,by omega⟩
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        have := (he q).mpr ⟨hpr,by omega,hub⟩
        exact (List.mem_cons.mp this).resolve_left (by omega)
    have ht' := skip_spec ht (by omega) hap hgap
    have htail := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
    have hs' := level_stepExact (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS
    simp only [total, List.map_cons, List.sum_cons, sweepExact] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (0:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
noncomputable def fastSweepExact (x y A S P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then incrementExact x y p A S t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_okExact {x y A S P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 524286) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweepExact x y A S P N ps T (prior y a PL) ≡
      sweepExact x y A S P N ps T (prior y a PL) [ZMOD 0] := by
  induction ps generalizing a T with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hs,he⟩ := hc
    have ⟨hp, hap,hpb⟩ := (he p).mp (by simp)
    have hlt := (List.pairwise_cons.mp hs).1
    have hgap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro hq
      rcases List.mem_cons.mp ((he q).mpr ⟨hq,hqa,by omega⟩) with h | h
      · omega
      · have := hlt q h; omega
    have hc' : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro hq
        obtain ⟨hpr,_,hq'⟩ := (he q).mp (List.mem_cons_of_mem _ hq)
        exact ⟨hpr,hlt q hq,hq'⟩
      · rintro ⟨hpr,hle,hub⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨hpr,by omega,hub⟩)).resolve_left (by omega)
    by_cases hf : x/p/(2*A+1) ≤ p
    · have heq := frozen_total (S := S) (P := P) (N := N) hPL hp.pos hf (p::ps) (fun r hr => by
        have hry := ((he r).mp hr).2.2
        rcases List.mem_cons.mp hr with rfl | h
        · omega
        · have := hlt r h; omega)
      have hsw := sweep_stepExact (P := P) (N := N) (x := x) hPL hb hy hS (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 0]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweepExact, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
noncomputable def blockValueExact (x y Re s A S : ℕ) : ℤ :=
  fastSweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def runExact (x y Re s S : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueExact x y Re s a S) (ih (Nat.add a S))) n A
theorem chainExact {x y Re s S : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1)
    (hS : S ≤ 524286) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + runExact x y Re s S n A [ZMOD 0] := by
  induction n generalizing A with
  | zero => simp [runExact, Int.ModEq]
  | succ n ih =>
    have hPL := primes_ok hy0 hy1
    have h := sweep_stepExact (x := x) (A := A) (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl
      (covers hPL hsort hRe) (initial A S)
    have hf : blockValueExact x y Re s A S ≡ sweepExact x y A S (posMask y s (primes y)) (negMask y s (primes y))
        (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y)) [ZMOD 0] :=
      fast_okExact (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' : state x y Re s (A+S) ≡ state x y Re s A + blockValueExact x y Re s A S [ZMOD 0] :=
      h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValueExact x y Re s A S + runExact x y Re s S n (A+S)) [ZMOD 0]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end W844MiddleExact
end

section
open W844Order
open Finset H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace W844Large4
def PLm : ℕ := 73857956926286802594624444475430969391768524741673773564569271751060541199465138065989129875891502601544082338850077919557115700787553942461960972531581911808196352198022707403531001781155863788888076430218959529851957966319505088321321698253577613247521518315830564871013890845820176800189259823044607102072160990504139006894638000776454193768100186723461240567236137337173127438870081293012123196694385285279941108431094345959913849065132097514698505080807935039616615591754896987032204722988818412105025522435622998418395793180859573123135276027908576750966340652367444676118015283629893644732923571443198870239025679184293722602045948859555307605042873754264464180305253387310327063648625346113118187337615270426138245630897733174179463332646982211532448268392539996184933354851390758219822714187219804911068917024514161109630641602853426941429072515471482469971338753470792351203676419614481728728310123957567661707066878832407515140708695377081222576892592496832269508514382799749160374619880794618592480211191606178255287114687820496104647090382450066371850536153783971321861686121191767490631790929002828368029559698050402649339805660072830750902212713831091219334974935783899195106160630587869873758843550060177466176712374712737225812457145907309088742286301624700834708154828854369697380376680440967199197645727879896119457797270149058075350319320370717692585271774651281376902063315145308950041778871751266778069576956679332671227103203859463340282581356388973796750940317606862169413244776761772179348347503489462082987111551496331152903905946334307386806108621048308616625677562017458208106654987333765863353726128178623808828715124614492235651180608357970425202849998359324209858964470088222886655151008697428890885674237781393060399932858070817431630312620314447881424490522264507446483900240335988977484150895776937499162505500772424655027924355313050618693551459795379459304049427473118980813689084569935136886787818703529784575285178881774777482559408712661273298196587388694120913986308581844582260965065260399504739281484919791410501690513375599016321292704369823932750646384131251812497668606273838013643364019275978350786759195398823775220441227300211312588123846036122321526532638221495943053297401116539586065339938951815333468753799488282171287678385531189992626395619396552233327240565079590024934296162471562903061822662983904752623725011571443001679703677330964522248014208665156255885064003429844386711264256305444040362148859432235423406329709320997628381636627804396115170166157999143515812994720283282974537571264793024042577601401219223622359661292366756622618328936035999372336793099317042107981880490604082658102626928804619092757425963058233051539474592980997794783105826455987387096401777058880991908986076762494641776012996231147974410284389808459615095579323714064916244738140675423253242764211165390459515755642498924526447885068819534288783100476607290525013931236605931251009478829041142251663582007137056468311593864098326644547488109407538607751525957209768621256988330824724261610376714843441146554117872977693490414823177674967231478850306090614250376374723387542160555262154960819421189224512699510769125388822140819100706731992404426882048523810572621940966739736630408802805457836308478461227568321161372564991531268422406434833766991969973917697675059546502857825540483358215120813831245181860452941864018383458248739830098393331921999047966001069960482799594240835997222702231529993671327918968961945084883423930453980443757483732690772032827207249516082667794543415454660376354055688225609221852520983026028442189583713141640998044306278415236373387679950905004883536445398217526699263080937587543299544066390556264353373624297034367648112294760864848702911963944872500194379416747033754938162511593973609224448601985113289130463109768933489947595296790411694573860853443336003128939162806274215144054211260170295354972477540867379632559153893284924287327549008701124076687361628855595917237953847830933963471079992810052772383894031673784236400542778481792169734044793047126866507173837480946927382555875275774842410256262436544127846698593847185355578166314906304964610544073616990024481253261162282842922112096723506769013365491008487658210419532183109297206952706091962149243569189016581602013873854514604655052775964107506135304575759595852933142377707884238754987177696116655806876152647029920923384236946324711702966226691324580167259411332216465351197698048190860640186299895664229146329832042547242994517589956588712984490427997299473274425700648804366716606705099609611714187266061483964183564163176444974305082600674692225296146885092255245785178334864341069235783574794278730626981375615139576277522465248365624963161834971895232231773574326536506923790516588374595998609123705985771691700970228116883989436139974467711473810298087536362008801739712832164415450096400143441126618747353690048441093064099719981542425376715459473658833163015139040362045686130030423029199375804696014699853008120427022351719247834537637947631104335049511541486757035871627585432617971315665713584595470254042294870680841471987901845135237421810070630378076923942600933655524070174480716777745257202855468006545476369243249312393377880247210164556860054635532943214435344872502754002185897639729492480511705880450467359432679144073893787114612043650942066727600551415608627168614067014584714357084561082474527239087536008298443424064798795697716031631830065078629275320591882851724634297884751525624983241518953102969843177380350101731677975871161975096279819509206846729197116983819372128671216705257667127979227001948695029740675669527406235547666958312162958641071673930495622884534474323850090240996633007065662466420802452846687838315872155896570603071964865115566860450363545307974248404971591633402287888964149849979457027317556955654163211732991953353193768109113057737197484794833561299150561520906256860498689956464775576472040651676579777039256595230299099760756020750442011289437440010971530360604613309653092600861213195632432804130032107405002464491632226937551641223091420271641575018118758673584974482799350359721197746359525243750541004704393591675883195183637106127415875643355028954263451148268243082347099120276816194800475938351778411823671391046421903416456042057234840579379968545231123664332330171994241820297242672417111645595858126909263861885045541846179160672722007900402276710952295020867741848169754585837208314842262783736582890745020158596659583846852267839033309829831221625229946690131350834154502976560579761642380855033362492265278322748806041229478010503132377798093886527966965370689517385877089523237280072115105652329653158275736720226283256972132253341186302450996857991519583314626998163741154183166440274611674881321906639134666223477014612612757252157573696034042050566831117266668263007299353763434093807285029512158332032760438366047556120631602642970562355794232919017304355316193786185834617648737231091428669609092564161429202926022266340229849660316570186342103929448720386674598661072722845667729310697237081727098508062329892012961815068409793169999875357976768054178046106704144867213508155051388000275388194575264132403431272154374496094166041000972222638192867736698247941025487325757380806782497905144420834254422816428940659562302010813723054702644371430711573314214029846125304198255529374807117406473515243215185867946155466776366297784352585645148112776741940989397640235940614475688341269990450078173845149988176500046145158765555963569824998977389555924472534932570655762701673312921176536640833608038124430812177496981343673096407681421565886151804120094045807134098198953300278717636967581619818274300373222042399079924750071728820094550745460315901414981974155905896552909846190292810307766305294046546480822343683999072247787440367002801067050770732503396735693072177420632977292366519487958423254130089104568424499547764864479967428156181340184535671553394001090488977672455302199867037707241023740467180189391328277666732250453198105466125899599401821161560837492608929793608151894167546367813146795332549675685587073498198487685130939438605072844086235843554274166404418056925852473219851036567617731675460346200289227305927606888951315264699488990215341287920034891576065836212214687383265369422747586743702244545423775804600959103798523630387950726812525860121700996169756486505121352015308480059974897436465669662020632645218175795348829188067315733417547090593144231836840832092509919760901711472007340914055567088968596505877201766975230751059073993124416624270585997389284908184497625195266269104884141839275361832444064363603411119321999331028928100179607197341560444815304360126532535545221892570826259333403727149691172301564039666215797638438611330480387227758672636980560973519933712342405742290549137221815885797827635888239522136834603089674486910885311054029560474756025221008979429340956025452466975631009607192347818489286361373099648191092910424381590755454642424906040565075735212363223162566793996573976562329800990511067822340178099943501149380962006153303847852789455525692507464146402599673797776744178765638347145357538507682773880543674333297360970002110678232571242355214614661591681068511794770689679578906710490041875591635588243721204251714566534335803834526964947188068880035960971162897803837945092745039113688480520733592641247218325742412279721443728467120919145085634862203296722142944002146465790375699957986619343938
def NLm : ℕ := 117571579276726923777908179825046241177007811215049292239724140192155387620214471479641367848197409411305336573748483061934569663391869717873606155987923209296425298247009349505654119594832035052748454856620021740548303811261415516798089373222512971969496717403309235067111072960772254417810436124123742139070515147986037679022408128973027547237759858774956517936177834051008308988885860126297077180138948010684535162144461969253540685524972097172905558898027490715921756146036573267592149282873642499536181410236770021304225983596483391334298433420132902554795743626827331051719021262649538007643827308989446216779775445271611782146133889434442559845951820103475293992224442228655115619480567454404489787531499120620841613687157903354972060498444428153895371991626583282373933610355735216776203281162414760273101124793311667819140666200518394964525354849153158080064825997952954501935410531138334516085151561998664112789939038285745356445472489782579206333135156639789747827477550187352736195549364183248843244661003949087303973525669855017954059230194726314662239314103535423431076513412127218908713988659477102872203194079114159229661739297732976546140781579518305367383511888037764760139280781749533840022238148033531436286099876663905486904887024895646883994369792253428130566892423911490075361730661726789118341229266170714625095393263318057700508082406100118721816583616693764846601478240121565375685831668587620706530775893525508096834436416740411327445664055023847393963652601380476014934776259371526916867373096107615911053615060509768751830130093490875165036954769932240498551141732897809364539446814567881016915896720843500434616387341134542642454857288697533624449396164165186154372439906028962449418759967992857251553179601921717209678709026153918755756425091612141396218029599427767439728341816969953133242917385277634529670392915723273593312882667413638217940211509684700235187477630993982116776610967156165930402095807920763867820698533840539727117605847063452451353256602552365251703043622179479104594490406199567897349856018449028034925490332562408019370184476838409951195973663199179380856731184541108576021759619506754636138176383349740623615881317114801793276038410076655371983781605500569740647344458654115441680006077766597332575536428074604659056024203786176912942938899163725043204596156822224903160212591653082775513907491360837854892227102761554523569989112109525477613534343796660813887087155290358208122383522234825412677552242220824771113470660621352793290881235790613643631975971970969331317619224387696925960040965349803259883259519993503662303862315160761046175135565328127072595286464799604123338521713035301978543003341981692898390126352118425030565052198848427403892511183478539111013559954219352331651392465599926209708285071139961326764791884148124454791368665922614072152850662012284045222348507143919545590520147131354760601110350789479569946517319102790798627567381216433816589920487375071432788944901401422373996996267789690631192596213929646335927619514632635453807967126376727334539217243447027830627872359733861571125773771337217997083348394595400100550381030070267715180991440517510105117884701254991124969578724536102155681151153902556098679489426523700942203868986374261109451237414156446603877530404726910422993927028862581074201159108820608463965992696206323350264539070318826919962139714082981307774770223582341568639456648349615450693785425384168995802744797359835671004518858082776997695009276014836596807993045464548313517195042781406471521616700555347512110916189590026224515721513464054972933623454830382369393835258602075616098684895461215051015822326872584970116761757420674811352669493402777429642808827693811131910159082185251376811962536791822094581735770353788423162677361024773199148019711638701571901961383451889438846343038816397686959122424700460712889408431541033992608649744727890441028278361111565828772972669913523331280981574989260348689523956731082159234136968358224816816737495607563110741895212183261794440824892385649009361469271247435599400003520719463486222578850882162694774265580348094362101206329732244070640887271724493856421882396485688589951644946452552337355411587492744993563624747247182430653480354919123295239747430555181717032533763391930017535686464830134648050934514732004065839945081636972836476280884192127548170226162363677673066908032882181936830808648508730199122364184920392127262423880394301571555835778403254196699746530411245766711043196264138165087153506837846145111338183251808702716384123599870301236087139381397111139675467608769277485186402962230186678947842075106474958019542599982670004804133826855955241254935349233787450930650662916718295083141721260456627366975897859919148956884844489331430994234235778307162532771570814461202035875378010268886583152546098021597639685012461035706881820286512415547859321632972600805734334089687045065297642676267250034385551655482180298724068975711662556520250872587747338871640637273796319745921161504790176887209423197576719886133811263632635297907383391913329705424204806541937017488928257788910508394149928998482444635725060265861745287426203788491453732401187342534070128632631668309160707019808066372172621343943526330254286906651163563558866908510817483509816026382882793979677232811477507071348849983925239533627429964778276467480738978307644005745110786203601012412918986217330338363734031980566402346414741366151519966804530598651759952704359289325690479386138473165816431464489063760108584277313746832537322631554916559991339812170679223577558054495957335516960314128775684002769152212835397118470077177285284726041022351213387087324021189102631154282051045429129935320536926976587142291654654274769316241957763724656211094502453210223071840366985435077578830219880750355740127049479298278006735282408186580079839935729860315121523566163612261140217729332110620708680725677038600743831518593551711170900864061148907469862034700522190948599066911583908748396982338566136772331053285209642607113980708520966853691072542187524431153282301557828345445179487013773108739095180739040413994122805843065656748718609190695373253360747082162845276561016646367696258778230951838830833242985894904241279119747799147477730839690169445412077704296847505791537806714199396692197790977894329835596452903739051339987833424701071314770733810838863981736887003643996891580458183577643611925701941850955946793003248247782766924920600797455152589959613973134885472305184963697038611845207033372525925827474943248355364865703939407412722818314352327448190918521018934908327702578416787093595466062425862871306535355405328406038178103384174600814075296047349826524668145559211765442622064758960213017816522928445494761076875057829003981231955257306438220038919959418078048980879001030618268580759472577253764578962574310530498654335346685163775755500265062652361765981560614720928958040634950892319238896248530824460254048829055726557846682869062015237147129982900045846490685800318627449841430291755021818395214296380523375438641804424689755081687451655221891124125222753893782037077314190645890140113583523224949451639501131827250976086992825335998889435067918751652946590323799218825021435015571390860181405070288768757230634495086794562614580708976716795975587099718203715321242971549503313420352381958065997119185125268737809721335274067487347271942729475612212948111479118396927928991421128684926912006311256567991225644887748590894792528882594155751436585835744102946887981385590098699113156174213142654775999673681936455021672927035278855525675127889543990441705303430685136099482027405269945358739091640818577071818101485780654462859925808717735155437898936911928367587347257995582147362879599224368221817305575185966775135100471302529217881906781744696093930012335527678452743292525293546647823711712058596967462809027856269161748190742873382541980578060150040601936900006197678740029391979900041463578237610555037614983283425245568496280021795602397500065888409329854388738031670245886194409990905895405516618312559434303086103933594231646199629783227321377882781877909949828790396348641602400477490573604248513742833986451706518498038986585402559039009968539656347903888847613275457989021853921535934157882673861716733155757598698832477552669406714993401384721201351420948899143827473861276012816620332689126676098521434176347669251323631104715212002633289143485380771336308692193939766487807228729824612733307363485949656942206946347165456872569831882170031097619667504423758699653573053738666458136643779514501371132760524288309063293030601839633333837056970711012643044248132413277015952237001177579018653841373559846167603238606963573158797868941122230910351229107878495685521011928341187310323095264365486536059110314237231925462969229246511863558609222176820034298495490668797794565710968631546922600852814746398204193117150358994995879979220525891935533445162128286587813924449140740466052619550725857035475003550542317401219600747974374231242818163303416691389809528733538617442548107698436920293937258285262483742052924351300527990245262047619748213541130755074334947567046282162549451681171558051927019314540754090248038553321968656333903326388916615650028960542786807625319808329205630757160328491377553470429960652586280158879437076505838963638745953693744421570839485706485905586898716364644754252677274863418695704889470071746517974323831233564524544587679099456361925707590665428570244526692051577154971820
def RLm : ℕ := 73633229273507100180524046410189785248333565773901791462917659797821827283351746120501348881178138973801890206580006277931181532225143457280679717145532771950278237240107420205268732184515979402683714714201633961306112823831723272079021211530545719694154552461866424323444805180174927925197662417085095590025748196690820562737859963880677212639713643709851396312750868398923508553788610829177814689477245132695613162040521665021739394582159922351095765329282143693657996912330179159454058441064132686169803840796692398457496008290946952284196604347190487044290058515496098372106858611593461258843481793802318705420370825241381236037996788707121175166981322667693293227919993443767541604788397637398798023988971973863919928634642629079939020940785502178019030692932691792161892140966737352280510187354739850667113640865771376468673451361471961016191861593661391805362531950286378848465472200360069543197229925310797184917611236625185889286449237445958872354734504613496386100373468091657123942268639353849231141337250936189434706402137152394107551492379201858559308575975975126398153420454935187918880233144178863109119035551204597671213276902390469678534902059474253895114657200976927860496904731111034324926758395520693096832408935653318216143128421237587096319546303494292640568637909258715646892945437583235836577671285246020925566205834949129458513479088191232535971305378506251295857546810658925715437153271779165504404488317706774991386188637043776243959070086205623385414656795748642793544677790267858543599692976033683227699651600184598258353216315965356840124099833640833450499847121790378710962248999231818826061770638884414169514408232667509911003922167610442761753685956061264393531252678864379958627788210837054822981286433339972938164415187877476228717308901167375370425853082151691007885336717692313936340610881776154927169650146818712296872003969368642291272242947695188738069167052255696758587502569260988751112311868995540758069214243330906474551101768823793270896991595798461859224719027864183276587576871478569821420697402476250655503391610999970903996447402410998322680598359460239697012177050270798915171058089149209781051681265886248243249389637499470217391212838138866596786102797462087683629959020135913099429522906440291505544594498677330863738124097348188453657430920481362020255503989745791021095336628958866408724563914351294734114489738644961396623997465075336714008302256092855451041894663335512802923392010782753420479210713133914126445317514225678020347226111570799834140168161201767901059038201221272684363094468445627406806348300009459004182042651650329741774954153630797034267239374944884520828524612261081776283612046409358888680382856332490597589589996666958096424785824726871829397372507069107736812926884056676028600949162193570553338145893711609535762180361353257735274026355754836879846668937463146875433446438136456805725588414603967410394679735436989064996695989453717864681265513430198786932962532541378264699854278020281621854189381855928092025329828262535469091774237088128336837567417577491562127050969111338362729717574503707135684076849402059872854403752387667855216677987418875125916101481518617248514662584754927246497021013001315544380016590855687148823136951072733123111892022927559438518260769086925589633027130334429807602974361492579796855465662082043672924022466872775400933683918263945488418638943689437227082162468389128627621547703891293660321214282126722629260624673965683772661320119841640692597913055001754103400960983769815937375041481722438314178380250824263705587830899107069414855851340134822558760186580504296562494065252781436622726780997193258765661667939019963653440984211118026497005682015065574673505950839981701687516742902169666810004165872392996566850060607664339623346111064957784071889530454243228582979979807919790885417097640884681400598390711032684989441723647764184498088133494249224847657981174485333695478630837897863230220109374819634921986645456734086590128391206056120259250924750493843711510193765605519465807766250935679471493023665392825868654066983799046614996261032158759986226300230661755395849261987654021623347028361968923412676733474620438666812059833049632406615443037957913914401371795907213550787996765982388162241565341659867117537722412790945262195737486856793818928540866034140887791493062200420365945570054349097299217846723481766886351108191987163806633856909016834248313344135072256764903639417411402947062755426174868089494451004045139989936300506217914717241581667109906839435878831462776821784868428756325484064682771271473851340035254091401579521336503002763864848713148101216378255694536815226685789200291039173323110761108052267947998887132912491544449820179685761521274213228806305246932632817077279591880949171302066672294028442453390649502946905312591072164993134001457717414955834116495322296176046704273618885948043626707362496164259867389301447202622289361376166375585395797998748351844529275428487644360323098952720722318741564503834749426356841201447451111702182002691692094264874445067711260768747686493735036565840256022150732300491159317431353817046557095473667311388002412452967030766784450611109286437235618848513620505171875356799543364376001103200318149587988040780933625788059816396220673029242674501702147106064060843277680587861909107324599539481431063914485823776275293129949494495547302583297545082621486859686759777336188387653149308920453318676656457405968557148444466234030270368001948663018749120464333835262323715675232515525969677793460239060845692907658066267323928085133569224955636950276872870018840814424798888139440394412039059768606222036251056043466806817956022477084533262901726410061863580539294130485294832097339501143774484164513502728910171514198349714010214443886572578734116109851629517965419411411951838634748156999713160962334619123755161375857028052958181856083168573673961445068666581180886773725405855143927449820540169690799286809382089686218457581863904602813841255766850394639603195740655969368148398656352164139429656607310227322846406072532245082364696253028880723138578847713763858920474340646076198057353675092521182228895296269432893939154887041307164837437035596175972756170818606597513425985590126891717796351268905520267500383703086176931771497891192183881073573857747095499555514724099982799252436517313033565290912516638126430358879080799961740546094831569828128825246805021071669653135350228816643718896668647247220520601854996420813542791947778977483242246141882059912524016681635980160941324074890584666503246600691204973562707897290249222894595860742441946331598529818419962215987346646536799840909073601137195974847043720632937448072680556533928360130125140966276197266940795536016723563711010735107456153983670737858544255072003895063422454066442362622322035144453565023719998376967372839570221309920215663577018236871351433864833560773105114734663281433439227033551898765139267039552570100816870711396007113570031521127815422694676732143041579975759839550276573799819096111290855494792717756717810954005340022043590075326791801757881780450890921890312897514038621699538459877076218029920648591751240322387472062507616327613346464054794580902880529578970978431388487601370888846517182665623434575170624794624455432656683772457907427458317287809415551746604908275648018955877826997124905151249792018216126711131625227948317183967734041706162420380573131777137937480000924618675902285046467592903661534992477655315055200361994618473684150183422887840523828634601614696388064314294233311165488201638903411454044461636514241986316035668131896670296002889065275177101242875616472295742467938818103040374500286554176271621160625366265930767877916759646093565527067929798408598584543472658442392593081275626626568786234726820054737724358391758146564721456752352279011211627620060146359318456301334988093004325305876523812598945636650975076192839265644169548227975304173561735042838786708382903671046496560082766632727581275118752630406943524965267219994344627447315863052990310524358651822541827404205908023284248912092520047324156252452354212101288685087460577019384007391238935791461642418062593738808657605081438286534714343344504492267121592584931988236502642787073649018785187063618216375654234153528616754269223534639542648758111140585468689402740426109965481191572199845659760716578739266192864388679832003724963580244061032197644296369895653743441255893212602205026025793005760321864877382649002460116512650909974742822974403001460394122621029626273784515645627346601542797602207951075178505052760784495292831014678785973867910796901130382658824454398458172539659567179677673388078390271183900534276296131812773246258029188119511210844454471267399452148451039961638413001168772939924152738525333266719489971250101556659913482423773346651067122994172954866472249720471359961279083307834932247425941001067332825069026097862628237938277734800292605261878450247268887983245668207554522283935044718139172168423948772410056508955689134373334835786993467529117156159836588777672033937925572848478978006248106241293449340485185497376971185491954391863565011144750016339473775854560414685542571870958064951375404329683401818896891732853398733766340175701114492728371957477781704175163125146744571413671136492315594461747962448881402040599920843427622282235200345598785431965784380703070589724156651189128483850051623303685594364125600670594625717013385695507938648053499423018669055165762877696682
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341]
set_option maxRecDepth 200000 in
private noncomputable def sealed_PLm_eq : PLift (PLm = posMask 31110 175 (primes 31110)) := ⟨by decide +kernel⟩
theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := sealed_PLm_eq.down
set_option maxRecDepth 200000 in
private noncomputable def sealed_NLm_eq : PLift (NLm = negMask 31110 175 (primes 31110)) := ⟨by decide +kernel⟩
theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := sealed_NLm_eq.down
set_option maxRecDepth 200000 in
private noncomputable def sealed_RLm_eq : PLift (RLm = prior 31110 3 (primes 31110)) := ⟨by decide +kernel⟩
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := sealed_RLm_eq.down
set_option maxRecDepth 200000 in
private noncomputable def sealed_MLm_eq : PLift (MLm = primesIn (primes 31110) 2343) := ⟨by decide +kernel⟩
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := sealed_MLm_eq.down
noncomputable def blockL (A S : ℕ) : ℤ :=
  W844MiddleExact.fastSweepExact 30110134441897 31110 A S PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S n A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockL a S) (ih (Nat.add a S))) n A
theorem runL_eq (S n A : ℕ) : runL S n A = W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
  have hb : ∀ a, blockL a S = W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 a S := by
    intro a
    unfold blockL W844MiddleExact.blockValueExact
    rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockL A S) (runL S n (Nat.add A S)) =
      Int.add (W844MiddleExact.blockValueExact 30110134441897 31110 2343 175 A S)
        (W844MiddleExact.runExact 30110134441897 31110 2343 175 S n (Nat.add A S))
    rw [hb, ih]
abbrev At (A : ℕ) (v : ℤ) := state 30110134441897 31110 2343 175 A = v
theorem beginState : At 0 0 := start _ _ _ _
theorem midAdvance {A : ℕ} (S n : ℕ) {before after : ℤ} (delta : ℤ) (h : At A before)
    (hS : S ≤ 524286 := by decide)
    (he : runL S n A = delta := by set_option maxRecDepth 200000 in decide +kernel)
    (hadd : before + delta = after := by decide) : At (A+n*S) after := by
  have hstep := W844MiddleExact.chainExact (x := 30110134441897) (y := 31110) (Re := 2343) (s := 175)
    (by decide) (by decide) sorted31110 (by decide) hS n A
  have eqStep : state 30110134441897 31110 2343 175 (A+n*S) =
      state 30110134441897 31110 2343 175 A + W844MiddleExact.runExact 30110134441897 31110 2343 175 S n A := by
    exact Int.modEq_zero_iff.mp hstep
  exact eqStep.trans (by rw [← runL_eq, he, h, hadd])
end W844Large4
end

section
open Finset ArithmeticFunction H2Masks H2MiddleRange H2MiddleTotal H2MiddleSweep
open H2MiddleChain H2TargetOrd H2SegT H2Count

namespace PublicPrefix

noncomputable def entries (y r : ℕ) (z : ℤ) : Finset ℕ :=
  (Ico (y / r + 1) (y + 1)).filter
    (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, r < q)

noncomputable def signed (x y r A : ℕ) (z : ℤ) : ℕ :=
  ∑ j ∈ entries y r z, ((range (min ((x / r / j + 1) / 2) A)).filter
    (fun i => ∀ m < r, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card

noncomputable def part (x y Re A : ℕ) : ℤ :=
  ∑ p ∈ (Ico 17 Re).filter Nat.Prime, ((signed x y p A 1 : ℤ) - signed x y p A (-1))

theorem rough_iff {y r n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hn : n ≤ y) :
    (rough y r PL).testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q := by
  have hpos : ∀ p ∈ PL.filter (· ≤ r), 0 < p := fun p hp =>
    ((hPL.mem p).mp (List.mem_filter.mp hp).1).1.pos
  unfold rough
  rw [testBit_roughMask (by omega) hpos]
  constructor
  · intro h q hq
    by_contra hc
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqy : q ≤ y := le_trans (Nat.le_of_dvd (by omega) hqd) hn
    exact h q (List.mem_filter.mpr ⟨(hPL.mem q).mpr ⟨hqp, hqy⟩, by simp; omega⟩) hqd
  · intro h p hp hpd
    obtain ⟨hpl, hpr⟩ := List.mem_filter.mp hp
    have hpp := ((hPL.mem p).mp hpl).1
    have := h p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
    simp at hpr; omega

theorem sign_eq {x y r A mask : ℕ} {z : ℤ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hsign : ∀ j ≤ y, mask.testBit j = true ↔ 1 ≤ j ∧ Squarefree j ∧ moebius j = z) :
    signTotal x y r A mask (rough y r PL) = signed x y r A z := by
  have hset : bits (mask &&& rough y r PL) (y / r + 1) (y + 1) = entries y r z := by
    ext j
    by_cases hb : j ∈ Ico (y / r + 1) (y + 1)
    · obtain ⟨hlo, hhi⟩ := mem_Ico.mp hb
      have h1 : 1 ≤ j := (Nat.succ_le_succ (Nat.zero_le (y / r))).trans hlo
      have h2 : j ≤ y := by omega
      simp only [bits, entries, mem_filter, hb, true_and, Nat.testBit_and, Bool.and_eq_true,
        hsign j h2, rough_iff (r := r) hPL h1 h2, h1, true_and]
    · simp [bits, entries, hb]
  unfold signTotal prefixTotal signed
  rw [hset] <;> rfl

theorem part_eq_state (x y Re s A : ℕ) (hy0 : 177 ≤ y + 1) (hy1 : y ≤ 31110)
    (hRe : Re ≤ y + 1) (hs : ∀ m, m * m < y + 1 → m < s + 2) :
    part x y Re A = state x y Re s A := by
  let l := primesIn (primes y) Re
  have hPL := primes_ok hy0 hy1
  have hl (p : ℕ) : p ∈ l ↔ (p.Prime ∧ p ≤ y) ∧ 3 ≤ p ∧ p < Re := by
    simp [l,primesIn,hPL.mem]
  have he : (Ico 17 Re).filter Nat.Prime = l.toFinset.filter (fun p => 17 ≤ p) := by
    ext p
    simp only [mem_filter,mem_Ico,List.mem_toFinset,hl]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨⟨⟨hp,by omega⟩,by omega,h2⟩,h1⟩
    · rintro ⟨⟨⟨hp,_⟩,_,h2⟩,h1⟩; exact ⟨⟨h1,h2⟩,hp⟩
  unfold part
  rw [he, sum_filter]
  unfold state total
  have hn : (primesIn (primes y) Re).Nodup := hPL.nodup.filter _
  rw [← List.sum_toFinset _ hn]
  apply sum_congr rfl
  intro p hp
  by_cases h : 17 ≤ p
  · simp only [if_pos h, level]
    rw [sign_eq (mask := posMask y s (primes y)) (z := (1 : ℤ)) hPL
          (fun j hj => testBit_posMask hPL hs hj),
        sign_eq (mask := negMask y s (primes y)) (z := (-1 : ℤ)) hPL
          (fun j hj => testBit_negMask hPL hs hj)]
  · simp [h]

end PublicPrefix
end

end W844MiddleSlice4_2

namespace W844Interval4_2

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddleSlice4_2.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddleSlice4_2.H2MiddleChain.state 30110134441897 31110 2343 175 4718592 + v

theorem initialState : At 4718592 0 := by simp [At]

private theorem advanceBlock {A : ℕ} {total delta next : ℤ}
    (prev : At A total) (value : W844MiddleSlice4_2.W844Large4.runL 32768 1 A = delta)
    (sum : total + delta = next) : At (A+32768) next :=
  W844MiddleSlice4_2.W844Large4.midAdvance (A := A) 32768 1 delta prev (he := value) (hadd := by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4751360 : PLift (At 4751360 (-1362144960)) :=
  ⟨advanceBlock (A := 4718592) (total := (0)) (delta := (-1362144960)) initialState (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4784128 : PLift (At 4784128 (-2721363585)) :=
  ⟨advanceBlock (A := 4751360) (total := (-1362144960)) (delta := (-1359218625)) cert4751360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4816896 : PLift (At 4816896 (-4074976141)) :=
  ⟨advanceBlock (A := 4784128) (total := (-2721363585)) (delta := (-1353612556)) cert4784128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4849664 : PLift (At 4849664 (-5420757766)) :=
  ⟨advanceBlock (A := 4816896) (total := (-4074976141)) (delta := (-1345781625)) cert4816896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4882432 : PLift (At 4882432 (-6760091831)) :=
  ⟨advanceBlock (A := 4849664) (total := (-5420757766)) (delta := (-1339334065)) cert4849664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4915200 : PLift (At 4915200 (-8094228903)) :=
  ⟨advanceBlock (A := 4882432) (total := (-6760091831)) (delta := (-1334137072)) cert4882432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4947968 : PLift (At 4947968 (-9413302279)) :=
  ⟨advanceBlock (A := 4915200) (total := (-8094228903)) (delta := (-1319073376)) cert4915200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert4980736 : PLift (At 4980736 (-10731425385)) :=
  ⟨advanceBlock (A := 4947968) (total := (-9413302279)) (delta := (-1318123106)) cert4947968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5013504 : PLift (At 5013504 (-12043111737)) :=
  ⟨advanceBlock (A := 4980736) (total := (-10731425385)) (delta := (-1311686352)) cert4980736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5046272 : PLift (At 5046272 (-13350759668)) :=
  ⟨advanceBlock (A := 5013504) (total := (-12043111737)) (delta := (-1307647931)) cert5013504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5079040 : PLift (At 5079040 (-14651921461)) :=
  ⟨advanceBlock (A := 5046272) (total := (-13350759668)) (delta := (-1301161793)) cert5046272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5111808 : PLift (At 5111808 (-15942433869)) :=
  ⟨advanceBlock (A := 5079040) (total := (-14651921461)) (delta := (-1290512408)) cert5079040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5144576 : PLift (At 5144576 (-17231235694)) :=
  ⟨advanceBlock (A := 5111808) (total := (-15942433869)) (delta := (-1288801825)) cert5111808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5177344 : PLift (At 5177344 (-18512964673)) :=
  ⟨advanceBlock (A := 5144576) (total := (-17231235694)) (delta := (-1281728979)) cert5144576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5210112 : PLift (At 5210112 (-19788692920)) :=
  ⟨advanceBlock (A := 5177344) (total := (-18512964673)) (delta := (-1275728247)) cert5177344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5242880 : PLift (At 5242880 (-21060126582)) :=
  ⟨advanceBlock (A := 5210112) (total := (-19788692920)) (delta := (-1271433662)) cert5210112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5275648 : PLift (At 5275648 (-22326377129)) :=
  ⟨advanceBlock (A := 5242880) (total := (-21060126582)) (delta := (-1266250547)) cert5242880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5308416 : PLift (At 5308416 (-23583847223)) :=
  ⟨advanceBlock (A := 5275648) (total := (-22326377129)) (delta := (-1257470094)) cert5275648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5341184 : PLift (At 5341184 (-24838549141)) :=
  ⟨advanceBlock (A := 5308416) (total := (-23583847223)) (delta := (-1254701918)) cert5308416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5373952 : PLift (At 5373952 (-26083893675)) :=
  ⟨advanceBlock (A := 5341184) (total := (-24838549141)) (delta := (-1245344534)) cert5341184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5406720 : PLift (At 5406720 (-27325796490)) :=
  ⟨advanceBlock (A := 5373952) (total := (-26083893675)) (delta := (-1241902815)) cert5373952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5439488 : PLift (At 5439488 (-28561837173)) :=
  ⟨advanceBlock (A := 5406720) (total := (-27325796490)) (delta := (-1236040683)) cert5406720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5472256 : PLift (At 5472256 (-29794484908)) :=
  ⟨advanceBlock (A := 5439488) (total := (-28561837173)) (delta := (-1232647735)) cert5439488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5505024 : PLift (At 5505024 (-31018824781)) :=
  ⟨advanceBlock (A := 5472256) (total := (-29794484908)) (delta := (-1224339873)) cert5472256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5537792 : PLift (At 5537792 (-32239364926)) :=
  ⟨advanceBlock (A := 5505024) (total := (-31018824781)) (delta := (-1220540145)) cert5505024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5570560 : PLift (At 5570560 (-33451811079)) :=
  ⟨advanceBlock (A := 5537792) (total := (-32239364926)) (delta := (-1212446153)) cert5537792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5603328 : PLift (At 5603328 (-34661357879)) :=
  ⟨advanceBlock (A := 5570560) (total := (-33451811079)) (delta := (-1209546800)) cert5570560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5636096 : PLift (At 5636096 (-35865169603)) :=
  ⟨advanceBlock (A := 5603328) (total := (-34661357879)) (delta := (-1203811724)) cert5603328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5668864 : PLift (At 5668864 (-37064918343)) :=
  ⟨advanceBlock (A := 5636096) (total := (-35865169603)) (delta := (-1199748740)) cert5636096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5701632 : PLift (At 5701632 (-38256328508)) :=
  ⟨advanceBlock (A := 5668864) (total := (-37064918343)) (delta := (-1191410165)) cert5668864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5734400 : PLift (At 5734400 (-39446309701)) :=
  ⟨advanceBlock (A := 5701632) (total := (-38256328508)) (delta := (-1189981193)) cert5701632.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5767168 : PLift (At 5767168 (-40629657456)) :=
  ⟨advanceBlock (A := 5734400) (total := (-39446309701)) (delta := (-1183347755)) cert5734400.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5799936 : PLift (At 5799936 (-41807934872)) :=
  ⟨advanceBlock (A := 5767168) (total := (-40629657456)) (delta := (-1178277416)) cert5767168.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5832704 : PLift (At 5832704 (-42981615699)) :=
  ⟨advanceBlock (A := 5799936) (total := (-41807934872)) (delta := (-1173680827)) cert5799936.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5865472 : PLift (At 5865472 (-44151972010)) :=
  ⟨advanceBlock (A := 5832704) (total := (-42981615699)) (delta := (-1170356311)) cert5832704.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5898240 : PLift (At 5898240 (-45317747289)) :=
  ⟨advanceBlock (A := 5865472) (total := (-44151972010)) (delta := (-1165775279)) cert5865472.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5931008 : PLift (At 5931008 (-46477466796)) :=
  ⟨advanceBlock (A := 5898240) (total := (-45317747289)) (delta := (-1159719507)) cert5898240.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5963776 : PLift (At 5963776 (-47632303485)) :=
  ⟨advanceBlock (A := 5931008) (total := (-46477466796)) (delta := (-1154836689)) cert5931008.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert5996544 : PLift (At 5996544 (-48783392687)) :=
  ⟨advanceBlock (A := 5963776) (total := (-47632303485)) (delta := (-1151089202)) cert5963776.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6029312 : PLift (At 6029312 (-49927342250)) :=
  ⟨advanceBlock (A := 5996544) (total := (-48783392687)) (delta := (-1143949563)) cert5996544.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6062080 : PLift (At 6062080 (-51067086925)) :=
  ⟨advanceBlock (A := 6029312) (total := (-49927342250)) (delta := (-1139744675)) cert6029312.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6094848 : PLift (At 6094848 (-52202126498)) :=
  ⟨advanceBlock (A := 6062080) (total := (-51067086925)) (delta := (-1135039573)) cert6062080.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6127616 : PLift (At 6127616 (-53333910353)) :=
  ⟨advanceBlock (A := 6094848) (total := (-52202126498)) (delta := (-1131783855)) cert6094848.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6160384 : PLift (At 6160384 (-54463799177)) :=
  ⟨advanceBlock (A := 6127616) (total := (-53333910353)) (delta := (-1129888824)) cert6127616.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6193152 : PLift (At 6193152 (-55586488751)) :=
  ⟨advanceBlock (A := 6160384) (total := (-54463799177)) (delta := (-1122689574)) cert6160384.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6225920 : PLift (At 6225920 (-56704936801)) :=
  ⟨advanceBlock (A := 6193152) (total := (-55586488751)) (delta := (-1118448050)) cert6193152.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6258688 : PLift (At 6258688 (-57817578209)) :=
  ⟨advanceBlock (A := 6225920) (total := (-56704936801)) (delta := (-1112641408)) cert6225920.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6291456 : PLift (At 6291456 (-58926309234)) :=
  ⟨advanceBlock (A := 6258688) (total := (-57817578209)) (delta := (-1108731025)) cert6258688.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6324224 : PLift (At 6324224 (-60032515330)) :=
  ⟨advanceBlock (A := 6291456) (total := (-58926309234)) (delta := (-1106206096)) cert6291456.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6356992 : PLift (At 6356992 (-61133717995)) :=
  ⟨advanceBlock (A := 6324224) (total := (-60032515330)) (delta := (-1101202665)) cert6324224.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6389760 : PLift (At 6389760 (-62230941971)) :=
  ⟨advanceBlock (A := 6356992) (total := (-61133717995)) (delta := (-1097223976)) cert6356992.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6422528 : PLift (At 6422528 (-63322930726)) :=
  ⟨advanceBlock (A := 6389760) (total := (-62230941971)) (delta := (-1091988755)) cert6389760.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6455296 : PLift (At 6455296 (-64411694761)) :=
  ⟨advanceBlock (A := 6422528) (total := (-63322930726)) (delta := (-1088764035)) cert6422528.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6488064 : PLift (At 6488064 (-65493870321)) :=
  ⟨advanceBlock (A := 6455296) (total := (-64411694761)) (delta := (-1082175560)) cert6455296.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6520832 : PLift (At 6520832 (-66573049171)) :=
  ⟨advanceBlock (A := 6488064) (total := (-65493870321)) (delta := (-1079178850)) cert6488064.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6553600 : PLift (At 6553600 (-67646009571)) :=
  ⟨advanceBlock (A := 6520832) (total := (-66573049171)) (delta := (-1072960400)) cert6520832.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6586368 : PLift (At 6586368 (-68718822650)) :=
  ⟨advanceBlock (A := 6553600) (total := (-67646009571)) (delta := (-1072813079)) cert6553600.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6619136 : PLift (At 6619136 (-69786149161)) :=
  ⟨advanceBlock (A := 6586368) (total := (-68718822650)) (delta := (-1067326511)) cert6586368.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6651904 : PLift (At 6651904 (-70849590294)) :=
  ⟨advanceBlock (A := 6619136) (total := (-69786149161)) (delta := (-1063441133)) cert6619136.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6684672 : PLift (At 6684672 (-71910891113)) :=
  ⟨advanceBlock (A := 6651904) (total := (-70849590294)) (delta := (-1061300819)) cert6651904.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6717440 : PLift (At 6717440 (-72965672842)) :=
  ⟨advanceBlock (A := 6684672) (total := (-71910891113)) (delta := (-1054781729)) cert6684672.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6750208 : PLift (At 6750208 (-74018362236)) :=
  ⟨advanceBlock (A := 6717440) (total := (-72965672842)) (delta := (-1052689394)) cert6717440.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6782976 : PLift (At 6782976 (-75063993099)) :=
  ⟨advanceBlock (A := 6750208) (total := (-74018362236)) (delta := (-1045630863)) cert6750208.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6815744 : PLift (At 6815744 (-76110876403)) :=
  ⟨advanceBlock (A := 6782976) (total := (-75063993099)) (delta := (-1046883304)) cert6782976.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6848512 : PLift (At 6848512 (-77151604047)) :=
  ⟨advanceBlock (A := 6815744) (total := (-76110876403)) (delta := (-1040727644)) cert6815744.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6881280 : PLift (At 6881280 (-78188523044)) :=
  ⟨advanceBlock (A := 6848512) (total := (-77151604047)) (delta := (-1036918997)) cert6848512.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6914048 : PLift (At 6914048 (-79222043901)) :=
  ⟨advanceBlock (A := 6881280) (total := (-78188523044)) (delta := (-1033520857)) cert6881280.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6946816 : PLift (At 6946816 (-80251764700)) :=
  ⟨advanceBlock (A := 6914048) (total := (-79222043901)) (delta := (-1029720799)) cert6914048.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert6979584 : PLift (At 6979584 (-81277336492)) :=
  ⟨advanceBlock (A := 6946816) (total := (-80251764700)) (delta := (-1025571792)) cert6946816.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7012352 : PLift (At 7012352 (-82297869980)) :=
  ⟨advanceBlock (A := 6979584) (total := (-81277336492)) (delta := (-1020533488)) cert6979584.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7045120 : PLift (At 7045120 (-83315506558)) :=
  ⟨advanceBlock (A := 7012352) (total := (-82297869980)) (delta := (-1017636578)) cert7012352.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7077888 : PLift (At 7077888 (-84331817207)) :=
  ⟨advanceBlock (A := 7045120) (total := (-83315506558)) (delta := (-1016310649)) cert7045120.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7110656 : PLift (At 7110656 (-85340564871)) :=
  ⟨advanceBlock (A := 7077888) (total := (-84331817207)) (delta := (-1008747664)) cert7077888.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7143424 : PLift (At 7143424 (-86347271432)) :=
  ⟨advanceBlock (A := 7110656) (total := (-85340564871)) (delta := (-1006706561)) cert7110656.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7176192 : PLift (At 7176192 (-87352528990)) :=
  ⟨advanceBlock (A := 7143424) (total := (-86347271432)) (delta := (-1005257558)) cert7143424.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7208960 : PLift (At 7208960 (-88355458204)) :=
  ⟨advanceBlock (A := 7176192) (total := (-87352528990)) (delta := (-1002929214)) cert7176192.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7241728 : PLift (At 7241728 (-89353466768)) :=
  ⟨advanceBlock (A := 7208960) (total := (-88355458204)) (delta := (-998008564)) cert7208960.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7274496 : PLift (At 7274496 (-90345963702)) :=
  ⟨advanceBlock (A := 7241728) (total := (-89353466768)) (delta := (-992496934)) cert7241728.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7307264 : PLift (At 7307264 (-91336229286)) :=
  ⟨advanceBlock (A := 7274496) (total := (-90345963702)) (delta := (-990265584)) cert7274496.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7340032 : PLift (At 7340032 (-92320110203)) :=
  ⟨advanceBlock (A := 7307264) (total := (-91336229286)) (delta := (-983880917)) cert7307264.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7372800 : PLift (At 7372800 (-93303920362)) :=
  ⟨advanceBlock (A := 7340032) (total := (-92320110203)) (delta := (-983810159)) cert7340032.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7405568 : PLift (At 7405568 (-94285861225)) :=
  ⟨advanceBlock (A := 7372800) (total := (-93303920362)) (delta := (-981940863)) cert7372800.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7438336 : PLift (At 7438336 (-95262009617)) :=
  ⟨advanceBlock (A := 7405568) (total := (-94285861225)) (delta := (-976148392)) cert7405568.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7471104 : PLift (At 7471104 (-96232930854)) :=
  ⟨advanceBlock (A := 7438336) (total := (-95262009617)) (delta := (-970921237)) cert7438336.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7503872 : PLift (At 7503872 (-97202499500)) :=
  ⟨advanceBlock (A := 7471104) (total := (-96232930854)) (delta := (-969568646)) cert7471104.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7536640 : PLift (At 7536640 (-98168640690)) :=
  ⟨advanceBlock (A := 7503872) (total := (-97202499500)) (delta := (-966141190)) cert7503872.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7569408 : PLift (At 7569408 (-99131437880)) :=
  ⟨advanceBlock (A := 7536640) (total := (-98168640690)) (delta := (-962797190)) cert7536640.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7602176 : PLift (At 7602176 (-100091269026)) :=
  ⟨advanceBlock (A := 7569408) (total := (-99131437880)) (delta := (-959831146)) cert7569408.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7634944 : PLift (At 7634944 (-101048338940)) :=
  ⟨advanceBlock (A := 7602176) (total := (-100091269026)) (delta := (-957069914)) cert7602176.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7667712 : PLift (At 7667712 (-102001745717)) :=
  ⟨advanceBlock (A := 7634944) (total := (-101048338940)) (delta := (-953406777)) cert7634944.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7700480 : PLift (At 7700480 (-102950723444)) :=
  ⟨advanceBlock (A := 7667712) (total := (-102001745717)) (delta := (-948977727)) cert7667712.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7733248 : PLift (At 7733248 (-103897319661)) :=
  ⟨advanceBlock (A := 7700480) (total := (-102950723444)) (delta := (-946596217)) cert7700480.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7766016 : PLift (At 7766016 (-104844029475)) :=
  ⟨advanceBlock (A := 7733248) (total := (-103897319661)) (delta := (-946709814)) cert7733248.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7798784 : PLift (At 7798784 (-105786736811)) :=
  ⟨advanceBlock (A := 7766016) (total := (-104844029475)) (delta := (-942707336)) cert7766016.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7831552 : PLift (At 7831552 (-106724584056)) :=
  ⟨advanceBlock (A := 7798784) (total := (-105786736811)) (delta := (-937847245)) cert7798784.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7864320 : PLift (At 7864320 (-107659925553)) :=
  ⟨advanceBlock (A := 7831552) (total := (-106724584056)) (delta := (-935341497)) cert7831552.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7897088 : PLift (At 7897088 (-108592211800)) :=
  ⟨advanceBlock (A := 7864320) (total := (-107659925553)) (delta := (-932286247)) cert7864320.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7929856 : PLift (At 7929856 (-109522775368)) :=
  ⟨advanceBlock (A := 7897088) (total := (-108592211800)) (delta := (-930563568)) cert7897088.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7962624 : PLift (At 7962624 (-110449855705)) :=
  ⟨advanceBlock (A := 7929856) (total := (-109522775368)) (delta := (-927080337)) cert7929856.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert7995392 : PLift (At 7995392 (-111373053898)) :=
  ⟨advanceBlock (A := 7962624) (total := (-110449855705)) (delta := (-923198193)) cert7962624.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8028160 : PLift (At 8028160 (-112292978016)) :=
  ⟨advanceBlock (A := 7995392) (total := (-111373053898)) (delta := (-919924118)) cert7995392.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8060928 : PLift (At 8060928 (-113210640403)) :=
  ⟨advanceBlock (A := 8028160) (total := (-112292978016)) (delta := (-917662387)) cert8028160.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8093696 : PLift (At 8093696 (-114124751057)) :=
  ⟨advanceBlock (A := 8060928) (total := (-113210640403)) (delta := (-914110654)) cert8060928.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8126464 : PLift (At 8126464 (-115036546559)) :=
  ⟨advanceBlock (A := 8093696) (total := (-114124751057)) (delta := (-911795502)) cert8093696.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8159232 : PLift (At 8159232 (-115945034263)) :=
  ⟨advanceBlock (A := 8126464) (total := (-115036546559)) (delta := (-908487704)) cert8126464.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8192000 : PLift (At 8192000 (-116849702647)) :=
  ⟨advanceBlock (A := 8159232) (total := (-115945034263)) (delta := (-904668384)) cert8159232.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8224768 : PLift (At 8224768 (-117753974506)) :=
  ⟨advanceBlock (A := 8192000) (total := (-116849702647)) (delta := (-904271859)) cert8192000.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8257536 : PLift (At 8257536 (-118654047731)) :=
  ⟨advanceBlock (A := 8224768) (total := (-117753974506)) (delta := (-900073225)) cert8224768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8290304 : PLift (At 8290304 (-119549275568)) :=
  ⟨advanceBlock (A := 8257536) (total := (-118654047731)) (delta := (-895227837)) cert8257536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8323072 : PLift (At 8323072 (-120445827282)) :=
  ⟨advanceBlock (A := 8290304) (total := (-119549275568)) (delta := (-896551714)) cert8290304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8355840 : PLift (At 8355840 (-121337824549)) :=
  ⟨advanceBlock (A := 8323072) (total := (-120445827282)) (delta := (-891997267)) cert8323072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8388608 : PLift (At 8388608 (-122227340294)) :=
  ⟨advanceBlock (A := 8355840) (total := (-121337824549)) (delta := (-889515745)) cert8355840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8421376 : PLift (At 8421376 (-123113919585)) :=
  ⟨advanceBlock (A := 8388608) (total := (-122227340294)) (delta := (-886579291)) cert8388608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8454144 : PLift (At 8454144 (-123997165234)) :=
  ⟨advanceBlock (A := 8421376) (total := (-123113919585)) (delta := (-883245649)) cert8421376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8486912 : PLift (At 8486912 (-124879819846)) :=
  ⟨advanceBlock (A := 8454144) (total := (-123997165234)) (delta := (-882654612)) cert8454144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8519680 : PLift (At 8519680 (-125759679773)) :=
  ⟨advanceBlock (A := 8486912) (total := (-124879819846)) (delta := (-879859927)) cert8486912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8552448 : PLift (At 8552448 (-126635850528)) :=
  ⟨advanceBlock (A := 8519680) (total := (-125759679773)) (delta := (-876170755)) cert8519680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8585216 : PLift (At 8585216 (-127507241528)) :=
  ⟨advanceBlock (A := 8552448) (total := (-126635850528)) (delta := (-871391000)) cert8552448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8617984 : PLift (At 8617984 (-128377099796)) :=
  ⟨advanceBlock (A := 8585216) (total := (-127507241528)) (delta := (-869858268)) cert8585216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8650752 : PLift (At 8650752 (-129246258198)) :=
  ⟨advanceBlock (A := 8617984) (total := (-128377099796)) (delta := (-869158402)) cert8617984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8683520 : PLift (At 8683520 (-130110340453)) :=
  ⟨advanceBlock (A := 8650752) (total := (-129246258198)) (delta := (-864082255)) cert8650752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8716288 : PLift (At 8716288 (-130974192814)) :=
  ⟨advanceBlock (A := 8683520) (total := (-130110340453)) (delta := (-863852361)) cert8683520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8749056 : PLift (At 8749056 (-131834368350)) :=
  ⟨advanceBlock (A := 8716288) (total := (-130974192814)) (delta := (-860175536)) cert8716288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8781824 : PLift (At 8781824 (-132693297903)) :=
  ⟨advanceBlock (A := 8749056) (total := (-131834368350)) (delta := (-858929553)) cert8749056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8814592 : PLift (At 8814592 (-133546975850)) :=
  ⟨advanceBlock (A := 8781824) (total := (-132693297903)) (delta := (-853677947)) cert8781824.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8847360 : PLift (At 8847360 (-134401589458)) :=
  ⟨advanceBlock (A := 8814592) (total := (-133546975850)) (delta := (-854613608)) cert8814592.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8880128 : PLift (At 8880128 (-135249877532)) :=
  ⟨advanceBlock (A := 8847360) (total := (-134401589458)) (delta := (-848288074)) cert8847360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8912896 : PLift (At 8912896 (-136097097410)) :=
  ⟨advanceBlock (A := 8880128) (total := (-135249877532)) (delta := (-847219878)) cert8880128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8945664 : PLift (At 8945664 (-136939033369)) :=
  ⟨advanceBlock (A := 8912896) (total := (-136097097410)) (delta := (-841935959)) cert8912896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert8978432 : PLift (At 8978432 (-137784348839)) :=
  ⟨advanceBlock (A := 8945664) (total := (-136939033369)) (delta := (-845315470)) cert8945664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9011200 : PLift (At 9011200 (-138624653722)) :=
  ⟨advanceBlock (A := 8978432) (total := (-137784348839)) (delta := (-840304883)) cert8978432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9043968 : PLift (At 9043968 (-139460721822)) :=
  ⟨advanceBlock (A := 9011200) (total := (-138624653722)) (delta := (-836068100)) cert9011200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9076736 : PLift (At 9076736 (-140297154754)) :=
  ⟨advanceBlock (A := 9043968) (total := (-139460721822)) (delta := (-836432932)) cert9043968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9109504 : PLift (At 9109504 (-141128043946)) :=
  ⟨advanceBlock (A := 9076736) (total := (-140297154754)) (delta := (-830889192)) cert9076736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9142272 : PLift (At 9142272 (-141960320938)) :=
  ⟨advanceBlock (A := 9109504) (total := (-141128043946)) (delta := (-832276992)) cert9109504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9175040 : PLift (At 9175040 (-142789458280)) :=
  ⟨advanceBlock (A := 9142272) (total := (-141960320938)) (delta := (-829137342)) cert9142272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9207808 : PLift (At 9207808 (-143615006200)) :=
  ⟨advanceBlock (A := 9175040) (total := (-142789458280)) (delta := (-825547920)) cert9175040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9240576 : PLift (At 9240576 (-144436620255)) :=
  ⟨advanceBlock (A := 9207808) (total := (-143615006200)) (delta := (-821614055)) cert9207808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9273344 : PLift (At 9273344 (-145255572117)) :=
  ⟨advanceBlock (A := 9240576) (total := (-144436620255)) (delta := (-818951862)) cert9240576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9306112 : PLift (At 9306112 (-146076612470)) :=
  ⟨advanceBlock (A := 9273344) (total := (-145255572117)) (delta := (-821040353)) cert9273344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9338880 : PLift (At 9338880 (-146894571925)) :=
  ⟨advanceBlock (A := 9306112) (total := (-146076612470)) (delta := (-817959455)) cert9306112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9371648 : PLift (At 9371648 (-147706939023)) :=
  ⟨advanceBlock (A := 9338880) (total := (-146894571925)) (delta := (-812367098)) cert9338880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9404416 : PLift (At 9404416 (-148520229537)) :=
  ⟨advanceBlock (A := 9371648) (total := (-147706939023)) (delta := (-813290514)) cert9371648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9437184 : PLift (At 9437184 (-149330150320)) :=
  ⟨advanceBlock (A := 9404416) (total := (-148520229537)) (delta := (-809920783)) cert9404416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9469952 : PLift (At 9469952 (-150137563013)) :=
  ⟨advanceBlock (A := 9437184) (total := (-149330150320)) (delta := (-807412693)) cert9437184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9502720 : PLift (At 9502720 (-150941173168)) :=
  ⟨advanceBlock (A := 9469952) (total := (-150137563013)) (delta := (-803610155)) cert9469952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9535488 : PLift (At 9535488 (-151744635985)) :=
  ⟨advanceBlock (A := 9502720) (total := (-150941173168)) (delta := (-803462817)) cert9502720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9568256 : PLift (At 9568256 (-152544720898)) :=
  ⟨advanceBlock (A := 9535488) (total := (-151744635985)) (delta := (-800084913)) cert9535488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9601024 : PLift (At 9601024 (-153343476985)) :=
  ⟨advanceBlock (A := 9568256) (total := (-152544720898)) (delta := (-798756087)) cert9568256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9633792 : PLift (At 9633792 (-154138711121)) :=
  ⟨advanceBlock (A := 9601024) (total := (-153343476985)) (delta := (-795234136)) cert9601024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9666560 : PLift (At 9666560 (-154933553929)) :=
  ⟨advanceBlock (A := 9633792) (total := (-154138711121)) (delta := (-794842808)) cert9633792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9699328 : PLift (At 9699328 (-155725318826)) :=
  ⟨advanceBlock (A := 9666560) (total := (-154933553929)) (delta := (-791764897)) cert9666560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9732096 : PLift (At 9732096 (-156516061262)) :=
  ⟨advanceBlock (A := 9699328) (total := (-155725318826)) (delta := (-790742436)) cert9699328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9764864 : PLift (At 9764864 (-157301349139)) :=
  ⟨advanceBlock (A := 9732096) (total := (-156516061262)) (delta := (-785287877)) cert9732096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9797632 : PLift (At 9797632 (-158085946165)) :=
  ⟨advanceBlock (A := 9764864) (total := (-157301349139)) (delta := (-784597026)) cert9764864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9830400 : PLift (At 9830400 (-158870175425)) :=
  ⟨advanceBlock (A := 9797632) (total := (-158085946165)) (delta := (-784229260)) cert9797632.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9863168 : PLift (At 9863168 (-159652592111)) :=
  ⟨advanceBlock (A := 9830400) (total := (-158870175425)) (delta := (-782416686)) cert9830400.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9895936 : PLift (At 9895936 (-160431654700)) :=
  ⟨advanceBlock (A := 9863168) (total := (-159652592111)) (delta := (-779062589)) cert9863168.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9928704 : PLift (At 9928704 (-161210537649)) :=
  ⟨advanceBlock (A := 9895936) (total := (-160431654700)) (delta := (-778882949)) cert9895936.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9961472 : PLift (At 9961472 (-161985899193)) :=
  ⟨advanceBlock (A := 9928704) (total := (-161210537649)) (delta := (-775361544)) cert9928704.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert9994240 : PLift (At 9994240 (-162758053205)) :=
  ⟨advanceBlock (A := 9961472) (total := (-161985899193)) (delta := (-772154012)) cert9961472.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10027008 : PLift (At 10027008 (-163530757278)) :=
  ⟨advanceBlock (A := 9994240) (total := (-162758053205)) (delta := (-772704073)) cert9994240.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10059776 : PLift (At 10059776 (-164299498398)) :=
  ⟨advanceBlock (A := 10027008) (total := (-163530757278)) (delta := (-768741120)) cert10027008.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10092544 : PLift (At 10092544 (-165066127296)) :=
  ⟨advanceBlock (A := 10059776) (total := (-164299498398)) (delta := (-766628898)) cert10059776.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10125312 : PLift (At 10125312 (-165830982379)) :=
  ⟨advanceBlock (A := 10092544) (total := (-165066127296)) (delta := (-764855083)) cert10092544.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10158080 : PLift (At 10158080 (-166594346829)) :=
  ⟨advanceBlock (A := 10125312) (total := (-165830982379)) (delta := (-763364450)) cert10125312.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10190848 : PLift (At 10190848 (-167355252403)) :=
  ⟨advanceBlock (A := 10158080) (total := (-166594346829)) (delta := (-760905574)) cert10158080.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10223616 : PLift (At 10223616 (-168113269640)) :=
  ⟨advanceBlock (A := 10190848) (total := (-167355252403)) (delta := (-758017237)) cert10190848.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10256384 : PLift (At 10256384 (-168870993840)) :=
  ⟨advanceBlock (A := 10223616) (total := (-168113269640)) (delta := (-757724200)) cert10223616.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10289152 : PLift (At 10289152 (-169628442241)) :=
  ⟨advanceBlock (A := 10256384) (total := (-168870993840)) (delta := (-757448401)) cert10256384.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10321920 : PLift (At 10321920 (-170380248041)) :=
  ⟨advanceBlock (A := 10289152) (total := (-169628442241)) (delta := (-751805800)) cert10289152.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10354688 : PLift (At 10354688 (-171132452047)) :=
  ⟨advanceBlock (A := 10321920) (total := (-170380248041)) (delta := (-752204006)) cert10321920.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10387456 : PLift (At 10387456 (-171883341710)) :=
  ⟨advanceBlock (A := 10354688) (total := (-171132452047)) (delta := (-750889663)) cert10354688.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10420224 : PLift (At 10420224 (-172630093300)) :=
  ⟨advanceBlock (A := 10387456) (total := (-171883341710)) (delta := (-746751590)) cert10387456.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10452992 : PLift (At 10452992 (-173376511975)) :=
  ⟨advanceBlock (A := 10420224) (total := (-172630093300)) (delta := (-746418675)) cert10420224.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10485760 : PLift (At 10485760 (-174120715510)) :=
  ⟨advanceBlock (A := 10452992) (total := (-173376511975)) (delta := (-744203535)) cert10452992.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10518528 : PLift (At 10518528 (-174864676435)) :=
  ⟨advanceBlock (A := 10485760) (total := (-174120715510)) (delta := (-743960925)) cert10485760.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10551296 : PLift (At 10551296 (-175603771690)) :=
  ⟨advanceBlock (A := 10518528) (total := (-174864676435)) (delta := (-739095255)) cert10518528.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10584064 : PLift (At 10584064 (-176342220092)) :=
  ⟨advanceBlock (A := 10551296) (total := (-175603771690)) (delta := (-738448402)) cert10551296.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10616832 : PLift (At 10616832 (-177079419698)) :=
  ⟨advanceBlock (A := 10584064) (total := (-176342220092)) (delta := (-737199606)) cert10584064.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10649600 : PLift (At 10649600 (-177814359126)) :=
  ⟨advanceBlock (A := 10616832) (total := (-177079419698)) (delta := (-734939428)) cert10616832.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10682368 : PLift (At 10682368 (-178547645629)) :=
  ⟨advanceBlock (A := 10649600) (total := (-177814359126)) (delta := (-733286503)) cert10649600.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10715136 : PLift (At 10715136 (-179279634789)) :=
  ⟨advanceBlock (A := 10682368) (total := (-178547645629)) (delta := (-731989160)) cert10682368.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10747904 : PLift (At 10747904 (-180008706672)) :=
  ⟨advanceBlock (A := 10715136) (total := (-179279634789)) (delta := (-729071883)) cert10715136.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10780672 : PLift (At 10780672 (-180735846875)) :=
  ⟨advanceBlock (A := 10747904) (total := (-180008706672)) (delta := (-727140203)) cert10747904.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10813440 : PLift (At 10813440 (-181461084279)) :=
  ⟨advanceBlock (A := 10780672) (total := (-180735846875)) (delta := (-725237404)) cert10780672.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10846208 : PLift (At 10846208 (-182185729293)) :=
  ⟨advanceBlock (A := 10813440) (total := (-181461084279)) (delta := (-724645014)) cert10813440.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10878976 : PLift (At 10878976 (-182907760280)) :=
  ⟨advanceBlock (A := 10846208) (total := (-182185729293)) (delta := (-722030987)) cert10846208.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10911744 : PLift (At 10911744 (-183628696688)) :=
  ⟨advanceBlock (A := 10878976) (total := (-182907760280)) (delta := (-720936408)) cert10878976.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10944512 : PLift (At 10944512 (-184349065931)) :=
  ⟨advanceBlock (A := 10911744) (total := (-183628696688)) (delta := (-720369243)) cert10911744.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert10977280 : PLift (At 10977280 (-185067534852)) :=
  ⟨advanceBlock (A := 10944512) (total := (-184349065931)) (delta := (-718468921)) cert10944512.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11010048 : PLift (At 11010048 (-185782425785)) :=
  ⟨advanceBlock (A := 10977280) (total := (-185067534852)) (delta := (-714890933)) cert10977280.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11042816 : PLift (At 11042816 (-186496814160)) :=
  ⟨advanceBlock (A := 11010048) (total := (-185782425785)) (delta := (-714388375)) cert11010048.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11075584 : PLift (At 11075584 (-187208141630)) :=
  ⟨advanceBlock (A := 11042816) (total := (-186496814160)) (delta := (-711327470)) cert11042816.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11108352 : PLift (At 11108352 (-187917275495)) :=
  ⟨advanceBlock (A := 11075584) (total := (-187208141630)) (delta := (-709133865)) cert11075584.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11141120 : PLift (At 11141120 (-188626581392)) :=
  ⟨advanceBlock (A := 11108352) (total := (-187917275495)) (delta := (-709305897)) cert11108352.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11173888 : PLift (At 11173888 (-189332310641)) :=
  ⟨advanceBlock (A := 11141120) (total := (-188626581392)) (delta := (-705729249)) cert11141120.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11206656 : PLift (At 11206656 (-190038474578)) :=
  ⟨advanceBlock (A := 11173888) (total := (-189332310641)) (delta := (-706163937)) cert11173888.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11239424 : PLift (At 11239424 (-190741620766)) :=
  ⟨advanceBlock (A := 11206656) (total := (-190038474578)) (delta := (-703146188)) cert11206656.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11272192 : PLift (At 11272192 (-191443411414)) :=
  ⟨advanceBlock (A := 11239424) (total := (-190741620766)) (delta := (-701790648)) cert11239424.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11304960 : PLift (At 11304960 (-192144548847)) :=
  ⟨advanceBlock (A := 11272192) (total := (-191443411414)) (delta := (-701137433)) cert11272192.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11337728 : PLift (At 11337728 (-192842453723)) :=
  ⟨advanceBlock (A := 11304960) (total := (-192144548847)) (delta := (-697904876)) cert11304960.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11370496 : PLift (At 11370496 (-193540440444)) :=
  ⟨advanceBlock (A := 11337728) (total := (-192842453723)) (delta := (-697986721)) cert11337728.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11403264 : PLift (At 11403264 (-194235764172)) :=
  ⟨advanceBlock (A := 11370496) (total := (-193540440444)) (delta := (-695323728)) cert11370496.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11436032 : PLift (At 11436032 (-194929627450)) :=
  ⟨advanceBlock (A := 11403264) (total := (-194235764172)) (delta := (-693863278)) cert11403264.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11468800 : PLift (At 11468800 (-195622416381)) :=
  ⟨advanceBlock (A := 11436032) (total := (-194929627450)) (delta := (-692788931)) cert11436032.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11501568 : PLift (At 11501568 (-196312890308)) :=
  ⟨advanceBlock (A := 11468800) (total := (-195622416381)) (delta := (-690473927)) cert11468800.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11534336 : PLift (At 11534336 (-197001758126)) :=
  ⟨advanceBlock (A := 11501568) (total := (-196312890308)) (delta := (-688867818)) cert11501568.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11567104 : PLift (At 11567104 (-197687728462)) :=
  ⟨advanceBlock (A := 11534336) (total := (-197001758126)) (delta := (-685970336)) cert11534336.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11599872 : PLift (At 11599872 (-198373251173)) :=
  ⟨advanceBlock (A := 11567104) (total := (-197687728462)) (delta := (-685522711)) cert11567104.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11632640 : PLift (At 11632640 (-199058442463)) :=
  ⟨advanceBlock (A := 11599872) (total := (-198373251173)) (delta := (-685191290)) cert11599872.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11665408 : PLift (At 11665408 (-199740993115)) :=
  ⟨advanceBlock (A := 11632640) (total := (-199058442463)) (delta := (-682550652)) cert11632640.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11698176 : PLift (At 11698176 (-200420317142)) :=
  ⟨advanceBlock (A := 11665408) (total := (-199740993115)) (delta := (-679324027)) cert11665408.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11730944 : PLift (At 11730944 (-201099853948)) :=
  ⟨advanceBlock (A := 11698176) (total := (-200420317142)) (delta := (-679536806)) cert11698176.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11763712 : PLift (At 11763712 (-201778296549)) :=
  ⟨advanceBlock (A := 11730944) (total := (-201099853948)) (delta := (-678442601)) cert11730944.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11796480 : PLift (At 11796480 (-202453201793)) :=
  ⟨advanceBlock (A := 11763712) (total := (-201778296549)) (delta := (-674905244)) cert11763712.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11829248 : PLift (At 11829248 (-203129612042)) :=
  ⟨advanceBlock (A := 11796480) (total := (-202453201793)) (delta := (-676410249)) cert11796480.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11862016 : PLift (At 11862016 (-203802713322)) :=
  ⟨advanceBlock (A := 11829248) (total := (-203129612042)) (delta := (-673101280)) cert11829248.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11894784 : PLift (At 11894784 (-204473478135)) :=
  ⟨advanceBlock (A := 11862016) (total := (-203802713322)) (delta := (-670764813)) cert11862016.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11927552 : PLift (At 11927552 (-205143171237)) :=
  ⟨advanceBlock (A := 11894784) (total := (-204473478135)) (delta := (-669693102)) cert11894784.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11960320 : PLift (At 11960320 (-205813580662)) :=
  ⟨advanceBlock (A := 11927552) (total := (-205143171237)) (delta := (-670409425)) cert11927552.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert11993088 : PLift (At 11993088 (-206480047663)) :=
  ⟨advanceBlock (A := 11960320) (total := (-205813580662)) (delta := (-666467001)) cert11960320.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12025856 : PLift (At 12025856 (-207146345191)) :=
  ⟨advanceBlock (A := 11993088) (total := (-206480047663)) (delta := (-666297528)) cert11993088.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12058624 : PLift (At 12058624 (-207809177716)) :=
  ⟨advanceBlock (A := 12025856) (total := (-207146345191)) (delta := (-662832525)) cert12025856.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12091392 : PLift (At 12091392 (-208473465974)) :=
  ⟨advanceBlock (A := 12058624) (total := (-207809177716)) (delta := (-664288258)) cert12058624.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12124160 : PLift (At 12124160 (-209133755027)) :=
  ⟨advanceBlock (A := 12091392) (total := (-208473465974)) (delta := (-660289053)) cert12091392.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12156928 : PLift (At 12156928 (-209793045145)) :=
  ⟨advanceBlock (A := 12124160) (total := (-209133755027)) (delta := (-659290118)) cert12124160.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12189696 : PLift (At 12189696 (-210451752949)) :=
  ⟨advanceBlock (A := 12156928) (total := (-209793045145)) (delta := (-658707804)) cert12156928.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12222464 : PLift (At 12222464 (-211108107255)) :=
  ⟨advanceBlock (A := 12189696) (total := (-210451752949)) (delta := (-656354306)) cert12189696.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12255232 : PLift (At 12255232 (-211763106550)) :=
  ⟨advanceBlock (A := 12222464) (total := (-211108107255)) (delta := (-654999295)) cert12222464.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12288000 : PLift (At 12288000 (-212416222187)) :=
  ⟨advanceBlock (A := 12255232) (total := (-211763106550)) (delta := (-653115637)) cert12255232.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12320768 : PLift (At 12320768 (-213067592932)) :=
  ⟨advanceBlock (A := 12288000) (total := (-212416222187)) (delta := (-651370745)) cert12288000.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12353536 : PLift (At 12353536 (-213718843062)) :=
  ⟨advanceBlock (A := 12320768) (total := (-213067592932)) (delta := (-651250130)) cert12320768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12386304 : PLift (At 12386304 (-214368679382)) :=
  ⟨advanceBlock (A := 12353536) (total := (-213718843062)) (delta := (-649836320)) cert12353536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12419072 : PLift (At 12419072 (-215015789260)) :=
  ⟨advanceBlock (A := 12386304) (total := (-214368679382)) (delta := (-647109878)) cert12386304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12451840 : PLift (At 12451840 (-215663572455)) :=
  ⟨advanceBlock (A := 12419072) (total := (-215015789260)) (delta := (-647783195)) cert12419072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12484608 : PLift (At 12484608 (-216306613097)) :=
  ⟨advanceBlock (A := 12451840) (total := (-215663572455)) (delta := (-643040642)) cert12451840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12517376 : PLift (At 12517376 (-216950297871)) :=
  ⟨advanceBlock (A := 12484608) (total := (-216306613097)) (delta := (-643684774)) cert12484608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12550144 : PLift (At 12550144 (-217592034804)) :=
  ⟨advanceBlock (A := 12517376) (total := (-216950297871)) (delta := (-641736933)) cert12517376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12582912 : PLift (At 12582912 (-218232309790)) :=
  ⟨advanceBlock (A := 12550144) (total := (-217592034804)) (delta := (-640274986)) cert12550144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12615680 : PLift (At 12615680 (-218871261358)) :=
  ⟨advanceBlock (A := 12582912) (total := (-218232309790)) (delta := (-638951568)) cert12582912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12648448 : PLift (At 12648448 (-219507907726)) :=
  ⟨advanceBlock (A := 12615680) (total := (-218871261358)) (delta := (-636646368)) cert12615680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12681216 : PLift (At 12681216 (-220144711830)) :=
  ⟨advanceBlock (A := 12648448) (total := (-219507907726)) (delta := (-636804104)) cert12648448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12713984 : PLift (At 12713984 (-220778636975)) :=
  ⟨advanceBlock (A := 12681216) (total := (-220144711830)) (delta := (-633925145)) cert12681216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12746752 : PLift (At 12746752 (-221412690185)) :=
  ⟨advanceBlock (A := 12713984) (total := (-220778636975)) (delta := (-634053210)) cert12713984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12779520 : PLift (At 12779520 (-222045554553)) :=
  ⟨advanceBlock (A := 12746752) (total := (-221412690185)) (delta := (-632864368)) cert12746752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12812288 : PLift (At 12812288 (-222677080595)) :=
  ⟨advanceBlock (A := 12779520) (total := (-222045554553)) (delta := (-631526042)) cert12779520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12845056 : PLift (At 12845056 (-223307050140)) :=
  ⟨advanceBlock (A := 12812288) (total := (-222677080595)) (delta := (-629969545)) cert12812288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12877824 : PLift (At 12877824 (-223934125392)) :=
  ⟨advanceBlock (A := 12845056) (total := (-223307050140)) (delta := (-627075252)) cert12845056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12910592 : PLift (At 12910592 (-224562176446)) :=
  ⟨advanceBlock (A := 12877824) (total := (-223934125392)) (delta := (-628051054)) cert12877824.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12943360 : PLift (At 12943360 (-225188672969)) :=
  ⟨advanceBlock (A := 12910592) (total := (-224562176446)) (delta := (-626496523)) cert12910592.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert12976128 : PLift (At 12976128 (-225813405811)) :=
  ⟨advanceBlock (A := 12943360) (total := (-225188672969)) (delta := (-624732842)) cert12943360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13008896 : PLift (At 13008896 (-226436376302)) :=
  ⟨advanceBlock (A := 12976128) (total := (-225813405811)) (delta := (-622970491)) cert12976128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13041664 : PLift (At 13041664 (-227057735070)) :=
  ⟨advanceBlock (A := 13008896) (total := (-226436376302)) (delta := (-621358768)) cert13008896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13074432 : PLift (At 13074432 (-227678449337)) :=
  ⟨advanceBlock (A := 13041664) (total := (-227057735070)) (delta := (-620714267)) cert13041664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13107200 : PLift (At 13107200 (-228298397373)) :=
  ⟨advanceBlock (A := 13074432) (total := (-227678449337)) (delta := (-619948036)) cert13074432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13139968 : PLift (At 13139968 (-228915860150)) :=
  ⟨advanceBlock (A := 13107200) (total := (-228298397373)) (delta := (-617462777)) cert13107200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13172736 : PLift (At 13172736 (-229532543287)) :=
  ⟨advanceBlock (A := 13139968) (total := (-228915860150)) (delta := (-616683137)) cert13139968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13205504 : PLift (At 13205504 (-230148380958)) :=
  ⟨advanceBlock (A := 13172736) (total := (-229532543287)) (delta := (-615837671)) cert13172736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13238272 : PLift (At 13238272 (-230763539103)) :=
  ⟨advanceBlock (A := 13205504) (total := (-230148380958)) (delta := (-615158145)) cert13205504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13271040 : PLift (At 13271040 (-231376436944)) :=
  ⟨advanceBlock (A := 13238272) (total := (-230763539103)) (delta := (-612897841)) cert13238272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13303808 : PLift (At 13303808 (-231987764383)) :=
  ⟨advanceBlock (A := 13271040) (total := (-231376436944)) (delta := (-611327439)) cert13271040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13336576 : PLift (At 13336576 (-232597827514)) :=
  ⟨advanceBlock (A := 13303808) (total := (-231987764383)) (delta := (-610063131)) cert13303808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13369344 : PLift (At 13369344 (-233206418521)) :=
  ⟨advanceBlock (A := 13336576) (total := (-232597827514)) (delta := (-608591007)) cert13336576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13402112 : PLift (At 13402112 (-233813906639)) :=
  ⟨advanceBlock (A := 13369344) (total := (-233206418521)) (delta := (-607488118)) cert13369344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13434880 : PLift (At 13434880 (-234420247521)) :=
  ⟨advanceBlock (A := 13402112) (total := (-233813906639)) (delta := (-606340882)) cert13402112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13467648 : PLift (At 13467648 (-235026529099)) :=
  ⟨advanceBlock (A := 13434880) (total := (-234420247521)) (delta := (-606281578)) cert13434880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13500416 : PLift (At 13500416 (-235629981671)) :=
  ⟨advanceBlock (A := 13467648) (total := (-235026529099)) (delta := (-603452572)) cert13467648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13533184 : PLift (At 13533184 (-236233625516)) :=
  ⟨advanceBlock (A := 13500416) (total := (-235629981671)) (delta := (-603643845)) cert13500416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13565952 : PLift (At 13565952 (-236834858705)) :=
  ⟨advanceBlock (A := 13533184) (total := (-236233625516)) (delta := (-601233189)) cert13533184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13598720 : PLift (At 13598720 (-237434446484)) :=
  ⟨advanceBlock (A := 13565952) (total := (-236834858705)) (delta := (-599587779)) cert13565952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13631488 : PLift (At 13631488 (-238032831212)) :=
  ⟨advanceBlock (A := 13598720) (total := (-237434446484)) (delta := (-598384728)) cert13598720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13664256 : PLift (At 13664256 (-238631300136)) :=
  ⟨advanceBlock (A := 13631488) (total := (-238032831212)) (delta := (-598468924)) cert13631488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13697024 : PLift (At 13697024 (-239227309728)) :=
  ⟨advanceBlock (A := 13664256) (total := (-238631300136)) (delta := (-596009592)) cert13664256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13729792 : PLift (At 13729792 (-239823360764)) :=
  ⟨advanceBlock (A := 13697024) (total := (-239227309728)) (delta := (-596051036)) cert13697024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13762560 : PLift (At 13762560 (-240417916872)) :=
  ⟨advanceBlock (A := 13729792) (total := (-239823360764)) (delta := (-594556108)) cert13729792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13795328 : PLift (At 13795328 (-241010982735)) :=
  ⟨advanceBlock (A := 13762560) (total := (-240417916872)) (delta := (-593065863)) cert13762560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13828096 : PLift (At 13828096 (-241602680006)) :=
  ⟨advanceBlock (A := 13795328) (total := (-241010982735)) (delta := (-591697271)) cert13795328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13860864 : PLift (At 13860864 (-242193338656)) :=
  ⟨advanceBlock (A := 13828096) (total := (-241602680006)) (delta := (-590658650)) cert13828096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13893632 : PLift (At 13893632 (-242783670893)) :=
  ⟨advanceBlock (A := 13860864) (total := (-242193338656)) (delta := (-590332237)) cert13860864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13926400 : PLift (At 13926400 (-243372032199)) :=
  ⟨advanceBlock (A := 13893632) (total := (-242783670893)) (delta := (-588361306)) cert13893632.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13959168 : PLift (At 13959168 (-243959471987)) :=
  ⟨advanceBlock (A := 13926400) (total := (-243372032199)) (delta := (-587439788)) cert13926400.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert13991936 : PLift (At 13991936 (-244546322773)) :=
  ⟨advanceBlock (A := 13959168) (total := (-243959471987)) (delta := (-586850786)) cert13959168.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14024704 : PLift (At 14024704 (-245130813228)) :=
  ⟨advanceBlock (A := 13991936) (total := (-244546322773)) (delta := (-584490455)) cert13991936.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14057472 : PLift (At 14057472 (-245713700181)) :=
  ⟨advanceBlock (A := 14024704) (total := (-245130813228)) (delta := (-582886953)) cert14024704.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14090240 : PLift (At 14090240 (-246295998109)) :=
  ⟨advanceBlock (A := 14057472) (total := (-245713700181)) (delta := (-582297928)) cert14057472.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14123008 : PLift (At 14123008 (-246878708253)) :=
  ⟨advanceBlock (A := 14090240) (total := (-246295998109)) (delta := (-582710144)) cert14090240.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14155776 : PLift (At 14155776 (-247458984736)) :=
  ⟨advanceBlock (A := 14123008) (total := (-246878708253)) (delta := (-580276483)) cert14123008.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14188544 : PLift (At 14188544 (-248038324743)) :=
  ⟨advanceBlock (A := 14155776) (total := (-247458984736)) (delta := (-579340007)) cert14155776.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14221312 : PLift (At 14221312 (-248617091273)) :=
  ⟨advanceBlock (A := 14188544) (total := (-248038324743)) (delta := (-578766530)) cert14188544.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14254080 : PLift (At 14254080 (-249194095176)) :=
  ⟨advanceBlock (A := 14221312) (total := (-248617091273)) (delta := (-577003903)) cert14221312.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14286848 : PLift (At 14286848 (-249769570767)) :=
  ⟨advanceBlock (A := 14254080) (total := (-249194095176)) (delta := (-575475591)) cert14254080.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14319616 : PLift (At 14319616 (-250344306135)) :=
  ⟨advanceBlock (A := 14286848) (total := (-249769570767)) (delta := (-574735368)) cert14286848.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14352384 : PLift (At 14352384 (-250916522372)) :=
  ⟨advanceBlock (A := 14319616) (total := (-250344306135)) (delta := (-572216237)) cert14319616.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14385152 : PLift (At 14385152 (-251489474135)) :=
  ⟨advanceBlock (A := 14352384) (total := (-250916522372)) (delta := (-572951763)) cert14352384.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14417920 : PLift (At 14417920 (-252059998375)) :=
  ⟨advanceBlock (A := 14385152) (total := (-251489474135)) (delta := (-570524240)) cert14385152.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14450688 : PLift (At 14450688 (-252630958830)) :=
  ⟨advanceBlock (A := 14417920) (total := (-252059998375)) (delta := (-570960455)) cert14417920.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14483456 : PLift (At 14483456 (-253198531606)) :=
  ⟨advanceBlock (A := 14450688) (total := (-252630958830)) (delta := (-567572776)) cert14450688.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14516224 : PLift (At 14516224 (-253765829924)) :=
  ⟨advanceBlock (A := 14483456) (total := (-253198531606)) (delta := (-567298318)) cert14483456.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14548992 : PLift (At 14548992 (-254332905758)) :=
  ⟨advanceBlock (A := 14516224) (total := (-253765829924)) (delta := (-567075834)) cert14516224.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14581760 : PLift (At 14581760 (-254898636710)) :=
  ⟨advanceBlock (A := 14548992) (total := (-254332905758)) (delta := (-565730952)) cert14548992.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14614528 : PLift (At 14614528 (-255462218679)) :=
  ⟨advanceBlock (A := 14581760) (total := (-254898636710)) (delta := (-563581969)) cert14581760.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14647296 : PLift (At 14647296 (-256026253189)) :=
  ⟨advanceBlock (A := 14614528) (total := (-255462218679)) (delta := (-564034510)) cert14614528.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14680064 : PLift (At 14680064 (-256588785624)) :=
  ⟨advanceBlock (A := 14647296) (total := (-256026253189)) (delta := (-562532435)) cert14647296.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14712832 : PLift (At 14712832 (-257149653479)) :=
  ⟨advanceBlock (A := 14680064) (total := (-256588785624)) (delta := (-560867855)) cert14680064.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14745600 : PLift (At 14745600 (-257710034000)) :=
  ⟨advanceBlock (A := 14712832) (total := (-257149653479)) (delta := (-560380521)) cert14712832.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14778368 : PLift (At 14778368 (-258269112700)) :=
  ⟨advanceBlock (A := 14745600) (total := (-257710034000)) (delta := (-559078700)) cert14745600.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14811136 : PLift (At 14811136 (-258828235499)) :=
  ⟨advanceBlock (A := 14778368) (total := (-258269112700)) (delta := (-559122799)) cert14778368.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14843904 : PLift (At 14843904 (-259385700429)) :=
  ⟨advanceBlock (A := 14811136) (total := (-258828235499)) (delta := (-557464930)) cert14811136.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14876672 : PLift (At 14876672 (-259941162807)) :=
  ⟨advanceBlock (A := 14843904) (total := (-259385700429)) (delta := (-555462378)) cert14843904.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14909440 : PLift (At 14909440 (-260494935192)) :=
  ⟨advanceBlock (A := 14876672) (total := (-259941162807)) (delta := (-553772385)) cert14876672.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14942208 : PLift (At 14942208 (-261050786462)) :=
  ⟨advanceBlock (A := 14909440) (total := (-260494935192)) (delta := (-555851270)) cert14909440.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert14974976 : PLift (At 14974976 (-261604695319)) :=
  ⟨advanceBlock (A := 14942208) (total := (-261050786462)) (delta := (-553908857)) cert14942208.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15007744 : PLift (At 15007744 (-262157708435)) :=
  ⟨advanceBlock (A := 14974976) (total := (-261604695319)) (delta := (-553013116)) cert14974976.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15040512 : PLift (At 15040512 (-262708228200)) :=
  ⟨advanceBlock (A := 15007744) (total := (-262157708435)) (delta := (-550519765)) cert15007744.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15073280 : PLift (At 15073280 (-263259022061)) :=
  ⟨advanceBlock (A := 15040512) (total := (-262708228200)) (delta := (-550793861)) cert15040512.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15106048 : PLift (At 15106048 (-263807851987)) :=
  ⟨advanceBlock (A := 15073280) (total := (-263259022061)) (delta := (-548829926)) cert15073280.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15138816 : PLift (At 15138816 (-264356929183)) :=
  ⟨advanceBlock (A := 15106048) (total := (-263807851987)) (delta := (-549077196)) cert15106048.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15171584 : PLift (At 15171584 (-264904316097)) :=
  ⟨advanceBlock (A := 15138816) (total := (-264356929183)) (delta := (-547386914)) cert15138816.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15204352 : PLift (At 15204352 (-265450638935)) :=
  ⟨advanceBlock (A := 15171584) (total := (-264904316097)) (delta := (-546322838)) cert15171584.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15237120 : PLift (At 15237120 (-265995237401)) :=
  ⟨advanceBlock (A := 15204352) (total := (-265450638935)) (delta := (-544598466)) cert15204352.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15269888 : PLift (At 15269888 (-266539545307)) :=
  ⟨advanceBlock (A := 15237120) (total := (-265995237401)) (delta := (-544307906)) cert15237120.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15302656 : PLift (At 15302656 (-267082993085)) :=
  ⟨advanceBlock (A := 15269888) (total := (-266539545307)) (delta := (-543447778)) cert15269888.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15335424 : PLift (At 15335424 (-267626389908)) :=
  ⟨advanceBlock (A := 15302656) (total := (-267082993085)) (delta := (-543396823)) cert15302656.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15368192 : PLift (At 15368192 (-268167743616)) :=
  ⟨advanceBlock (A := 15335424) (total := (-267626389908)) (delta := (-541353708)) cert15335424.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15400960 : PLift (At 15400960 (-268707233644)) :=
  ⟨advanceBlock (A := 15368192) (total := (-268167743616)) (delta := (-539490028)) cert15368192.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15433728 : PLift (At 15433728 (-269246036145)) :=
  ⟨advanceBlock (A := 15400960) (total := (-268707233644)) (delta := (-538802501)) cert15400960.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15466496 : PLift (At 15466496 (-269783990554)) :=
  ⟨advanceBlock (A := 15433728) (total := (-269246036145)) (delta := (-537954409)) cert15433728.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15499264 : PLift (At 15499264 (-270321348175)) :=
  ⟨advanceBlock (A := 15466496) (total := (-269783990554)) (delta := (-537357621)) cert15466496.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15532032 : PLift (At 15532032 (-270856449263)) :=
  ⟨advanceBlock (A := 15499264) (total := (-270321348175)) (delta := (-535101088)) cert15499264.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15564800 : PLift (At 15564800 (-271391946544)) :=
  ⟨advanceBlock (A := 15532032) (total := (-270856449263)) (delta := (-535497281)) cert15532032.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15597568 : PLift (At 15597568 (-271925614195)) :=
  ⟨advanceBlock (A := 15564800) (total := (-271391946544)) (delta := (-533667651)) cert15564800.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15630336 : PLift (At 15630336 (-272459362075)) :=
  ⟨advanceBlock (A := 15597568) (total := (-271925614195)) (delta := (-533747880)) cert15597568.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15663104 : PLift (At 15663104 (-272992320624)) :=
  ⟨advanceBlock (A := 15630336) (total := (-272459362075)) (delta := (-532958549)) cert15630336.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15695872 : PLift (At 15695872 (-273524465281)) :=
  ⟨advanceBlock (A := 15663104) (total := (-272992320624)) (delta := (-532144657)) cert15663104.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15728640 : PLift (At 15728640 (-274054785094)) :=
  ⟨advanceBlock (A := 15695872) (total := (-273524465281)) (delta := (-530319813)) cert15695872.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15761408 : PLift (At 15761408 (-274584196987)) :=
  ⟨advanceBlock (A := 15728640) (total := (-274054785094)) (delta := (-529411893)) cert15728640.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15794176 : PLift (At 15794176 (-275113237949)) :=
  ⟨advanceBlock (A := 15761408) (total := (-274584196987)) (delta := (-529040962)) cert15761408.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15826944 : PLift (At 15826944 (-275638981954)) :=
  ⟨advanceBlock (A := 15794176) (total := (-275113237949)) (delta := (-525744005)) cert15794176.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15859712 : PLift (At 15859712 (-276166932107)) :=
  ⟨advanceBlock (A := 15826944) (total := (-275638981954)) (delta := (-527950153)) cert15826944.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15892480 : PLift (At 15892480 (-276692774184)) :=
  ⟨advanceBlock (A := 15859712) (total := (-276166932107)) (delta := (-525842077)) cert15859712.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15925248 : PLift (At 15925248 (-277218638509)) :=
  ⟨advanceBlock (A := 15892480) (total := (-276692774184)) (delta := (-525864325)) cert15892480.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15958016 : PLift (At 15958016 (-277742067372)) :=
  ⟨advanceBlock (A := 15925248) (total := (-277218638509)) (delta := (-523428863)) cert15925248.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert15990784 : PLift (At 15990784 (-278265075295)) :=
  ⟨advanceBlock (A := 15958016) (total := (-277742067372)) (delta := (-523007923)) cert15958016.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16023552 : PLift (At 16023552 (-278787381149)) :=
  ⟨advanceBlock (A := 15990784) (total := (-278265075295)) (delta := (-522305854)) cert15990784.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16056320 : PLift (At 16056320 (-279309256496)) :=
  ⟨advanceBlock (A := 16023552) (total := (-278787381149)) (delta := (-521875347)) cert16023552.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16089088 : PLift (At 16089088 (-279828807135)) :=
  ⟨advanceBlock (A := 16056320) (total := (-279309256496)) (delta := (-519550639)) cert16056320.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16121856 : PLift (At 16121856 (-280348562338)) :=
  ⟨advanceBlock (A := 16089088) (total := (-279828807135)) (delta := (-519755203)) cert16089088.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16154624 : PLift (At 16154624 (-280866478179)) :=
  ⟨advanceBlock (A := 16121856) (total := (-280348562338)) (delta := (-517915841)) cert16121856.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16187392 : PLift (At 16187392 (-281383990677)) :=
  ⟨advanceBlock (A := 16154624) (total := (-280866478179)) (delta := (-517512498)) cert16154624.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16220160 : PLift (At 16220160 (-281899667768)) :=
  ⟨advanceBlock (A := 16187392) (total := (-281383990677)) (delta := (-515677091)) cert16187392.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16252928 : PLift (At 16252928 (-282416299053)) :=
  ⟨advanceBlock (A := 16220160) (total := (-281899667768)) (delta := (-516631285)) cert16220160.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16285696 : PLift (At 16285696 (-282931153242)) :=
  ⟨advanceBlock (A := 16252928) (total := (-282416299053)) (delta := (-514854189)) cert16252928.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16318464 : PLift (At 16318464 (-283444515264)) :=
  ⟨advanceBlock (A := 16285696) (total := (-282931153242)) (delta := (-513362022)) cert16285696.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16351232 : PLift (At 16351232 (-283957068742)) :=
  ⟨advanceBlock (A := 16318464) (total := (-283444515264)) (delta := (-512553478)) cert16318464.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16384000 : PLift (At 16384000 (-284469488483)) :=
  ⟨advanceBlock (A := 16351232) (total := (-283957068742)) (delta := (-512419741)) cert16351232.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16416768 : PLift (At 16416768 (-284980700132)) :=
  ⟨advanceBlock (A := 16384000) (total := (-284469488483)) (delta := (-511211649)) cert16384000.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16449536 : PLift (At 16449536 (-285491078642)) :=
  ⟨advanceBlock (A := 16416768) (total := (-284980700132)) (delta := (-510378510)) cert16416768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16482304 : PLift (At 16482304 (-286001476553)) :=
  ⟨advanceBlock (A := 16449536) (total := (-285491078642)) (delta := (-510397911)) cert16449536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16515072 : PLift (At 16515072 (-286509544503)) :=
  ⟨advanceBlock (A := 16482304) (total := (-286001476553)) (delta := (-508067950)) cert16482304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16547840 : PLift (At 16547840 (-287017026727)) :=
  ⟨advanceBlock (A := 16515072) (total := (-286509544503)) (delta := (-507482224)) cert16515072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16580608 : PLift (At 16580608 (-287524327217)) :=
  ⟨advanceBlock (A := 16547840) (total := (-287017026727)) (delta := (-507300490)) cert16547840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16613376 : PLift (At 16613376 (-288029603441)) :=
  ⟨advanceBlock (A := 16580608) (total := (-287524327217)) (delta := (-505276224)) cert16580608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16646144 : PLift (At 16646144 (-288535522198)) :=
  ⟨advanceBlock (A := 16613376) (total := (-288029603441)) (delta := (-505918757)) cert16613376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16678912 : PLift (At 16678912 (-289040045032)) :=
  ⟨advanceBlock (A := 16646144) (total := (-288535522198)) (delta := (-504522834)) cert16646144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16711680 : PLift (At 16711680 (-289543695676)) :=
  ⟨advanceBlock (A := 16678912) (total := (-289040045032)) (delta := (-503650644)) cert16678912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16744448 : PLift (At 16744448 (-290046306330)) :=
  ⟨advanceBlock (A := 16711680) (total := (-289543695676)) (delta := (-502610654)) cert16711680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16777216 : PLift (At 16777216 (-290546948879)) :=
  ⟨advanceBlock (A := 16744448) (total := (-290046306330)) (delta := (-500642549)) cert16744448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16809984 : PLift (At 16809984 (-291048127953)) :=
  ⟨advanceBlock (A := 16777216) (total := (-290546948879)) (delta := (-501179074)) cert16777216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16842752 : PLift (At 16842752 (-291547305608)) :=
  ⟨advanceBlock (A := 16809984) (total := (-291048127953)) (delta := (-499177655)) cert16809984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16875520 : PLift (At 16875520 (-292046527804)) :=
  ⟨advanceBlock (A := 16842752) (total := (-291547305608)) (delta := (-499222196)) cert16842752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16908288 : PLift (At 16908288 (-292545720390)) :=
  ⟨advanceBlock (A := 16875520) (total := (-292046527804)) (delta := (-499192586)) cert16875520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16941056 : PLift (At 16941056 (-293042744173)) :=
  ⟨advanceBlock (A := 16908288) (total := (-292545720390)) (delta := (-497023783)) cert16908288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert16973824 : PLift (At 16973824 (-293539260607)) :=
  ⟨advanceBlock (A := 16941056) (total := (-293042744173)) (delta := (-496516434)) cert16941056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17006592 : PLift (At 17006592 (-294034237148)) :=
  ⟨advanceBlock (A := 16973824) (total := (-293539260607)) (delta := (-494976541)) cert16973824.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17039360 : PLift (At 17039360 (-294528872780)) :=
  ⟨advanceBlock (A := 17006592) (total := (-294034237148)) (delta := (-494635632)) cert17006592.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17072128 : PLift (At 17072128 (-295022325223)) :=
  ⟨advanceBlock (A := 17039360) (total := (-294528872780)) (delta := (-493452443)) cert17039360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17104896 : PLift (At 17104896 (-295514807183)) :=
  ⟨advanceBlock (A := 17072128) (total := (-295022325223)) (delta := (-492481960)) cert17072128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17137664 : PLift (At 17137664 (-296006302022)) :=
  ⟨advanceBlock (A := 17104896) (total := (-295514807183)) (delta := (-491494839)) cert17104896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17170432 : PLift (At 17170432 (-296498164538)) :=
  ⟨advanceBlock (A := 17137664) (total := (-296006302022)) (delta := (-491862516)) cert17137664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17203200 : PLift (At 17203200 (-296987666481)) :=
  ⟨advanceBlock (A := 17170432) (total := (-296498164538)) (delta := (-489501943)) cert17170432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17235968 : PLift (At 17235968 (-297477481239)) :=
  ⟨advanceBlock (A := 17203200) (total := (-296987666481)) (delta := (-489814758)) cert17203200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17268736 : PLift (At 17268736 (-297966989132)) :=
  ⟨advanceBlock (A := 17235968) (total := (-297477481239)) (delta := (-489507893)) cert17235968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17301504 : PLift (At 17301504 (-298454773525)) :=
  ⟨advanceBlock (A := 17268736) (total := (-297966989132)) (delta := (-487784393)) cert17268736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17334272 : PLift (At 17334272 (-298942532410)) :=
  ⟨advanceBlock (A := 17301504) (total := (-298454773525)) (delta := (-487758885)) cert17301504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17367040 : PLift (At 17367040 (-299428289938)) :=
  ⟨advanceBlock (A := 17334272) (total := (-298942532410)) (delta := (-485757528)) cert17334272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17399808 : PLift (At 17399808 (-299914032239)) :=
  ⟨advanceBlock (A := 17367040) (total := (-299428289938)) (delta := (-485742301)) cert17367040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17432576 : PLift (At 17432576 (-300398383189)) :=
  ⟨advanceBlock (A := 17399808) (total := (-299914032239)) (delta := (-484350950)) cert17399808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17465344 : PLift (At 17465344 (-300883229521)) :=
  ⟨advanceBlock (A := 17432576) (total := (-300398383189)) (delta := (-484846332)) cert17432576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17498112 : PLift (At 17498112 (-301367230361)) :=
  ⟨advanceBlock (A := 17465344) (total := (-300883229521)) (delta := (-484000840)) cert17465344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17530880 : PLift (At 17530880 (-301849880466)) :=
  ⟨advanceBlock (A := 17498112) (total := (-301367230361)) (delta := (-482650105)) cert17498112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17563648 : PLift (At 17563648 (-302330329443)) :=
  ⟨advanceBlock (A := 17530880) (total := (-301849880466)) (delta := (-480448977)) cert17530880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17596416 : PLift (At 17596416 (-302810703077)) :=
  ⟨advanceBlock (A := 17563648) (total := (-302330329443)) (delta := (-480373634)) cert17563648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17629184 : PLift (At 17629184 (-303291462014)) :=
  ⟨advanceBlock (A := 17596416) (total := (-302810703077)) (delta := (-480758937)) cert17596416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17661952 : PLift (At 17661952 (-303771130499)) :=
  ⟨advanceBlock (A := 17629184) (total := (-303291462014)) (delta := (-479668485)) cert17629184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17694720 : PLift (At 17694720 (-304248889220)) :=
  ⟨advanceBlock (A := 17661952) (total := (-303771130499)) (delta := (-477758721)) cert17661952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17727488 : PLift (At 17727488 (-304727313090)) :=
  ⟨advanceBlock (A := 17694720) (total := (-304248889220)) (delta := (-478423870)) cert17694720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17760256 : PLift (At 17760256 (-305204154794)) :=
  ⟨advanceBlock (A := 17727488) (total := (-304727313090)) (delta := (-476841704)) cert17727488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17793024 : PLift (At 17793024 (-305679682623)) :=
  ⟨advanceBlock (A := 17760256) (total := (-305204154794)) (delta := (-475527829)) cert17760256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17825792 : PLift (At 17825792 (-306155844346)) :=
  ⟨advanceBlock (A := 17793024) (total := (-305679682623)) (delta := (-476161723)) cert17793024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17858560 : PLift (At 17858560 (-306629227663)) :=
  ⟨advanceBlock (A := 17825792) (total := (-306155844346)) (delta := (-473383317)) cert17825792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17891328 : PLift (At 17891328 (-307103918051)) :=
  ⟨advanceBlock (A := 17858560) (total := (-306629227663)) (delta := (-474690388)) cert17858560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17924096 : PLift (At 17924096 (-307577472002)) :=
  ⟨advanceBlock (A := 17891328) (total := (-307103918051)) (delta := (-473553951)) cert17891328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17956864 : PLift (At 17956864 (-308050043129)) :=
  ⟨advanceBlock (A := 17924096) (total := (-307577472002)) (delta := (-472571127)) cert17924096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert17989632 : PLift (At 17989632 (-308520869950)) :=
  ⟨advanceBlock (A := 17956864) (total := (-308050043129)) (delta := (-470826821)) cert17956864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18022400 : PLift (At 18022400 (-308991771405)) :=
  ⟨advanceBlock (A := 17989632) (total := (-308520869950)) (delta := (-470901455)) cert17989632.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18055168 : PLift (At 18055168 (-309461487816)) :=
  ⟨advanceBlock (A := 18022400) (total := (-308991771405)) (delta := (-469716411)) cert18022400.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18087936 : PLift (At 18087936 (-309930594145)) :=
  ⟨advanceBlock (A := 18055168) (total := (-309461487816)) (delta := (-469106329)) cert18055168.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18120704 : PLift (At 18120704 (-310399355468)) :=
  ⟨advanceBlock (A := 18087936) (total := (-309930594145)) (delta := (-468761323)) cert18087936.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18153472 : PLift (At 18153472 (-310868051886)) :=
  ⟨advanceBlock (A := 18120704) (total := (-310399355468)) (delta := (-468696418)) cert18120704.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18186240 : PLift (At 18186240 (-311335384543)) :=
  ⟨advanceBlock (A := 18153472) (total := (-310868051886)) (delta := (-467332657)) cert18153472.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18219008 : PLift (At 18219008 (-311800996686)) :=
  ⟨advanceBlock (A := 18186240) (total := (-311335384543)) (delta := (-465612143)) cert18186240.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18251776 : PLift (At 18251776 (-312266744881)) :=
  ⟨advanceBlock (A := 18219008) (total := (-311800996686)) (delta := (-465748195)) cert18219008.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18284544 : PLift (At 18284544 (-312730570525)) :=
  ⟨advanceBlock (A := 18251776) (total := (-312266744881)) (delta := (-463825644)) cert18251776.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18317312 : PLift (At 18317312 (-313196291383)) :=
  ⟨advanceBlock (A := 18284544) (total := (-312730570525)) (delta := (-465720858)) cert18284544.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18350080 : PLift (At 18350080 (-313658873853)) :=
  ⟨advanceBlock (A := 18317312) (total := (-313196291383)) (delta := (-462582470)) cert18317312.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18382848 : PLift (At 18382848 (-314121619284)) :=
  ⟨advanceBlock (A := 18350080) (total := (-313658873853)) (delta := (-462745431)) cert18350080.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18415616 : PLift (At 18415616 (-314583701615)) :=
  ⟨advanceBlock (A := 18382848) (total := (-314121619284)) (delta := (-462082331)) cert18382848.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18448384 : PLift (At 18448384 (-315043938167)) :=
  ⟨advanceBlock (A := 18415616) (total := (-314583701615)) (delta := (-460236552)) cert18415616.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18481152 : PLift (At 18481152 (-315504715974)) :=
  ⟨advanceBlock (A := 18448384) (total := (-315043938167)) (delta := (-460777807)) cert18448384.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18513920 : PLift (At 18513920 (-315964306855)) :=
  ⟨advanceBlock (A := 18481152) (total := (-315504715974)) (delta := (-459590881)) cert18481152.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18546688 : PLift (At 18546688 (-316424150411)) :=
  ⟨advanceBlock (A := 18513920) (total := (-315964306855)) (delta := (-459843556)) cert18513920.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18579456 : PLift (At 18579456 (-316882778080)) :=
  ⟨advanceBlock (A := 18546688) (total := (-316424150411)) (delta := (-458627669)) cert18546688.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18612224 : PLift (At 18612224 (-317339750608)) :=
  ⟨advanceBlock (A := 18579456) (total := (-316882778080)) (delta := (-456972528)) cert18579456.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18644992 : PLift (At 18644992 (-317796110510)) :=
  ⟨advanceBlock (A := 18612224) (total := (-317339750608)) (delta := (-456359902)) cert18612224.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18677760 : PLift (At 18677760 (-318252313403)) :=
  ⟨advanceBlock (A := 18644992) (total := (-317796110510)) (delta := (-456202893)) cert18644992.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18710528 : PLift (At 18710528 (-318707532150)) :=
  ⟨advanceBlock (A := 18677760) (total := (-318252313403)) (delta := (-455218747)) cert18677760.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18743296 : PLift (At 18743296 (-319163085697)) :=
  ⟨advanceBlock (A := 18710528) (total := (-318707532150)) (delta := (-455553547)) cert18710528.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18776064 : PLift (At 18776064 (-319617177326)) :=
  ⟨advanceBlock (A := 18743296) (total := (-319163085697)) (delta := (-454091629)) cert18743296.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18808832 : PLift (At 18808832 (-320069983365)) :=
  ⟨advanceBlock (A := 18776064) (total := (-319617177326)) (delta := (-452806039)) cert18776064.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18841600 : PLift (At 18841600 (-320522179984)) :=
  ⟨advanceBlock (A := 18808832) (total := (-320069983365)) (delta := (-452196619)) cert18808832.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18874368 : PLift (At 18874368 (-320974728755)) :=
  ⟨advanceBlock (A := 18841600) (total := (-320522179984)) (delta := (-452548771)) cert18841600.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18907136 : PLift (At 18907136 (-321425647842)) :=
  ⟨advanceBlock (A := 18874368) (total := (-320974728755)) (delta := (-450919087)) cert18874368.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18939904 : PLift (At 18939904 (-321875191892)) :=
  ⟨advanceBlock (A := 18907136) (total := (-321425647842)) (delta := (-449544050)) cert18907136.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert18972672 : PLift (At 18972672 (-322325279836)) :=
  ⟨advanceBlock (A := 18939904) (total := (-321875191892)) (delta := (-450087944)) cert18939904.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19005440 : PLift (At 19005440 (-322774440429)) :=
  ⟨advanceBlock (A := 18972672) (total := (-322325279836)) (delta := (-449160593)) cert18972672.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19038208 : PLift (At 19038208 (-323222975240)) :=
  ⟨advanceBlock (A := 19005440) (total := (-322774440429)) (delta := (-448534811)) cert19005440.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19070976 : PLift (At 19070976 (-323670313614)) :=
  ⟨advanceBlock (A := 19038208) (total := (-323222975240)) (delta := (-447338374)) cert19038208.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19103744 : PLift (At 19103744 (-324118745921)) :=
  ⟨advanceBlock (A := 19070976) (total := (-323670313614)) (delta := (-448432307)) cert19070976.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19136512 : PLift (At 19136512 (-324564902834)) :=
  ⟨advanceBlock (A := 19103744) (total := (-324118745921)) (delta := (-446156913)) cert19103744.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19169280 : PLift (At 19169280 (-325011243246)) :=
  ⟨advanceBlock (A := 19136512) (total := (-324564902834)) (delta := (-446340412)) cert19136512.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19202048 : PLift (At 19202048 (-325455661050)) :=
  ⟨advanceBlock (A := 19169280) (total := (-325011243246)) (delta := (-444417804)) cert19169280.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19234816 : PLift (At 19234816 (-325901323593)) :=
  ⟨advanceBlock (A := 19202048) (total := (-325455661050)) (delta := (-445662543)) cert19202048.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19267584 : PLift (At 19267584 (-326345140043)) :=
  ⟨advanceBlock (A := 19234816) (total := (-325901323593)) (delta := (-443816450)) cert19234816.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19300352 : PLift (At 19300352 (-326788308657)) :=
  ⟨advanceBlock (A := 19267584) (total := (-326345140043)) (delta := (-443168614)) cert19267584.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19333120 : PLift (At 19333120 (-327229826599)) :=
  ⟨advanceBlock (A := 19300352) (total := (-326788308657)) (delta := (-441517942)) cert19300352.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19365888 : PLift (At 19365888 (-327672380134)) :=
  ⟨advanceBlock (A := 19333120) (total := (-327229826599)) (delta := (-442553535)) cert19333120.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19398656 : PLift (At 19398656 (-328114105975)) :=
  ⟨advanceBlock (A := 19365888) (total := (-327672380134)) (delta := (-441725841)) cert19365888.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19431424 : PLift (At 19431424 (-328554665979)) :=
  ⟨advanceBlock (A := 19398656) (total := (-328114105975)) (delta := (-440560004)) cert19398656.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19464192 : PLift (At 19464192 (-328994244820)) :=
  ⟨advanceBlock (A := 19431424) (total := (-328554665979)) (delta := (-439578841)) cert19431424.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19496960 : PLift (At 19496960 (-329434295970)) :=
  ⟨advanceBlock (A := 19464192) (total := (-328994244820)) (delta := (-440051150)) cert19464192.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19529728 : PLift (At 19529728 (-329872209616)) :=
  ⟨advanceBlock (A := 19496960) (total := (-329434295970)) (delta := (-437913646)) cert19496960.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19562496 : PLift (At 19562496 (-330310435772)) :=
  ⟨advanceBlock (A := 19529728) (total := (-329872209616)) (delta := (-438226156)) cert19529728.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19595264 : PLift (At 19595264 (-330747031367)) :=
  ⟨advanceBlock (A := 19562496) (total := (-330310435772)) (delta := (-436595595)) cert19562496.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19628032 : PLift (At 19628032 (-331184209215)) :=
  ⟨advanceBlock (A := 19595264) (total := (-330747031367)) (delta := (-437177848)) cert19595264.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19660800 : PLift (At 19660800 (-331620773405)) :=
  ⟨advanceBlock (A := 19628032) (total := (-331184209215)) (delta := (-436564190)) cert19628032.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19693568 : PLift (At 19693568 (-332056265846)) :=
  ⟨advanceBlock (A := 19660800) (total := (-331620773405)) (delta := (-435492441)) cert19660800.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19726336 : PLift (At 19726336 (-332490968661)) :=
  ⟨advanceBlock (A := 19693568) (total := (-332056265846)) (delta := (-434702815)) cert19693568.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19759104 : PLift (At 19759104 (-332926511398)) :=
  ⟨advanceBlock (A := 19726336) (total := (-332490968661)) (delta := (-435542737)) cert19726336.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19791872 : PLift (At 19791872 (-333359334579)) :=
  ⟨advanceBlock (A := 19759104) (total := (-332926511398)) (delta := (-432823181)) cert19759104.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19824640 : PLift (At 19824640 (-333792093727)) :=
  ⟨advanceBlock (A := 19791872) (total := (-333359334579)) (delta := (-432759148)) cert19791872.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19857408 : PLift (At 19857408 (-334224507578)) :=
  ⟨advanceBlock (A := 19824640) (total := (-333792093727)) (delta := (-432413851)) cert19824640.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19890176 : PLift (At 19890176 (-334656430080)) :=
  ⟨advanceBlock (A := 19857408) (total := (-334224507578)) (delta := (-431922502)) cert19857408.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19922944 : PLift (At 19922944 (-335087245003)) :=
  ⟨advanceBlock (A := 19890176) (total := (-334656430080)) (delta := (-430814923)) cert19890176.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19955712 : PLift (At 19955712 (-335518019932)) :=
  ⟨advanceBlock (A := 19922944) (total := (-335087245003)) (delta := (-430774929)) cert19922944.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert19988480 : PLift (At 19988480 (-335947257678)) :=
  ⟨advanceBlock (A := 19955712) (total := (-335518019932)) (delta := (-429237746)) cert19955712.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20021248 : PLift (At 20021248 (-336376663641)) :=
  ⟨advanceBlock (A := 19988480) (total := (-335947257678)) (delta := (-429405963)) cert19988480.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20054016 : PLift (At 20054016 (-336806393423)) :=
  ⟨advanceBlock (A := 20021248) (total := (-336376663641)) (delta := (-429729782)) cert20021248.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20086784 : PLift (At 20086784 (-337234779300)) :=
  ⟨advanceBlock (A := 20054016) (total := (-336806393423)) (delta := (-428385877)) cert20054016.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20119552 : PLift (At 20119552 (-337661528381)) :=
  ⟨advanceBlock (A := 20086784) (total := (-337234779300)) (delta := (-426749081)) cert20086784.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20152320 : PLift (At 20152320 (-338089728696)) :=
  ⟨advanceBlock (A := 20119552) (total := (-337661528381)) (delta := (-428200315)) cert20119552.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20185088 : PLift (At 20185088 (-338516489443)) :=
  ⟨advanceBlock (A := 20152320) (total := (-338089728696)) (delta := (-426760747)) cert20152320.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20217856 : PLift (At 20217856 (-338941214493)) :=
  ⟨advanceBlock (A := 20185088) (total := (-338516489443)) (delta := (-424725050)) cert20185088.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20250624 : PLift (At 20250624 (-339366540673)) :=
  ⟨advanceBlock (A := 20217856) (total := (-338941214493)) (delta := (-425326180)) cert20217856.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20283392 : PLift (At 20283392 (-339789687173)) :=
  ⟨advanceBlock (A := 20250624) (total := (-339366540673)) (delta := (-423146500)) cert20250624.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20316160 : PLift (At 20316160 (-340213438000)) :=
  ⟨advanceBlock (A := 20283392) (total := (-339789687173)) (delta := (-423750827)) cert20283392.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20348928 : PLift (At 20348928 (-340636041043)) :=
  ⟨advanceBlock (A := 20316160) (total := (-340213438000)) (delta := (-422603043)) cert20316160.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20381696 : PLift (At 20381696 (-341059759591)) :=
  ⟨advanceBlock (A := 20348928) (total := (-340636041043)) (delta := (-423718548)) cert20348928.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20414464 : PLift (At 20414464 (-341482009273)) :=
  ⟨advanceBlock (A := 20381696) (total := (-341059759591)) (delta := (-422249682)) cert20381696.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20447232 : PLift (At 20447232 (-341902765911)) :=
  ⟨advanceBlock (A := 20414464) (total := (-341482009273)) (delta := (-420756638)) cert20414464.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20480000 : PLift (At 20480000 (-342322604930)) :=
  ⟨advanceBlock (A := 20447232) (total := (-341902765911)) (delta := (-419839019)) cert20447232.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20512768 : PLift (At 20512768 (-342742359591)) :=
  ⟨advanceBlock (A := 20480000) (total := (-342322604930)) (delta := (-419754661)) cert20480000.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20545536 : PLift (At 20545536 (-343161898502)) :=
  ⟨advanceBlock (A := 20512768) (total := (-342742359591)) (delta := (-419538911)) cert20512768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20578304 : PLift (At 20578304 (-343581201329)) :=
  ⟨advanceBlock (A := 20545536) (total := (-343161898502)) (delta := (-419302827)) cert20545536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20611072 : PLift (At 20611072 (-343999661909)) :=
  ⟨advanceBlock (A := 20578304) (total := (-343581201329)) (delta := (-418460580)) cert20578304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20643840 : PLift (At 20643840 (-344416828879)) :=
  ⟨advanceBlock (A := 20611072) (total := (-343999661909)) (delta := (-417166970)) cert20611072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20676608 : PLift (At 20676608 (-344833894947)) :=
  ⟨advanceBlock (A := 20643840) (total := (-344416828879)) (delta := (-417066068)) cert20643840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20709376 : PLift (At 20709376 (-345250024593)) :=
  ⟨advanceBlock (A := 20676608) (total := (-344833894947)) (delta := (-416129646)) cert20676608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20742144 : PLift (At 20742144 (-345666541875)) :=
  ⟨advanceBlock (A := 20709376) (total := (-345250024593)) (delta := (-416517282)) cert20709376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20774912 : PLift (At 20774912 (-346081580129)) :=
  ⟨advanceBlock (A := 20742144) (total := (-345666541875)) (delta := (-415038254)) cert20742144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20807680 : PLift (At 20807680 (-346495620369)) :=
  ⟨advanceBlock (A := 20774912) (total := (-346081580129)) (delta := (-414040240)) cert20774912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20840448 : PLift (At 20840448 (-346910246034)) :=
  ⟨advanceBlock (A := 20807680) (total := (-346495620369)) (delta := (-414625665)) cert20807680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20873216 : PLift (At 20873216 (-347323493975)) :=
  ⟨advanceBlock (A := 20840448) (total := (-346910246034)) (delta := (-413247941)) cert20840448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20905984 : PLift (At 20905984 (-347736610539)) :=
  ⟨advanceBlock (A := 20873216) (total := (-347323493975)) (delta := (-413116564)) cert20873216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20938752 : PLift (At 20938752 (-348149156207)) :=
  ⟨advanceBlock (A := 20905984) (total := (-347736610539)) (delta := (-412545668)) cert20905984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert20971520 : PLift (At 20971520 (-348559974449)) :=
  ⟨advanceBlock (A := 20938752) (total := (-348149156207)) (delta := (-410818242)) cert20938752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21004288 : PLift (At 21004288 (-348970870313)) :=
  ⟨advanceBlock (A := 20971520) (total := (-348559974449)) (delta := (-410895864)) cert20971520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21037056 : PLift (At 21037056 (-349381868493)) :=
  ⟨advanceBlock (A := 21004288) (total := (-348970870313)) (delta := (-410998180)) cert21004288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21069824 : PLift (At 21069824 (-349791856982)) :=
  ⟨advanceBlock (A := 21037056) (total := (-349381868493)) (delta := (-409988489)) cert21037056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21102592 : PLift (At 21102592 (-350202136168)) :=
  ⟨advanceBlock (A := 21069824) (total := (-349791856982)) (delta := (-410279186)) cert21069824.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21135360 : PLift (At 21135360 (-350610758466)) :=
  ⟨advanceBlock (A := 21102592) (total := (-350202136168)) (delta := (-408622298)) cert21102592.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21168128 : PLift (At 21168128 (-351020156419)) :=
  ⟨advanceBlock (A := 21135360) (total := (-350610758466)) (delta := (-409397953)) cert21135360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21200896 : PLift (At 21200896 (-351427219991)) :=
  ⟨advanceBlock (A := 21168128) (total := (-351020156419)) (delta := (-407063572)) cert21168128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21233664 : PLift (At 21233664 (-351833970810)) :=
  ⟨advanceBlock (A := 21200896) (total := (-351427219991)) (delta := (-406750819)) cert21200896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21266432 : PLift (At 21266432 (-352242131696)) :=
  ⟨advanceBlock (A := 21233664) (total := (-351833970810)) (delta := (-408160886)) cert21233664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21299200 : PLift (At 21299200 (-352647819016)) :=
  ⟨advanceBlock (A := 21266432) (total := (-352242131696)) (delta := (-405687320)) cert21266432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21331968 : PLift (At 21331968 (-353053417144)) :=
  ⟨advanceBlock (A := 21299200) (total := (-352647819016)) (delta := (-405598128)) cert21299200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21364736 : PLift (At 21364736 (-353457821073)) :=
  ⟨advanceBlock (A := 21331968) (total := (-353053417144)) (delta := (-404403929)) cert21331968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21397504 : PLift (At 21397504 (-353862956291)) :=
  ⟨advanceBlock (A := 21364736) (total := (-353457821073)) (delta := (-405135218)) cert21364736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21430272 : PLift (At 21430272 (-354267357551)) :=
  ⟨advanceBlock (A := 21397504) (total := (-353862956291)) (delta := (-404401260)) cert21397504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21463040 : PLift (At 21463040 (-354670172201)) :=
  ⟨advanceBlock (A := 21430272) (total := (-354267357551)) (delta := (-402814650)) cert21430272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21495808 : PLift (At 21495808 (-355073715590)) :=
  ⟨advanceBlock (A := 21463040) (total := (-354670172201)) (delta := (-403543389)) cert21463040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21528576 : PLift (At 21528576 (-355475695011)) :=
  ⟨advanceBlock (A := 21495808) (total := (-355073715590)) (delta := (-401979421)) cert21495808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21561344 : PLift (At 21561344 (-355877956208)) :=
  ⟨advanceBlock (A := 21528576) (total := (-355475695011)) (delta := (-402261197)) cert21528576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21594112 : PLift (At 21594112 (-356279836037)) :=
  ⟨advanceBlock (A := 21561344) (total := (-355877956208)) (delta := (-401879829)) cert21561344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21626880 : PLift (At 21626880 (-356680689153)) :=
  ⟨advanceBlock (A := 21594112) (total := (-356279836037)) (delta := (-400853116)) cert21594112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21659648 : PLift (At 21659648 (-357080799817)) :=
  ⟨advanceBlock (A := 21626880) (total := (-356680689153)) (delta := (-400110664)) cert21626880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21692416 : PLift (At 21692416 (-357480477635)) :=
  ⟨advanceBlock (A := 21659648) (total := (-357080799817)) (delta := (-399677818)) cert21659648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21725184 : PLift (At 21725184 (-357878939064)) :=
  ⟨advanceBlock (A := 21692416) (total := (-357480477635)) (delta := (-398461429)) cert21692416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21757952 : PLift (At 21757952 (-358277139138)) :=
  ⟨advanceBlock (A := 21725184) (total := (-357878939064)) (delta := (-398200074)) cert21725184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21790720 : PLift (At 21790720 (-358676309015)) :=
  ⟨advanceBlock (A := 21757952) (total := (-358277139138)) (delta := (-399169877)) cert21757952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21823488 : PLift (At 21823488 (-359073569425)) :=
  ⟨advanceBlock (A := 21790720) (total := (-358676309015)) (delta := (-397260410)) cert21790720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21856256 : PLift (At 21856256 (-359470212466)) :=
  ⟨advanceBlock (A := 21823488) (total := (-359073569425)) (delta := (-396643041)) cert21823488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21889024 : PLift (At 21889024 (-359866225100)) :=
  ⟨advanceBlock (A := 21856256) (total := (-359470212466)) (delta := (-396012634)) cert21856256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21921792 : PLift (At 21921792 (-360262726216)) :=
  ⟨advanceBlock (A := 21889024) (total := (-359866225100)) (delta := (-396501116)) cert21889024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21954560 : PLift (At 21954560 (-360657477252)) :=
  ⟨advanceBlock (A := 21921792) (total := (-360262726216)) (delta := (-394751036)) cert21921792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert21987328 : PLift (At 21987328 (-361053088234)) :=
  ⟨advanceBlock (A := 21954560) (total := (-360657477252)) (delta := (-395610982)) cert21954560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22020096 : PLift (At 22020096 (-361447069155)) :=
  ⟨advanceBlock (A := 21987328) (total := (-361053088234)) (delta := (-393980921)) cert21987328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22052864 : PLift (At 22052864 (-361840751814)) :=
  ⟨advanceBlock (A := 22020096) (total := (-361447069155)) (delta := (-393682659)) cert22020096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22085632 : PLift (At 22085632 (-362234270455)) :=
  ⟨advanceBlock (A := 22052864) (total := (-361840751814)) (delta := (-393518641)) cert22052864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22118400 : PLift (At 22118400 (-362626511122)) :=
  ⟨advanceBlock (A := 22085632) (total := (-362234270455)) (delta := (-392240667)) cert22085632.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22151168 : PLift (At 22151168 (-363018723885)) :=
  ⟨advanceBlock (A := 22118400) (total := (-362626511122)) (delta := (-392212763)) cert22118400.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22183936 : PLift (At 22183936 (-363410085940)) :=
  ⟨advanceBlock (A := 22151168) (total := (-363018723885)) (delta := (-391362055)) cert22151168.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22216704 : PLift (At 22216704 (-363802011259)) :=
  ⟨advanceBlock (A := 22183936) (total := (-363410085940)) (delta := (-391925319)) cert22183936.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22249472 : PLift (At 22249472 (-364192002437)) :=
  ⟨advanceBlock (A := 22216704) (total := (-363802011259)) (delta := (-389991178)) cert22216704.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22282240 : PLift (At 22282240 (-364582158056)) :=
  ⟨advanceBlock (A := 22249472) (total := (-364192002437)) (delta := (-390155619)) cert22249472.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22315008 : PLift (At 22315008 (-364972792065)) :=
  ⟨advanceBlock (A := 22282240) (total := (-364582158056)) (delta := (-390634009)) cert22282240.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22347776 : PLift (At 22347776 (-365361941744)) :=
  ⟨advanceBlock (A := 22315008) (total := (-364972792065)) (delta := (-389149679)) cert22315008.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22380544 : PLift (At 22380544 (-365749830813)) :=
  ⟨advanceBlock (A := 22347776) (total := (-365361941744)) (delta := (-387889069)) cert22347776.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22413312 : PLift (At 22413312 (-366138752484)) :=
  ⟨advanceBlock (A := 22380544) (total := (-365749830813)) (delta := (-388921671)) cert22380544.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22446080 : PLift (At 22446080 (-366526234565)) :=
  ⟨advanceBlock (A := 22413312) (total := (-366138752484)) (delta := (-387482081)) cert22413312.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22478848 : PLift (At 22478848 (-366912413948)) :=
  ⟨advanceBlock (A := 22446080) (total := (-366526234565)) (delta := (-386179383)) cert22446080.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22511616 : PLift (At 22511616 (-367298736476)) :=
  ⟨advanceBlock (A := 22478848) (total := (-366912413948)) (delta := (-386322528)) cert22478848.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22544384 : PLift (At 22544384 (-367685475190)) :=
  ⟨advanceBlock (A := 22511616) (total := (-367298736476)) (delta := (-386738714)) cert22511616.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22577152 : PLift (At 22577152 (-368070615958)) :=
  ⟨advanceBlock (A := 22544384) (total := (-367685475190)) (delta := (-385140768)) cert22544384.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22609920 : PLift (At 22609920 (-368455568354)) :=
  ⟨advanceBlock (A := 22577152) (total := (-368070615958)) (delta := (-384952396)) cert22577152.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22642688 : PLift (At 22642688 (-368840504145)) :=
  ⟨advanceBlock (A := 22609920) (total := (-368455568354)) (delta := (-384935791)) cert22609920.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22675456 : PLift (At 22675456 (-369224868713)) :=
  ⟨advanceBlock (A := 22642688) (total := (-368840504145)) (delta := (-384364568)) cert22642688.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22708224 : PLift (At 22708224 (-369608333012)) :=
  ⟨advanceBlock (A := 22675456) (total := (-369224868713)) (delta := (-383464299)) cert22675456.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22740992 : PLift (At 22740992 (-369991245720)) :=
  ⟨advanceBlock (A := 22708224) (total := (-369608333012)) (delta := (-382912708)) cert22708224.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22773760 : PLift (At 22773760 (-370374152227)) :=
  ⟨advanceBlock (A := 22740992) (total := (-369991245720)) (delta := (-382906507)) cert22740992.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22806528 : PLift (At 22806528 (-370755846197)) :=
  ⟨advanceBlock (A := 22773760) (total := (-370374152227)) (delta := (-381693970)) cert22773760.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22839296 : PLift (At 22839296 (-371137704089)) :=
  ⟨advanceBlock (A := 22806528) (total := (-370755846197)) (delta := (-381857892)) cert22806528.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22872064 : PLift (At 22872064 (-371518918135)) :=
  ⟨advanceBlock (A := 22839296) (total := (-371137704089)) (delta := (-381214046)) cert22839296.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22904832 : PLift (At 22904832 (-371899594425)) :=
  ⟨advanceBlock (A := 22872064) (total := (-371518918135)) (delta := (-380676290)) cert22872064.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22937600 : PLift (At 22937600 (-372278865539)) :=
  ⟨advanceBlock (A := 22904832) (total := (-371899594425)) (delta := (-379271114)) cert22904832.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert22970368 : PLift (At 22970368 (-372658803283)) :=
  ⟨advanceBlock (A := 22937600) (total := (-372278865539)) (delta := (-379937744)) cert22937600.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23003136 : PLift (At 23003136 (-373037571988)) :=
  ⟨advanceBlock (A := 22970368) (total := (-372658803283)) (delta := (-378768705)) cert22970368.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23035904 : PLift (At 23035904 (-373415952852)) :=
  ⟨advanceBlock (A := 23003136) (total := (-373037571988)) (delta := (-378380864)) cert23003136.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23068672 : PLift (At 23068672 (-373793259718)) :=
  ⟨advanceBlock (A := 23035904) (total := (-373415952852)) (delta := (-377306866)) cert23035904.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23101440 : PLift (At 23101440 (-374171144032)) :=
  ⟨advanceBlock (A := 23068672) (total := (-373793259718)) (delta := (-377884314)) cert23068672.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23134208 : PLift (At 23134208 (-374547969919)) :=
  ⟨advanceBlock (A := 23101440) (total := (-374171144032)) (delta := (-376825887)) cert23101440.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23166976 : PLift (At 23166976 (-374924058570)) :=
  ⟨advanceBlock (A := 23134208) (total := (-374547969919)) (delta := (-376088651)) cert23134208.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23199744 : PLift (At 23199744 (-375299924006)) :=
  ⟨advanceBlock (A := 23166976) (total := (-374924058570)) (delta := (-375865436)) cert23166976.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23232512 : PLift (At 23232512 (-375675021373)) :=
  ⟨advanceBlock (A := 23199744) (total := (-375299924006)) (delta := (-375097367)) cert23199744.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23265280 : PLift (At 23265280 (-376050120479)) :=
  ⟨advanceBlock (A := 23232512) (total := (-375675021373)) (delta := (-375099106)) cert23232512.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23298048 : PLift (At 23298048 (-376424751139)) :=
  ⟨advanceBlock (A := 23265280) (total := (-376050120479)) (delta := (-374630660)) cert23265280.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23330816 : PLift (At 23330816 (-376799616124)) :=
  ⟨advanceBlock (A := 23298048) (total := (-376424751139)) (delta := (-374864985)) cert23298048.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23363584 : PLift (At 23363584 (-377173357433)) :=
  ⟨advanceBlock (A := 23330816) (total := (-376799616124)) (delta := (-373741309)) cert23330816.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23396352 : PLift (At 23396352 (-377547250945)) :=
  ⟨advanceBlock (A := 23363584) (total := (-377173357433)) (delta := (-373893512)) cert23363584.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23429120 : PLift (At 23429120 (-377919652034)) :=
  ⟨advanceBlock (A := 23396352) (total := (-377547250945)) (delta := (-372401089)) cert23396352.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23461888 : PLift (At 23461888 (-378291484673)) :=
  ⟨advanceBlock (A := 23429120) (total := (-377919652034)) (delta := (-371832639)) cert23429120.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23494656 : PLift (At 23494656 (-378663396215)) :=
  ⟨advanceBlock (A := 23461888) (total := (-378291484673)) (delta := (-371911542)) cert23461888.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23527424 : PLift (At 23527424 (-379034753229)) :=
  ⟨advanceBlock (A := 23494656) (total := (-378663396215)) (delta := (-371357014)) cert23494656.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23560192 : PLift (At 23560192 (-379405116143)) :=
  ⟨advanceBlock (A := 23527424) (total := (-379034753229)) (delta := (-370362914)) cert23527424.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23592960 : PLift (At 23592960 (-379775379798)) :=
  ⟨advanceBlock (A := 23560192) (total := (-379405116143)) (delta := (-370263655)) cert23560192.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23625728 : PLift (At 23625728 (-380144704450)) :=
  ⟨advanceBlock (A := 23592960) (total := (-379775379798)) (delta := (-369324652)) cert23592960.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23658496 : PLift (At 23658496 (-380513849020)) :=
  ⟨advanceBlock (A := 23625728) (total := (-380144704450)) (delta := (-369144570)) cert23625728.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23691264 : PLift (At 23691264 (-380882641946)) :=
  ⟨advanceBlock (A := 23658496) (total := (-380513849020)) (delta := (-368792926)) cert23658496.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23724032 : PLift (At 23724032 (-381250562604)) :=
  ⟨advanceBlock (A := 23691264) (total := (-380882641946)) (delta := (-367920658)) cert23691264.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23756800 : PLift (At 23756800 (-381618634606)) :=
  ⟨advanceBlock (A := 23724032) (total := (-381250562604)) (delta := (-368072002)) cert23724032.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23789568 : PLift (At 23789568 (-381986104659)) :=
  ⟨advanceBlock (A := 23756800) (total := (-381618634606)) (delta := (-367470053)) cert23756800.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23822336 : PLift (At 23822336 (-382352308010)) :=
  ⟨advanceBlock (A := 23789568) (total := (-381986104659)) (delta := (-366203351)) cert23789568.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23855104 : PLift (At 23855104 (-382718240882)) :=
  ⟨advanceBlock (A := 23822336) (total := (-382352308010)) (delta := (-365932872)) cert23822336.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23887872 : PLift (At 23887872 (-383084348224)) :=
  ⟨advanceBlock (A := 23855104) (total := (-382718240882)) (delta := (-366107342)) cert23855104.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23920640 : PLift (At 23920640 (-383449951258)) :=
  ⟨advanceBlock (A := 23887872) (total := (-383084348224)) (delta := (-365603034)) cert23887872.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23953408 : PLift (At 23953408 (-383815380607)) :=
  ⟨advanceBlock (A := 23920640) (total := (-383449951258)) (delta := (-365429349)) cert23920640.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert23986176 : PLift (At 23986176 (-384179373093)) :=
  ⟨advanceBlock (A := 23953408) (total := (-383815380607)) (delta := (-363992486)) cert23953408.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24018944 : PLift (At 24018944 (-384543960700)) :=
  ⟨advanceBlock (A := 23986176) (total := (-384179373093)) (delta := (-364587607)) cert23986176.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24051712 : PLift (At 24051712 (-384906773113)) :=
  ⟨advanceBlock (A := 24018944) (total := (-384543960700)) (delta := (-362812413)) cert24018944.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24084480 : PLift (At 24084480 (-385270204579)) :=
  ⟨advanceBlock (A := 24051712) (total := (-384906773113)) (delta := (-363431466)) cert24051712.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24117248 : PLift (At 24117248 (-385632098984)) :=
  ⟨advanceBlock (A := 24084480) (total := (-385270204579)) (delta := (-361894405)) cert24084480.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24150016 : PLift (At 24150016 (-385994397790)) :=
  ⟨advanceBlock (A := 24117248) (total := (-385632098984)) (delta := (-362298806)) cert24117248.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24182784 : PLift (At 24182784 (-386355779377)) :=
  ⟨advanceBlock (A := 24150016) (total := (-385994397790)) (delta := (-361381587)) cert24150016.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24215552 : PLift (At 24215552 (-386717228959)) :=
  ⟨advanceBlock (A := 24182784) (total := (-386355779377)) (delta := (-361449582)) cert24182784.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24248320 : PLift (At 24248320 (-387078212223)) :=
  ⟨advanceBlock (A := 24215552) (total := (-386717228959)) (delta := (-360983264)) cert24215552.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24281088 : PLift (At 24281088 (-387437898912)) :=
  ⟨advanceBlock (A := 24248320) (total := (-387078212223)) (delta := (-359686689)) cert24248320.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24313856 : PLift (At 24313856 (-387798372386)) :=
  ⟨advanceBlock (A := 24281088) (total := (-387437898912)) (delta := (-360473474)) cert24281088.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24346624 : PLift (At 24346624 (-388157818580)) :=
  ⟨advanceBlock (A := 24313856) (total := (-387798372386)) (delta := (-359446194)) cert24313856.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24379392 : PLift (At 24379392 (-388516557764)) :=
  ⟨advanceBlock (A := 24346624) (total := (-388157818580)) (delta := (-358739184)) cert24346624.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24412160 : PLift (At 24412160 (-388875381514)) :=
  ⟨advanceBlock (A := 24379392) (total := (-388516557764)) (delta := (-358823750)) cert24379392.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24444928 : PLift (At 24444928 (-389233526939)) :=
  ⟨advanceBlock (A := 24412160) (total := (-388875381514)) (delta := (-358145425)) cert24412160.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24477696 : PLift (At 24477696 (-389591469606)) :=
  ⟨advanceBlock (A := 24444928) (total := (-389233526939)) (delta := (-357942667)) cert24444928.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24510464 : PLift (At 24510464 (-389949176246)) :=
  ⟨advanceBlock (A := 24477696) (total := (-389591469606)) (delta := (-357706640)) cert24477696.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24543232 : PLift (At 24543232 (-390306118327)) :=
  ⟨advanceBlock (A := 24510464) (total := (-389949176246)) (delta := (-356942081)) cert24510464.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24576000 : PLift (At 24576000 (-390661865813)) :=
  ⟨advanceBlock (A := 24543232) (total := (-390306118327)) (delta := (-355747486)) cert24543232.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24608768 : PLift (At 24608768 (-391018544552)) :=
  ⟨advanceBlock (A := 24576000) (total := (-390661865813)) (delta := (-356678739)) cert24576000.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24641536 : PLift (At 24641536 (-391374054860)) :=
  ⟨advanceBlock (A := 24608768) (total := (-391018544552)) (delta := (-355510308)) cert24608768.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24674304 : PLift (At 24674304 (-391728920859)) :=
  ⟨advanceBlock (A := 24641536) (total := (-391374054860)) (delta := (-354865999)) cert24641536.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24707072 : PLift (At 24707072 (-392084529352)) :=
  ⟨advanceBlock (A := 24674304) (total := (-391728920859)) (delta := (-355608493)) cert24674304.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24739840 : PLift (At 24739840 (-392439318904)) :=
  ⟨advanceBlock (A := 24707072) (total := (-392084529352)) (delta := (-354789552)) cert24707072.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24772608 : PLift (At 24772608 (-392793618717)) :=
  ⟨advanceBlock (A := 24739840) (total := (-392439318904)) (delta := (-354299813)) cert24739840.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24805376 : PLift (At 24805376 (-393147690693)) :=
  ⟨advanceBlock (A := 24772608) (total := (-392793618717)) (delta := (-354071976)) cert24772608.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24838144 : PLift (At 24838144 (-393500406936)) :=
  ⟨advanceBlock (A := 24805376) (total := (-393147690693)) (delta := (-352716243)) cert24805376.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24870912 : PLift (At 24870912 (-393853102004)) :=
  ⟨advanceBlock (A := 24838144) (total := (-393500406936)) (delta := (-352695068)) cert24838144.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24903680 : PLift (At 24903680 (-394205067430)) :=
  ⟨advanceBlock (A := 24870912) (total := (-393853102004)) (delta := (-351965426)) cert24870912.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24936448 : PLift (At 24936448 (-394557827598)) :=
  ⟨advanceBlock (A := 24903680) (total := (-394205067430)) (delta := (-352760168)) cert24903680.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert24969216 : PLift (At 24969216 (-394909361384)) :=
  ⟨advanceBlock (A := 24936448) (total := (-394557827598)) (delta := (-351533786)) cert24936448.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25001984 : PLift (At 25001984 (-395260360357)) :=
  ⟨advanceBlock (A := 24969216) (total := (-394909361384)) (delta := (-350998973)) cert24969216.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25034752 : PLift (At 25034752 (-395610357702)) :=
  ⟨advanceBlock (A := 25001984) (total := (-395260360357)) (delta := (-349997345)) cert25001984.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25067520 : PLift (At 25067520 (-395961321842)) :=
  ⟨advanceBlock (A := 25034752) (total := (-395610357702)) (delta := (-350964140)) cert25034752.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25100288 : PLift (At 25100288 (-396310151346)) :=
  ⟨advanceBlock (A := 25067520) (total := (-395961321842)) (delta := (-348829504)) cert25067520.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25133056 : PLift (At 25133056 (-396660173784)) :=
  ⟨advanceBlock (A := 25100288) (total := (-396310151346)) (delta := (-350022438)) cert25100288.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25165824 : PLift (At 25165824 (-397008799411)) :=
  ⟨advanceBlock (A := 25133056) (total := (-396660173784)) (delta := (-348625627)) cert25133056.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25198592 : PLift (At 25198592 (-397357596339)) :=
  ⟨advanceBlock (A := 25165824) (total := (-397008799411)) (delta := (-348796928)) cert25165824.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25231360 : PLift (At 25231360 (-397705742687)) :=
  ⟨advanceBlock (A := 25198592) (total := (-397357596339)) (delta := (-348146348)) cert25198592.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25264128 : PLift (At 25264128 (-398053586907)) :=
  ⟨advanceBlock (A := 25231360) (total := (-397705742687)) (delta := (-347844220)) cert25231360.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25296896 : PLift (At 25296896 (-398400880456)) :=
  ⟨advanceBlock (A := 25264128) (total := (-398053586907)) (delta := (-347293549)) cert25264128.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25329664 : PLift (At 25329664 (-398747876552)) :=
  ⟨advanceBlock (A := 25296896) (total := (-398400880456)) (delta := (-346996096)) cert25296896.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25362432 : PLift (At 25362432 (-399094322709)) :=
  ⟨advanceBlock (A := 25329664) (total := (-398747876552)) (delta := (-346446157)) cert25329664.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25395200 : PLift (At 25395200 (-399440865915)) :=
  ⟨advanceBlock (A := 25362432) (total := (-399094322709)) (delta := (-346543206)) cert25362432.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25427968 : PLift (At 25427968 (-399786498993)) :=
  ⟨advanceBlock (A := 25395200) (total := (-399440865915)) (delta := (-345633078)) cert25395200.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25460736 : PLift (At 25460736 (-400131948793)) :=
  ⟨advanceBlock (A := 25427968) (total := (-399786498993)) (delta := (-345449800)) cert25427968.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25493504 : PLift (At 25493504 (-400476483905)) :=
  ⟨advanceBlock (A := 25460736) (total := (-400131948793)) (delta := (-344535112)) cert25460736.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25526272 : PLift (At 25526272 (-400820893293)) :=
  ⟨advanceBlock (A := 25493504) (total := (-400476483905)) (delta := (-344409388)) cert25493504.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25559040 : PLift (At 25559040 (-401165230052)) :=
  ⟨advanceBlock (A := 25526272) (total := (-400820893293)) (delta := (-344336759)) cert25526272.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25591808 : PLift (At 25591808 (-401508661746)) :=
  ⟨advanceBlock (A := 25559040) (total := (-401165230052)) (delta := (-343431694)) cert25559040.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25624576 : PLift (At 25624576 (-401851379620)) :=
  ⟨advanceBlock (A := 25591808) (total := (-401508661746)) (delta := (-342717874)) cert25591808.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25657344 : PLift (At 25657344 (-402194028554)) :=
  ⟨advanceBlock (A := 25624576) (total := (-401851379620)) (delta := (-342648934)) cert25624576.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25690112 : PLift (At 25690112 (-402536383381)) :=
  ⟨advanceBlock (A := 25657344) (total := (-402194028554)) (delta := (-342354827)) cert25657344.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25722880 : PLift (At 25722880 (-402878483545)) :=
  ⟨advanceBlock (A := 25690112) (total := (-402536383381)) (delta := (-342100164)) cert25690112.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25755648 : PLift (At 25755648 (-403220545079)) :=
  ⟨advanceBlock (A := 25722880) (total := (-402878483545)) (delta := (-342061534)) cert25722880.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25788416 : PLift (At 25788416 (-403561517627)) :=
  ⟨advanceBlock (A := 25755648) (total := (-403220545079)) (delta := (-340972548)) cert25755648.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25821184 : PLift (At 25821184 (-403902426253)) :=
  ⟨advanceBlock (A := 25788416) (total := (-403561517627)) (delta := (-340908626)) cert25788416.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25853952 : PLift (At 25853952 (-404242204476)) :=
  ⟨advanceBlock (A := 25821184) (total := (-403902426253)) (delta := (-339778223)) cert25821184.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25886720 : PLift (At 25886720 (-404582491638)) :=
  ⟨advanceBlock (A := 25853952) (total := (-404242204476)) (delta := (-340287162)) cert25853952.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25919488 : PLift (At 25919488 (-404922982686)) :=
  ⟨advanceBlock (A := 25886720) (total := (-404582491638)) (delta := (-340491048)) cert25886720.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25952256 : PLift (At 25952256 (-405262157233)) :=
  ⟨advanceBlock (A := 25919488) (total := (-404922982686)) (delta := (-339174547)) cert25919488.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert25985024 : PLift (At 25985024 (-405601577546)) :=
  ⟨advanceBlock (A := 25952256) (total := (-405262157233)) (delta := (-339420313)) cert25952256.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26017792 : PLift (At 26017792 (-405940029256)) :=
  ⟨advanceBlock (A := 25985024) (total := (-405601577546)) (delta := (-338451710)) cert25985024.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26050560 : PLift (At 26050560 (-406278343860)) :=
  ⟨advanceBlock (A := 26017792) (total := (-405940029256)) (delta := (-338314604)) cert26017792.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26083328 : PLift (At 26083328 (-406615506068)) :=
  ⟨advanceBlock (A := 26050560) (total := (-406278343860)) (delta := (-337162208)) cert26050560.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26116096 : PLift (At 26116096 (-406952835398)) :=
  ⟨advanceBlock (A := 26083328) (total := (-406615506068)) (delta := (-337329330)) cert26083328.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26148864 : PLift (At 26148864 (-407289867505)) :=
  ⟨advanceBlock (A := 26116096) (total := (-406952835398)) (delta := (-337032107)) cert26116096.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26181632 : PLift (At 26181632 (-407626295449)) :=
  ⟨advanceBlock (A := 26148864) (total := (-407289867505)) (delta := (-336427944)) cert26148864.down (by decide +kernel) (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private noncomputable def cert26214400 : PLift (At 26214400 (-407963511100)) :=
  ⟨advanceBlock (A := 26181632) (total := (-407626295449)) (delta := (-337215651)) cert26181632.down (by decide +kernel) (by decide)⟩

theorem m26214400 : At 26214400 (-407963511100) := cert26214400.down

end W844Interval4_2

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  have hp (a : ℕ) : W844MiddleSlice4_2.PublicPrefix.part 30110134441897 31110 2343 a = W844MiddleSlice4_2.H2MiddleChain.state 30110134441897 31110 2343 175 a :=
    W844MiddleSlice4_2.PublicPrefix.part_eq_state 30110134441897 31110 2343 175 a
      (by decide) (by decide) (by decide) (fun m hm => by nlinarith)
  change W844MiddleSlice4_2.PublicPrefix.part 30110134441897 31110 2343 26214400 = W844MiddleSlice4_2.PublicPrefix.part 30110134441897 31110 2343 4718592 + (-407963511100 : ℤ)
  rw [hp 26214400, hp 4718592]
  exact W844Interval4_2.m26214400
