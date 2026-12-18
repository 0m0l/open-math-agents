import OMAStatements.S_mo_221409
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
 
/-!
# Nearly self-distributive Laver-table-like families

Modify one residue class of rows above a fixed classical table. Each ordinary
lower lift doubles the selected row's period. A second possible lift produces
a finite distributivity defect in at least one of the two families. Good
residue classes of the first two arguments certify a uniform lower bound on
the density. The base size can be chosen arbitrarily large.

Problem by Joseph Van Name. Classical table lemmas from Michael Siebert
(@xor2k), proofs/mo-223321.lean. @bufoproover previously proved the first
question for a different formal statement in PR #188600. The row extensions and density proof follow.
-/
 
/- Classical Laver table construction by Michael Siebert (@xor2k), from
   upstream proofs/mo-223321.lean, commit cc681319d58702857870ab80dc9d1c6d4932cc43. -/
namespace MO223321Aux

/-- The recursively defined table on `1..M` (second argument read modulo `M`, `0` meaning `M`). -/
def T (M : ℕ) : ℕ → ℕ → ℕ
  | p, 0 => if p < M then M else (M - 1) % M + 1
  | p, q + 1 =>
    if hM : p < M then
      (if h : p < T M p q then T M (T M p q) (p + 1) else 0)
    else (q + 1 + M - 1) % M + 1
termination_by p q => (M - p, q)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)
    | exact Prod.Lex.left _ _ (by omega)

lemma T_zero (M p : ℕ) (hp : p < M) : T M p 0 = M := by
  rw [T.eq_1]; simp [hp]

lemma T_top (M p q : ℕ) (hp : M ≤ p) : T M p q = (q + M - 1) % M + 1 := by
  cases q with
  | zero => rw [T.eq_1]; simp [show ¬ p < M by omega]
  | succ q => rw [T.eq_2]; simp [show ¬ p < M by omega]

lemma T_succ (M p q : ℕ) (hp : p < M) (h : p < T M p q) :
    T M p (q + 1) = T M (T M p q) (p + 1) := by
  rw [T.eq_2]; simp [hp, h]

lemma T_range (M : ℕ) : ∀ k p, M - p = k → p < M → ∀ q, p < T M p q ∧ T M p q ≤ M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hk hp q
    induction q with
    | zero => rw [T_zero M p hp]; omega
    | succ q ihq =>
      rw [T_succ M p q hp ihq.1]
      by_cases hx : T M p q < M
      · have := ih (M - T M p q) (by omega) (T M p q) rfl hx (p + 1)
        omega
      · rw [T_top M _ _ (by omega)]
        have : (p + 1 + M - 1) % M = p := by
          rw [show p + 1 + M - 1 = p + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        omega

lemma T_gt (M p q : ℕ) (hp : p < M) : p < T M p q := (T_range M _ p rfl hp q).1
lemma T_le (M p q : ℕ) (hp : p < M) : T M p q ≤ M := (T_range M _ p rfl hp q).2

lemma T_pos (M p q : ℕ) (hM : 0 < M) : 1 ≤ T M p q := by
  by_cases hp : p < M
  · have := T_gt M p q hp; omega
  · rw [T_top M p q (by omega)]; omega

lemma T_le' (M p q : ℕ) (hM : 0 < M) : T M p q ≤ M := by
  by_cases hp : p < M
  · exact T_le M p q hp
  · rw [T_top M p q (by omega)]; have := Nat.mod_lt (q + M - 1) hM; omega

lemma T_rec (M p q : ℕ) (hp : p < M) : T M p (q + 1) = T M (T M p q) (p + 1) :=
  T_succ M p q hp (T_gt M p q hp)

/-- Once a row reaches `M` it starts over. -/
lemma T_hit (M p a : ℕ) (hp : p < M) (ha : T M p a = M) : ∀ r, T M p (a + r) = T M p r := by
  intro r
  induction r with
  | zero => rw [Nat.add_zero, ha, T_zero M p hp]
  | succ r ih => rw [← Nat.add_assoc, T_rec M p _ hp, ih, ← T_rec M p _ hp]

/-- A function that starts at `top` and starts over whenever it hits `top` hits it exactly at the
multiples of some `t ≥ 1`. -/
lemma hit_set (F : ℕ → ℕ) (top : ℕ) (h0 : F 0 = top)
    (hh : ∀ a, F a = top → ∀ r, F (a + r) = F r) (hex : ∃ a, 0 < a ∧ F a = top) :
    ∃ t, 0 < t ∧ ∀ q, F q = top ↔ t ∣ q := by
  classical
  let t := Nat.find hex
  have ht : 0 < t ∧ F t = top := Nat.find_spec hex
  have hmin : ∀ s, s < t → ¬ (0 < s ∧ F s = top) := fun s hs => Nat.find_min hex hs
  have hmul : ∀ k r, F (t * k + r) = F r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [show t * (k + 1) + r = t + (t * k + r) by ring, hh t ht.2, ih]
  refine ⟨t, ht.1, fun q => ⟨fun hq => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · have e := hmul (q / t) (q % t)
    rw [Nat.div_add_mod] at e
    by_contra hd
    have : q % t ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    exact hmin (q % t) (Nat.mod_lt _ ht.1) ⟨Nat.pos_of_ne_zero this, e ▸ hq⟩
  · rw [hk, ← Nat.add_zero (t * k), hmul, h0]

lemma T_zero' (M p : ℕ) (hM : 0 < M) : T M p 0 = M := by
  by_cases hp : p < M
  · exact T_zero M p hp
  · rw [T_top M p 0 (by omega)]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

lemma modfix (x M d : ℕ) (hM : 0 < M) (hd : d ∣ M) :
    ((x + M - 1) % M + 1) % d = (x + M) % d := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod, show x + M - 1 + 1 = x + M by omega]

lemma top_id (M x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ M) : (x + M - 1) % M + 1 = x := by
  rw [show x + M - 1 = (x - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The Laver property: every row ends with `M`. -/
def Lv (M : ℕ) : Prop := ∀ p, 1 ≤ p → p ≤ M → T M p M = M

lemma T_period (M : ℕ) (hM : 0 < M) (hL : Lv M) (p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M) (q : ℕ) :
    T M p (q + M) = T M p q := by
  by_cases hp : p < M
  · rw [Nat.add_comm]; exact T_hit M p M hp (hL p hp1 hpM) q
  · rw [T_top M p _ (by omega), T_top M p _ (by omega),
      show q + M + M - 1 = (q + M - 1) + M by omega, Nat.add_mod_right]

lemma T_mod (M : ℕ) (hM : 0 < M) (hL : Lv M) (p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M) (q : ℕ) :
    T M p (q % M) = T M p q := by
  conv_rhs => rw [← Nat.mod_add_div q M]
  generalize q / M = k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, T_period M hM hL p hp1 hpM, ih]

lemma T_cong (M : ℕ) (hM : 0 < M) (hL : Lv M) (p : ℕ) (hp1 : 1 ≤ p) (hpM : p ≤ M) (q q' : ℕ)
    (h : q % M = q' % M) : T M p q = T M p q' := by
  rw [← T_mod M hM hL p hp1 hpM q, h, T_mod M hM hL p hp1 hpM q']

lemma T_in (M p q : ℕ) (hM : 0 < M) : 1 ≤ T M p q ∧ T M p q ≤ M := ⟨T_pos M p q hM, T_le' M p q hM⟩

theorem LD (M : ℕ) (hM : 0 < M) (hL : Lv M) : ∀ k a, M - a = k → 1 ≤ a → a ≤ M →
    ∀ j b, M - b = j → 1 ≤ b → b ≤ M → ∀ c, T M a (T M b c) = T M (T M a b) (T M a c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro a hk ha1 haM j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro b hj hb1 hbM c
  by_cases hA : a < M
  · by_cases hB : b < M
    · induction c with
      | zero =>
        rw [T_zero M b hB, hL a ha1 haM, T_zero M a hA]
        have := T_in M a b hM
        rw [hL _ this.1 this.2]
      | succ c ihc =>
        have hbc := T_gt M b c hB
        have hbc' := T_le M b c hB
        have hab := T_gt M a b hA
        have hab' := T_le M a b hA
        have hac := T_in M a c hM
        rw [T_rec M b c hB]
        rw [ihj (M - T M b c) (by omega) (T M b c) rfl (by omega) hbc' (b + 1)]
        rw [ihc, T_rec M a b hA]
        rw [← ihk (M - T M a b) (by omega) (T M a b) rfl (by omega) hab' _ (T M a c) rfl hac.1
          hac.2 (a + 1)]
        rw [← T_rec M a c hA]
    · have hb : b = M := by omega
      have hac := T_in M a c hM
      rw [hb, hL a ha1 haM, T_top M M (T M a c) le_rfl, top_id M _ hac.1 hac.2, T_top M M c le_rfl]
      apply T_cong M hM hL a ha1 haM
      rw [modfix c M M hM dvd_rfl, Nat.add_mod_right]
  · have ha : a = M := by omega
    have hbc := T_in M b c hM
    rw [ha, T_top M M _ le_rfl, top_id M _ hbc.1 hbc.2, T_top M M b le_rfl, top_id M b hb1 hbM]
    apply T_cong M hM hL b hb1 hbM
    rw [T_top M M c le_rfl, modfix c M M hM dvd_rfl, Nat.add_mod_right]

def pi (N p : ℕ) : ℕ := (p + N - 1) % N + 1

lemma pi_in (N p : ℕ) (hN : 0 < N) : 1 ≤ pi N p ∧ pi N p ≤ N := by
  unfold pi; have := Nat.mod_lt (p + N - 1) hN; omega

lemma pi_mod (N p : ℕ) (hN : 0 < N) : pi N p % N = p % N := by
  unfold pi; rw [modfix p N N hN dvd_rfl, Nat.add_mod_right]

lemma pi_eq (N x y : ℕ) (hN : 0 < N) (h1 : 1 ≤ y) (h2 : y ≤ N) (h : x % N = y % N) :
    pi N x = y := by
  unfold pi
  rw [show x + N - 1 = x + (N - 1) by omega, Nat.add_mod, h, ← Nat.add_mod,
    show y + (N - 1) = y + N - 1 by omega, top_id N y h1 h2]

lemma T_one (N y : ℕ) (hN : 0 < N) (h1 : 1 ≤ y) (h2 : y ≤ N) : T N y 1 % N = (y + 1) % N := by
  by_cases hy : y < N
  · rw [T_rec N y 0 hy, T_zero N y hy, T_top N N _ le_rfl, top_id N (y + 1) (by omega) (by omega)]
  · have : y = N := by omega
    subst this
    rw [T_top y y 1 le_rfl, show 1 + y - 1 = 0 + y by omega, Nat.add_mod_right, Nat.zero_mod,
      Nat.zero_add, Nat.add_comm y 1, Nat.add_mod_right]

theorem hom (N : ℕ) (hN : 0 < N) (hL : Lv N) : ∀ k p, 2 * N - p = k → 1 ≤ p → p ≤ 2 * N →
    ∀ q, T (2 * N) p q % N = T N (pi N p) q % N := by
  have hd : N ∣ 2 * N := Dvd.intro_left 2 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro p hk hp1 hp2 q
  have hpi := pi_in N p hN
  by_cases hp : p < 2 * N
  · induction q with
    | zero => rw [T_zero' _ _ (by omega), T_zero' _ _ hN, Nat.mul_mod_left, Nat.mod_self]
    | succ q ihq =>
      have hx := T_gt (2 * N) p q hp
      have hx' := T_le (2 * N) p q hp
      rw [T_rec _ _ _ hp, ihk _ (by omega) (T (2 * N) p q) rfl (by omega) hx' (p + 1)]
      have hy := T_in N (pi N p) q hN
      rw [pi_eq N _ _ hN hy.1 hy.2 ihq]
      by_cases hq : pi N p < N
      · rw [T_rec N _ q hq]
        congr 1
        apply T_cong N hN hL _ hy.1 hy.2
        rw [Nat.add_mod p, ← pi_mod N p hN, ← Nat.add_mod]
      · have hpN : pi N p = N := by omega
        have hp0 : p % N = 0 := by rw [← pi_mod N p hN, hpN, Nat.mod_self]
        rw [T_cong N hN hL _ hy.1 hy.2 (p + 1) 1 (by rw [Nat.add_mod, hp0, Nat.zero_add, Nat.mod_mod]),
          T_one N _ hN hy.1 hy.2, hpN, T_top N N q le_rfl, T_top N N (q + 1) le_rfl,
          Nat.add_mod ((q + N - 1) % N + 1) 1 N, modfix q N N hN dvd_rfl, ← Nat.add_mod,
          modfix (q + 1) N N hN dvd_rfl]
        ring_nf
  · have hp' : p = 2 * N := by omega
    rw [hp', T_top _ _ _ le_rfl, modfix q (2 * N) N (by omega) hd]
    have : pi N (2 * N) = N := pi_eq N _ _ hN (by omega) le_rfl (by rw [Nat.mul_mod_left, Nat.mod_self])
    rw [this, T_top N N q le_rfl, modfix q N N hN dvd_rfl, Nat.add_mod_right, Nat.add_mod,
      Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

lemma two_cases (N x : ℕ) (hN : 0 < N) (h1 : 1 ≤ x) (h2 : x ≤ 2 * N) (h : x % N = 0) :
    x = N ∨ x = 2 * N := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp at h1
    · exact hc
  have hc2 : c ≤ 2 := by
    by_contra hc
    nlinarith
  interval_cases c <;> simp [Nat.mul_comm]

lemma exists_hit (M p : ℕ) (hp : p < M) : ∃ a, 0 < a ∧ T M p a = M := by
  have claim : ∀ q, (∃ a, 0 < a ∧ T M p a = M) ∨ p + q ≤ T M p q := by
    intro q
    induction q with
    | zero => right; rw [T_zero M p hp]; omega
    | succ q ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases hq : T M p q < M
        · right
          rw [T_rec M p q hp]
          have := T_gt M (T M p q) (p + 1) hq
          omega
        · by_cases hq0 : q = 0
          · subst hq0
            right
            rw [T_rec M p 0 hp, T_zero M p hp, T_top M M _ le_rfl,
              top_id M (p + 1) (by omega) (by omega)]
          · left
            exact ⟨q, by omega, by have := T_le M p q hp; omega⟩
  rcases claim (M + 1) with h | h
  · exact h
  · have := T_le M p (M + 1) hp
    omega

theorem laver_all : ∀ n, Lv (2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro p h1 h2
    have : p = 1 := by simp at h2; omega
    subst this
    simp [T_top]
  | succ n ih =>
    set N := 2 ^ n with hNdef
    have hN : 0 < N := by positivity
    rw [pow_succ, Nat.mul_comm]
    intro p h1 h2
    by_cases hp : p < 2 * N
    · have hhom := hom N hN ih _ p rfl h1 h2
      have hpi := pi_in N p hN
      have f1 : T (2 * N) p N % N = 0 := by
        rw [hhom, ih _ hpi.1 hpi.2, Nat.mod_self]
      have f2 : T (2 * N) p (2 * N) % N = 0 := by
        rw [hhom, two_mul, T_period N hN ih _ hpi.1 hpi.2, ih _ hpi.1 hpi.2, Nat.mod_self]
      have r1 := T_in (2 * N) p N (by omega)
      have r2 := T_in (2 * N) p (2 * N) (by omega)
      have v1 := two_cases N _ hN r1.1 r1.2 f1
      have v2 := two_cases N _ hN r2.1 r2.2 f2
      rcases v2 with h | h
      · exfalso
        rcases v1 with h1' | h1'
        · have det : ∀ r, T (2 * N) p (N + r) = T (2 * N) p (2 * N + r) := by
            intro r
            induction r with
            | zero => rw [Nat.add_zero, Nat.add_zero, h1', h]
            | succ r ihr => rw [← Nat.add_assoc, ← Nat.add_assoc, T_rec _ _ _ hp, T_rec _ _ _ hp, ihr]
          have per : ∀ k, T (2 * N) p (N + k * N) = N := by
            intro k
            induction k with
            | zero => rw [Nat.zero_mul, Nat.add_zero, h1']
            | succ k ihk =>
              rw [show N + (k + 1) * N = 2 * N + k * N by ring, ← det, ihk]
          obtain ⟨a, ha0, ha⟩ := exists_hit (2 * N) p hp
          have mul : ∀ k, T (2 * N) p (a * k) = 2 * N := by
            intro k
            induction k with
            | zero => rw [Nat.mul_zero, T_zero _ _ hp]
            | succ k ihk => rw [Nat.mul_succ, Nat.add_comm, T_hit _ _ _ hp ha, ihk]
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          have := mul N
          rw [show (a' + 1) * N = N + a' * N by ring, per] at this
          omega
        · have := T_hit _ _ N hp h1' N
          rw [← two_mul, h1'] at this
          omega
      · exact h
    · have : p = 2 * N := by omega
      subst this
      rw [T_top _ _ _ le_rfl, top_id _ _ (by omega) le_rfl]

end MO223321Aux

namespace SparseLaver
open OMA.S_mo_221409 MO223321Aux

structure Row where
  exp : ℕ
  digit : ℕ → ℕ

def Row.len (w : Row) := 2 ^ w.exp
def slot (p y : ℕ) := (y - 1) % p + 1
def Row.read (w : Row) (y : ℕ) := w.digit (slot w.len y)

structure Good (n x : ℕ) (w : Row) : Prop where
  bound : w.exp ≤ n
  increasing : ∀ a b, 1 ≤ a → a < b → b ≤ w.len → w.digit a < w.digit b
  first : w.digit 1 = (if x < 2^n then x+1 else 1)
  last : w.digit w.len = 2^n

theorem len_pos (w : Row) : 0 < w.len := by unfold Row.len; positivity
theorem slot_mem {p : ℕ} (hp : 0 < p) (y : ℕ) : 1 ≤ slot p y ∧ slot p y ≤ p := by
  unfold slot; have := Nat.mod_lt (y-1) hp; omega
theorem slot_id {p y : ℕ} (hy : 1 ≤ y) (h : y ≤ p) : slot p y = y := by
  unfold slot; rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem slot_dvd {p y : ℕ} (hp : 0 < p) (hy : 0 < y) (h : p ∣ y) : slot p y = p := by
  obtain ⟨i, rfl⟩ := h
  cases i with
  | zero => simp at hy
  | succ i =>
    unfold slot
    rw [Nat.mul_succ, show p*i+p-1=(p-1)+i*p by rw [Nat.mul_comm p i]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem slot_comp {p q : ℕ} (h : p ∣ q) (y : ℕ) : slot p (slot q y) = slot p y := by
  simp [slot, Nat.mod_mod_of_dvd _ h]

theorem read_id {w : Row} {y : ℕ} (hy : 1 ≤ y) (h : y ≤ w.len) :
    w.read y = w.digit y := by rw [Row.read, slot_id hy h]

theorem Good.range {n x w} (g : Good n x w) {i : ℕ} (hi : 1 ≤ i) (h : i ≤ w.len) :
    1 ≤ w.digit i ∧ w.digit i ≤ 2^n := by
  have hf := g.first
  have hl := g.last
  have hfirst : 1 ≤ w.digit 1 := by split at hf <;> omega
  constructor
  · rcases eq_or_lt_of_le hi with he|he
    · rwa [← he]
    · have := g.increasing 1 i (by decide) he h; omega
  · rcases eq_or_lt_of_le h with he|he
    · rw [he, hl]
    · have := g.increasing i w.len hi he le_rfl; omega

def doubleRow (s : ℕ) (w : Row) : Row :=
  ⟨w.exp + 1, fun i => if i ≤ w.len then w.digit i else w.digit (i - w.len) + s⟩
def upperRow (s : ℕ) (w : Row) : Row := ⟨w.exp, fun i => w.digit i + s⟩
def capRow (s : ℕ) (w : Row) : Row :=
  ⟨w.exp, fun i => if i = w.len then 2*s else w.digit i⟩

@[simp] theorem double_len (s) (w : Row) : (doubleRow s w).len = w.len + w.len := by
  simp [Row.len, doubleRow, pow_succ, Nat.mul_two]
@[simp] theorem upper_len (s) (w : Row) : (upperRow s w).len = w.len := rfl
@[simp] theorem cap_len (s) (w : Row) : (capRow s w).len = w.len := rfl

theorem Good.double {n x w} (g : Good n x w) (hx : x < 2^n) :
    Good (n+1) x (doubleRow (2^n) w) := by
  have hs : 0 < 2^n := by positivity
  have hp := len_pos w
  have hN : 2^(n+1) = 2^n + 2^n := by simp [pow_succ, Nat.mul_two]
  refine ⟨Nat.succ_le_succ g.bound, ?_, ?_, ?_⟩
  · intro a b ha hab hb
    rw [double_len] at hb
    change (if a ≤ w.len then _ else _) < (if b ≤ w.len then _ else _)
    split <;> split
    · exact g.increasing a b ha hab (by assumption)
    · have := g.range ha (show a ≤ w.len by assumption)
      have := g.range (i:=b-w.len) (by omega) (by omega)
      omega
    · omega
    · have := g.increasing (a-w.len) (b-w.len) (by omega) (by omega) (by omega)
      omega
  · simp [doubleRow, show 1 ≤ w.len by omega, g.first, hx, hN, show x < 2^n+2^n by omega]
  · rw [double_len]; change (if _ then _ else _) = _
    simp [show ¬ w.len+w.len ≤ w.len by omega, g.last,hN]

theorem Good.upper {n x w} (g : Good n x w) (hx : x < 2^n) :
    Good (n+1) (x+2^n) (upperRow (2^n) w) := by
  have hN : 2^(n+1) = 2^n + 2^n := by simp [pow_succ, Nat.mul_two]
  refine ⟨Nat.le_succ_of_le g.bound, ?_, ?_, ?_⟩
  · intro a b ha hab hb; exact Nat.add_lt_add_right (g.increasing a b ha hab hb) _
  · simp [upperRow, g.first, hx, hN]; omega
  · change w.digit w.len + _ = _; rw [g.last,hN]

theorem Good.cap {n x w} (g : Good n x w) (hx : x < 2^n) (hp : 1 < w.len) :
    Good (n+1) x (capRow (2^n) w) := by
  have hs : 0 < 2^n := by positivity
  have hN : 2^(n+1) = 2^n + 2^n := by simp [pow_succ, Nat.mul_two]
  refine ⟨Nat.le_succ_of_le g.bound, ?_, ?_, ?_⟩
  · intro a b ha hab hb; change b ≤ w.len at hb
    change (if a = w.len then _ else _) < (if b = w.len then _ else _)
    rw [if_neg (by omega)]; split
    · have := g.range ha (show a ≤ w.len by omega); omega
    · exact g.increasing a b ha hab hb
  · simp [capRow, show 1 ≠ w.len by omega, g.first, hx, hN, show x < 2^n+2^n by omega]
  · rw [cap_len]; simp [capRow, hN, two_mul]

end SparseLaver

namespace SparseLaver
open OMA.S_mo_221409 MO223321Aux

theorem classical_first {n x : ℕ} (hx : x < 2^n) : T (2^n) x 1 = x+1 := by
  rw [T_rec _ x 0 hx, T_zero _ x hx, T_top _ _ _ le_rfl, top_id _ _ (by omega) (by omega)]

theorem exists_classical {n x : ℕ} (hx : IsEntry n x) :
    ∃ w : Row, Good n x w ∧ ∀ y, IsEntry n y → w.read y = T (2^n) x y := by
  obtain ⟨hx1,hxN⟩ := hx
  let N := 2^n
  have hN : 0 < N := by dsimp [N]; positivity
  change x ≤ N at hxN
  by_cases h : x < N
  · have hl := laver_all n x hx1 hxN
    obtain ⟨p,hp,hh⟩ := hit_set (T N x) N (T_zero _ _ h)
      (fun a ha r => T_hit _ _ _ h ha r) ⟨N,hN,hl⟩
    obtain ⟨m,hm,hmp⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((hh N).mp hl)
    let w : Row := ⟨m, T N x⟩
    have hw : w.len = p := hmp.symm
    have hend := (hh p).mpr dvd_rfl
    have hsuc : ∀ a, 1 ≤ a → a < p → T N x a < T N x (a+1) := by
      intro a ha hap
      have hn : T N x a ≠ N := fun he => Nat.not_le_of_gt hap (Nat.le_of_dvd ha ((hh a).mp he))
      rw [T_rec _ _ _ h]
      exact T_gt _ _ _ (lt_of_le_of_ne (T_le _ _ _ h) hn)
    refine ⟨w, ⟨hm, ?_, ?_, ?_⟩, ?_⟩
    · intro a b ha hab hb
      rw [hw] at hb
      change T N x a < T N x b
      induction b,hab using Nat.le_induction with
      | base => exact hsuc a ha (by omega)
      | succ b hab ih => exact lt_trans (ih (by omega)) (hsuc b (by omega) (by omega))
    · change T N x 1 = _
      rw [if_pos h]; exact classical_first h
    · rw [hw]; exact hend
    · intro y hy
      obtain ⟨hy1,hyN⟩ := hy
      have per : ∀ i j, T N x (p*i+j) = T N x j := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro j; rw [show p*(i+1)+j=p+(p*i+j) by ring, T_hit _ _ _ h hend,ih]
      change T N x (slot w.len y) = T N x y
      rw [hw]; unfold slot
      have e := per ((y-1)/p) ((y-1)%p+1)
      rw [← Nat.add_assoc, Nat.div_add_mod] at e
      simpa [Nat.sub_add_cancel hy1] using e.symm
  · have ex : x = N := by omega
    let w : Row := ⟨n, id⟩
    have hw : w.len = N := rfl
    refine ⟨w, ⟨le_rfl, fun _ _ _ hab _ => hab, ?_, rfl⟩, ?_⟩
    · rw [if_neg h]; rfl
    · intro y hy
      rw [read_id (w:=w) hy.1 hy.2, ex, T_top _ _ _ le_rfl, top_id _ _ hy.1 hy.2]
      rfl

noncomputable def baseRow (n x : ℕ) : Row :=
  open Classical in
  if h : IsEntry n x then (exists_classical h).choose else ⟨0,fun _ => 1⟩

theorem base_good {n x : ℕ} (h : IsEntry n x) : Good n x (baseRow n x) := by
  rw [baseRow, dif_pos h]; exact (exists_classical h).choose_spec.1

theorem base_read {n x y : ℕ} (hx : IsEntry n x) (hy : IsEntry n y) :
    (baseRow n x).read y = T (2^n) x y := by
  rw [baseRow, dif_pos hx]; exact (exists_classical hx).choose_spec.2 y hy

end SparseLaver

namespace SparseLaver
open OMA.S_mo_221409 MO223321Aux

theorem slot_add {p x : ℕ} (hx : 1 ≤ x) : slot p (x+p) = slot p x := by
  unfold slot; rw [show x+p-1=(x-1)+p by omega,Nat.add_mod_right]

theorem project_slot {n x : ℕ} (hx : IsEntry (n+1) x) : project n x = slot (2^n) x := by
  obtain ⟨h1,h2⟩ := hx
  rw [pow_succ] at h2
  unfold project; split
  · exact (slot_id h1 (by assumption)).symm
  · rename_i h
    have e : x-2^n+2^n=x := by omega
    conv_rhs => rw [← e,slot_add (by omega),slot_id (by omega) (by omega)]

theorem project_mem {n x : ℕ} (hx : IsEntry (n+1) x) : IsEntry n (project n x) := by
  rw [project_slot hx]; exact slot_mem (by positivity) _

theorem project_low {n x : ℕ} (hx : x ≤ 2^n) : project n x = x := if_pos hx
theorem project_high {n x : ℕ} (hx : 1 ≤ x) : project n (x+2^n) = x := by
  simp [project,show ¬x+2^n≤2^n by omega]

theorem slot_pi {s x : ℕ} (hs : 0 < s) (hx : 1 ≤ x) : slot s x = pi s x := by
  simp [slot,pi,show x+s-1=(x-1)+s by omega]

theorem classical_project {n x y : ℕ} (hx : IsEntry (n+1) x) (hy : IsEntry (n+1) y) :
    project n (T (2^(n+1)) x y) = T (2^n) (project n x) (project n y) := by
  let s := 2^n
  have hs : 0 < s := by dsimp [s]; positivity
  have e : 2^(n+1) = 2*s := by simp [s,pow_succ,Nat.mul_comm]
  have hout : IsEntry (n+1) (T (2^(n+1)) x y) := T_in _ _ _ (by positivity)
  rw [project_slot hout,project_slot hx,project_slot hy,slot_pi hs hout.1,slot_pi hs hx.1,slot_pi hs hy.1]
  have hrow := pi_in s x hs
  apply pi_eq s _ _ hs (T_pos _ _ _ hs) (T_le' _ _ _ hs)
  rw [e,hom s hs (laver_all n) _ x rfl hx.1 (e ▸ hx.2)]
  rw [T_cong s hs (laver_all n) _ hrow.1 hrow.2 y (pi s y) (pi_mod s y hs).symm]

theorem child_column {n y : ℕ} {w : Row} {x : ℕ} (g : Good n x w) (hy : IsEntry (n+1) y) :
    w.read (project n y) = w.read y := by
  rw [project_slot hy]; unfold Row.read
  exact congrArg w.digit (slot_comp (p:=w.len) (pow_dvd_pow 2 g.bound) y)

theorem upper_project {n x y : ℕ} {w : Row} (g : Good n x w) :
    project n ((upperRow (2^n) w).read y) = w.read y := by
  change project n (w.digit (slot w.len y)+2^n) = _
  apply project_high
  exact (g.range (slot_mem (len_pos w) y).1 (slot_mem (len_pos w) y).2).1

theorem cap_project {n x y : ℕ} {w : Row} (g : Good n x w) :
    project n ((capRow (2^n) w).read y) = w.read y := by
  change project n (if slot w.len y = w.len then 2*(2^n) else _) = w.digit (slot w.len y)
  split
  · rename_i e
    rw [e,g.last,two_mul,project_high (n:=n) (x:=2^n) (Nat.one_le_two_pow)]
  · apply project_low
    exact (g.range (slot_mem (len_pos w) y).1 (slot_mem (len_pos w) y).2).2

theorem double_project {n x y : ℕ} {w : Row} (g : Good n x w) :
    project n ((doubleRow (2^n) w).read y) = w.read y := by
  let i := slot (w.len+w.len) y
  have hi := slot_mem (show 0<w.len+w.len by have := len_pos w; omega) y
  change 1 ≤ i ∧ i ≤ w.len+w.len at hi
  have he : slot w.len i = slot w.len y := slot_comp (dvd_add dvd_rfl dvd_rfl) y
  unfold Row.read; rw [double_len]
  change project n (if i ≤ w.len then _ else _) = _
  split
  · rename_i h
    rw [slot_id hi.1 h] at he
    rw [← he]; exact project_low (g.range hi.1 h).2
  · rename_i h
    have h1 : 1 ≤ i-w.len := by omega
    have h2 : i-w.len ≤ w.len := by omega
    have hi' : i = (i-w.len)+w.len := by omega
    conv_lhs at he => rw [hi',slot_add h1,slot_id h1 h2]
    rw [← he]; exact project_high (g.range h1 h2).1

end SparseLaver

namespace SparseLaver
open OMA.S_mo_221409 MO223321Aux

/-- At the base of the construction all rows remain classical. Only the selected
residue can change at later levels. The Boolean selects the alternate first lift. -/
noncomputable def rows (k v : ℕ) (alt : Bool) : ℕ → ℕ → Row
  | 0, x => baseRow 0 x
  | n+1, x =>
    if k ≤ n ∧ slot (2^k) x = v then
      let w := rows k v alt n (project n x)
      if x ≤ 2^n then
        if alt = true ∧ n = k ∧ 1 < w.len then capRow (2^n) w else doubleRow (2^n) w
      else upperRow (2^n) w
    else baseRow (n+1) x

noncomputable def op (k v : ℕ) (alt : Bool) (n x y : ℕ) := (rows k v alt n x).read y

theorem unchanged {k v n x : ℕ} {alt : Bool} (h : n ≤ k ∨ slot (2^k) x ≠ v) :
    rows k v alt n x = baseRow n x := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [rows,if_neg]; omega

theorem residue_project {k n x : ℕ} (hkn : k ≤ n) (hx : IsEntry (n+1) x) :
    slot (2^k) (project n x) = slot (2^k) x := by
  rw [project_slot hx, slot_comp (pow_dvd_pow 2 hkn)]

theorem selected_parent_lt {k n x v : ℕ} (hv : v < 2^k) (hkn : k ≤ n)
    (hx : IsEntry (n+1) x) (hsel : slot (2^k) x = v) : project n x < 2^n := by
  have hm := project_mem hx
  have he := residue_project hkn hx
  obtain ⟨_,hu⟩ := hm
  by_contra! h
  have eq : project n x = 2^n := by omega
  rw [eq,slot_dvd (by positivity) (by positivity) (pow_dvd_pow 2 hkn),hsel] at he
  omega

theorem rows_good {k v : ℕ} (hv : v < 2^k) (alt : Bool) :
    ∀ n x, IsEntry n x → Good n x (rows k v alt n x) := by
  intro n
  induction n with
  | zero => intro x hx; exact base_good hx
  | succ n ih =>
    intro x hx; rw [rows]
    split
    · rename_i h
      have hg := ih _ (project_mem hx)
      have hlt := selected_parent_lt hv h.1 hx h.2
      dsimp only
      split
      · rename_i hlow
        rw [project_low hlow] at hg hlt ⊢
        split
        · rename_i hcap; exact hg.cap hlt hcap.2.2
        · exact hg.double hlt
      · rename_i hhigh
        have he : project n x + 2^n = x := by
          rw [project,if_neg hhigh]; omega
        simpa only [he] using hg.upper hlt
    · exact base_good hx

theorem good_period {k v n x : ℕ} {alt : Bool} (hx : IsEntry n x)
    (g : Good n x (rows k v alt n x)) :
    HasRowPeriod (op k v alt) n x (rows k v alt n x).exp := by
  let w := rows k v alt n x
  refine ⟨hx,g.bound,?_,?_⟩
  · intro a b ha hab hb
    change w.read a < w.read b
    rw [read_id ha (by change b ≤ w.len at hb; omega),read_id (by omega) hb]
    exact g.increasing a b ha hab hb
  · intro y hy _
    change w.digit (slot w.len y) = w.digit (slot w.len (y+w.len))
    rw [slot_add hy]

theorem op_agrees {k v n x y : ℕ} {alt : Bool} (hx : IsEntry n x) (hy : IsEntry n y)
    (h : n ≤ k ∨ slot (2^k) x ≠ v) : op k v alt n x y = T (2^n) x y := by
  rw [op,unchanged h,base_read hx hy]

theorem op_project {k v : ℕ} (hv : v < 2^k) (alt : Bool) (n x y : ℕ)
    (hx : IsEntry (n+1) x) (hy : IsEntry (n+1) y) :
    project n (op k v alt (n+1) x y) = op k v alt n (project n x) (project n y) := by
  have g := rows_good hv alt n _ (project_mem hx)
  by_cases h : k ≤ n ∧ slot (2^k) x = v
  · unfold op; rw [rows,if_pos h]; dsimp only
    rw [child_column g hy]
    split
    · split
      · exact cap_project g
      · exact double_project g
    · exact upper_project g
  · have hc : n+1 ≤ k ∨ slot (2^k) x ≠ v := by omega
    have hp : n ≤ k ∨ slot (2^k) (project n x) ≠ v := by
      by_cases hh : k ≤ n
      · rw [residue_project hh hx]; omega
      · omega
    rw [op_agrees hx hy hc,op_agrees (project_mem hx) (project_mem hy) hp]
    exact classical_project hx hy

theorem family {k v : ℕ} (hv : v < 2^k) (alt : Bool) : IsLaverFamily (op k v alt) := by
  refine ⟨?_,?_,?_,?_,op_project hv alt,?_⟩
  · intro n x y hx _
    have g := rows_good hv alt n x hx
    exact g.range (slot_mem (len_pos _) y).1 (slot_mem (len_pos _) y).2
  · intro n x hx
    have htop : IsEntry n (2^n) := ⟨Nat.one_le_two_pow,le_rfl⟩
    have h : n ≤ k ∨ slot (2^k) (2^n) ≠ v := by
      by_cases hkn : k ≤ n
      · rw [slot_dvd (by positivity) (by positivity) (pow_dvd_pow 2 hkn)]; omega
      · omega
    rw [op_agrees htop hx h,T_top _ _ _ le_rfl,top_id _ _ hx.1 hx.2]
  · intro n x h1 h2
    have g := rows_good hv alt n x ⟨h1,by omega⟩
    rw [op, read_id (by decide) (len_pos _),g.first,if_pos h2]
  · intro n x hx
    have g := rows_good hv alt n x hx
    unfold op Row.read
    rw [slot_dvd (len_pos _) (by positivity) (pow_dvd_pow 2 g.bound),g.last]
  · intro n x hx; exact ⟨_,good_period hx (rows_good hv alt n x hx)⟩

end SparseLaver

namespace SparseLaver
open OMA.S_mo_221409 MO223321Aux Finset
noncomputable section

theorem classical_at_base {k : ℕ} (d : ℕ) {x y : ℕ} (hx : IsEntry (k+d) x)
    (hy : IsEntry (k+d) y) :
    slot (2^k) (T (2^(k+d)) x y) = T (2^k) (slot (2^k) x) (slot (2^k) y) := by
  induction d generalizing x y with
  | zero =>
    simp only [Nat.add_zero] at *
    rw [slot_id (T_pos _ _ _ (by positivity)) (T_le' _ _ _ (by positivity)),
      slot_id hx.1 hx.2,slot_id hy.1 hy.2]
  | succ d ih =>
    have hkn : k ≤ k+d := by omega
    have hT : IsEntry (k+d+1) (T (2^(k+d+1)) x y) := T_in _ _ _ (by positivity)
    rw [← Nat.add_assoc] at hx hy ⊢
    rw [← residue_project hkn hT, classical_project hx hy,
      ih (project_mem hx) (project_mem hy),residue_project hkn hx,residue_project hkn hy]

theorem identity_safe {k v d x y z : ℕ} {alt : Bool}
    (hx : IsEntry (k+d) x) (hy : IsEntry (k+d) y) (hz : IsEntry (k+d) z)
    (hx1 : v < slot (2^k) x) (hx2 : slot (2^k) x < 2^k) (hy1 : v < slot (2^k) y) :
    let f := op k v alt (k+d)
    f x (f y z) = f (f x y) (f x z) := by
  dsimp only
  let N := 2^(k+d)
  have hN : 0<N := by dsimp [N]; positivity
  have hx' : k+d ≤ k ∨ slot (2^k) x ≠ v := Or.inr (by omega)
  have hy' : k+d ≤ k ∨ slot (2^k) y ≠ v := Or.inr (by omega)
  have hxy : k+d ≤ k ∨ slot (2^k) (T N x y) ≠ v := by
    right; change slot (2^k) (T (2^(k+d)) x y) ≠ v
    rw [classical_at_base d hx hy]
    have := T_gt (2^k) _ (slot (2^k) y) hx2; omega
  rw [op_agrees hy hz hy', op_agrees hx hy hx', op_agrees hx hz hx',
    op_agrees hx (T_in N y z hN) hx', op_agrees (T_in N x y hN) (T_in N x z hN) hxy]
  exact LD N hN (laver_all _) _ x rfl hx.1 hx.2 _ y rfl hy.1 hy.2 z

def shift (s : ℕ) : ℕ ↪ ℕ := ⟨fun a => a+s,fun _ _ he => Nat.add_right_cancel he⟩
def safe (k v : ℕ) : ℕ → Finset ℕ
  | 0 => Ioo v (2^k)
  | d+1 => safe k v d ∪ (safe k v d).map (shift (2^(k+d)))

theorem safe_mem {k v : ℕ} (d : ℕ) {x : ℕ} (hx : x ∈ safe k v d) :
    IsEntry (k+d) x ∧ v < slot (2^k) x ∧ slot (2^k) x < 2^k := by
  induction d generalizing x with
  | zero =>
    have h := mem_Ioo.mp hx
    simp only [Nat.add_zero]; rw [slot_id (by omega) (by omega)]
    exact ⟨⟨by omega,by omega⟩,h⟩
  | succ d ih =>
    rw [safe,mem_union,mem_map] at hx
    have hN : 2^(k+(d+1)) = 2^(k+d)+2^(k+d) := by rw [← Nat.add_assoc,pow_succ,Nat.mul_two]
    rcases hx with hx|⟨a,ha,rfl⟩
    · obtain ⟨⟨h1,h2⟩,hr⟩ := ih hx
      exact ⟨⟨h1,hN ▸ (by omega)⟩,hr⟩
    · obtain ⟨⟨h1,h2⟩,hr⟩ := ih ha
      change IsEntry _ (a+2^(k+d)) ∧ _
      have he : slot (2^k) (a+2^(k+d)) = slot (2^k) a := by
        have e := residue_project (show k ≤ k+d by omega)
          (x:=a+2^(k+d)) (⟨by omega,by change a+2^(k+d) ≤ 2^(k+(d+1)); rw [hN]; omega⟩)
        rw [project_high h1] at e; exact e.symm
      exact ⟨⟨by omega,by rw [hN]; omega⟩,he ▸ hr⟩

theorem safe_card (k v d : ℕ) : (safe k v d).card = (2^k-v-1)*2^d := by
  induction d with
  | zero => simp [safe]
  | succ d ih =>
    have hd : Disjoint (safe k v d) ((safe k v d).map (shift (2^(k+d)))) := by
      rw [disjoint_left]; intro x hx hxm
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hxm
      have h1 := (safe_mem d ha).1.1
      have h2 := (safe_mem d hx).1.2
      change a+2^(k+d) ≤ 2^(k+d) at h2
      omega
    rw [safe,card_union_of_disjoint hd,card_map,ih,pow_succ]; ring

def triples (n : ℕ) := (Icc 1 (2^n) : Finset ℕ) ×ˢ ((Icc 1 (2^n)) ×ˢ (Icc 1 (2^n)))
def sat (f : ℕ → ℕ → ℕ) (t : ℕ × ℕ × ℕ) := f t.1 (f t.2.1 t.2.2) = f (f t.1 t.2.1) (f t.1 t.2.2)
instance (f) (t) : Decidable (sat f t) := inferInstanceAs (Decidable (_ = (_ : ℕ)))

theorem all_card (n : ℕ) : (triples n).card = 8^n := by
  simp only [triples,card_product,Nat.card_Icc,Nat.add_sub_cancel]; rw [← mul_pow,← mul_pow]; rfl

theorem density_early {k v n : ℕ} (alt : Bool) (hn : n ≤ k) : density (op k v alt) n = 1 := by
  have hall : (triples n).filter (sat (op k v alt n)) = triples n := by
    apply filter_true_of_mem
    intro t ht
    obtain ⟨hx,hy,hz⟩ := (show IsEntry n t.1 ∧ IsEntry n t.2.1 ∧ IsEntry n t.2.2 from by
      simpa [triples,IsEntry] using ht)
    let N := 2^n
    have hp : 0<N := by dsimp [N]; positivity
    unfold sat
    rw [op_agrees hy hz (Or.inl hn), op_agrees hx hy (Or.inl hn),
        op_agrees hx hz (Or.inl hn), op_agrees hx (T_in N _ _ hp) (Or.inl hn),
        op_agrees (T_in N _ _ hp) (T_in N _ _ hp) (Or.inl hn)]
    exact LD N hp (laver_all n) _ _ rfl hx.1 hx.2 _ _ rfl hy.1 hy.2 _
  change (((triples n).filter (sat (op k v alt n))).card : ℝ) / 8^n = 1
  rw [hall,all_card]; push_cast; exact div_self (by positivity)

theorem density_bound (k v d : ℕ) (alt : Bool) :
    ((2^k-v-1 : ℕ) : ℝ)^2 * (2:ℝ)^(2*d) * (2:ℝ)^(k+d) ≤
      density (op k v alt) (k+d) * (8:ℝ)^(k+d) := by
  let n := k+d
  let A := safe k v d
  let Z : Finset ℕ := Icc 1 (2^n)
  have hs : A ×ˢ (A ×ˢ Z) ⊆ (triples n).filter (sat (op k v alt n)) := by
    intro t ht
    obtain ⟨hx,hy,hz⟩ := (show t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ Z from by simpa using ht)
    obtain ⟨hxe,hx1,hx2⟩ := safe_mem d hx
    obtain ⟨hye,hy1,_⟩ := safe_mem d hy
    have hze : IsEntry n t.2.2 := mem_Icc.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hxe,mem_product.mpr ⟨mem_Icc.mpr hye,hz⟩⟩,
      identity_safe hxe hye hze hx1 hx2 hy1⟩
  have hc := card_le_card hs
  simp only [card_product,A,Z,Nat.card_Icc,Nat.add_sub_cancel,safe_card] at hc
  change _ ≤ (((((triples n).filter (sat (op k v alt n))).card:ℕ):ℝ) / 8^n) * 8^n
  rw [div_mul_cancel₀ _ (by positivity)]
  calc
    _ = (((2^k-v-1)*2^d * (((2^k-v-1)*2^d) * 2^n) : ℕ) : ℝ) := by
      push_cast; rw [show 2*d=d+d by omega,pow_add]; ring
    _ ≤ _ := by exact_mod_cast hc

end
end SparseLaver

namespace SparseLaver
open OMA.S_mo_221409 MO223321Aux Finset

theorem full_of_density_one {f : ℕ → ℕ → ℕ → ℕ} {n : ℕ} (h : 1 ≤ density f n)
    {x y z : ℕ} (hx : IsEntry n x) (hy : IsEntry n y) (hz : IsEntry n z) :
    sat (f n) (x,y,z) := by
  classical
  by_contra hh
  have hm : (x,y,z) ∈ triples n := mem_product.mpr
    ⟨mem_Icc.mpr hx,mem_product.mpr ⟨mem_Icc.mpr hy,mem_Icc.mpr hz⟩⟩
  have hlt := card_lt_card (filter_ssubset.mpr ⟨_,hm,hh⟩)
  rw [all_card] at hlt
  change 1 ≤ (((triples n).filter (sat (f n))).card : ℝ)/8^n at h
  have h' := (le_div_iff₀ (show 0 < (8:ℝ)^n by positivity)).mp h
  rw [one_mul] at h'
  exact (Nat.not_le_of_lt hlt) (by exact_mod_cast h')

theorem growth {k v : ℕ} (h1 : 1 ≤ v) (hv : v < 2^k) (d : ℕ) :
    d ≤ (rows k v false (k+d) v).exp := by
  induction d with
  | zero => omega
  | succ d ih =>
    have hbound : v ≤ 2^(k+d) := le_trans (Nat.le_of_lt hv) (Nat.pow_le_pow_right (by decide) (by omega))
    change d+1 ≤ (rows k v false ((k+d)+1) v).exp
    rw [rows, if_pos ⟨by omega,slot_id h1 (by omega)⟩,project_low hbound]
    dsimp only
    rw [if_pos hbound,if_neg (by simp)]
    exact Nat.succ_le_succ ih

theorem defect {k : ℕ} (hk : 2 < 2^k) :
    ∃ a : Bool, density (op k 1 a) (k+1) < 1 := by
  let H := 2^k
  let w := baseRow k 1
  let p := w.len
  have h1 : IsEntry k 1 := ⟨by decide,by omega⟩
  have g := base_good h1
  have first : w.digit 1 = 2 := by simpa [w,show 1<2^k by omega] using g.first
  have last : w.digit p = H := g.last
  have ppos := len_pos w
  have hp : 1<p := by
    by_contra! h
    have e : p=1 := by change 0<p at ppos; omega
    rw [e,first] at last; change 2<H at hk; omega
  have plen : p ≤ H := Nat.pow_le_pow_right (by decide) g.bound
  have top : 2^(k+1)=H+H := by simp [H,pow_succ,Nat.mul_two]
  have row : ∀ a, rows k 1 a (k+1) 1 = if a=true then capRow H w else doubleRow H w := by
    intro a
    rw [rows,if_pos ⟨le_rfl,slot_id (by decide) h1.2⟩,project_low h1.2]
    dsimp only
    rw [if_pos h1.2,unchanged (Or.inl le_rfl)]
    cases a <;> simp [w,H,show 1 < (baseRow k 1).len from hp]
  let u := w.digit (p-1)
  have hu : 2 ≤ u := by
    rcases eq_or_lt_of_le (show 1 ≤ p-1 by omega) with he|he
    · change 2 ≤ w.digit (p-1); rw [← he,first]
    · have := g.increasing 1 (p-1) (by decide) he (show p-1≤p by omega)
      change w.digit 1 < u at this; omega
  have huH : u ≤ H := (g.range (i:=p-1) (by omega) (by change p-1≤p; omega)).2
  have penult : ∀ a, op k 1 a (k+1) 1 (p-1) = u := by
    intro a; rw [op,row]
    cases a
    · simp only [Bool.false_eq_true,if_false]
      rw [read_id (by omega) (by rw [double_len]; change p-1≤p+p; omega)]
      change (if p-1 ≤ p then _ else _) = u
      rw [if_pos (by omega)]
    · simp only [if_true]
      rw [read_id (by omega) (by change p-1≤p; omega)]
      change (if p-1=p then _ else _) = u
      rw [if_neg (by omega)]
  have endFalse : op k 1 false (k+1) 1 p = H := by
    rw [op,row]; simp only [Bool.false_eq_true,if_false]
    rw [read_id (by omega) (by rw [double_len]; change p ≤ p+p; omega)]
    exact (if_pos (le_refl p)).trans last
  have endTrue : op k 1 true (k+1) 1 p = 2*H := by
    rw [op,row]; simp only [if_true]
    rw [read_id (by omega) (by change p ≤ p; rfl)]
    exact if_pos rfl
  have e1 : IsEntry (k+1) 1 := ⟨by decide,by rw [top]; omega⟩
  have ey : IsEntry (k+1) (p-1) := ⟨by omega,by rw [top]; omega⟩
  have eu : IsEntry (k+1) u := ⟨by omega,by rw [top]; omega⟩
  have e2 : IsEntry (k+1) 2 := ⟨by decide,by rw [top]; omega⟩
  have heq : ∀ a : Bool, 1 ≤ density (op k 1 a) (k+1) →
      op k 1 a (k+1) 1 p = T (2^(k+1)) u 2 := by
    intro a ha
    have hall := family (show 1 < 2^k by omega) a
    have e := full_of_density_one ha e1 ey e1
    change op k 1 a (k+1) 1 (op k 1 a (k+1) (p-1) 1) =
      op k 1 a (k+1) (op k 1 a (k+1) 1 (p-1)) (op k 1 a (k+1) 1 1) at e
    rw [hall.2.2.1 _ _ ey.1 (by rw [top]; omega),Nat.sub_add_cancel (by omega),
      penult a,hall.2.2.1 _ _ e1.1 (by rw [top]; omega)] at e
    rw [e]; exact op_agrees eu e2 (Or.inr (by rw [slot_id (by omega) huH]; omega))
  by_contra! h
  have ea := heq false (h false)
  have eb := heq true (h true)
  rw [endFalse] at ea
  rw [endTrue,← ea] at eb
  change 2 < H at hk; omega

end SparseLaver

namespace SparseLaver
open OMA.S_mo_221409

theorem choose_level {δ : ℝ} (hd : δ < 1) (v : ℕ) :
    ∃ k : ℕ, v+2 < 2^k ∧ δ*((2:ℝ)^k)^2 < (((2^k-v-1:ℕ):ℝ))^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max ((v:ℝ)+2) (2*((v:ℝ)+1)/(1-δ)))
  have hk' : (k:ℝ) < (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self : k < 2^k)
  have h1 := lt_trans (lt_of_le_of_lt (le_max_left _ _) hk) hk'
  have h2 := lt_trans (lt_of_le_of_lt (le_max_right _ _) hk) hk'
  have hn : v+2 < 2^k := by exact_mod_cast h1
  refine ⟨k,hn,?_⟩
  have hh := (div_lt_iff₀ (by linarith : 0 < 1-δ)).mp h2
  have h' := mul_lt_mul_of_pos_right hh (by positivity : 0 < (2:ℝ)^k)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
  nlinarith [sq_nonneg ((v:ℝ)+1)]

theorem uniform_density {δ : ℝ} {k v : ℕ} (hd : δ<1)
    (hb : δ*((2:ℝ)^k)^2 < (((2^k-v-1:ℕ):ℝ))^2) (alt : Bool) (n : ℕ) :
    δ < density (op k v alt) n := by
  by_cases h : n ≤ k
  · rwa [density_early alt h]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    have hh := density_bound k v d alt
    let D := ((2:ℝ)^(2*d))*(2:ℝ)^(k+d)
    have hD : 0<D := by dsimp [D]; positivity
    have e : ((2:ℝ)^k)^2 * D = (8:ℝ)^(k+d) := by
      dsimp [D]
      rw [show (8:ℝ)=2^3 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1; omega
    have hh' := mul_lt_mul_of_pos_right hb hD
    rw [mul_assoc δ, e] at hh'
    dsimp [D] at hh'
    rw [← mul_assoc] at hh'
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hh' hh) (by positivity)

theorem result : type_of% @OMA.S_mo_221409.main := by
  constructor
  · intro δ hd v h1
    obtain ⟨k,hk,hb⟩ := choose_level hd v
    have hv : v < 2^k := by omega
    refine ⟨op k v false,family hv false,fun n => (uniform_density hd hb false n).le,
      fun n => k+n,?_,?_⟩
    · simpa only [Nat.unpaired, Nat.unpair_pair, id_eq] using
        (Nat.Primrec.add.comp (Nat.Primrec.pair (Nat.Primrec.const k) Nat.Primrec.id))
    · intro d
      have hx : IsEntry (k+d) v := ⟨h1,le_trans hv.le (Nat.pow_le_pow_right (by decide) (by omega))⟩
      exact ⟨_,growth h1 hv d,good_period hx (rows_good hv false _ _ hx)⟩
  · intro δ hd
    obtain ⟨k,hk,hb⟩ := choose_level hd 1
    obtain ⟨a,ha⟩ := defect (k:=k) (by omega)
    exact ⟨op k 1 a,family (by omega) a,⟨_,ha⟩,uniform_density hd hb a⟩

end SparseLaver

theorem OMA.solution : type_of% @OMA.S_mo_221409.main := SparseLaver.result
