import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

section
open Finset
namespace H2PrefixProduct
def pack (B : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^i
def rep (B n : ℕ) : ℕ := ∑ i ∈ range n, B^i
def pre (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (i+1), f j
theorem pack_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun i => f (i+1)) n := by
  unfold pack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  simp only [mul_left_comm, mul_comm, mul_assoc, add_comm]
theorem pre_head (f : ℕ → ℕ) (i : ℕ) :
    pre f (i+1) = f 0 + pre (fun j => f (j+1)) i := by
  unfold pre
  rw [sum_range_succ']
  exact add_comm _ _
theorem pack_prefix_head (B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pack B (pre f) (n+1) =
      f 0 * rep B (n+1) + B * pack B (pre (fun j => f (j+1))) n := by
  rw [pack_head]
  simp only [pre_head, pack, add_mul, sum_add_distrib, ← mul_sum, rep]
  rw [sum_range_succ' (f := fun i => B^i)]
  simp only [pow_succ, ← sum_mul, pow_zero, pre, Nat.zero_add, sum_range_one]
  ring
theorem prefix_product (B : ℕ) (n : ℕ) (f : ℕ → ℕ) :
    pack B f n * rep B n ≡ pack B (pre f) n [MOD B^n] := by
  induction n generalizing f with
  | zero => simp [pack, rep, Nat.ModEq]
  | succ n ih =>
    rw [pack_prefix_head, pack_head, add_mul]
    apply Nat.ModEq.add_left
    rw [mul_assoc]
    have h := (ih (fun i => f (i+1))).mul_left' B
    rw [← pow_succ'] at h
    apply Nat.ModEq.trans _ h
    rw [rep, sum_range_succ, mul_add, mul_add]
    apply Nat.ModEq.symm
    rw [show B * (pack B (fun i => f (i+1)) n * B^n) =
        pack B (fun i => f (i+1)) n * B^(n+1) by ring]
    simp [Nat.ModEq, rep]
theorem pack_digits (B t n : ℕ) :
    pack B (fun i => t / B^i % B) n = t % B^n := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ih, pow_succ, Nat.mod_mul]
    ac_rfl
theorem field_of_pack {B n : ℕ} (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : pack B f n / B^i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [pack_head]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun j hj => hf (j+1) (by omega)) i (by omega)
theorem rep_eq {B : ℕ} (hB : 1 < B) (n : ℕ) : rep B n = (B^n-1)/(B-1) := by
  unfold rep
  rw [← geom_sum_mul_of_one_le hB.le n, Nat.mul_div_cancel _ (by omega)]
theorem prefix_field {B t n i : ℕ} (hB : 1 < B) (hi : i < n)
    (f : ℕ → ℕ) (hd : ∀ j < n, t / B^j % B = f j) (hb : ∀ j < n, pre f j < B) :
    (t * ((B^n-1)/(B-1))) / B^i % B = pre f i := by
  have he : pack B f n = t % B^n := by
    rw [← pack_digits]
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a => a * B^j) (hd j (mem_range.mp hj)).symm
  have ht : t ≡ pack B f n [MOD B^n] := he ▸ (Nat.mod_modEq _ _).symm
  have h := ((ht.mul_right (rep B n)).trans (prefix_product B n f)).of_dvd
    (pow_dvd_pow B (show i+1 ≤ n by omega))
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  rw [← rep_eq hB, ← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self,
    field_of_pack (by omega) _ hb i hi]
end H2PrefixProduct
end

section
open Finset
namespace H2Phi
def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card
theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2
    omega
theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ
  congr 1
  apply filter_congr
  intro n _
  constructor
  · intro h m hm
    exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | heq
    · exact h m hlt h2 hmn
    · subst heq
      have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr
            ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)
theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) =
      A.filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | heq
      · exact h2 m hlt h2m
      · subst heq; exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card =
      (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p
        nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hd1 : d ≠ 1 := by omega
        have hq := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c
          omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro d hd h2d hdvd
        exact h3 d hd h2d (hdvd.mul_left p)
  rw [hA, hB]
  omega
theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    have hnot : K ∉ Ico k0 K := by simp
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp)]
      rw [← phi_succ_of_prime hp z]
      ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]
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
namespace H2Count
open H2Phi H2Seg H2Pop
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
namespace H2SegG
open H2Seg H2Pop H2Count
def sieveSegG (A S g : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSegG A S g t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mul g (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))))
def ValidPatG (S g : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, g * (S + e.1) ≤ (g * e.1) * 2 ^ depth ∧
    e.2 = cpat (g * e.1) depth (g * (S + e.1))
theorem testBit_sieveSegG {A S g : ℕ} (hg : 0 < g) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPatG S g e) → ∀ i, i < g * S →
    ((sieveSegG A S g L s).testBit i = true ↔
      (s.testBit i = true ∧ (g ∣ i → ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + i / g) + 1))) := by
  intro L
  induction L with
  | nil => intro s _ i _; simp [sieveSegG]
  | cons e t ih =>
    intro s hv i hi
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hp : 0 < e.1 := by omega
    set r := (A + (e.1 + 1) / 2) % e.1 with hr
    have hrp : r < e.1 := Nat.mod_lt _ hp
    simp only [sieveSegG]
    rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) i hi]
    have hstep : (Nat.land s (Nat.shiftRight e.2 (Nat.mul g
        (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))).testBit i =
        (s.testBit i && (cpat (g * e.1) depth (g * (S + e.1))).testBit (g * r + i)) := by
      rw [hpat]
      show (s &&& (_ >>> (g * r))).testBit i = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hlt : g * r + i < g * (S + e.1) := by nlinarith
    rw [hstep, testBit_cpat (by positivity) hlen hlt]
    have key : g ∣ i → (g * e.1 ∣ g * r + i ↔ e.1 ∣ 2 * (A + i / g) + 1) := by
      intro hgi
      obtain ⟨j, rfl⟩ := hgi
      rw [Nat.mul_div_cancel_left j hg, ← Nat.mul_add, Nat.mul_dvd_mul_iff_left hg,
        dvd_odd_iff hodd, add_comm j r]
    have hnot : ¬ g ∣ i → ¬ (g * e.1 ∣ g * r + i) := by
      intro hgi h
      exact hgi ((Nat.dvd_add_right (dvd_mul_right g r)).mp (dvd_trans (dvd_mul_right g e.1) h))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    by_cases hgi : g ∣ i
    · rw [key hgi]; tauto
    · have := hnot hgi; tauto
theorem testBit_full {g d i : ℕ} (hg : 0 < g) :
    (periodic g d).testBit i = true ↔ (i < g * 2 ^ d ∧ g ∣ i) := by
  rw [testBit_periodic hg]
  simp [Nat.dvd_iff_mod_eq_zero]
theorem segG_count {A d g t k M : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (hg : 0 < g)
    (ht : t ≤ 2 ^ d) (hv : ∀ e ∈ L, ValidPatG (2 ^ d) g e) (hL : Complete k L)
    (hgM : 2 ^ g ≡ 1 [MOD M]) :
    sieveSegG A (2 ^ d) g L (periodic g d) % 2 ^ (g * t) ≡
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card [MOD M] := by
  set s := sieveSegG A (2 ^ d) g L (periodic g d) % 2 ^ (g * t)
  have hbits : ∀ i, s.testBit i = true → g ∣ i := by
    intro i hi
    simp only [s, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hi2 : i < g * 2 ^ d := by nlinarith
    rw [testBit_sieveSegG hg L _ hv i hi2, testBit_full hg] at hi
    exact hi.2.1.2
  have hlt : s < 2 ^ (g * t) := Nat.mod_lt _ (by positivity)
  have hc := modEq_count hgM hbits hlt
  refine hc.trans ?_
  rw [show cntBits s (g * t) = ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card from ?_]
  unfold cntBits
  apply card_bij (fun i _ => A + i / g)
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    have hgi := hbits i hi.2
    simp only [s, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨hi1, hi3, hi4⟩ := hi
    have hi2 : i < g * 2 ^ d := by nlinarith
    rw [testBit_sieveSegG hg L _ hv i hi2, testBit_full hg] at hi4
    obtain ⟨j, rfl⟩ := hgi
    rw [Nat.mul_div_cancel_left j hg] at hi4 ⊢
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
    exact (surv_iff hk (by omega) hL).mp (hi4.2 ⟨j, rfl⟩)
  · intro a ha b hb h
    have ha' := hbits a (mem_filter.mp ha).2
    have hb' := hbits b (mem_filter.mp hb).2
    obtain ⟨u, rfl⟩ := ha'; obtain ⟨v, rfl⟩ := hb'
    rw [Nat.mul_div_cancel_left u hg, Nat.mul_div_cancel_left v hg] at h
    have : u = v := by omega
    rw [this]
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨g * (i - A), ?_, by rw [Nat.mul_div_cancel_left _ hg]; omega⟩
    simp only [mem_filter, mem_range, s, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hlt1 : g * (i - A) < g * t := by
      exact Nat.mul_lt_mul_of_pos_left (by omega) hg
    have hlt2 : g * (i - A) < g * 2 ^ d := lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left g ht)
    refine ⟨hlt1, hlt1, ?_⟩
    rw [testBit_sieveSegG hg L _ hv _ hlt2, testBit_full hg]
    refine ⟨⟨hlt2, dvd_mul_right _ _⟩, fun _ => ?_⟩
    rw [Nat.mul_div_cancel_left _ hg, show A + (i - A) = i by omega]
    exact (surv_iff hk (by omega) hL).mpr h3
end H2SegG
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
theorem pi_mod {z k S W g M : ℕ} (hk : 3 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1)
    (hS : (z + 1) / 2 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    1 + Nat.primeCounting z ≡
      classSum (sieveSeg 0 S (oddPats S k) (2 ^ S - 1) % 2 ^ ((z + 1) / 2)) g W g +
        Nat.primeCounting (k - 1) [MOD M] := by
  have he := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [← he, phi_odd hk]
  have hc := seg_count (A := 0) (S := S) (t := (z + 1) / 2) hk hS (oddPats_valid S k)
    oddPats_complete (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg 0 S (oddPats S k) (2 ^ S - 1) % 2 ^ ((z + 1) / 2))
    (W := W) hg hgM
  rw [hc, zero_add, ← range_eq_Ico] at hcs
  exact (hcs.symm.add_right _)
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
namespace H2Small
open H2Seg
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
open Finset
namespace H2Glue
open H2Phi H2Seg H2Pop H2Count H2Demo H2Bits
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (f a) ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lsum] at ih ⊢; rw [List.map_cons, List.sum_cons, ← ih]; rfl
theorem finset_sum_bits {B N : ℕ} {s : Finset ℕ} (hB : B < 2 ^ N)
    (hs : ∀ n, n ∈ s ↔ B.testBit n = true) {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ n ∈ s, f n = ((bitsDesc N B).map f).sum := by
  obtain ⟨hm, hp, _⟩ := bitsDesc_spec N B hB
  have hnd : (bitsDesc N B).Nodup := hp.imp (fun h => ne_of_gt h)
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext n; rw [List.mem_toFinset, hm, hs]
def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)
def cntTab (T n g W : ℕ) : ℕ := classSum (Nat.mod T (Nat.pow 2 n)) g W g
theorem phi_tab {z k S W g M : ℕ} (hk : 3 ≤ k) (hS : (z + 1) / 2 ≤ S) (hW : S ≤ g * 2 ^ W)
    (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    cntTab (oddTab S k) ((z + 1) / 2) g W ≡ Φ z k [MOD M] := by
  rw [phi_odd hk]
  have hc := seg_count (A := 0) (S := S) (t := (z + 1) / 2) hk hS (oddPats_valid S k)
    oddPats_complete (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg 0 S (oddPats S k) (2 ^ S - 1) % 2 ^ ((z + 1) / 2))
    (W := W) hg hgM
  rw [hc, zero_add, ← range_eq_Ico] at hcs
  exact hcs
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
open Finset ArithmeticFunction
namespace H2Lmo
open H2Phi
def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)
theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) : moebius (p * m) = - moebius m := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm),
    moebius_apply_prime hp]
  ring
theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hdisj : Disjoint (SFP P y) ((SFP P (y / p)).image (p * ·)) := by
    rw [disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn'
    simp only [SFP, mem_filter, mem_Icc] at hn hm
    have hm0 : m ≠ 0 := by omega
    have : p ∈ (p * m).primeFactors := by
      rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors]; simp
    exact hPp (hn.2.2 p this)
  have hinj : Set.InjOn (p * ·) (SFP P (y / p) : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [← sum_image hinj, ← sum_union hdisj]
  congr 1
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hsq, hP⟩
    by_cases hpn : p ∣ n
    · right
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h1
      obtain ⟨_, _, hsqm⟩ := Nat.squarefree_mul_iff.mp hsq
      have hcop := (Nat.squarefree_mul_iff.mp hsq).1
      have hpm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
      refine ⟨m, ⟨⟨by omega, ?_⟩, hsqm, ?_⟩, rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      · intro q hq
        have hq' : q ∈ (p * m).primeFactors := by
          rw [Nat.primeFactors_mul hp0 hm0]; exact mem_union_right _ hq
        rcases hP q hq' with h | h
        · exact h
        · subst h
          exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
    · left
      refine ⟨⟨h1, h2⟩, hsq, fun q hq => ?_⟩
      rcases hP q hq with h | h
      · exact h
      · subst h; exact absurd (Nat.dvd_of_mem_primeFactors hq) hpn
  · rintro (⟨⟨h1, h2⟩, hsq, hP⟩ | ⟨m, ⟨⟨h1, h2⟩, hsq, hP⟩, rfl⟩)
    · exact ⟨⟨h1, h2⟩, hsq, fun q hq => Or.inl (hP q hq)⟩
    · have hm0 : m ≠ 0 := by omega
      have hpm : ¬ p ∣ m := by
        intro hdvd
        have := hP p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)
        exact hPp this
      refine ⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self y p
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact Nat.squarefree_mul_iff.mpr
          ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm, hp.prime.squarefree, hsq⟩
      · intro q hq
        rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact Or.inr (mem_singleton.mp h)
        · exact Or.inl (hP q h)
def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y,
    if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z
theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩
theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by
  unfold SFP; simp
theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩
    by_contra hn
    have hn1 : n ≠ 1 := hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn1
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩
theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h
  simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p,
    ← Nat.div_div_eq_div_mul]
  ring
theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p)
      (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega)]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by
    rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
theorem inner_self {p : ℕ} (hp : p.Prime) {y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner
  rw [SFP_empty_factors _ (fun q _ => by omega) hy]
  simp
theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec
    rw [h1]
    simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hk hy, ← sum_sub_distrib]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]
        ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]
        ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord
        rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by
            rcases (show q < k ∨ q = k by omega) with h | h
            · exact h
            · exact absurd (h ▸ hq) hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec
        rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl
        intro r _
        unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by
            rcases (show q < k ∨ q = k by omega) with h' | h'
            · exact h'
            · exact absurd (h' ▸ hq) hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]
end H2Lmo
end

section
open Finset
namespace H2Masks
open H2Seg H2Small H2Mu H2Enum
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
theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    H2Lmo.Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm =>
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : H2Lmo.SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold H2Lmo.SFP
    apply filter_congr
    intro n hn
    simp only [mem_Icc] at hn
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun q hq => ?_⟩
      have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      omega
  unfold H2Lmo.Ord
  rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      ArithmeticFunction.moebius n * ((x / n : ℕ) : ℤ) =
        (if ArithmeticFunction.moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hn.2]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (posMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · apply sum_enum (hle _ (negMask_lt y s PL))
    intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩
    · intro h
      have hn := mask_bit_le (negMask_lt y s PL) h
      obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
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
noncomputable def leafMaskR (sgn rough a b : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (Nat.land sgn rough) a) (Nat.pow 2 (Nat.sub b a))
noncomputable def InnerR (r k y z a b : ℕ) : ℤ :=
  ∑ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < k) y).filter (fun n => a ≤ n ∧ n < b),
    if y < n * r then ArithmeticFunction.moebius n * ((H2Phi.Φ (z / (n * r)) r : ℕ) : ℤ) else 0
theorem inner_range_eq {y s d r x M : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime)
    {a b : ℕ} (ha : y / r + 1 ≤ a) (hb : b ≤ y + 1)
    (F : ℕ → ℕ) (hF : ∀ n, a ≤ n → n < b → (F n : ℤ) ≡ (H2Phi.Φ (x / (n * r)) r : ℤ) [ZMOD M]) :
    InnerR r (y + 1) y x a b ≡
      ((enumAcc d (leafMaskR (posMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) a b)
          a []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMaskR (negMask y s PL) (roughMask (y + 1) (PL.filter (· ≤ r))) a b)
          a []).map (fun n => (F n : ℤ))).sum [ZMOD M] := by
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
  have hlt : ∀ sg, leafMaskR sg R a b < 2 ^ 2 ^ d := by
    intro sg
    unfold leafMaskR
    show ((sg &&& R) >>> a) % 2 ^ (b - a) < _
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (by generalize y / r = Q at *; omega))
  have hbit : ∀ sg n, a ≤ n → ((leafMaskR sg R a b).testBit (n - a) =
      (decide (n < b) && sg.testBit n && R.testBit n)) := by
    intro sg n hn
    unfold leafMaskR
    show (((sg &&& R) >>> a) % 2 ^ (b - a)).testBit _ = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, show a + (n - a) = n by generalize y / r = Q at *; omega]
    have : (n - a < b - a) ↔ n < b := by generalize y / r = Q at *; omega
    simp only [this, Bool.and_assoc]
  have hdiv : ∀ n, a ≤ n → y < n * r := by
    intro n hn
    have := (Nat.div_lt_iff_lt_mul hr.pos).mp (show y / r < n by generalize y / r = Q at *; omega)
    linarith
  have hmem : ∀ n, n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => a ≤ n ∧ n < b) ↔
      (a ≤ n ∧ n < b ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n
    simp only [H2Lmo.SFP, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨h5, h6, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, by generalize y / r = Q at *; omega⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, h1, h2⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold InnerR
  have hsplit : ∀ n ∈ (H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => a ≤ n ∧ n < b),
      (if y < n * r then ArithmeticFunction.moebius n * ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) =
        (if ArithmeticFunction.moebius n = 1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) -
        (if ArithmeticFunction.moebius n = -1 then ((H2Phi.Φ (x / (n * r)) r : ℕ) : ℤ) else 0) := by
    intro n hn
    obtain ⟨h1, _, hsq, _⟩ := (hmem n).mp hn
    rw [if_pos (hdiv n h1)]
    have hmu : ArithmeticFunction.moebius n = 1 ∨ ArithmeticFunction.moebius n = -1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  refine Int.ModEq.sub ?_ ?_
  · rw [← sum_enum (hlt _) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => a ≤ n ∧ n < b)).filter (fun n => ArithmeticFunction.moebius n = 1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n h1 h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true, testBit_posMask hPL hs (by generalize y / r = Q at *; omega),
          hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)]
        exact ⟨⟨by simpa using h2, by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true] at h2
        obtain ⟨⟨h2a, h2b⟩, h2c⟩ := h2
        have hnb : n < b := by simpa using h2a
        rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), ] at h2b
        rw [hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2c
        exact ⟨⟨h1, hnb, h2b.2.1, h2c⟩, h2b.2.2⟩
  · rw [← sum_enum (hlt _) (s := ((H2Lmo.SFP (fun q => r < q ∧ q < y + 1) y).filter
      (fun n => a ≤ n ∧ n < b)).filter (fun n => ArithmeticFunction.moebius n = -1))]
    · exact Int.ModEq.symm (sum_modEq _ _ _ (fun n hn => by
          obtain ⟨h1, h2, _, _⟩ := (hmem n).mp (mem_filter.mp hn).1
          exact hF n h1 h2))
    · intro n
      rw [mem_filter, hmem]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨h1, ?_⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true, testBit_negMask hPL hs (by generalize y / r = Q at *; omega),
          hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)]
        exact ⟨⟨by simpa using h2, by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
      · rintro ⟨h1, h2⟩
        rw [hbit _ n h1, Bool.and_eq_true, Bool.and_eq_true] at h2
        obtain ⟨⟨h2a, h2b⟩, h2c⟩ := h2
        have hnb : n < b := by simpa using h2a
        rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega)] at h2b
        rw [hRbit n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2c
        exact ⟨⟨h1, hnb, h2b.2.1, h2c⟩, h2b.2.2⟩
theorem innerR_split {r k y z a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    InnerR r k y z a b + InnerR r k y z b c = InnerR r k y z a c := by
  unfold InnerR
  rw [← sum_union]
  · congr 1; ext n; simp only [mem_filter, mem_union]; constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hn : n < b
      · exact Or.inl ⟨h1, h2, hn⟩
      · exact Or.inr ⟨h1, by omega, h3⟩
  · rw [disjoint_left]; intro n h1 h2; simp only [mem_filter] at h1 h2; omega
theorem innerR_full {r y z : ℕ} (hr : 0 < r) :
    InnerR r (y + 1) y z (y / r + 1) (y + 1) = H2Lmo.Inner r (y + 1) y z := by
  unfold InnerR H2Lmo.Inner
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  simp only [H2Lmo.SFP, mem_filter, mem_Icc] at hn
  by_cases h : y / r + 1 ≤ n
  · rw [if_pos ⟨h, by omega⟩]
  · rw [if_neg (fun h' => h h'.1)]
    have : ¬ y < n * r := by
      intro hlt
      have := (Nat.div_lt_iff_lt_mul hr).mpr hlt
      omega
    rw [if_neg this]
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
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes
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
theorem Fc_seg_lo {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hkY : k ≤ Y) (hA : Y ≤ 2 * A + 1) (hend : 2 * (A + S) < k ^ 2)
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  have hc := seg_count (A := A) (S := S) (t := t) hk ht primePats_valid
    (primePats_complete (S := S) hPL hk) (g * 2 ^ W) hW
  have hcs := classSum_count (s := sieveSeg A S (primePats S PL) (2 ^ S - 1) % 2 ^ t)
    (W := W) hg hgM
  rw [hc] at hcs
  have hsame : ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))) =
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))) := by
    apply filter_congr
    intro i hi
    simp only [mem_Ico] at hi
    exact surv_eq_of_prime_range (by omega) hkY (by omega) (by nlinarith)
  rw [hsame] at hcs
  have hsplit : Fc Y (A + t) = Fc Y A +
      ((Ico A (A + t)).filter (fun i => Surv Y (2 * i + 1))).card := by
    unfold Fc
    have hr : range (A + t) = range A ∪ Ico A (A + t) := by
      ext i; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd : Disjoint (range A) (Ico A (A + t)) := by
      rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hr, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  rw [hsplit]
  exact Nat.ModEq.add_left _ hcs.symm
theorem Fc_seg_gen {A S t k Y W g M : ℕ} {PL : List ℕ} (hPL : PrimeList (k - 1) PL) (hk : 3 ≤ k)
    (hcase : k = Y ∨ (k ≤ Y ∧ Y ≤ 2 * A + 1 ∧ 2 * (A + S) < k ^ 2))
    (ht : t ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    Fc Y (A + t) ≡ Fc Y A + classSum (segTab A S PL % 2 ^ t) g W g [MOD M] := by
  rcases hcase with rfl | ⟨h1, h2, h3⟩
  · exact Fc_seg hPL hk ht hW hg hgM
  · exact Fc_seg_lo hPL hk h1 h2 h3 ht hW hg hgM
theorem primeList_filter {y z : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (hz : z ≤ y) :
    PrimeList z (PL.filter (fun p => Nat.ble p z)) := by
  constructor
  · exact hPL.nodup.filter _
  · intro p
    rw [List.mem_filter, hPL.mem, Nat.ble_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
end H2SegT
end

section
open Finset H2Seg H2SegT H2Count H2SegG H2PrefixProduct H2Masks H2Demo
namespace H2PackedRank
def entry (S g p : ℕ) : ℕ × ℕ :=
  (p, cpat (Nat.mul g p) (depthOf S p) (Nat.mul g (Nat.add S p)))
noncomputable def pats (S g : ℕ) (PL : List ℕ) :=
  lmap (entry S g) (PL.filter fun p => Nat.beq (Nat.mod p 2) 1)
theorem valid {S g : ℕ} {PL : List ℕ} : ∀ e ∈ pats S g PL, ValidPatG S g e := by
  intro e he
  unfold pats at he
  rw [lmap_eq] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,h⟩ := List.mem_filter.mp hp
  have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true h
  refine ⟨ho,depthOf S p,?_,rfl⟩
  have hp : 0 < p := by omega
  have ha := Nat.lt_mul_div_succ (S+p) hp
  have hb := @Nat.lt_log2_self ((S+p)/p)
  change g*(S+p) ≤ g*p*2^(Nat.log2 ((S+p)/p)+1)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left g (ha.le.trans (Nat.mul_le_mul_left p hb))
theorem complete {S g k : ℕ} {PL : List ℕ} (hp : PrimeList (k-1) PL) (hk : 3 ≤ k) :
    Complete k (pats S g PL) := by
  unfold pats
  rw [lmap_eq]
  constructor
  · intro e he
    obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp he
    obtain ⟨h,hodd⟩ := List.mem_filter.mp hpMem
    obtain ⟨hpr,hlt⟩ := (hp.mem p).mp h
    have := hpr.two_le
    have ho : p % 2 = 1 := Nat.eq_of_beq_eq_true hodd
    change 3 ≤ p ∧ p < k
    omega
  · intro p hpr h3 hlt
    refine ⟨entry S g p, List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨(hp.mem p).mpr ⟨hpr,by omega⟩,?_⟩,rfl⟩,rfl⟩
    exact Nat.beq_eq.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
noncomputable def tab (A d g : ℕ) (PL : List ℕ) :=
  sieveSegG A (Nat.pow 2 d) g (pats (Nat.pow 2 d) g PL) (periodic g d)
private theorem bit_one {b : ℕ} (hb : b ≠ 0) : (1 : ℕ).testBit b = false :=
  Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hb)
theorem field {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hg : 0 < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    tab A d g PL / (2^g)^j % 2^g = if Surv k (2*(A+j)+1) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < g
  · simp only [hb, decide_true, Bool.true_and]
    have hlim : g*j+b < g*2^d := by
      calc
        g*j+b < g*(j+1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := Nat.mul_le_mul_left g hj
    have he := testBit_sieveSegG (A := A) hg (pats (2^d) g PL) (periodic g d)
      valid (g*j+b) hlim
    rw [testBit_full hg] at he
    by_cases h0 : b = 0
    · subst b
      simp only [Nat.add_zero, dvd_mul_right, Nat.mul_div_cancel_left _ hg,
        true_implies, true_and, hlim] at he
      rw [surv_iff hk (by omega) (complete hPL hk)] at he
      have hjg := Nat.mul_lt_mul_of_pos_left hj hg
      simp only [hjg, and_self, true_and] at he
      by_cases hs : Surv k (2*(A+j)+1)
      · simpa [hs, tab] using he.mpr hs
      · simpa [hs, tab] using Bool.eq_false_iff.mpr (fun h => hs (he.mp h))
    · have hnd : ¬g ∣ g*j+b := by
        rw [Nat.dvd_add_right (dvd_mul_right g j)]
        exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hb
      have hfalse := Bool.eq_false_iff.mpr (fun h => hnd (he.mp h).1.2)
      simpa [tab, bit_one h0, hfalse] using
        (show false = (if Surv k (2*(A+j)+1) then 1 else 0 : ℕ).testBit b by
          split <;> simp [bit_one h0])
  · have hb0 : b ≠ 0 := by omega
    simp only [hb, decide_false, Bool.false_and]
    split <;> simp [bit_one hb0]
noncomputable def packed (A d g : ℕ) (PL : List ℕ) : ℕ :=
  Nat.mul (tab A d g PL)
    (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul g (Nat.pow 2 d))) 1) (Nat.sub (Nat.pow 2 g) 1))
def atField (v g j : ℕ) := Nat.mod (Nat.shiftRight v (Nat.mul g j)) (Nat.pow 2 g)
theorem count_prefix {A d g k : ℕ} {PL : List ℕ} (hk : 3 ≤ k) (hd : d < g)
    (hPL : PrimeList (k-1) PL) {j : ℕ} (hj : j < 2^d) :
    Fc k (A+(j+1)) = Fc k A + atField (packed A d g PL) g j := by
  let f := fun i => if Surv k (2*(A+i)+1) then 1 else 0
  have hb : ∀ i < 2^d, pre f i < 2^g := by
    intro i hi
    have hle : pre f i ≤ ∑ _a ∈ range (i+1), 1 := by
      apply sum_le_sum
      intro a _
      dsimp [f]
      split <;> decide
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hle
    exact lt_of_le_of_lt (hle.trans hi) (Nat.pow_lt_pow_right (by decide) hd)
  have hf := prefix_field (t := tab A d g PL) (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : g ≠ 0))
    hj f (fun _ hj => field hk (by omega) hPL hj) hb
  have hev : atField (packed A d g PL) g j = pre f j := by
    change ((tab A d g PL * ((2^(g*2^d)-1)/(2^g-1))) >>> (g*j)) % 2^g = _
    rw [Nat.shiftRight_eq_div_pow]
    simpa only [← pow_mul] using hf
  rw [hev]
  unfold Fc pre
  simp only [card_filter]
  rw [sum_range_add]
end H2PackedRank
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
theorem lsum_cast (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]
end H2TargetOrd
end

section
open Finset H2Lmo H2Phi ArithmeticFunction
namespace H2PrimeLevels
theorem cofactors {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) :
    SFP (fun q => r < q ∧ q < y+1) y = insert 1 ((Ioc r y).filter Nat.Prime) := by
  classical
  ext n
  simp only [SFP, mem_filter, mem_Icc, mem_insert, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hny⟩, _, hf⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hm := Nat.minFac_prime h1
    have hmin := (hf _ (Nat.mem_primeFactors.mpr ⟨hm, n.minFac_dvd, by omega⟩)).1
    have hp : n.Prime := by
      by_contra h
      have hsq := Nat.minFac_sq_le_self hn h
      nlinarith [Nat.mul_self_lt_mul_self hmin]
    exact Or.inr ⟨⟨by simpa [hp.minFac_eq] using hmin, hny⟩, hp⟩
  · rintro (rfl | ⟨⟨hrn, hny⟩, hp⟩)
    · simp [show 1 ≤ y by omega]
    · refine ⟨⟨by omega,hny⟩, hp.squarefree, ?_⟩
      intro q hq
      have hqp : q = n := by simpa [hp.primeFactors] using hq
      omega
theorem inner_primes {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2) (x : ℕ) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, (Φ (x/(p*r)) r : ℤ) := by
  classical
  unfold H2Lmo.Inner
  rw [cofactors hr hy hsmall, sum_insert (by simp [show ¬r < 1 by omega])]
  simp only [one_mul, if_neg (not_lt.mpr hy), zero_add, ← sum_neg_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, _⟩, hprime⟩ := hp
  rw [if_pos (by nlinarith), moebius_apply_prime hprime]
  ring
theorem inner_easy {r y x : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r^2)
    (hx : y^3 ≤ x) (hfour : x ≤ r^4) :
    Inner r (y+1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime,
      (1 + (Nat.primeCounting (x/(p*r)) : ℤ) - Nat.primeCounting (r-1)) := by
  rw [inner_primes hr hy hsmall]
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  obtain ⟨⟨hrp, hpy⟩, _⟩ := hp
  have hd : 0 < p*r := Nat.mul_pos (by omega) (by omega)
  have hlow : r ≤ x/(p*r) := (Nat.le_div_iff_mul_le hd).mpr (le_trans
    (show r*(p*r) ≤ y^3 by rw [show y^3 = y*(y*y) by ring]; gcongr) hx)
  have hhigh : x/(p*r) < r^2 := Nat.div_lt_of_lt_mul (lt_of_le_of_lt hfour
    (show r^4 < p*r*r^2 by
      rw [show r^4 = r*r*r^2 by ring]
      gcongr))
  have h := phi_easy hr hhigh (by omega : r ≤ x/(p*r)+1)
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hi
  linarith
end H2PrimeLevels
end

section
open Finset
namespace H2Query
open H2Pop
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
def qAns (T c t g W w : ℕ) : ℕ :=
  let o := Nat.mul (Nat.div t (Nat.pow 2 c)) (Nat.pow 2 c)
  Nat.add (classSum (Nat.mod T (Nat.pow 2 o)) g W g)
    (classSum (Nat.mod (Nat.mod (Nat.shiftRight T o) (Nat.pow 2 (Nat.pow 2 c))) (Nat.pow 2 (Nat.sub t o))) g w g)
theorem qAns_spec {T c t g W w M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M])
    (ht : t ≤ g * 2 ^ W) (hc : 2 ^ c ≤ g * 2 ^ w) :
    qAns T c t g W w ≡ classSum (T % 2 ^ t) g W g [MOD M] := by
  set C := 2 ^ c with hC
  set o := t / C * C with ho
  have hCpos : 0 < C := by positivity
  have hot : o ≤ t := Nat.div_mul_le_self t C
  have htC : t < o + C := by
    have := Nat.lt_mul_div_succ t hCpos; rw [ho]; nlinarith
  have e := cnt_split (T := T) (o := o) (t := t) (C := C) (N1 := g * 2 ^ W) (N2 := g * 2 ^ W)
    (N3 := g * 2 ^ w) hot htC.le ht (le_trans hot ht) (by omega)
  have a1 := classSum_count (s := T % 2 ^ o) (W := W) hg hgM
  have a2 := classSum_count (s := (T >>> o) % 2 ^ C % 2 ^ (t - o)) (W := w) hg hgM
  have a3 := classSum_count (s := T % 2 ^ t) (W := W) hg hgM
  show classSum (T % 2 ^ o) g W g + classSum ((T >>> o) % 2 ^ C % 2 ^ (t - o)) g w g ≡ _ [MOD M]
  rw [e] at a3
  exact (a1.add a2).trans a3.symm
end H2Query
namespace H2Query
open H2Pop
def mkC (T g W w C o : ℕ) : ℕ × ℕ × ℕ :=
  (o, classSum (Nat.mod T (Nat.pow 2 o)) g W g, Nat.mod (Nat.shiftRight T o) (Nat.pow 2 C))
noncomputable def chunksD (T g W w C o0 : ℕ) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun k ih => mkC T g W w C (Nat.add o0 (Nat.mul k C)) :: ih) n
theorem mem_chunksD {T g W w C o0 : ℕ} : ∀ (n : ℕ) (e : ℕ × ℕ × ℕ), e ∈ chunksD T g W w C o0 n →
    ∃ o, e = mkC T g W w C o := by
  intro n
  induction n with
  | zero => intro e h; simp [chunksD] at h
  | succ n ih =>
    intro e h
    change e ∈ mkC T g W w C (o0 + n * C) :: chunksD T g W w C o0 n at h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨_, h⟩
    · exact ih e h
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
noncomputable def csum (T g W : ℕ) (qs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ ih => Nat.add (classSum (T % 2 ^ t) g W g) ih) qs
theorem chunk_ans1 {T g W w C o t M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M])
    (hot : o ≤ t) (htC : t < o + C) (ht : t ≤ g * 2 ^ W) (hC : C ≤ g * 2 ^ w) :
    classSum (T % 2 ^ o) g W g + classSum ((T >>> o) % 2 ^ C % 2 ^ (t - o)) g w g ≡
      classSum (T % 2 ^ t) g W g [MOD M] := by
  have e := cnt_split (T := T) (o := o) (t := t) (C := C) (N1 := g * 2 ^ W) (N2 := g * 2 ^ W)
    (N3 := g * 2 ^ w) hot htC.le ht (le_trans hot ht) (by omega)
  have a1 := classSum_count (s := T % 2 ^ o) (W := W) hg hgM
  have a2 := classSum_count (s := (T >>> o) % 2 ^ C % 2 ^ (t - o)) (W := w) hg hgM
  have a3 := classSum_count (s := T % 2 ^ t) (W := W) hg hgM
  rw [e] at a3
  exact (a1.add a2).trans a3.symm
theorem walkD_spec {T g W w C M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) (hC : C ≤ g * 2 ^ w) :
    ∀ (fuel : ℕ) (cs : List (ℕ × ℕ × ℕ)) (qs : List ℕ), (∀ e ∈ cs, ∃ o, e = mkC T g W w C o) →
    (∀ t ∈ qs, t ≤ g * 2 ^ W) → walkD T g W w C fuel cs qs ≡ csum T g W qs [MOD M] := by
  intro fuel
  induction fuel with
  | zero =>
    intro cs qs _ _
    induction qs with
    | nil => rfl
    | cons t qs ih => exact Nat.ModEq.add_left _ (ih (fun t h => by simp_all))
  | succ fuel ih =>
    intro cs qs hcs hqs
    cases qs with
    | nil => rfl
    | cons t qs' =>
      have hqs' : ∀ t ∈ qs', t ≤ g * 2 ^ W := fun t h => hqs t (by simp [h])
      have ht : t ≤ g * 2 ^ W := hqs t (by simp)
      cases cs with
      | nil =>
        show classSum (T % 2 ^ t) g W g + walkD T g W w C fuel [] qs' ≡ _ [MOD M]
        exact Nat.ModEq.add_left _ (ih [] qs' (by simp) hqs')
      | cons e cs' =>
        obtain ⟨o, rfl⟩ := hcs e (by simp)
        have hcs' : ∀ e ∈ cs', ∃ o, e = mkC T g W w C o := fun e he => hcs e (by simp [he])
        have ihr := ih (mkC T g W w C o :: cs') qs' hcs hqs'
        show Bool.rec (walkD T g W w C fuel cs' (t :: qs'))
          (Bool.rec (Nat.add (classSum (Nat.mod T (Nat.pow 2 t)) g W g) (walkD T g W w C fuel (mkC T g W w C o :: cs') qs'))
            (Nat.add (Nat.add (mkC T g W w C o).2.1 (classSum (Nat.mod (mkC T g W w C o).2.2
              (Nat.pow 2 (Nat.sub t (mkC T g W w C o).1))) g w g)) (walkD T g W w C fuel (mkC T g W w C o :: cs') qs'))
            (Nat.blt t (Nat.add (mkC T g W w C o).1 C)))
          (Nat.ble (mkC T g W w C o).1 t) ≡ _ [MOD M]
        rw [show (mkC T g W w C o).1 = o from rfl]
        cases h1 : Nat.ble o t with
        | false => exact ih cs' (t :: qs') hcs' hqs
        | true =>
          cases h2 : Nat.blt t (Nat.add o C) with
          | false => exact Nat.ModEq.add_left _ ihr
          | true =>
            have hot : o ≤ t := Nat.le_of_ble_eq_true h1
            have htC : t < o + C := Nat.blt_eq.mp h2
            show classSum (T % 2 ^ o) g W g + classSum ((T >>> o) % 2 ^ C % 2 ^ (t - o)) g w g +
              walkD T g W w C fuel (mkC T g W w C o :: cs') qs' ≡ _ [MOD M]
            exact (chunk_ans1 hg hgM hot htC ht hC).add ihr
end H2Query
end

section
open Finset
namespace H2P2
open H2Phi H2Seg H2Pop H2Count H2Demo H2Glue H2Enum H2Masks H2Primes H2SegT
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
theorem p2_terms {x k A S W g M kt : ℕ} {PL : List ℕ} (hPL : PrimeList (kt - 1) PL) (hk : 3 ≤ k)
    (hkt : 3 ≤ kt) (hcase : kt = k ∨ (kt ≤ k ∧ k ≤ 2 * A + 1 ∧ 2 * (A + S) < kt ^ 2))
    (hW : S ≤ g * 2 ^ W) (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) (lp : List ℕ)
    (hlp : ∀ p ∈ lp, A ≤ (x / p + 1) / 2 ∧ (x / p + 1) / 2 < A + S ∧ x / p < k ^ 2 ∧ k ≤ x / p + 1) :
    (lp.map (fun p => ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ))).sum ≡
      (lp.length : ℤ) * ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
        (lp.map (fun p => ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ))).sum
        [ZMOD M] := by
  induction lp with
  | nil => simp
  | cons p t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hlp p (by simp)
    have iht := ih (fun q hq => hlp q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have he := phi_easy (z := x / p) (k := k) (by omega) h3 h4
    have hf := Fc_seg_gen (A := A) (S := S) (t := (x / p + 1) / 2 - A) (Y := k) (W := W) (g := g)
      (M := M) hPL hkt hcase (by omega) hW hg hgM
    rw [show A + ((x / p + 1) / 2 - A) = (x / p + 1) / 2 by omega, ← phi_Fc hk] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    have hterm : ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡
        ((Fc k A : ℤ) + (Nat.primeCounting (k - 1) : ℤ)) +
          ((classSum (segTab A S PL % 2 ^ ((x / p + 1) / 2 - A)) g W g : ℕ) : ℤ) [ZMOD M] := by
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at this hf' ⊢
      rw [← this]
      have := hf'.add_right ((Nat.primeCounting (k - 1) : ℤ))
      refine this.trans ?_
      unfold Int.ModEq; ring_nf
    refine (hterm.add iht).trans ?_
    unfold Int.ModEq; push_cast; ring_nf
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
noncomputable def p2step (x Y K S W g M kp c : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (lsum (fun p => classSum (Nat.mod T (Nat.pow 2 (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)))) g W g) ps)) M)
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
theorem lsum_cast' (f : ℕ → ℕ) (l : List ℕ) :
    ((lsum f l : ℕ) : ℤ) = (l.map (fun a => (f a : ℤ))).sum := by
  rw [lsum_eq]; induction l with
  | nil => simp
  | cons a t ih => simp [ih]
theorem lsum_one (l : List ℕ) : lsum (fun _ => 1) l = l.length := by
  rw [lsum_eq]; induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring
theorem p2_step {x Y K S W g M kp c : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g)
    (hgM : 2 ^ g ≡ 1 [MOD M]) (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2step x Y K S W g M kp c PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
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
  have hterms := p2_terms (x := x) (A := s * S) (S := S) (W := W) (g := g) (M := M) hPLt hY hkt hcase hW hg hgM ps
    (by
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
      nlinarith [Nat.mul_le_mul_right p hc'])
  have hsplit : (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s + 1) =
      (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s) ∪
        (P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s) := by
    ext p; simp only [mem_filter, mem_union]
    by_cases h : p ∈ P2set Y K <;> simp [h]; omega
  have hdisj : Disjoint ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S < s))
      ((P2set Y K).filter (fun p => ((x / p + 1) / 2) / S = s)) := by
    rw [disjoint_filter]; intro p _ h1 h2; omega
  constructor
  · -- base
    have hf := Fc_seg_gen (A := s * S) (S := S) (t := S) (Y := Y) (W := W) (g := g) (M := M) hPLt hkt
      hcase le_rfl hW hg hgM
    rw [Nat.mod_eq_of_lt (segTab_lt _ _ _), show s * S + S = (s + 1) * S by ring] at hf
    have hf' := (Int.natCast_modEq_iff).mpr hf
    show (Fc Y ((s + 1) * S) : ℤ) ≡ ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) [ZMOD M]
    refine hf'.trans ?_
    have : ((Nat.mod (Nat.add v.1 (classSum T g W g)) M : ℕ) : ℤ) ≡ (v.1 : ℤ) + classSum T g W g
        [ZMOD M] := by
      show (((v.1 + classSum T g W g) % M : ℕ) : ℤ) ≡ _ [ZMOD M]
      rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
    push_cast
    exact (hb.add_right _).trans this.symm
  · rw [hsplit, sum_union hdisj, hfib, List.sum_toFinset _ hspec.1]
    show _ ≡ (((v.2 + lsum (fun _ => 1) ps * (v.1 + c) +
      lsum (fun p => classSum (T % 2 ^ ((x / p + 1) / 2 - s * S)) g W g) ps) % M : ℕ) : ℤ) [ZMOD M]
    rw [Int.natCast_mod]
    refine Int.ModEq.trans ?_ (Int.mod_modEq _ _).symm
    rw [lsum_one]
    push_cast
    rw [lsum_cast']
    refine (ha.add hterms).trans ?_
    have := ((hb.add hc.symm).mul_left (ps.length : ℤ))
    have key := (this.add_right ((ps.map (fun p => ((classSum (segTab (s * S) S PLt %
      2 ^ ((x / p + 1) / 2 - s * S)) g W g : ℕ) : ℤ))).sum)).add_left (v.2 : ℤ)
    refine key.trans ?_
    rw [hT]
    unfold Int.ModEq; ring_nf
theorem p2_final {x Y K S M NS : ℕ} {v : ℕ × ℕ} (hQ : Q x Y K S M NS v)
    (hall : ∀ p ∈ P2set Y K, ((x / p + 1) / 2) / S < NS) :
    ∑ p ∈ P2set Y K, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) ≡ v.2 [ZMOD M] := by
  have := hQ.2
  rwa [filter_true_of_mem hall] at this
noncomputable def p2stepQ (x Y K S W g M kp c cq wq : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (lsum (fun p => H2Query.qAns T cq (Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) g W wq) ps)) M)
theorem lsum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    lsum f l ≡ lsum g l [MOD M] := by
  rw [lsum_eq, lsum_eq]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
theorem p2_stepQ {x Y K S W g M kp c cq wq : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hW : S ≤ g * 2 ^ W) (hg : 0 < g)
    (hgM : 2 ^ g ≡ 1 [MOD M]) (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y)
    (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x) (hcq : 2 ^ cq ≤ g * 2 ^ wq)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2stepQ x Y K S W g M kp c cq wq PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  have h0 := p2_step (W := W) (g := g) (kp := kp) (c := c) hPLt hkt hY hS1 hW hg hgM hPLp hkp hkpY hKk hc hx hKx
    hQ hcase rfl
  subst hstep
  obtain ⟨h1, h2⟩ := h0
  refine ⟨h1, h2.trans ?_⟩
  apply (Int.natCast_modEq_iff).mpr
  show (_ + _ + _) % M ≡ (_ + _ + _) % M [MOD M]
  refine Nat.ModEq.trans (Nat.mod_modEq _ _) (Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm)
  refine Nat.ModEq.add_left _ ?_
  apply lsum_modEq
  intro p hp
  have hspec := (primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp
    (le_trans hkpY (le_max_left _ _))
    (le_trans (by unfold pHi; split_ifs <;> simp) hKk) (le_of_lt Nat.lt_log2_self)
    (le_of_lt Nat.lt_log2_self)).2 p
  obtain ⟨hpr, h1', h2'⟩ := hspec.mp hp
  have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1', h2'⟩
  have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
  rw [hseg.2.2] at hd2
  have hm : S * (s + 1) = s * S + S := by ring
  have ht : (x / p + 1) / 2 - s * S ≤ S := by omega
  exact (H2Query.qAns_spec hg hgM (le_trans ht hW) hcq).symm
noncomputable def p2stepW (x Y K S W g M kp c C nC w : ℕ) (PLt PLp : List ℕ) (v : ℕ × ℕ) (s : ℕ) : ℕ × ℕ :=
  let T := segTab (Nat.mul s S) S PLt
  let ps := p2list x Y K S kp s PLp 0
  (Nat.mod (Nat.add v.1 (classSum T g W g)) M,
   Nat.mod (Nat.add (Nat.add v.2 (Nat.mul (lsum (fun _ => 1) ps) (Nat.add v.1 c)))
      (H2Query.walkD T g W w C 1000000 (H2Query.chunksD T g W w C 0 nC)
        (lmapN (fun p => Nat.sub (Nat.div (Nat.add (Nat.div x p) 1) 2) (Nat.mul s S)) ps))) M)
theorem csum_map (T g W : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    H2Query.csum T g W (lmapN f l) = lsum (fun p => classSum (Nat.mod T (Nat.pow 2 (f p))) g W g) l := by
  rw [lmapN_eq]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons]
    show classSum (T % 2 ^ f a) g W g + H2Query.csum T g W (t.map f) = _
    rw [ih]; rfl
theorem p2_stepW {x Y K S W g M kp c C nC w : ℕ} {PLt PLp : List ℕ} {kt : ℕ}
    (hPLt : PrimeList (kt - 1) PLt) (hkt : 3 ≤ kt) (hY : 3 ≤ Y) (hS1 : 1 ≤ S) (hW : S ≤ g * 2 ^ W)
    (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) (hPLp : PrimeList (kp - 1) PLp) (hkp : 3 ≤ kp)
    (hkpY : kp ≤ Y) (hKk : K ≤ kp ^ 2) (hc : (c : ℤ) ≡ (Nat.primeCounting (Y - 1) : ℤ) [ZMOD M])
    (hx : x < Y ^ 3) (hKx : (K - 1) ^ 2 ≤ x) (hC : C ≤ g * 2 ^ w)
    {s : ℕ} {v v' : ℕ × ℕ} (hQ : Q x Y K S M s v)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2 * (s * S) + 1 ∧ 2 * (s * S + S) < kt ^ 2))
    (hstep : p2stepW x Y K S W g M kp c C nC w PLt PLp v s = v') : Q x Y K S M (s + 1) v' := by
  have h0 := p2_step (W := W) (g := g) (kp := kp) (c := c) hPLt hkt hY hS1 hW hg hgM hPLp hkp hkpY hKk hc
    hx hKx hQ hcase rfl
  subst hstep
  obtain ⟨h1, h2⟩ := h0
  refine ⟨h1, h2.trans ?_⟩
  apply (Int.natCast_modEq_iff).mpr
  show (_ + _ + _) % M ≡ (_ + _ + _) % M [MOD M]
  refine Nat.ModEq.trans (Nat.mod_modEq _ _) (Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm)
  refine Nat.ModEq.add_left _ ?_
  rw [← csum_map]
  refine (H2Query.walkD_spec hg hgM hC 1000000 _ _ (fun e he => H2Query.mem_chunksD nC e he) ?_).symm
  intro t ht
  rw [lmapN_eq, List.mem_map] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  have hspec := (primesSeg_spec (S := 2 ^ (Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1))
    (d := Nat.log2 ((pHi x K S s) / 2 - (pLo x Y S s) / 2) + 1) hPLp hkp
    (le_trans hkpY (le_max_left _ _))
    (le_trans (by unfold pHi; split_ifs <;> simp) hKk) (le_of_lt Nat.lt_log2_self)
    (le_of_lt Nat.lt_log2_self)).2 p
  obtain ⟨hpr, h1', h2'⟩ := hspec.mp hp
  have hseg := (mem_seg_iff (x := x) (Y := Y) (K := K) hS1 hpr.pos).mpr ⟨h1', h2'⟩
  have hd2 := Nat.lt_mul_div_succ ((x / p + 1) / 2) (show 0 < S by omega)
  rw [hseg.2.2] at hd2
  have hm : S * (s + 1) = s * S + S := by ring
  show (x / p + 1) / 2 - s * S ≤ g * 2 ^ W
  omega
end H2P2
end

section
open Finset
namespace H2EasyI
open H2Enum H2Glue H2P2 H2SegT H2PackedRank
theorem list_sum_modEq {M : ℕ} (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≡ g a [MOD M]) :
    (l.map f).sum ≡ (l.map g).sum [MOD M] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
noncomputable def pbits (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Nat.lor (Nat.pow 2 p) ih) L
theorem testBit_pbits (L : List ℕ) (i : ℕ) : (pbits L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [pbits]
  | cons a t ih =>
    show (2 ^ a ||| pbits t).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]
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
def tt (x r p : ℕ) : ℕ := (x / r / p + 1) / 2
theorem seg_iff {x r p D j : ℕ} (hp : 0 < p) (hD : 0 < D) :
    (1 ≤ tt x r p ∧ (tt x r p - 1) / D = j) ↔
      (x / r / (2 * ((j + 1) * D) + 1) < p ∧ p ≤ x / r / (2 * (j * D) + 1)) := by
  unfold tt
  have e1 := lt_seg (x := x / r) (c := (j + 1) * D + 1) hp (by omega)
  have e2 := le_seg (x := x / r) (c := j * D + 1) hp (by omega)
  rw [show 2 * ((j + 1) * D + 1) - 1 = 2 * ((j + 1) * D) + 1 by ring_nf; omega] at e1
  rw [show 2 * (j * D + 1) - 1 = 2 * (j * D) + 1 by ring_nf; omega] at e2
  rw [← e1, ← e2]
  set t := (x / r / p + 1) / 2
  constructor
  · rintro ⟨h1, h2⟩
    have a := Nat.div_mul_le_self (t - 1) D
    have b := Nat.lt_mul_div_succ (t - 1) hD
    rw [h2] at a b
    have m1 : D * (j + 1) = j * D + D := by ring
    have m2 : (j + 1) * D = j * D + D := by ring
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have m2 : (j + 1) * D = j * D + D := by ring
    refine ⟨by omega, Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega
def Sset (Re y : ℕ) : Finset ℕ := (Icc Re y).filter Nat.Prime
def Pset (r y : ℕ) : Finset ℕ := (Ioc r y).filter Nat.Prime
def segOf (D x r p : ℕ) : ℕ := (tt x r p - 1) / D
def QI (x y Re ke D M j : ℕ) (v : ℕ × ℕ) : Prop :=
  Fc ke (j * D) ≡ v.1 [MOD M] ∧
  ∑ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) ≡ v.2 [MOD M]
theorem QI_zero (x y Re ke D M : ℕ) : QI x y Re ke D M 0 (0, 0) := by
  constructor
  · simp [Fc]; rfl
  · simp; rfl
noncomputable def ivalA (B a b : ℕ) : List ℕ := ival B a b (Nat.add (Nat.log2 (Nat.sub b a)) 1)
theorem ivalA_spec {B a b : ℕ} :
    (ivalA B a b).Nodup ∧ ∀ i, i ∈ ivalA B a b ↔ a ≤ i ∧ i < b ∧ B.testBit i = true :=
  ival_spec (le_of_lt Nat.lt_log2_self)
noncomputable def innerL (x y D dd PB j r : ℕ) : List ℕ :=
  ivalA PB (max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1)) (min (y + 1) (x / r / (2 * (j * D) + 1) + 1))
theorem innerL_spec {x y D dd PB j r : ℕ} (hdd : y + 1 ≤ 2 ^ dd) :
    (innerL x y D dd PB j r).Nodup ∧ ∀ p, p ∈ innerL x y D dd PB j r ↔
      max (r + 1) (x / r / (2 * ((j + 1) * D) + 1) + 1) ≤ p ∧
      p < min (y + 1) (x / r / (2 * (j * D) + 1) + 1) ∧ PB.testBit p = true := by
  unfold innerL
  exact ivalA_spec
noncomputable def stepI (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + atField T g (2 ^ d - 1)) % M,
   (v.2 + lsum (fun r => lsum (fun p => v.1 + atField T g (tt x r p - j * 2 ^ d - 1))
      (innerL x y (2 ^ d) dd PB j r)) (ival PB ra (rb + 1) dd)) % M)
theorem stepI_spec {x y Re ke d g M dd ra rb j : ℕ} {PLe PLy : List ℕ} {v v' : ℕ × ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hPLe : H2Masks.PrimeList (ke - 1) PLe) (hke : 3 ≤ ke)
    (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hRe : Re ≤ ra) (hrb : rb ≤ y) (hy2 : y * y ≤ x)
    (hlo : ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / (2 * ((j + 1) * 2 ^ d) + 1))
    (hhi : ∀ r ∈ Sset Re y, rb < r → x / r / (2 * (j * 2 ^ d) + 1) ≤ r)
    (hQ : QI x y Re ke (2 ^ d) M j v) (h : stepI x y d g M dd ra rb PLe PLy v j = v') :
    QI x y Re ke (2 ^ d) M (j + 1) v' := by
  subst h
  obtain ⟨hb, ha⟩ := hQ
  set D := 2 ^ d with hD
  have hD0 : 0 < D := by positivity
  set T := packed (j * D) d g PLe with hT
  set PB := pbits PLy with hPB
  have hPBb : ∀ i, PB.testBit i = true ↔ i.Prime ∧ i ≤ y := by
    intro i; rw [hPB, testBit_pbits, hPLy.mem]
  have hcp : ∀ r p, 0 < r → 0 < p → 1 ≤ tt x r p → (tt x r p - 1) / D = j →
      Fc ke (tt x r p) ≡ v.1 + atField T g (tt x r p - j * D - 1) [MOD M] := by
    intro r p _ _ h1 h2
    have a := Nat.div_mul_le_self (tt x r p - 1) D
    have b := Nat.lt_mul_div_succ (tt x r p - 1) hD0
    rw [h2] at a b
    have hm : D * (j + 1) = j * D + D := by ring
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe
      (j := tt x r p - j * D - 1) (by omega)
    rw [show j * D + (tt x r p - j * D - 1 + 1) = tt x r p by omega] at hc
    rw [hc]
    exact Nat.ModEq.add_right _ hb
  constructor
  · -- base
    have hc := count_prefix (A := j * D) (d := d) (g := g) (k := ke) hke hdg hPLe (j := D - 1) (by omega)
    rw [show j * D + (D - 1 + 1) = (j + 1) * D by rw [Nat.sub_add_cancel hD0]; ring] at hc
    show Fc ke ((j + 1) * D) ≡ (v.1 + atField T g (D - 1)) % M [MOD M]
    rw [hc]
    exact (Nat.ModEq.add_right _ hb).trans (Nat.mod_modEq _ _).symm
  · -- partial sums
    show _ ≡ (v.2 + _) % M [MOD M]
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
    have hsplit : ∀ r ∈ Sset Re y, ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j + 1), Fc ke (tt x r p) =
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p < j), Fc ke (tt x r p) +
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) := by
      intro r _
      rw [← sum_union]
      · congr 1; ext p; simp only [mem_filter, mem_union]
        by_cases hp : p ∈ Pset r y <;> simp [hp]; omega
      · rw [disjoint_filter]; intro p _ h1 h2; omega
    rw [sum_congr rfl hsplit, sum_add_distrib]
    refine Nat.ModEq.add ha ?_
    have hrs : (Sset Re y).filter (fun r => ra ≤ r ∧ r ≤ rb) = (ival PB ra (rb + 1) dd).toFinset := by
      ext r
      rw [mem_filter, List.mem_toFinset, (ival_spec (by omega)).2, hPBb]
      simp only [Sset, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4, h5⟩; exact ⟨h4, by omega, h3, h2⟩
      · rintro ⟨h4, h5, h3, h2⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h4, by omega⟩
    have hout : ∀ r ∈ Sset Re y, ¬ (ra ≤ r ∧ r ≤ rb) →
        ∑ p ∈ (Pset r y).filter (fun p => segOf D x r p = j), Fc ke (tt x r p) = 0 := by
      intro r hr hn
      apply sum_eq_zero
      intro p hp
      exfalso
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩ := hp
      have hr0 : 0 < r := by simp only [Sset, mem_filter] at hr; exact hr.2.pos
      have htt : 1 ≤ tt x r p := by
        unfold tt
        have : 1 ≤ x / r / p := by
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
        omega
      obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
      rcases not_and_or.mp hn with h | h
      · have := hlo r hr (by omega); omega
      · have := hhi r hr (by omega); omega
    rw [← sum_filter_add_sum_filter_not (Sset Re y) (fun r => ra ≤ r ∧ r ≤ rb)]
    rw [sum_eq_zero (fun r hr => hout r (mem_filter.mp hr).1 (mem_filter.mp hr).2), add_zero, hrs,
      List.sum_toFinset _ (ival_spec (by omega)).1, ← lsum_eq]
    rw [lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := ((ival_spec (by omega)).2 r).mp hr
    rw [hPBb] at hr3
    have hr0 : 0 < r := hr3.1.pos
    have hset : (Pset r y).filter (fun p => segOf D x r p = j) = (innerL x y D dd PB j r).toFinset := by
      ext p
      rw [mem_filter, List.mem_toFinset, (innerL_spec hdd).2, hPBb]
      simp only [Pset, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hrp, hpy⟩, hpp⟩, hseg⟩
        have htt : 1 ≤ tt x r p := by
          unfold tt
          have : 1 ≤ x / r / p := by
            rw [Nat.div_div_eq_div_mul]
            exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hpp.pos)).mpr (by nlinarith)
          omega
        obtain ⟨i1, i2⟩ := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mp ⟨htt, hseg⟩
        exact ⟨max_le (by omega) (by omega), lt_min (by omega) (by omega), hpp, hpy⟩
      · rintro ⟨h1, h2, hpp, hpy⟩
        have a1 := le_of_max_le_left h1; have a2 := le_of_max_le_right h1
        have b1 := lt_of_lt_of_le h2 (min_le_left _ _); have b2 := lt_of_lt_of_le h2 (min_le_right _ _)
        have := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hpp.pos hD0).mpr ⟨by omega, by omega⟩
        exact ⟨⟨⟨by omega, hpy⟩, hpp⟩, this.2⟩
    rw [hset, List.sum_toFinset _ (innerL_spec hdd).1, ← lsum_eq, lsum_eq, lsum_eq]
    apply list_sum_modEq
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := ((innerL_spec hdd).2 p).mp hp
    rw [hPBb] at hp3
    have htt : 1 ≤ tt x r p := by
      unfold tt
      have : 1 ≤ x / r / p := by
        rw [Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr0 hp3.1.pos)).mpr (by nlinarith [hr2, hp3.2])
      omega
    have hseg := (seg_iff (x := x) (r := r) (p := p) (D := D) (j := j) hp3.1.pos hD0).mpr
      ⟨by have := le_of_max_le_right hp1; omega, by have := lt_of_lt_of_le hp2 (min_le_right _ _); omega⟩
    exact hcp r p hr0 hp3.1.pos htt hseg.2
theorem hhi_of {x y Re rb c : ℕ} (h : x / (rb + 1) / c ≤ rb + 1) :
    ∀ r ∈ Sset Re y, rb < r → x / r / c ≤ r := by
  intro r _ hr
  have : x / r / c ≤ x / (rb + 1) / c := Nat.div_le_div_right (Nat.div_le_div_left (by omega) (by omega))
  omega
theorem hlo_of {x y Re ra c : ℕ} (h : ra ≤ Re ∨ (2 ≤ ra ∧ y ≤ x / (ra - 1) / c)) :
    ∀ r ∈ Sset Re y, r < ra → y ≤ x / r / c := by
  intro r hr hra
  simp only [Sset, mem_filter, mem_Icc] at hr
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have : x / (ra - 1) / c ≤ x / r / c :=
      Nat.div_le_div_right (Nat.div_le_div_left (by omega) hr.2.pos)
    omega
theorem QI_final {x y Re ke D M NS : ℕ} {v : ℕ × ℕ} (hQ : QI x y Re ke D M NS v)
    (hall : ∀ r ∈ Sset Re y, ∀ p ∈ Pset r y, segOf D x r p < NS) :
    ∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, Fc ke (tt x r p) ≡ v.2 [MOD M] := by
  have := hQ.2
  rwa [sum_congr rfl (fun r hr => by rw [filter_true_of_mem (hall r hr)])] at this
end H2EasyI
end

section
open Finset
namespace H2Cursor
open H2Glue H2EasyI
noncomputable def dropLT (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p t ih => Bool.rec (p :: t) ih (Nat.blt p a)) l
noncomputable def sumLT (f : ℕ → ℕ) (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Bool.rec 0 (Nat.add (f p) ih) (Nat.blt p b)) l
theorem dropLT_eq {a : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → dropLT a l = l.filter (fun p => a ≤ p) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => List ℕ) (p :: t) (dropLT a t) (Nat.blt p a) = _
    by_cases hpa : p < a
    · rw [Nat.blt_eq.mpr hpa, List.filter_cons, if_neg (by simp; omega)]; exact ih ht
    · rw [Bool.eq_false_iff.mpr (fun h' => hpa (Nat.blt_eq.mp h')), List.filter_cons,
        if_pos (by simp; omega)]
      show p :: t = _
      congr 1
      symm; rw [List.filter_eq_self]; intro q hq; have := hp q hq; simp; omega
theorem sumLT_eq {f : ℕ → ℕ} {b : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    sumLT f b l = ((l.filter (fun p => p < b)).map f).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p t ih =>
    intro h
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
    show Bool.rec (motive := fun _ => ℕ) 0 (Nat.add (f p) (sumLT f b t)) (Nat.blt p b) = _
    by_cases hpb : p < b
    · rw [Nat.blt_eq.mpr hpb, List.filter_cons, if_pos (by simp; omega), List.map_cons, List.sum_cons]
      show f p + sumLT f b t = _
      rw [ih ht]
    · rw [Bool.eq_false_iff.mpr (fun h' => hpb (Nat.blt_eq.mp h')), List.filter_cons,
        if_neg (by simp; omega)]
      have : t.filter (fun q => q < b) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq; have := hp q hq; simp; omega
      rw [this]; rfl
noncomputable def loopC (L : List ℕ) (A B : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (levels : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun r _ ih cur a0 =>
      let cur' := Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L) (dropLT (A r) cur) (Nat.ble a0 (A r))
      Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) cur')) (ih cur' (A r))) levels
theorem loopC_eq {L : List ℕ} (hL : L.Pairwise (· < ·)) {A B : ℕ → ℕ} {F : ℕ → ℕ → ℕ} :
    ∀ (levels : List ℕ) (a0 : ℕ), loopC L A B F levels (L.filter (fun p => a0 ≤ p)) a0 =
      (levels.map (fun r => ((L.filter (fun p => max (r + 1) (A r) ≤ p ∧ p < B r)).map (F r)).sum)).sum := by
  intro levels
  induction levels with
  | nil => intro _; rfl
  | cons r t ih =>
    intro a0
    have hcur : Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)) = L.filter (fun p => A r ≤ p) := by
      cases h : Nat.ble a0 (A r)
      · exact dropLT_eq hL
      · show dropLT (A r) (L.filter (fun p => a0 ≤ p)) = _
        rw [dropLT_eq (hL.filter _), List.filter_filter]
        have := Nat.le_of_ble_eq_true h
        congr 1; funext p; simp; omega
    show Nat.add (sumLT (F r) (B r) (dropLT (Nat.add r 1) (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r)))))
      (loopC L A B F t (Bool.rec (motive := fun _ => List ℕ) (dropLT (A r) L)
        (dropLT (A r) (L.filter (fun p => a0 ≤ p))) (Nat.ble a0 (A r))) (A r)) = _
    rw [hcur, ih, List.map_cons, List.sum_cons]
    show (_ : ℕ) + _ = _ + _
    congr 1
    rw [dropLT_eq (hL.filter _), sumLT_eq ((hL.filter _).filter _), List.filter_filter, List.filter_filter]
    congr 2
    apply List.filter_congr
    intro p _
    simp only [Nat.add_eq]
    by_cases h1 : p < B r <;> by_cases h2 : r + 1 ≤ p <;> by_cases h3 : A r ≤ p <;> simp [h1, h2, h3] <;> omega
noncomputable def stepC (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let T := H2PackedRank.packed (j * 2 ^ d) d g PLe
  let PB := pbits PLy
  ((v.1 + H2PackedRank.atField T g (2 ^ d - 1)) % M,
   (v.2 + loopC PLy (fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
      (fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
      (fun r p => v.1 + H2PackedRank.atField T g (tt x r p - j * 2 ^ d - 1))
      (ival PB ra (rb + 1) dd).reverse PLy 0) % M)
theorem lsum_ivalA {PLy : List ℕ} (hnd : PLy.Nodup) {a b : ℕ} (f : ℕ → ℕ) :
    lsum f (ivalA (pbits PLy) a b) = ((PLy.filter (fun p => a ≤ p ∧ p < b)).map f).sum := by
  obtain ⟨h1, h2⟩ := ivalA_spec (B := pbits PLy) (a := a) (b := b)
  rw [lsum_eq, ← List.sum_toFinset f h1, ← List.sum_toFinset f (hnd.filter _)]
  congr 1; ext p
  rw [List.mem_toFinset, List.mem_toFinset, h2, testBit_pbits, List.mem_filter]
  simp only [decide_eq_true_eq]; tauto
theorem stepC_eq {x y d g M dd ra rb : ℕ} {PLe PLy : List ℕ} (hs : PLy.Pairwise (· < ·)) (v : ℕ × ℕ) (j : ℕ) :
    stepC x y d g M dd ra rb PLe PLy v j = stepI x y d g M dd ra rb PLe PLy v j := by
  have hnd : PLy.Nodup := hs.imp (fun h => ne_of_lt h)
  unfold stepC stepI
  dsimp only
  have h0 : PLy.filter (fun p => 0 ≤ p) = PLy := by rw [List.filter_eq_self]; intro p _; simp
  have key := loopC_eq hs (A := fun r => x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1)
    (B := fun r => min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))
    (F := fun r p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))
    (ival (pbits PLy) ra (rb + 1) dd).reverse 0
  rw [h0] at key
  rw [key, List.map_reverse, List.sum_reverse, lsum_eq]
  have hm : ∀ r, lsum (fun p => v.1 + H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g
      (tt x r p - j * 2 ^ d - 1)) (innerL x y (2 ^ d) dd (pbits PLy) j r) =
      ((PLy.filter (fun p => max (r + 1) (x / r / (2 * ((j + 1) * 2 ^ d) + 1) + 1) ≤ p ∧
        p < min (y + 1) (x / r / (2 * (j * 2 ^ d) + 1) + 1))).map (fun p => v.1 +
        H2PackedRank.atField (H2PackedRank.packed (j * 2 ^ d) d g PLe) g (tt x r p - j * 2 ^ d - 1))).sum := by
    intro r; unfold innerL; rw [lsum_ivalA hnd]
  simp only [hm]
noncomputable def stepCK (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let D := Nat.pow 2 d
  let T := H2PackedRank.packed (Nat.mul j D) d g PLe
  let jD := Nat.mul j D
  let c1 := Nat.add (Nat.mul 2 (Nat.mul (Nat.add j 1) D)) 1
  let c0 := Nat.add (Nat.mul 2 jD) 1
  (Nat.mod (Nat.add v.1 (H2PackedRank.atField T g (Nat.sub D 1))) M,
   Nat.mod (Nat.add v.2 (loopC PLy (fun r => Nat.add (Nat.div (Nat.div x r) c1) 1)
      (fun r => min (Nat.add y 1) (Nat.add (Nat.div (Nat.div x r) c0) 1))
      (fun r p => Nat.add v.1 (H2PackedRank.atField T g
        (Nat.sub (Nat.sub (Nat.div (Nat.add (Nat.div (Nat.div x r) p) 1) 2) jD) 1)))
      (ival (pbits PLy) ra (Nat.add rb 1) dd).reverse PLy 0)) M)
theorem stepCK_eq (x y d g M dd ra rb : ℕ) (PLe PLy : List ℕ) (v : ℕ × ℕ) (j : ℕ) :
    stepCK x y d g M dd ra rb PLe PLy v j = stepC x y d g M dd ra rb PLe PLy v j := rfl
def okI (x y Re d : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (Re ≤ e.2.1) && decide (e.2.2 ≤ y) &&
  (decide (e.2.1 ≤ Re) || (decide (2 ≤ e.2.1) &&
    decide (y ≤ x / (e.2.1 - 1) / (2 * ((e.1 + 1) * 2 ^ d) + 1)))) &&
  (decide (e.2.2 = y) || decide (x / (e.2.2 + 1) / (2 * (e.1 * 2 ^ d) + 1) ≤ e.2.2 + 1))
def allOk (x y Re d : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | j0, e :: t => decide (e.1 = j0) && okI x y Re d e && allOk x y Re d (j0 + 1) t
noncomputable def runI (x y d g M dd : ℕ) (PLe PLy : List ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ) (fun v => v)
    (fun e _ ih v => ih (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1)) l
theorem blockI {x y Re ke d g M dd : ℕ} {PLe PLy : List ℕ}
    (hPLy : H2Masks.PrimeList y PLy) (hs : PLy.Pairwise (· < ·)) (hPLe : H2Masks.PrimeList (ke - 1) PLe)
    (hke : 3 ≤ ke) (hdg : d < g) (hdd : y + 1 ≤ 2 ^ dd) (hy2 : y * y ≤ x) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (j0 : ℕ) (v : ℕ × ℕ), allOk x y Re d j0 l = true →
      QI x y Re ke (2 ^ d) M j0 v → QI x y Re ke (2 ^ d) M (j0 + l.length) (runI x y d g M dd PLe PLy l v) := by
  intro l
  induction l with
  | nil => intro j0 v _ h; exact h
  | cons e t ih =>
    intro j0 v hok hQ
    simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he, hk⟩, ht⟩ := hok
    simp only [okI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
    have hQ' : QI x y Re ke (2 ^ d) M (j0 + 1) (stepCK x y d g M dd e.2.1 e.2.2 PLe PLy v e.1) := by
      rw [stepCK_eq, stepC_eq hs]
      subst he
      have hhi : ∀ r ∈ Sset Re y, e.2.2 < r → x / r / (2 * (e.1 * 2 ^ d) + 1) ≤ r := by
        rcases h4 with h | h
        · intro r hr hlt; simp only [Sset, mem_filter, mem_Icc] at hr; omega
        · exact hhi_of h
      exact stepI_spec hPLy hPLe hke hdg hdd h1 h2 hy2 (hlo_of h3) hhi hQ rfl
    have := ih (j0 + 1) _ ht hQ'
    rw [List.length_cons, show j0 + (t.length + 1) = j0 + 1 + t.length by omega]
    exact this
end H2Cursor
end

section
open Finset
namespace H2Rank
theorem sum_rank (s : Finset ℕ) :
    2 * ∑ p ∈ s, (s.filter (· < p)).card = s.card * (s.card - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 : ((insert a s).filter (· < a)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ p ∈ s, ((insert a s).filter (· < p)).card = (s.filter (· < p)).card := by
      intro p hp
      rw [filter_insert, if_neg (by have := hlt p hp; omega)]
    rw [sum_congr rfl h2, h1, mul_add, ih]
    rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h]
    · cases hc : s.card with
      | zero => omega
      | succ m => simp [Nat.succ_sub_one]; ring
theorem pi_sub_one {y p : ℕ} (hp : y + 1 ≤ p) :
    Nat.primeCounting (p - 1) = Nat.primeCounting y +
      ((Ico (y + 1) p).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rw [← card_union_of_disjoint]
  · congr 1; ext q; simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ico]
    by_cases hq : q.Prime <;> simp [hq]; omega
  · rw [disjoint_left]; intro q h1 h2
    simp only [Nat.mem_primesLE, mem_filter, mem_Ico] at h1 h2; omega
theorem sum_pi_sub_one (y K : ℕ) :
    2 * ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) =
      2 * ((Ico (y + 1) K).filter Nat.Prime).card * Nat.primeCounting y +
        ((Ico (y + 1) K).filter Nat.Prime).card * (((Ico (y + 1) K).filter Nat.Prime).card - 1) := by
  set s := (Ico (y + 1) K).filter Nat.Prime with hs
  have h : ∀ p ∈ s, Nat.primeCounting (p - 1) = Nat.primeCounting y + (s.filter (· < p)).card := by
    intro p hp
    simp only [hs, mem_filter, mem_Ico] at hp
    rw [pi_sub_one hp.1.1]
    congr 1
    congr 1; ext q; simp only [hs, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [sum_congr rfl h, sum_add_distrib, mul_add, ← sum_rank s, sum_const, smul_eq_mul]
  ring
end H2Rank
end

section
open Finset
namespace H2EasyIFinal
open H2EasyI H2Phi H2SegT H2Lmo
theorem rank_sum (f : ℕ → ℤ) (S : Finset ℕ) :
    ∑ r ∈ S, f ((S.filter (fun q => r < q)).card) = ∑ k ∈ range S.card, f k := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm]
    have h1 : ((insert a s).filter (fun q => a < q)).card = s.card := by
      rw [filter_insert, if_neg (lt_irrefl a)]
      congr 1; exact filter_true_of_mem (fun q hq => hlt q hq)
    have h2 : ∀ r ∈ s, ((insert a s).filter (fun q => r < q)).card = (s.filter (fun q => r < q)).card := by
      intro r hr; rw [filter_insert, if_neg (by have := hlt r hr; omega)]
    rw [sum_congr rfl (fun r hr => by rw [h2 r hr]), ih, h1]
theorem catI {x y Re ke : ℕ} (hRe2 : 2 ≤ Re) (hRey : Re ≤ y) (hsmall : y ≤ Re ^ 2) (hx3 : y ^ 3 ≤ x)
    (hx4 : x ≤ Re ^ 4) (hke : 3 ≤ ke) (hkey : ke ≤ y) (hw : x / Re / Re < ke ^ 2) :
    ∑ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ r ∈ Sset Re y, ∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
      ∑ k ∈ range (Sset Re y).card,
        (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y) := by
  have hlev : ∀ r ∈ Sset Re y, Inner r (y + 1) y x =
      -(∑ p ∈ Pset r y, (Fc ke (tt x r p) : ℤ)) -
        ((Pset r y).card : ℤ) * (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    rw [H2PrimeLevels.inner_easy hrp.two_le h2 (le_trans hsmall (Nat.pow_le_pow_left h1 2)) hx3
      (le_trans hx4 (Nat.pow_le_pow_left h1 4))]
    have hterm : ∀ p ∈ Pset r y, (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - Nat.primeCounting (r - 1)) =
        (Fc ke (tt x r p) : ℤ) + (Nat.primeCounting (ke - 1) - Nat.primeCounting (r - 1)) := by
      intro p hp
      simp only [Pset, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨hrp', hpy⟩, hpp⟩ := hp
      have hwd : x / (p * r) = x / r / p := by rw [Nat.div_div_eq_div_mul, mul_comm]
      have hlow : ke ≤ x / (p * r) + 1 := by
        have : y ≤ x / (p * r) := (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hrp.pos)).mpr (by
          calc y * (p * r) ≤ y * (y * y) := by gcongr <;> omega
            _ = y ^ 3 := by ring
            _ ≤ x := hx3)
        omega
      have hhigh : x / (p * r) < ke ^ 2 := by
        rw [hwd]
        exact lt_of_le_of_lt (le_trans (Nat.div_le_div_right (Nat.div_le_div_left h1 (by omega)))
          (Nat.div_le_div_left (by omega : Re ≤ p) (by omega))) hw
      have he := phi_easy (by omega : 2 ≤ ke) hhigh hlow
      rw [phi_Fc hke, hwd] at he
      have he' := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at he'
      unfold tt
      rw [hwd]
      linarith
    show -∑ p ∈ Pset r y, _ = _
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hlev, sum_sub_distrib, ← sum_neg_distrib]
  congr 1
  have hrank : ∀ r ∈ Sset Re y, (Pset r y).card = ((Sset Re y).filter (fun q => r < q)).card ∧
      Nat.primeCounting (r - 1) + 1 + (Pset r y).card = Nat.primeCounting y := by
    intro r hr
    simp only [Sset, mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, hrp⟩ := hr
    constructor
    · congr 1; ext q; simp only [Pset, Sset, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨⟨by omega, b⟩, c⟩, a⟩
      · rintro ⟨⟨⟨_, b⟩, c⟩, a⟩; exact ⟨⟨a, b⟩, c⟩
    · have h3 := H2Rank.pi_sub_one (y := r) (p := y + 1) (by omega)
      have h4 := H2Rank.pi_sub_one (y := r - 1) (p := r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h3 h4
      rw [show r - 1 + 1 = r by omega] at h4
      have h5' : (Ico r (r + 1)).filter Nat.Prime = {r} := by
        ext q; simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨h, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, hrp⟩
      have h5 : ((Ico r (r + 1)).filter Nat.Prime).card = 1 := by rw [h5']; simp
      have h6 : (Pset r y).card = ((Ico (r + 1) (y + 1)).filter Nat.Prime).card := by
        congr 1; ext q; simp [Pset, mem_Ioc, mem_Ico]
      omega
  have := rank_sum (fun k => (k : ℤ) * ((k : ℤ) + Nat.primeCounting (ke - 1) + 1 - Nat.primeCounting y))
    (Sset Re y)
  rw [← this]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hc, hp⟩ := hrank r hr
  rw [← hc]
  have : (Nat.primeCounting (r - 1) : ℤ) = Nat.primeCounting y - 1 - (Pset r y).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hp; push_cast at this; linarith
  rw [this]; ring
end H2EasyIFinal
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
def chunk (T g W u : ℕ) := classSum (Nat.mod T (Nat.pow 2 u)) g W g
theorem chunk_spec {T A S r g W M u : ℕ} (ht : Matches T A S r) (hu : u ≤ S)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    Fc r (A+u) ≡ Fc r A + chunk T g W u [MOD M] := by
  have h := classSum_count (s := T % 2^u) (W := W) hg hm
  have he : cntBits (T % 2^u) (g*2^W) =
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    apply congrArg Finset.card
    ext j
    simp only [cntBits, mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hj : j < u
    · rw [ht j (by omega)]
      simp [hj, show j < g*2^W by omega]
    · simp [hj]
  rw [he] at h
  have hc : Fc r (A+u) = Fc r A +
      ((range u).filter (fun j => Surv r (2*(A+j)+1))).card := by
    simp only [Fc, card_filter, sum_range_add]
  rw [hc]
  exact h.symm.add_left _
theorem chunk_clip {T A S r g W M : ℕ} (ht : Matches T A S r)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunk T g W (clip A S t) [MOD M] := by
  by_cases h : t < A
  · have hz : chunk T g W 0 ≡ 0 [MOD M] := by
      have h0 := chunk_spec ht (Nat.zero_le S) hS hg hm
      simp only [Nat.add_zero] at h0
      exact Nat.ModEq.add_left_cancel' (Fc r A) (by simpa using h0.symm)
    rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le]]
    simpa using hz.symm.add_left (Fc r t)
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunk_spec ht (min_le_left ..) hS hg hm
end H2Middle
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
def cutCount (B a b g W : ℕ) :=
  classSum (Nat.mod (Nat.shiftRight B a) (Nat.pow 2 (Nat.sub b a))) g W g
theorem cutCount_ok {B a b g W M : ℕ} (hb : b-a ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) : cutCount B a b g W ≡ (bits B a b).card [MOD M] := by
  have hh := classSum_count (s := (B >>> a) % 2^(b-a)) (W := W) hg hm
  apply hh.trans
  apply congrArg (fun n => n % M)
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
noncomputable def piece (T B w a b A S g W V : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCount B a u g V) (chunk T g W S))
    (lsum (fun n => chunk T g W (Nat.sub (target w n) A)) (ivalA B u v))
theorem piece_ok {T B w a b A S g W V k M : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + piece T B w a b A S g W V [MOD M] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left .. 
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunk T g W (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD M] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunk_clip ht hS hg hm _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunk T g W S := by
    trans ∑ _n ∈ bits B a u, chunk T g W S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunk T g W _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunk T g W _ = _
    rw [hz]
    change classSum (T % 1) g W g = 0
    rw [Nat.mod_one]
    have hz0 (n : ℕ) : classSum 0 g W n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change classSum 0 g W n + ((0 &&& _) >>> n) = 0
        simp [ih]
    exact hz0 g
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunk T g W (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunk T g W (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunk T g W _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  exact (cutCount_ok (B := B) (a := a) (b := u) (by omega) hg hm).symm.mul_right _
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
noncomputable def increment (x y r A S g W V T P N R : ℕ) : ℤ :=
  (piece T (P &&& R) (x/r) (y/r+1) (y+1) A S g W V : ℤ) -
   piece T (N &&& R) (x/r) (y/r+1) (y+1) A S g W V
theorem level_step {x y r A S g W V T M P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    level x y r (A+S) P N R ≡ level x y r A P N R +
      increment x y r A S g W V T P N R [ZMOD M] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := piece_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS hg hm
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, increment, signTotal] <;> ring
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
noncomputable def sweep (x y A S g W V P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then increment x y p A S g W V T P N R' else 0
    val + sweep x y A S g W V P N ps (clr A T p (depthOf S p) S) R'
noncomputable def total (x y A P N : ℕ) (PL ps : List ℕ) :=
  (ps.map (fun p => if 17 ≤ p then level x y p A P N (rough y p PL) else 0)).sum
def Covers (a b : ℕ) (ps : List ℕ) :=
  ps.Pairwise (· < ·) ∧ ∀ p, p ∈ ps ↔ p.Prime ∧ a ≤ p ∧ p < b
theorem sweep_step {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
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
    have hs' := level_step (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS hg hm
    simp only [total, List.map_cons, List.sum_cons, sweep] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (M:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
end H2MiddleSweep
end

section
open H2TargetOrd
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
end

section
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
noncomputable def value (x y Re s A S g W V : ℕ) :=
  sweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
theorem start (x y Re s : ℕ) : state x y Re s 0 = 0 := by
  simp [state,total,level_zero]
theorem step {x y Re s A S g W V M : ℕ}
    (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110) (hsort : (primes y).Pairwise (· < ·))
    (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W)
    (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) :
    state x y Re s (A+S) ≡ state x y Re s A + value x y Re s A S g W V [ZMOD M] :=
  sweep_step (primes_ok hy0 hy1) hRe hy hS hg hm _ le_rfl
    (covers (primes_ok hy0 hy1) hsort hRe) (initial A S)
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
noncomputable def fastSweep (x y A S g W V P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then increment x y p A S g W V t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_ok {x y A S g W V P N M b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ g*2^V) (hS : S ≤ g*2^W) (hg : 0 < g)
    (hm : 2^g ≡ 1 [MOD M]) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweep x y A S g W V P N ps T (prior y a PL) ≡
      sweep x y A S g W V P N ps T (prior y a PL) [ZMOD M] := by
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
      have hsw := sweep_step (P := P) (N := N) (x := x) hPL hb hy hS hg hm (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD M]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweep, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
end H2MiddlePrune
end

section
open H2MiddlePrune H2MiddleChain H2MiddleSweep H2MiddleTotal H2Masks H2TargetOrd H2Middle
namespace H2MiddleRun
noncomputable def blockValue (x y Re s g V A S W : ℕ) : ℤ :=
  fastSweep x y A S g W V (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def run (x y Re s g V S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValue x y Re s g V a S W) (ih (Nat.add a S))) n A
theorem chain {x y Re s g V S W M : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1) (hy : y+1 ≤ g*2^V)
    (hS : S ≤ g*2^W) (hg : 0 < g) (hm : 2^g ≡ 1 [MOD M]) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + run x y Re s g V S W n A [ZMOD M] := by
  induction n generalizing A with
  | zero => simp [run, Int.ModEq]
  | succ n ih =>
    have h := step (x := x) (A := A) (s := s) hy0 hy1 hsort hRe hy hS hg hm
    have hPL := primes_ok hy0 hy1
    have hf : blockValue x y Re s g V A S W ≡ value x y Re s A S g W V [ZMOD M] :=
      fast_ok hPL hRe hy hS hg hm _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' := h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValue x y Re s g V A S W + run x y Re s g V S W n (A+S)) [ZMOD M]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end H2MiddleRun
end

section
open H2Phi H2Lmo H2Masks H2Enum H2Glue H2TargetOrd H2Primes
namespace H2Levels
def f2 (z : ℕ) := z
theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 (by decide)).symm
def f3 (z : ℕ) := Nat.sub (f2 z) (f2 (Nat.div z 2))
theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (p := 2) (by decide) z
  unfold f3
  rw [ok2, ok2]
  change Φ z 2 - Φ (z / 2) 2 = Φ z 3
  rw [← h, Nat.add_sub_cancel]
def f5 (z : ℕ) := Nat.sub (f3 z) (f3 (Nat.div z 3))
theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h := phi_succ_of_prime (p := 3) (by decide) z
  rw [← phi_succ_of_not_prime (k := 4) (by decide) z] at h
  unfold f5
  rw [ok3, ok3]
  change Φ z 3 - Φ (z / 3) 3 = Φ z 5
  rw [← h, Nat.add_sub_cancel]
def f7 (z : ℕ) := Nat.sub (f5 z) (f5 (Nat.div z 5))
theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h := phi_succ_of_prime (p := 5) (by decide) z
  rw [← phi_succ_of_not_prime (k := 6) (by decide) z] at h
  unfold f7
  rw [ok5, ok5]
  change Φ z 5 - Φ (z / 5) 5 = Φ z 7
  rw [← h, Nat.add_sub_cancel]
def f11 (z : ℕ) := Nat.sub (f7 z) (f7 (Nat.div z 7))
theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h := phi_succ_of_prime (p := 7) (by decide) z
  rw [← phi_succ_of_not_prime (k := 8) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 9) (by decide) z] at h
  rw [← phi_succ_of_not_prime (k := 10) (by decide) z] at h
  unfold f11
  rw [ok7, ok7]
  change Φ z 7 - Φ (z / 7) 7 = Φ z 11
  rw [← h, Nat.add_sub_cancel]
def f13 (z : ℕ) := Nat.sub (f11 z) (f11 (Nat.div z 11))
theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h := phi_succ_of_prime (p := 11) (by decide) z
  rw [← phi_succ_of_not_prime (k := 12) (by decide) z] at h
  unfold f13
  rw [ok11, ok11]
  change Φ z 11 - Φ (z / 11) 11 = Φ z 13
  rw [← h, Nat.add_sub_cancel]
noncomputable def leafSum (x y s r : ℕ) (f : ℕ → ℕ) (mask : ℕ) :=
  lsum (fun n => f (Nat.div x (Nat.mul n r)))
    (enumAcc 15 (leafMask mask (roughMask (y+1) ((primes y).filter (· ≤ r))) r y)
      (y/r+1) [])
theorem level {x y s r : ℕ} (ha : 177 ≤ y+1) (hb : y ≤ 31110)
    (hs : ∀ m, m*m < y+1 → m < s+2) (hr : r.Prime) (hry : r ≤ y)
    (f : ℕ → ℕ) (hf : ∀ z, f z = Φ z r) (M : ℕ) :
    Inner r (y+1) y x ≡
      (leafSum x y s r f (posMask y s (primes y)) : ℤ) -
      (leafSum x y s r f (negMask y s (primes y)) : ℤ) [ZMOD M] := by
  unfold leafSum
  rw [lsum_cast, lsum_cast]
  exact inner_eq (primes_ok ha hb) hs (by norm_num; omega) hr hry _
    (fun n _ _ => by rw [hf]; rfl)
end H2Levels
end

section
open Finset
namespace H2Phi
theorem phi_const_of_no_primes {a b : ℕ} (hab : a ≤ b)
    (h : ∀ p, a ≤ p → p < b → ¬ p.Prime) (z : ℕ) : Φ z b = Φ z a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [phi_succ_of_not_prime (h b hb (by omega))]
    exact ih (fun p h1 h2 => h p h1 (by omega))
def DescPrimes : ℕ → List ℕ → Prop
  | k, [] => ∀ p, p < k → ¬ p.Prime
  | k, r :: t => r.Prime ∧ r < k ∧ (∀ p, r < p → p < k → ¬ p.Prime) ∧ DescPrimes r t
def dfs (L : ℕ → ℕ → ℤ) (y : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], z, _ => z
  | r :: t, z, n => dfs L y t z n -
      (if y < n * r then L (z / r) r else dfs L y t (z / r) (n * r))
theorem dfs_correct {L : ℕ → ℕ → ℤ} (hL : ∀ w r, L w r = Φ w r) (y : ℕ) :
    ∀ (l : List ℕ) (k z n : ℕ), DescPrimes k l → dfs L y l z n = Φ z k := by
  intro l
  induction l with
  | nil =>
    intro k z n h
    have hk : k ≤ 2 := by
      by_contra hk
      exact h 2 (by omega) Nat.prime_two
    simp [dfs, phi_le_two z k hk]
  | cons r t ih =>
    intro k z n h
    obtain ⟨hr, hrk, hgap, ht⟩ := h
    have hchild : (if y < n * r then L (z / r) r else dfs L y t (z / r) (n * r)) =
        Φ (z / r) r := by
      split_ifs
      · exact hL _ _
      · exact ih r (z / r) (n * r) ht
    rw [dfs, hchild, ih r z n ht,
      phi_const_of_no_primes (show r + 1 ≤ k by omega)
        (fun p h1 h2 => hgap p (by omega) h2) z]
    have := phi_succ_of_prime hr z
    omega
theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hp2 := hpr.two_le
    apply phi_easy hp2
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc
      nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq
      omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum
  rw [← hsum]
  omega
end H2Phi
end

section
open Finset
namespace H2Assemble
open H2Phi H2Lmo H2Masks H2Enum H2Primes
theorem primes_toFinset {y : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) :
    (range (y + 1)).filter Nat.Prime = PL.toFinset := by
  ext p; simp only [mem_filter, mem_range, List.mem_toFinset, hPL.mem]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
theorem spec_eq {y : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (x : ℕ) :
    Spec (y + 1) y x = (PL.map (fun r => Inner r (y + 1) y x)).sum := by
  unfold Spec
  rw [primes_toFinset hPL, List.sum_toFinset _ hPL.nodup]
theorem master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    ((1 + Nat.primeCounting x : ℕ) : ℤ) +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((1 + Nat.primeCounting (x / p) : ℕ) : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, ((Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        ((Nat.primeCounting (K - 1) : ℕ) : ℤ) := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  rw [← hl]
  linarith
end H2Assemble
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
theorem block {x Y K M g c kt s n : ℕ} {u v : V}
    (hkt : 177 ≤ kt) (ht : kt ≤ 31111) (hY : 2400 ≤ Y) (hK : K ≤ 2400^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hg : 4 ≤ g) (hm : 2^g ≡ 1 [MOD M])
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (trans x Y K M g c kt) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [← hv]
  apply run_ind hu
  intro j hj w hw
  apply p2_stepW (kt := kt) (hPLt := primes_ok (by omega) (by omega)) (by omega) (by omega)
    (by decide) (by omega) (by omega) hm (primes_ok (y := 2399) (by decide) (by decide))
    (by decide) hY hK hc hx hxK (by omega) hw _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
end H2Blocks
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Assemble H2Rank
namespace H1Gen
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
set_option maxRecDepth 100000 in
def FL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219]
set_option maxRecDepth 100000 in
theorem FL_eq : FL = primes 8219 := by decide +kernel
theorem FLok : PrimeList 8219 FL := FL_eq ▸ primes_ok (by decide) (by decide)
theorem okF {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 8220) : PrimeList (k-1) (filt k FL) :=
  filt_ok FLok (by omega) h1
set_option maxRecDepth 100000 in
def FLinc : incFrom FL 0 = true := by decide +kernel
theorem sortedF (k : ℕ) : (filt k FL).Pairwise (· < ·) := by
  rw [filt_eq]; exact (incFrom_spec _ _ FLinc).2.filter _
noncomputable def transK (x Y K M g c kp W C nC w : ℕ) (lt lp : List ℕ) : V → ℕ → V :=
  p2stepW x Y K 262144 W g M kp c C nC w lt lp
theorem blockK {x Y K M g c kt kp W C nC w s n : ℕ} {lt lp : List ℕ} {u v : V}
    (ht : PrimeList (kt-1) lt) (hp : PrimeList (kp-1) lp)
    (hkt : 3 ≤ kt) (hkp : 3 ≤ kp) (hkpY : kp ≤ Y) (hK : K ≤ kp^2)
    (hcase : kt = Y ∨ (kt ≤ Y ∧ Y ≤ 2*(s*262144)+1 ∧ 2*((s+n)*262144) < kt^2))
    (hg : 0 < g) (hW : 262144 ≤ g*2^W) (hw : C ≤ g*2^w) (hm : 2^g ≡ 1 [MOD M])
    (hc : (c : ℤ) ≡ (Nat.primeCounting (Y-1) : ℤ) [ZMOD M])
    (hx : x < Y^3) (hxK : (K-1)^2 ≤ x)
    (hu : Q x Y K 262144 M s u) (hv : run (transK x Y K M g c kp W C nC w lt lp) s u n = v) :
    Q x Y K 262144 M (s+n) v := by
  rw [← hv]
  apply run_ind hu
  intro j hj z hz
  apply p2_stepW (kt := kt) ht hkt (by omega) (by decide) hW hg hm hp hkp hkpY hK hc hx hxK hw hz _ rfl
  rcases hcase with h | ⟨h1,h2,h3⟩
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h1, ?_, ?_⟩
    · exact h2.trans (by gcongr; exact Nat.le_add_right s j)
    · apply lt_of_le_of_lt _ h3
      rw [← Nat.succ_mul]
      gcongr
      omega
def remaining (x y K : ℕ) : ℤ :=
  Spec (y+1) y x + ∑ p ∈ (Ico (y+1) K).filter Nat.Prime, (Nat.primeCounting (x/p) : ℤ)
theorem rank_identity {x y K : ℕ} (h1 : x < K^2) (h2 : (K-1)^2 ≤ x)
    (h3 : 2 ≤ K) (h4 : x < (y+1)^3) (h5 : y+1 ≤ K) (h6 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) + remaining x y K =
      Ord (y+1) y x + ((∑ p ∈ (Ico (y+1) K).filter Nat.Prime, Nat.primeCounting (p-1) : ℕ) : ℤ)
      + Nat.primeCounting (K-1) - ((Ico (y+1) K).filter Nat.Prime).card - 1 := by
  have h := master h1 h2 h3 h4 h5 h6
  simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  unfold remaining
  push_cast
  linarith
def mid (x y Re : ℕ) : ℤ :=
  ∑ r ∈ (Ico 17 Re).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
theorem parts {x y Re : ℕ} (hr : 17 ≤ Re) (hy : Re ≤ y+1) :
    Spec (y+1) y x =
      ∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (y+1) y x
      + mid x y Re + ∑ r ∈ Sset Re y, H2Lmo.Inner r (y+1) y x := by
  have h1 : range Re = range 17 ∪ Ico 17 Re := by
    ext n
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have h2 : range (y+1) = range Re ∪ Icc Re y := by
    ext n
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have d1 : Disjoint (range 17) (Ico 17 Re) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Ico.mp hm).1
  have d2 : Disjoint (range Re) (Icc Re y) := by
    rw [disjoint_left]
    intro n hn hm
    exact (mem_range.mp hn).not_ge (mem_Icc.mp hm).1
  unfold Spec mid Sset
  rw [h2, filter_union, sum_union (disjoint_filter_filter d2), h1,
    filter_union, sum_union (disjoint_filter_filter d1)]
theorem small (f : ℕ → ℤ) : ∑ r ∈ (range 17).filter Nat.Prime, f r =
    f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  have h : (range 17).filter Nat.Prime = {2,3,5,7,11,13} := by decide
  rw [h]
  simp [add_assoc]
theorem sq_sum (m : ℕ) (a b : ℤ) :
    6 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + a + 1 - b) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (a + 1 - b) * m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
theorem card_S {a a' y A B : ℕ} (ha1 : 1 ≤ a) (hay : a ≤ y + 1) (haa : a - 1 = a')
    (ha : Nat.primeCounting a' = A) (hy : Nat.primeCounting y = B) : (Sset a y).card = B - A := by
  subst haa
  have h1 : Sset a y = Nat.primesLE y \ Nat.primesLE (a-1) := by
    ext p; simp only [Sset, mem_filter, mem_Icc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hsub : Nat.primesLE (a-1) ⊆ Nat.primesLE y := Nat.primesLE_mono (by omega)
  rw [h1, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, ha, hy]
theorem pi_le (x : ℕ) : Nat.primeCounting x ≤ x + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting']
  exact Nat.count_le _ |>.trans (le_refl _)
end H1Gen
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
open Finset H2Pop
namespace H1Par
def par (T a b : ℕ) : Bool := decide ((((Ico a b).filter (fun i => T.testBit i)).card) % 2 = 1)
theorem par_split {T a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    par T a c = Bool.xor (par T a b) (par T b c) := by
  have hu : (Ico a c).filter (fun i => T.testBit i) =
      (Ico a b).filter (fun i => T.testBit i) ∪ (Ico b c).filter (fun i => T.testBit i) := by
    ext i; simp only [mem_filter, mem_union, mem_Ico]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : i < b
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  have hd : Disjoint ((Ico a b).filter (fun i => T.testBit i)) ((Ico b c).filter (fun i => T.testBit i)) := by
    rw [disjoint_left]; intro i h1 h2
    simp only [mem_filter, mem_Ico] at h1 h2; omega
  unfold par
  rw [hu, card_union_of_disjoint hd]
  generalize ((Ico a b).filter (fun i => T.testBit i)).card = m
  generalize ((Ico b c).filter (fun i => T.testBit i)).card = n
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;>
  simp [h, h', Nat.add_mod]
def pstep (P j : ℕ) : ℕ := Nat.xor P (Nat.shiftLeft P (Nat.pow 2 j))
def pxor (T : ℕ) (k : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) T (fun j ih => pstep ih j) k
theorem pxor_spec (T : ℕ) : ∀ k i, (pxor T k).testBit i = par T (i + 1 - 2 ^ k) (i + 1) := by
  intro k
  induction k with
  | zero =>
    intro i
    show T.testBit i = _
    unfold par
    simp only [pow_zero, Nat.add_sub_cancel]
    have : (Ico i (i + 1)).filter (fun j => T.testBit j) = if T.testBit i then {i} else ∅ := by
      ext j; simp only [mem_filter, mem_Ico]
      split_ifs with h
      · simp only [mem_singleton]; constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, h⟩
      · simp only [notMem_empty, iff_false, not_and]
        intro ⟨h1, h2⟩ hb; exact h (by rwa [show j = i by omega] at hb)
    rw [this]
    split_ifs with h <;> simp [h]
  | succ k ih =>
    intro i
    show (Nat.xor (pxor T k) (Nat.shiftLeft (pxor T k) (Nat.pow 2 k))).testBit i = _
    change ((pxor T k) ^^^ ((pxor T k) <<< (2 ^ k))).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, ih i]
    by_cases hk : 2 ^ k ≤ i
    · simp only [hk, decide_true, Bool.true_and]
      rw [ih (i - 2 ^ k)]
      rw [show i - 2 ^ k + 1 = i + 1 - 2 ^ k by omega, show i + 1 - 2 ^ k - 2 ^ k = i + 1 - 2 ^ (k+1) by
        rw [pow_succ]; omega]
      rw [par_split (a := i + 1 - 2 ^ (k+1)) (b := i + 1 - 2 ^ k) (c := i + 1)
        (Nat.sub_le_sub_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) _) (Nat.sub_le _ _)]
      exact Bool.xor_comm _ _
    · simp only [hk, decide_false, Bool.false_and, Bool.xor_false]
      rw [show i + 1 - 2 ^ k = 0 by omega, show i + 1 - 2 ^ (k+1) = 0 by rw [pow_succ]; omega]
def c6 (T P u W : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.mul 3 (Nat.mod (Nat.shiftRight P (Nat.sub u 1)) 2))
    (Nat.mul 4 (Nat.mod (classSum (Nat.mod T (Nat.pow 2 u)) 2 W 2) 3))) 6
theorem c6_spec {T u W N : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ 18) (hW : u ≤ 2 * 2 ^ W) (hN : u ≤ N) :
    c6 T (pxor T 18) u W = cntBits (T % 2 ^ u) N % 6 := by
  have hc : cntBits (T % 2 ^ u) N = ((Ico 0 u).filter (fun i => T.testBit i)).card := by
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨⟨Nat.zero_le _, h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h1, h2⟩
  have hp := pxor_spec T 18 (u - 1)
  rw [show u - 1 + 1 = u by omega, show u - 2 ^ 18 = 0 by omega] at hp
  have hbit : (pxor T 18 >>> (u - 1)) % 2 = cntBits (T % 2 ^ u) N % 2 := by
    rw [Nat.shiftRight_eq_div_pow, hc]
    have h2 := Nat.testBit_eq_decide_div_mod_eq (x := pxor T 18) (i := u - 1)
    rw [hp] at h2
    unfold par at h2
    rcases Nat.mod_two_eq_zero_or_one ((pxor T 18) / 2 ^ (u - 1)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (((Ico 0 u).filter (fun i => T.testBit i)).card) with h' | h' <;>
    simp_all
  have h3 : classSum (T % 2 ^ u) 2 W 2 % 3 = cntBits (T % 2 ^ u) N % 3 := by
    have := classSum_count (s := T % 2 ^ u) (W := W) (g := 2) (M := 3) (by decide) (by decide)
    rw [H1P2E.cntBits_congr (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega) hN] at this
    exact this
  show (3 * ((pxor T 18 >>> (u - 1)) % 2) + 4 * (classSum (T % 2 ^ u) 2 W 2 % 3)) % 6 = _
  rw [hbit, h3]
  omega
end H1Par
end

section
open Finset H2Lmo H2Middle H2MiddleRange H2MiddleTotal H2MiddleSweep H2MiddlePrune H2MiddleChain
open H2SegT H2Phi H2Masks H2Enum H2Seg H2Demo H2Pop H2EasyI H2TargetOrd H2Glue H2Count H1Par
namespace H1Mid6
def chunk6 (T P W u : ℕ) : ℕ := Bool.rec (c6 T P u W) 0 (Nat.beq u 0)
theorem chunk6_spec {T A S r W u : ℕ} (ht : Matches T A S r) (hu : u ≤ S) (hS : S ≤ 2^18)
    (hW : S ≤ 2*2^W) : Fc r (A+u) ≡ Fc r A + chunk6 T (pxor T 18) W u [MOD 6] := by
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
  unfold chunk6
  cases hb : Nat.beq u 0 with
  | true =>
    have : u = 0 := Nat.eq_of_beq_eq_true hb
    subst this; simp [Nat.ModEq]
  | false =>
    have hu1 : 1 ≤ u := by have := Nat.ne_of_beq_eq_false hb; omega
    show _ ≡ c6 T (pxor T 18) u W [MOD 6]
    rw [c6_spec hu1 (by omega) (by omega) le_rfl, he]
    exact (Nat.mod_modEq _ _).symm
theorem chunk6_zero (T P W : ℕ) : chunk6 T P W 0 = 0 := rfl
theorem chunk6_clip {T A S r W : ℕ} (ht : Matches T A S r) (hS : S ≤ 2^18) (hW : S ≤ 2*2^W) (t : ℕ) :
    Fc r (min t (A+S)) ≡ Fc r (min t A) + chunk6 T (pxor T 18) W (clip A S t) [MOD 6] := by
  by_cases h : t < A
  · rw [min_eq_left (by omega), min_eq_left h.le, show clip A S t = 0 by simp [clip, Nat.sub_eq_zero_of_le h.le],
      chunk6_zero, Nat.add_zero]
  · rw [min_eq_right (by omega : A ≤ t), show min t (A+S) = A+clip A S t by unfold clip; omega]
    exact chunk6_spec ht (min_le_left ..) hS hW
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
noncomputable def piece6 (T P B w a b A S W : ℕ) :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  Nat.add (Nat.mul (cutCountE B a u) (chunk6 T P W S))
    (lsum (fun n => chunk6 T P W (Nat.sub (target w n) A)) (ivalA B u v))
theorem piece6_ok {T B w a b A S W k : ℕ} (ht : Matches T A S k)
    (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ 524286) (hS : S ≤ 2^18) (hW : S ≤ 2*2^W) :
    prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A + piece6 T (pxor T 18) B w a b A S W [MOD 6] := by
  let u := cut w a b (A+S)
  let v := cut w a b A
  have hau : a ≤ u := le_max_left ..
  have hvb : v ≤ b := max_le hab (min_le_left ..)
  have huv : u ≤ v := by
    apply max_le_max_left
    apply min_le_min_left
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1
  let f := fun n => chunk6 T (pxor T 18) W (clip A S (target w n))
  have hmain : prefixTotal B w a b k (A+S) ≡ prefixTotal B w a b k A +
      ∑ n ∈ bits B a b, f n [MOD 6] := by
    unfold prefixTotal
    rw [← sum_add_distrib]
    generalize bits B a b = l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert e l he ih =>
      rw [sum_insert he, sum_insert he]
      exact (chunk6_clip ht hS hW _).add ih
  refine hmain.trans (Nat.ModEq.add_left _ ?_)
  rw [bits_split hau (huv.trans hvb), bits_split huv hvb]
  have full : ∑ n ∈ bits B a u, f n = (bits B a u).card * chunk6 T (pxor T 18) W S := by
    trans ∑ _n ∈ bits B a u, chunk6 T (pxor T 18) W S
    swap
    · simp
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) h1 (h2.trans_le (huv.trans hvb)) (by omega)).mp h2
    change chunk6 T (pxor T 18) W _ = _
    rw [show clip A S (target w n) = S by unfold clip; omega]
  have zero : ∑ n ∈ bits B v b, f n = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A) ((hau.trans huv).trans h1) h2 (by omega)).not.mp (not_lt.mpr h1)
    have hz : clip A S (target w n) = 0 := by unfold clip; omega
    change chunk6 T (pxor T 18) W _ = _
    rw [hz, chunk6_zero]
  have loc : ∑ n ∈ bits B u v, f n =
      lsum (fun n => chunk6 T (pxor T 18) W (target w n-A)) (ivalA B u v) := by
    change _ = lsum _ (ival B u v (Nat.log2 (v-u)+1))
    rw [← sum_ival (B := B) (a := u) (b := v) (le_of_lt Nat.lt_log2_self) (s := bits B u v)
      (fun n => by simp [bits, and_assoc]) (fun n => chunk6 T (pxor T 18) W (target w n-A))]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have he := (before (w := w) (t := A+S) (hau.trans h1) (h2.trans_le hvb) (by omega)).not.mp (not_lt.mpr h1)
    change chunk6 T (pxor T 18) W _ = _
    rw [show clip A S (target w n) = target w n-A by unfold clip; omega]
  rw [full, zero, Nat.add_zero, loc]
  apply Nat.ModEq.add_right
  rw [cutCountE_ok (B := B) (a := a) (b := u) (by omega)]
  exact Nat.ModEq.refl _
noncomputable def increment6 (x y r A S W T P N R : ℕ) : ℤ :=
  (fun Q => (piece6 T Q (P &&& R) (x/r) (y/r+1) (y+1) A S W : ℤ) -
   piece6 T Q (N &&& R) (x/r) (y/r+1) (y+1) A S W) (pxor T 18)
theorem level_step6 {x y r A S W T P N R : ℕ} (hr : 1 ≤ r) (ht : Matches T A S r)
    (hy : y+1 ≤ 524286) (hS : S ≤ 2^18) (hW : S ≤ 2*2^W) :
    level x y r (A+S) P N R ≡ level x y r A P N R + increment6 x y r A S W T P N R [ZMOD 6] := by
  have hle := Nat.div_le_self y r
  have hh (sg : ℕ) := piece6_ok (w := x/r) (B := sg &&& R) (a := y/r+1) (b := y+1)
    ht (Nat.zero_lt_succ _) (Nat.succ_le_succ hle) ((Nat.sub_le ..).trans hy) hS hW
  have h := ((Int.natCast_modEq_iff).mpr (hh P)).sub ((Int.natCast_modEq_iff).mpr (hh N))
  push_cast at h
  convert h using 1 <;> simp only [level, increment6, signTotal] <;> ring
noncomputable def sweep6 (x y A S W P N : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | p::ps,T,R =>
    let R' := nextR R y p
    let val := if 17 ≤ p then increment6 x y p A S W T P N R' else 0
    val + sweep6 x y A S W P N ps (clr A T p (depthOf S p) S) R'
theorem sweep_step6 {x y A S W P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 2^18) (hW : S ≤ 2*2^W) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    total x y (A+S) P N PL ps ≡ total x y A P N PL ps +
      sweep6 x y A S W P N ps T (prior y a PL) [ZMOD 6] := by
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
    have hs' := level_step6 (x := x) (y := y) (P := P) (N := N) (R := rough y p PL)
      (by omega : 1 ≤ p) ht' hy hS hW
    simp only [total, List.map_cons, List.sum_cons, sweep6] at htail ⊢
    rw [gap hPL hap hgap, nextR_ok hPL hp (by omega)]
    rw [succ_prior] at htail
    by_cases h17 : 17 ≤ p
    · simp only [if_pos h17]
      exact (hs'.add htail).trans (by apply congrArg (fun z : ℤ => z % (6:ℤ)); ring)
    · simp only [if_neg h17, zero_add]
      exact htail
noncomputable def fastSweep6 (x y A S W P N : ℕ) (ps : List ℕ) (T R : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℤ) (fun _ _ => 0)
    (fun p _ ih t mask =>
      if Nat.ble (Nat.div (Nat.div x p) (Nat.add (Nat.mul 2 A) 1)) p then 0 else
        let next := nextR mask y p
        (if 17 ≤ p then increment6 x y p A S W t P N next else 0) +
        ih (clr A t p (depthOf S p) S) next) ps T R
theorem fast_ok6 {x y A S W P N b : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hb : b ≤ y+1) (hy : y+1 ≤ 524286) (hS : S ≤ 2^18) (hW : S ≤ 2*2^W) (ps : List ℕ) {a T : ℕ} (ha : 3 ≤ a)
    (hc : Covers a b ps) (ht : Matches T A S a) :
    fastSweep6 x y A S W P N ps T (prior y a PL) ≡
      sweep6 x y A S W P N ps T (prior y a PL) [ZMOD 6] := by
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
      have hsw := sweep_step6 (P := P) (N := N) (x := x) hPL hb hy hS hW (p::ps) ha hc ht
      rw [heq] at hsw
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 6]
      rw [Nat.ble_eq.mpr hf, if_pos rfl]
      exact Int.ModEq.add_left_cancel' (total x y A P N PL (p::ps)) (by simpa using hsw)
    · have ht' := skip_spec ht (by omega) hap hgap
      have hi := ih (by omega : 3 ≤ p+1) hc' (clear_spec ht' hp (by omega))
      rw [succ_prior] at hi
      change (if Nat.ble (x/p/(2*A+1)) p then _ else _) ≡ _ [ZMOD 6]
      rw [if_neg (fun h => hf (Nat.ble_eq.mp h))]
      simp only [sweep6, gap hPL hap hgap, nextR_ok hPL hp (by omega)]
      exact hi.add_left _
noncomputable def blockValue6 (x y Re s A S W : ℕ) : ℤ :=
  fastSweep6 x y A S W (posMask y s (primes y)) (negMask y s (primes y))
    (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y))
noncomputable def run6 (x y Re s S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValue6 x y Re s a S W) (ih (Nat.add a S))) n A
theorem chain6 {x y Re s S W : ℕ} (hy0 : 177 ≤ y+1) (hy1 : y ≤ 31110)
    (hsort : (primes y).Pairwise (· < ·)) (hRe : Re ≤ y+1)
    (hS : S ≤ 2^18) (hW : S ≤ 2*2^W) (n A : ℕ) :
    state x y Re s (A+n*S) ≡ state x y Re s A + run6 x y Re s S W n A [ZMOD 6] := by
  induction n generalizing A with
  | zero => simp [run6, Int.ModEq]
  | succ n ih =>
    have hPL := primes_ok hy0 hy1
    have h := sweep_step6 (x := x) (A := A) (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS hW _ le_rfl
      (covers hPL hsort hRe) (initial A S)
    have hf : blockValue6 x y Re s A S W ≡ sweep6 x y A S W (posMask y s (primes y)) (negMask y s (primes y))
        (primesIn (primes y) Re) (Nat.sub (Nat.pow 2 S) 1) (prior y 3 (primes y)) [ZMOD 6] :=
      fast_ok6 (P := posMask y s (primes y)) (N := negMask y s (primes y)) hPL hRe (by omega) hS hW _ le_rfl (covers hPL hsort hRe) (initial A S)
    have h' : state x y Re s (A+S) ≡ state x y Re s A + blockValue6 x y Re s A S W [ZMOD 6] :=
      h.trans (hf.symm.add_left _)
    rw [show A+(n+1)*S = (A+S)+n*S by ring]
    change _ ≡ state x y Re s A + (blockValue6 x y Re s A S W + run6 x y Re s S W n (A+S)) [ZMOD 6]
    rw [← add_assoc]
    exact (ih (A+S)).trans (h'.add_right _)
end H1Mid6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
theorem PLy : PrimeList 454 (primes 454) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 454) 0 = true := by decide +kernel
theorem sorted : (primes 454).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 455 FL).length = 87 := by decide +kernel
theorem piY : Nat.primeCounting 454 = 87 :=
  (primeCount_list (okF (k := 455) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 454 FL).length = 87 := by decide +kernel
theorem piKe : Nat.primeCounting 453 = 87 :=
  (primeCount_list (okF (k := 454) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 99 FL).length = 25 := by decide +kernel
theorem piRe : Nat.primeCounting 98 = 25 :=
  (primeCount_list (okF (k := 99) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (0 + H2Pop.classSum (segTab 0 131072 (primes 2399) % 2^4850) 24 13 24) % 16777215 = 841 := by decide +kernel
theorem fcK : Fc 2400 4850 = 841 := step (t := 4850) fc0 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 9699 = 1197 :=
  pi_from_fc (z := 9699) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 94085731 / n) (enumAcc 15 (posMask 454 20 (primes 454)) 0 []) = 223962691 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 94085731 / n) (enumAcc 15 (negMask 454 20 (primes 454)) 0 []) = 224362423 := by decide +kernel
theorem ord : H2Lmo.Ord (454+1) 454 94085731 = (-399732 : ℤ) := by
  rw [ord_eq PLy (s := 20) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 94085731 : ℤ) + remaining 94085731 454 9700 = 312419 := by
  have hc := pi_sub_one (y := 454) (p := 9700) (by decide)
  change Nat.primeCounting 9699 = Nat.primeCounting 454 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (454+1) 9700).filter Nat.Prime).card = 1110 := by omega
  have hr := sum_pi_sub_one 454 9700
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (454+1) 9700).filter Nat.Prime, Nat.primeCounting (p-1)) = 712065 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 9699 : ℤ) - _ - _ = _
  rw [piK]
  decide
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
abbrev C := Q 94085731 455 9700 262144 134217727
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (87:ℤ) ≡ (Nat.primeCounting 454 : ℤ) [ZMOD 134217727] := by rw [piY]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 455 ∨ (t ≤ 455 ∧ 455 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (transK 94085731 455 9700 134217727 27 87 455 14 8192 32 9 (filt t FL) (filt 455 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  blockK (okF (k := t) (by omega) hb.2) (okF (k := 455) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht (by decide) (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
def p1 : C 1 (45296,3900552) := advance 0 1 455 (0,0) (45296,3900552) p0
theorem quotient : (∑ p ∈ (Ico (454+1) 9700).filter Nat.Prime,
    (Nat.primeCounting (94085731/p) : ℤ)) % 134217727 = 3899442 := by
  have h := p2_final p1 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 94085731) hp.1.1 (by decide : 0 < 455)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 454) (p := 9700) (by decide)
  change Nat.primeCounting 9699 = Nat.primeCounting 454 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (454+1) 9700).filter Nat.Prime).card = 1110 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (1110+w) % 134217727 = 3900552) : w % 134217727 = 3899442 := by omega
  exact drop _ h
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
set_option maxRecDepth 100000 in
def vP2 : leafSum 94085731 454 20 2 f2 (posMask 454 20 (primes 454)) = 6222733 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 94085731 454 20 2 f2 (negMask 454 20 (primes 454)) = 6965230 := by decide +kernel
theorem inner_2 : Inner 2 (454+1) 454 94085731 ≡ 133475230 [ZMOD 134217727] := by
  have h := level (x := 94085731) (y := 454) (s := 20) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 134217727
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 94085731 454 20 3 f3 (posMask 454 20 (primes 454)) = 2172522 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 94085731 454 20 3 f3 (negMask 454 20 (primes 454)) = 2968955 := by decide +kernel
theorem inner_3 : Inner 3 (454+1) 454 94085731 ≡ 133421294 [ZMOD 134217727] := by
  have h := level (x := 94085731) (y := 454) (s := 20) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 134217727
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 94085731 454 20 5 f5 (posMask 454 20 (primes 454)) = 756673 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 94085731 454 20 5 f5 (negMask 454 20 (primes 454)) = 1802441 := by decide +kernel
theorem inner_5 : Inner 5 (454+1) 454 94085731 ≡ 133171959 [ZMOD 134217727] := by
  have h := level (x := 94085731) (y := 454) (s := 20) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 134217727
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 94085731 454 20 7 f7 (posMask 454 20 (primes 454)) = 203633 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 94085731 454 20 7 f7 (negMask 454 20 (primes 454)) = 1311866 := by decide +kernel
theorem inner_7 : Inner 7 (454+1) 454 94085731 ≡ 133109494 [ZMOD 134217727] := by
  have h := level (x := 94085731) (y := 454) (s := 20) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 134217727
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 94085731 454 20 11 f11 (posMask 454 20 (primes 454)) = 48864 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 94085731 454 20 11 f11 (negMask 454 20 (primes 454)) = 904697 := by decide +kernel
theorem inner_11 : Inner 11 (454+1) 454 94085731 ≡ 133361894 [ZMOD 134217727] := by
  have h := level (x := 94085731) (y := 454) (s := 20) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 134217727
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 94085731 454 20 13 f13 (posMask 454 20 (primes 454)) = 11944 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 94085731 454 20 13 f13 (negMask 454 20 (primes 454)) = 773258 := by decide +kernel
theorem inner_13 : Inner 13 (454+1) 454 94085731 ≡ 133456413 [ZMOD 134217727] := by
  have h := level (x := 94085731) (y := 454) (s := 20) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 134217727
  rw [vP13, vN13] at h
  exact h.trans (by decide)
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
abbrev CI := QI 94085731 454 99 454 (2^10) 134217727
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 94085731 454 99 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 94085731 454 10 11 134217727 15 (filt 454 FL) (filt 455 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 99) (ke := 454) (dd := 15) (g := 11)
    (okF (k := 455) (by decide) (by decide)) (sortedF 455) (okF (k := 454) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i5 : CI 5 (1168,368282) := advI 0 5 (0,0) (1168,368282) [(0,102,454),(1,99,213),(2,99,151),(3,99,123),(4,99,106)] i0
set_option maxRecDepth 100000 in
theorem cardS : (Sset 99 454).card = 62 := card_S (a' := 98) (A := 25) (B := 87) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 99 454, Inner r (454 + 1) 454 94085731) % 134217727 = 133770023 := by
  have hU := QI_final i5 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 94085731 / r / p ≤ 94085731 / 99 / 99 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (94085731 / r / p + 1) / 2 ≤ 4800 := by
      have h2 : 94085731 / 99 / 99 = 9599 := by decide
      omega
    omega)
  have hc := catI (x := 94085731) (y := 454) (Re := 99) (ke := 454) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (454 : ℕ) - 1 = 453 from rfl, piKe, piY] at hc
  have hq := sq_sum 62 87 87
  have hU' := (Int.natCast_modEq_iff (n := 134217727)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 62, (k : ℤ) * ((k : ℤ) + 87 + 1 - 87)) = Q at hc hq
  generalize (∑ r ∈ Sset 99 454, ∑ p ∈ Pset r 454, (Fc 454 (tt 94085731 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
def PLm : ℕ := 0x68e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x20ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 454 20 (primes 454) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 454 20 (primes 454) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 454 3 (primes 454) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 454) 99 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 94085731 454 A S 27 W 5 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 94085731 454 99 20 27 5 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 94085731 454 99 20 27 5 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 94085731 454 99 20 27 5 A S W) (run 94085731 454 99 20 27 5 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 94085731 454 99 20 a ≡ v [ZMOD 134217727]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 27*2^W) (he : runL S W n a % 134217727 = c)
    (hq : QM a b) (hd : (b+c)%134217727 = d) : QM (a+n*S) d := by
  have h := chain (x := 94085731) (Re := 99) (s := 20) (V := 5)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^27 ≡ 1 [MOD 134217727]) n a
  have hh : run 94085731 454 99 20 27 5 S W n a ≡ c [ZMOD 134217727] :=
    (Int.mod_modEq _ _).symm.trans (show run 94085731 454 99 20 27 5 S W n a % 134217727 ≡ c [ZMOD 134217727] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 27*2^W := by decide)
    (he : runL S W n a % 134217727 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%134217727 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m106496 : QM 106496 130948640 := advM 0 4096 8 26 0 130948640 130948640 m0
theorem middle : mid 94085731 454 99 % 134217727 = 130948640 := by
  have h := finish (x := 94085731) (y := 454) (Re := 99) (s := 20) (d := 15) (A := 106496) (M := 134217727)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m106496
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T1
theorem spec_res : Spec (454+1) 454 94085731 % 134217727 = 125190858 := by
  have hi := catI_res
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (454+1) 454 94085731) ≡ 799996284 [ZMOD 134217727] :=
    (small (fun r => H2Lmo.Inner r (454+1) 454 94085731)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 799996284 [ZMOD 134217727]) (h2 : b % 134217727 = 130948640) (h3 : c % 134217727 = 133770023) :
      (a+b+c) % 134217727 = 125190858 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 94085731) (y := 454) (Re := 99) (by decide) (by decide)]
  exact combine _ _ _ hsm middle hi
theorem piRes : Nat.primeCounting 94085731 % 134217727 = 5439846 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  unfold remaining at hid
  omega
theorem endpoint : Nat.primeCounting 94085731 % 6 = 0 := by
  have h := piRes
  have hb := pi_le 94085731
  omega
end H1T1
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
theorem PLy : PrimeList 838 (primes 838) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 838) 0 = true := by decide +kernel
theorem sorted : (primes 838).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 839 FL).length = 145 := by decide +kernel
theorem piY : Nat.primeCounting 838 = 145 :=
  (primeCount_list (okF (k := 839) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 838 FL).length = 145 := by decide +kernel
theorem piKe : Nat.primeCounting 837 = 145 :=
  (primeCount_list (okF (k := 838) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 156 FL).length = 36 := by decide +kernel
theorem piRe : Nat.primeCounting 155 = 36 :=
  (primeCount_list (okF (k := 156) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (0 + H2Pop.classSum (segTab 0 131072 (primes 2399) % 2^12147) 24 13 24) % 16777215 = 2344 := by decide +kernel
theorem fcK : Fc 2400 12147 = 2344 := step (t := 12147) fc0 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 24294 = 2700 :=
  pi_from_fc (z := 24294) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 590237761 / n) (enumAcc 15 (posMask 838 27 (primes 838)) 0 []) = 1516251141 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 590237761 / n) (enumAcc 15 (negMask 838 27 (primes 838)) 0 []) = 1516350635 := by decide +kernel
theorem ord : H2Lmo.Ord (838+1) 838 590237761 = (-99494 : ℤ) := by
  rw [ord_eq PLy (s := 27) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 590237761 : ℤ) + remaining 590237761 838 24295 = 3533860 := by
  have hc := pi_sub_one (y := 838) (p := 24295) (by decide)
  change Nat.primeCounting 24294 = Nat.primeCounting 838 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (838+1) 24295).filter Nat.Prime).card = 2555 := by omega
  have hr := sum_pi_sub_one 838 24295
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (838+1) 24295).filter Nat.Prime, Nat.primeCounting (p-1)) = 3633210 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 24294 : ℤ) - _ - _ = _
  rw [piK]
  decide
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
abbrev C := Q 590237761 839 24295 262144 7
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (5:ℤ) ≡ (Nat.primeCounting 838 : ℤ) [ZMOD 7] := by rw [piY]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 839 ∨ (t ≤ 839 ∧ 839 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (transK 590237761 839 24295 7 6 5 839 16 8192 32 11 (filt t FL) (filt 839 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  blockK (okF (k := t) (by omega) hb.2) (okF (k := 839) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht (by decide) (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
def p1 : C 1 (0,5) := advance 0 1 839 (0,0) (0,5) p0
def p2 : C 2 (0,4) := advance 1 1 839 (0,5) (0,4) p1
theorem quotient : (∑ p ∈ (Ico (838+1) 24295).filter Nat.Prime,
    (Nat.primeCounting (590237761/p) : ℤ)) % 7 = 4 := by
  have h := p2_final p2 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 590237761) hp.1.1 (by decide : 0 < 839)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 838) (p := 24295) (by decide)
  change Nat.primeCounting 24294 = Nat.primeCounting 838 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (838+1) 24295).filter Nat.Prime).card = 2555 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (2555+w) % 7 = 4) : w % 7 = 4 := by omega
  exact drop _ h
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
set_option maxRecDepth 100000 in
def vP2 : leafSum 590237761 838 27 2 f2 (posMask 838 27 (primes 838)) = 40483688 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 590237761 838 27 2 f2 (negMask 838 27 (primes 838)) = 42325416 := by decide +kernel
theorem inner_2 : Inner 2 (838+1) 838 590237761 ≡ 0 [ZMOD 7] := by
  have h := level (x := 590237761) (y := 838) (s := 27) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 7
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 590237761 838 27 3 f3 (posMask 838 27 (primes 838)) = 15159026 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 590237761 838 27 3 f3 (negMask 838 27 (primes 838)) = 17829538 := by decide +kernel
theorem inner_3 : Inner 3 (838+1) 838 590237761 ≡ 2 [ZMOD 7] := by
  have h := level (x := 590237761) (y := 838) (s := 27) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 7
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 590237761 838 27 5 f5 (posMask 838 27 (primes 838)) = 5663506 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 590237761 838 27 5 f5 (negMask 838 27 (primes 838)) = 10283909 := by decide +kernel
theorem inner_5 : Inner 5 (838+1) 838 590237761 ≡ 3 [ZMOD 7] := by
  have h := level (x := 590237761) (y := 838) (s := 27) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 7
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 590237761 838 27 7 f7 (posMask 838 27 (primes 838)) = 2266558 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 590237761 838 27 7 f7 (negMask 838 27 (primes 838)) = 7266719 := by decide +kernel
theorem inner_7 : Inner 7 (838+1) 838 590237761 ≡ 2 [ZMOD 7] := by
  have h := level (x := 590237761) (y := 838) (s := 27) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 7
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 590237761 838 27 11 f11 (posMask 838 27 (primes 838)) = 690563 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 590237761 838 27 11 f11 (negMask 838 27 (primes 838)) = 5107119 := by decide +kernel
theorem inner_11 : Inner 11 (838+1) 838 590237761 ≡ 3 [ZMOD 7] := by
  have h := level (x := 590237761) (y := 838) (s := 27) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 7
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 590237761 838 27 13 f13 (posMask 838 27 (primes 838)) = 262812 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 590237761 838 27 13 f13 (negMask 838 27 (primes 838)) = 4331485 := by decide +kernel
theorem inner_13 : Inner 13 (838+1) 838 590237761 ≡ 0 [ZMOD 7] := by
  have h := level (x := 590237761) (y := 838) (s := 27) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 7
  rw [vP13, vN13] at h
  exact h.trans (by decide)
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
abbrev CI := QI 590237761 838 156 838 (2^10) 7
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 590237761 838 156 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 590237761 838 10 11 7 15 (filt 838 FL) (filt 839 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 156) (ke := 838) (dd := 15) (g := 11)
    (okF (k := 839) (by decide) (by decide)) (sortedF 839) (okF (k := 838) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i12 : CI 12 (5,6) := advI 0 12 (0,0) (5,6) [(0,344,838),(1,172,536),(2,156,379),(3,156,309),(4,156,267),(5,156,239),(6,156,218),(7,156,202),(8,156,189),(9,156,178),(10,156,169),(11,156,161)] i0
set_option maxRecDepth 100000 in
theorem cardS : (Sset 156 838).card = 109 := card_S (a' := 155) (A := 36) (B := 145) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 156 838, Inner r (838 + 1) 838 590237761) % 7 = 2 := by
  have hU := QI_final i12 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 590237761 / r / p ≤ 590237761 / 156 / 156 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (590237761 / r / p + 1) / 2 ≤ 12127 := by
      have h2 : 590237761 / 156 / 156 = 24253 := by decide
      omega
    omega)
  have hc := catI (x := 590237761) (y := 838) (Re := 156) (ke := 838) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (838 : ℕ) - 1 = 837 from rfl, piKe, piY] at hc
  have hq := sq_sum 109 145 145
  have hU' := (Int.natCast_modEq_iff (n := 7)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 109, (k : ℤ) * ((k : ℤ) + 145 + 1 - 145)) = Q at hc hq
  generalize (∑ r ∈ Sset 156 838, ∑ p ∈ Pset r 838, (Fc 838 (tt 590237761 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
def PLm : ℕ := 0x488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x46ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 838 27 (primes 838) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 838 27 (primes 838) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 838 3 (primes 838) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 838) 156 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 590237761 838 A S 6 W 8 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 590237761 838 156 27 6 8 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 590237761 838 156 27 6 8 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 590237761 838 156 27 6 8 A S W) (run 590237761 838 156 27 6 8 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 590237761 838 156 27 a ≡ v [ZMOD 7]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 6*2^W) (he : runL S W n a % 7 = c)
    (hq : QM a b) (hd : (b+c)%7 = d) : QM (a+n*S) d := by
  have h := chain (x := 590237761) (Re := 156) (s := 27) (V := 8)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^6 ≡ 1 [MOD 7]) n a
  have hh : run 590237761 838 156 27 6 8 S W n a ≡ c [ZMOD 7] :=
    (Int.mod_modEq _ _).symm.trans (show run 590237761 838 156 27 6 8 S W n a % 7 ≡ c [ZMOD 7] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 6*2^W := by decide)
    (he : runL S W n a % 7 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%7 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m131072 : QM 131072 3 := advM 0 4096 10 32 0 3 3 m0
def m262144 : QM 262144 6 := advM 131072 4096 10 32 3 3 6 m131072
def m352256 : QM 352256 1 := advM 262144 4096 10 22 6 2 1 m262144
theorem middle : mid 590237761 838 156 % 7 = 1 := by
  have h := finish (x := 590237761) (y := 838) (Re := 156) (s := 27) (d := 15) (A := 352256) (M := 7)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m352256
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T2
theorem spec_res : Spec (838+1) 838 590237761 % 7 = 6 := by
  have hi := catI_res
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (838+1) 838 590237761) ≡ 10 [ZMOD 7] :=
    (small (fun r => H2Lmo.Inner r (838+1) 838 590237761)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 10 [ZMOD 7]) (h2 : b % 7 = 1) (h3 : c % 7 = 2) :
      (a+b+c) % 7 = 6 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 590237761) (y := 838) (Re := 156) (by decide) (by decide)]
  exact combine _ _ _ hsm middle hi
theorem piRes : Nat.primeCounting 590237761 % 7 = 5 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  unfold remaining at hid
  omega
theorem endpoint : Nat.primeCounting 590237761 % 7 = 5 := piRes
end H1T2
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
theorem PLy : PrimeList 2184 (primes 2184) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 2184) 0 = true := by decide +kernel
theorem sorted : (primes 2184).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 2185 FL).length = 327 := by decide +kernel
theorem piY : Nat.primeCounting 2184 = 327 :=
  (primeCount_list (okF (k := 2185) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2184 FL).length = 327 := by decide +kernel
theorem piKe : Nat.primeCounting 2183 = 327 :=
  (primeCount_list (okF (k := 2184) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 320 FL).length = 66 := by decide +kernel
theorem piRe : Nat.primeCounting 319 = 66 :=
  (primeCount_list (okF (k := 320) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (0 + H2Pop.classSum (segTab 0 131072 (primes 2399) % 2^51053) 24 13 24) % 16777215 = 9423 := by decide +kernel
theorem fcK : Fc 2400 51053 = 9423 := step (t := 51053) fc0 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 102105 = 9779 :=
  pi_from_fc (z := 102105) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 10425579253 / n) (enumAcc 15 (posMask 2184 45 (primes 2184)) 0 []) = 29820312146 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 10425579253 / n) (enumAcc 15 (negMask 2184 45 (primes 2184)) 0 []) = 29786836763 := by decide +kernel
theorem ord : H2Lmo.Ord (2184+1) 2184 10425579253 = (33475383 : ℤ) := by
  rw [ord_eq PLy (s := 45) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 10425579253 : ℤ) + remaining 10425579253 2184 102106 = 81231939 := by
  have hc := pi_sub_one (y := 2184) (p := 102106) (by decide)
  change Nat.primeCounting 102105 = Nat.primeCounting 2184 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (2184+1) 102106).filter Nat.Prime).card = 9452 := by omega
  have hr := sum_pi_sub_one 2184 102106
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (2184+1) 102106).filter Nat.Prime, Nat.primeCounting (p-1)) = 47756230 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 102105 : ℤ) - _ - _ = _
  rw [piK]
  decide
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
abbrev C := Q 10425579253 2185 102106 262144 11
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (8:ℤ) ≡ (Nat.primeCounting 2184 : ℤ) [ZMOD 11] := by rw [piY]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 2185 ∨ (t ≤ 2185 ∧ 2185 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (transK 10425579253 2185 102106 11 10 8 2185 15 8192 32 10 (filt t FL) (filt 2185 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  blockK (okF (k := t) (by omega) hb.2) (okF (k := 2185) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht (by decide) (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
def p1 : C 1 (10,9) := advance 0 1 2185 (0,0) (10,9) p0
def p5 : C 5 (0,1) := advance 1 4 1620 (10,9) (0,1) p1
def p9 : C 9 (5,4) := advance 5 4 2173 (0,1) (5,4) p5
def p10 : C 10 (3,3) := advance 9 1 2185 (5,4) (3,3) p9
theorem quotient : (∑ p ∈ (Ico (2184+1) 102106).filter Nat.Prime,
    (Nat.primeCounting (10425579253/p) : ℤ)) % 11 = 0 := by
  have h := p2_final p10 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 10425579253) hp.1.1 (by decide : 0 < 2185)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 2184) (p := 102106) (by decide)
  change Nat.primeCounting 102105 = Nat.primeCounting 2184 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (2184+1) 102106).filter Nat.Prime).card = 9452 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (9452+w) % 11 = 3) : w % 11 = 0 := by omega
  exact drop _ h
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
set_option maxRecDepth 100000 in
def vP2 : leafSum 10425579253 2184 45 2 f2 (posMask 2184 45 (primes 2184)) = 746558021 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 10425579253 2184 45 2 f2 (negMask 2184 45 (primes 2184)) = 729374809 := by decide +kernel
theorem inner_2 : Inner 2 (2184+1) 2184 10425579253 ≡ 2 [ZMOD 11] := by
  have h := level (x := 10425579253) (y := 2184) (s := 45) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 11
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 10425579253 2184 45 3 f3 (posMask 2184 45 (primes 2184)) = 279509486 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 10425579253 2184 45 3 f3 (negMask 2184 45 (primes 2184)) = 299897224 := by decide +kernel
theorem inner_3 : Inner 3 (2184+1) 2184 10425579253 ≡ 3 [ZMOD 11] := by
  have h := level (x := 10425579253) (y := 2184) (s := 45) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 11
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 10425579253 2184 45 5 f5 (posMask 2184 45 (primes 2184)) = 121373166 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 10425579253 2184 45 5 f5 (negMask 2184 45 (primes 2184)) = 163714956 := by decide +kernel
theorem inner_5 : Inner 5 (2184+1) 2184 10425579253 ≡ 4 [ZMOD 11] := by
  have h := level (x := 10425579253) (y := 2184) (s := 45) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 11
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 10425579253 2184 45 7 f7 (posMask 2184 45 (primes 2184)) = 59694280 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 10425579253 2184 45 7 f7 (negMask 2184 45 (primes 2184)) = 113038306 := by decide +kernel
theorem inner_7 : Inner 7 (2184+1) 2184 10425579253 ≡ 1 [ZMOD 11] := by
  have h := level (x := 10425579253) (y := 2184) (s := 45) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 11
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 10425579253 2184 45 11 f11 (posMask 2184 45 (primes 2184)) = 26377432 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 10425579253 2184 45 11 f11 (negMask 2184 45 (primes 2184)) = 77974091 := by decide +kernel
theorem inner_11 : Inner 11 (2184+1) 2184 10425579253 ≡ 7 [ZMOD 11] := by
  have h := level (x := 10425579253) (y := 2184) (s := 45) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 11
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 10425579253 2184 45 13 f13 (posMask 2184 45 (primes 2184)) = 13014449 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 10425579253 2184 45 13 f13 (negMask 2184 45 (primes 2184)) = 65376774 := by decide +kernel
theorem inner_13 : Inner 13 (2184+1) 2184 10425579253 ≡ 7 [ZMOD 11] := by
  have h := level (x := 10425579253) (y := 2184) (s := 45) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 11
  rw [vP13, vN13] at h
  exact h.trans (by decide)
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
abbrev CI := QI 10425579253 2184 320 2184 (2^10) 11
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 10425579253 2184 320 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 10425579253 2184 10 11 11 15 (filt 2184 FL) (filt 2185 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 320) (ke := 2184) (dd := 15) (g := 11)
    (okF (k := 2185) (by decide) (by decide)) (sortedF 2185) (okF (k := 2184) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i10 : CI 10 (6,0) := advI 0 10 (0,0) (6,0) [(0,2185,2184),(1,1166,2184),(2,777,1594),(3,583,1302),(4,467,1127),(5,389,1008),(6,333,920),(7,320,852),(8,320,797),(9,320,751)] i0
set_option maxRecDepth 200000 in
def i50 : CI 50 (8,4) := advI 10 50 (6,0) (8,4) [(10,320,712),(11,320,679),(12,320,650),(13,320,625),(14,320,602),(15,320,582),(16,320,563),(17,320,546),(18,320,531),(19,320,517),(20,320,504),(21,320,491),(22,320,480),(23,320,469),(24,320,460),(25,320,450),(26,320,441),(27,320,433),(28,320,425),(29,320,418),(30,320,411),(31,320,404),(32,320,398),(33,320,392),(34,320,386),(35,320,380),(36,320,375),(37,320,370),(38,320,365),(39,320,360),(40,320,356),(41,320,351),(42,320,347),(43,320,343),(44,320,339),(45,320,335),(46,320,332),(47,320,328),(48,320,325),(49,320,321)] i10
set_option maxRecDepth 100000 in
theorem cardS : (Sset 320 2184).card = 261 := card_S (a' := 319) (A := 66) (B := 327) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 320 2184, Inner r (2184 + 1) 2184 10425579253) % 11 = 4 := by
  have hU := QI_final i50 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 10425579253 / r / p ≤ 10425579253 / 320 / 320 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (10425579253 / r / p + 1) / 2 ≤ 50906 := by
      have h2 : 10425579253 / 320 / 320 = 101812 := by decide
      omega
    omega)
  have hc := catI (x := 10425579253) (y := 2184) (Re := 320) (ke := 2184) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2184 : ℕ) - 1 = 2183 from rfl, piKe, piY] at hc
  have hq := sq_sum 261 327 327
  have hU' := (Int.natCast_modEq_iff (n := 11)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 261, (k : ℤ) * ((k : ℤ) + 327 + 1 - 327)) = Q at hc hq
  generalize (∑ r ∈ Sset 320 2184, ∑ p ∈ Pset r 2184, (Fc 2184 (tt 10425579253 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
def PLm : ℕ := 0xe26ca0a82a0404cca002e484006284480ae642c42c04240c82e242caa402ee428a8c2482e80c044206280ae8606a40c8ae0228466e24820888c4668c800aa0c28024ca4e8280c4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x8000e4604aaca0246e0086aee042a80e000a82842e84aa24c0c242048ac002c00424a6402e0e2ac2080c40684800c06406c860880c228e4260a00224ea0402068ca20202c4c28e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 2184 45 (primes 2184) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 2184 45 (primes 2184) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 2184 3 (primes 2184) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 2184) 320 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 10425579253 2184 A S 10 W 8 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 10425579253 2184 320 45 10 8 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 10425579253 2184 320 45 10 8 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 10425579253 2184 320 45 10 8 A S W) (run 10425579253 2184 320 45 10 8 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 10425579253 2184 320 45 a ≡ v [ZMOD 11]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 10*2^W) (he : runL S W n a % 11 = c)
    (hq : QM a b) (hd : (b+c)%11 = d) : QM (a+n*S) d := by
  have h := chain (x := 10425579253) (Re := 320) (s := 45) (V := 8)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^10 ≡ 1 [MOD 11]) n a
  have hh : run 10425579253 2184 320 45 10 8 S W n a ≡ c [ZMOD 11] :=
    (Int.mod_modEq _ _).symm.trans (show run 10425579253 2184 320 45 10 8 S W n a % 11 ≡ c [ZMOD 11] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 10*2^W := by decide)
    (he : runL S W n a % 11 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%11 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m16384 : QM 16384 10 := advM 0 4096 9 4 0 10 10 m0
def m28672 : QM 28672 0 := advM 16384 4096 9 3 10 1 0 m16384
def m53248 : QM 53248 9 := advM 28672 4096 9 6 0 9 9 m28672
def m135168 : QM 135168 10 := advM 53248 4096 9 20 9 1 10 m53248
def m266240 : QM 266240 6 := advM 135168 4096 9 32 10 7 6 m135168
def m397312 : QM 397312 3 := advM 266240 4096 9 32 6 8 3 m266240
def m528384 : QM 528384 2 := advM 397312 4096 9 32 3 10 2 m397312
def m659456 : QM 659456 8 := advM 528384 4096 9 32 2 6 8 m528384
def m790528 : QM 790528 8 := advM 659456 4096 9 32 8 0 8 m659456
def m921600 : QM 921600 7 := advM 790528 4096 9 32 8 10 7 m790528
def m1048576 : QM 1048576 3 := advM 921600 4096 9 31 7 7 3 m921600
def m1572864 : QM 1572864 9 := advM 1048576 16384 11 32 3 6 9 m1048576
def m2097152 : QM 2097152 5 := advM 1572864 16384 11 32 9 7 5 m1572864
def m2392064 : QM 2392064 5 := advM 2097152 16384 11 18 5 0 5 m2097152
theorem middle : mid 10425579253 2184 320 % 11 = 5 := by
  have h := finish (x := 10425579253) (y := 2184) (Re := 320) (s := 45) (d := 15) (A := 2392064) (M := 11)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m2392064
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T3
theorem spec_res : Spec (2184+1) 2184 10425579253 % 11 = 0 := by
  have hi := catI_res
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (2184+1) 2184 10425579253) ≡ 24 [ZMOD 11] :=
    (small (fun r => H2Lmo.Inner r (2184+1) 2184 10425579253)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 24 [ZMOD 11]) (h2 : b % 11 = 5) (h3 : c % 11 = 4) :
      (a+b+c) % 11 = 0 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 10425579253) (y := 2184) (Re := 320) (by decide) (by decide)]
  exact combine _ _ _ hsm middle hi
theorem piRes : Nat.primeCounting 10425579253 % 11 = 8 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  unfold remaining at hid
  omega
theorem endpoint : Nat.primeCounting 10425579253 % 11 = 8 := piRes
end H1T3
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
theorem PLy : PrimeList 3036 (primes 3036) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 3036) 0 = true := by decide +kernel
theorem sorted : (primes 3036).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 3037 FL).length = 434 := by decide +kernel
theorem piY : Nat.primeCounting 3036 = 434 :=
  (primeCount_list (okF (k := 3037) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2400 FL).length = 357 := by decide +kernel
theorem piKe : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (okF (k := 2400) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 410 FL).length = 80 := by decide +kernel
theorem piRe : Nat.primeCounting 409 = 80 :=
  (primeCount_list (okF (k := 410) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (0 + H2Pop.classSum (segTab 0 131072 (primes 2399) % 2^83675) 24 13 24) % 16777215 = 14933 := by decide +kernel
theorem fcK : Fc 2400 83675 = 14933 := step (t := 83675) fc0 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 167350 = 15289 :=
  pi_from_fc (z := 167350) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 28006150079 / n) (enumAcc 15 (posMask 3036 54 (primes 3036)) 0 []) = 82858223986 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 28006150079 / n) (enumAcc 15 (negMask 3036 54 (primes 3036)) 0 []) = 82895525918 := by decide +kernel
theorem ord : H2Lmo.Ord (3036+1) 3036 28006150079 = (-37301932 : ℤ) := by
  rw [ord_eq PLy (s := 54) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 28006150079 : ℤ) + remaining 28006150079 3036 167351 = 79473656 := by
  have hc := pi_sub_one (y := 3036) (p := 167351) (by decide)
  change Nat.primeCounting 167350 = Nat.primeCounting 3036 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (3036+1) 167351).filter Nat.Prime).card = 14855 := by omega
  have hr := sum_pi_sub_one 3036 167351
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (3036+1) 167351).filter Nat.Prime, Nat.primeCounting (p-1)) = 116775155 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 167350 : ℤ) - _ - _ = _
  rw [piK]
  decide
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
abbrev C := Q 28006150079 3037 167351 262144 3
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (2:ℤ) ≡ (Nat.primeCounting 3036 : ℤ) [ZMOD 3] := by rw [piY]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 3037 ∨ (t ≤ 3037 ∧ 3037 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (transK 28006150079 3037 167351 3 4 2 2400 16 8192 32 11 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  blockK (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht (by decide) (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
def p1 : C 1 (0,2) := advance 0 1 3037 (0,0) (0,2) p0
def p5 : C 5 (0,0) := advance 1 4 1620 (0,2) (0,0) p1
def p9 : C 9 (2,0) := advance 5 4 2173 (0,0) (2,0) p5
def p13 : C 13 (0,2) := advance 9 4 2611 (2,0) (0,2) p9
def p17 : C 17 (0,0) := advance 13 4 2986 (0,2) (0,0) p13
def p18 : C 18 (2,0) := advance 17 1 3037 (0,0) (2,0) p17
theorem quotient : (∑ p ∈ (Ico (3036+1) 167351).filter Nat.Prime,
    (Nat.primeCounting (28006150079/p) : ℤ)) % 3 = 1 := by
  have h := p2_final p18 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 28006150079) hp.1.1 (by decide : 0 < 3037)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 3036) (p := 167351) (by decide)
  change Nat.primeCounting 167350 = Nat.primeCounting 3036 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (3036+1) 167351).filter Nat.Prime).card = 14855 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (14855+w) % 3 = 0) : w % 3 = 1 := by omega
  exact drop _ h
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
set_option maxRecDepth 100000 in
def vP2 : leafSum 28006150079 3036 54 2 f2 (posMask 3036 54 (primes 3036)) = 1932664361 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 28006150079 3036 54 2 f2 (negMask 3036 54 (primes 3036)) = 1970398698 := by decide +kernel
theorem inner_2 : Inner 2 (3036+1) 3036 28006150079 ≡ 2 [ZMOD 3] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 3
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 28006150079 3036 54 3 f3 (posMask 3036 54 (primes 3036)) = 747909300 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 28006150079 3036 54 3 f3 (negMask 3036 54 (primes 3036)) = 813617948 := by decide +kernel
theorem inner_3 : Inner 3 (3036+1) 3036 28006150079 ≡ 1 [ZMOD 3] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 3
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 28006150079 3036 54 5 f5 (posMask 3036 54 (primes 3036)) = 334610516 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 28006150079 3036 54 5 f5 (negMask 3036 54 (primes 3036)) = 426205555 := by decide +kernel
theorem inner_5 : Inner 5 (3036+1) 3036 28006150079 ≡ 1 [ZMOD 3] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 3
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 28006150079 3036 54 7 f7 (posMask 3036 54 (primes 3036)) = 171747104 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 28006150079 3036 54 7 f7 (negMask 3036 54 (primes 3036)) = 291316536 := by decide +kernel
theorem inner_7 : Inner 7 (3036+1) 3036 28006150079 ≡ 2 [ZMOD 3] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 3
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 28006150079 3036 54 11 f11 (posMask 3036 54 (primes 3036)) = 80424300 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 28006150079 3036 54 11 f11 (negMask 3036 54 (primes 3036)) = 201723830 := by decide +kernel
theorem inner_11 : Inner 11 (3036+1) 3036 28006150079 ≡ 1 [ZMOD 3] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 3
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 28006150079 3036 54 13 f13 (posMask 3036 54 (primes 3036)) = 44101928 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 28006150079 3036 54 13 f13 (negMask 3036 54 (primes 3036)) = 167446023 := by decide +kernel
theorem inner_13 : Inner 13 (3036+1) 3036 28006150079 ≡ 2 [ZMOD 3] := by
  have h := level (x := 28006150079) (y := 3036) (s := 54) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 3
  rw [vP13, vN13] at h
  exact h.trans (by decide)
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
abbrev CI := QI 28006150079 3036 410 2400 (2^10) 3
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 28006150079 3036 410 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 28006150079 3036 10 11 3 15 (filt 2400 FL) (filt 3037 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 410) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 3037) (by decide) (by decide)) (sortedF 3037) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i5 : CI 5 (1,0) := advI 0 5 (0,0) (1,0) [(0,3037,3036),(1,2252,3036),(2,1502,2614),(3,1126,2134),(4,901,1848)] i0
set_option maxRecDepth 200000 in
def i17 : CI 17 (0,1) := advI 5 17 (1,0) (0,1) [(5,751,1653),(6,644,1509),(7,563,1397),(8,501,1306),(9,451,1232),(10,410,1168),(11,410,1114),(12,410,1066),(13,410,1025),(14,410,987),(15,410,954),(16,410,923)] i5
set_option maxRecDepth 200000 in
def i65 : CI 65 (0,1) := advI 17 65 (0,1) (0,1) [(17,410,896),(18,410,871),(19,410,847),(20,410,826),(21,410,806),(22,410,787),(23,410,770),(24,410,754),(25,410,739),(26,410,724),(27,410,711),(28,410,698),(29,410,686),(30,410,674),(31,410,663),(32,410,653),(33,410,643),(34,410,633),(35,410,624),(36,410,615),(37,410,607),(38,410,599),(39,410,591),(40,410,584),(41,410,577),(42,410,570),(43,410,563),(44,410,556),(45,410,550),(46,410,544),(47,410,538),(48,410,533),(49,410,527),(50,410,522),(51,410,517),(52,410,512),(53,410,507),(54,410,502),(55,410,498),(56,410,493),(57,410,489),(58,410,485),(59,410,480),(60,410,476),(61,410,472),(62,410,469),(63,410,465),(64,410,461)] i17
set_option maxRecDepth 200000 in
def i82 : CI 82 (2,0) := advI 65 82 (0,1) (2,0) [(65,410,458),(66,410,454),(67,410,451),(68,410,447),(69,410,444),(70,410,441),(71,410,438),(72,410,435),(73,410,432),(74,410,429),(75,410,426),(76,410,423),(77,410,420),(78,410,418),(79,410,415),(80,410,412),(81,410,410)] i65
set_option maxRecDepth 100000 in
theorem cardS : (Sset 410 3036).card = 354 := card_S (a' := 409) (A := 80) (B := 434) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 410 3036, Inner r (3036 + 1) 3036 28006150079) % 3 = 1 := by
  have hU := QI_final i82 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 28006150079 / r / p ≤ 28006150079 / 410 / 410 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (28006150079 / r / p + 1) / 2 ≤ 83302 := by
      have h2 : 28006150079 / 410 / 410 = 166604 := by decide
      omega
    omega)
  have hc := catI (x := 28006150079) (y := 3036) (Re := 410) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2400 : ℕ) - 1 = 2399 from rfl, piKe, piY] at hc
  have hq := sq_sum 354 357 434
  have hU' := (Int.natCast_modEq_iff (n := 3)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 354, (k : ℤ) * ((k : ℤ) + 357 + 1 - 434)) = Q at hc hq
  generalize (∑ r ∈ Sset 410 3036, ∑ p ∈ Pset r 3036, (Fc 2400 (tt 28006150079 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
def PLm : ℕ := 0x8e84224a84acce66064c0a860aa4a42c4686062406c8cc062c08884e8a0400a082806a00c80e00e00062000020060206a0e40a8c4c86c8468662acec402022400ea28268e8ac4e0e4a24c0e2c0ca084088400460e82044082caa80e4008288080c6226004ac0e84428ce4e26ca0a82a0404cca002e484006284480ae642c42c04240c82e242caa402ee428a8c2482e80c044206280ae8606a40c8ae0228466e24820888c4668c800aa0c28024ca4e8280c4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x404ac4a068402000a882e060e0484ac22828084a402220a88266068044e2ca44646e04aa06a0e40aec8ce66e8e48e8e00808e442222804a860804002aa4c848460446804064220a0848a26080c24e60e268ee28202c8aae640044e0266686466e20888cea4060288c420208000e4604aaca0246e0086aee042a80e000a82842e84aa24c0c242048ac002c00424a6402e0e2ac2080c40684800c06406c860880c228e4260a00224ea0402068ca20202c4c28e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 3036 54 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 3036 54 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 3036 3 (primes 3036) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 3036) 410 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 28006150079 3036 A S 4 W 10 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 28006150079 3036 410 54 4 10 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 28006150079 3036 410 54 4 10 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 28006150079 3036 410 54 4 10 A S W) (run 28006150079 3036 410 54 4 10 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 28006150079 3036 410 54 a ≡ v [ZMOD 3]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 4*2^W) (he : runL S W n a % 3 = c)
    (hq : QM a b) (hd : (b+c)%3 = d) : QM (a+n*S) d := by
  have h := chain (x := 28006150079) (Re := 410) (s := 54) (V := 10)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^4 ≡ 1 [MOD 3]) n a
  have hh : run 28006150079 3036 410 54 4 10 S W n a ≡ c [ZMOD 3] :=
    (Int.mod_modEq _ _).symm.trans (show run 28006150079 3036 410 54 4 10 S W n a % 3 ≡ c [ZMOD 3] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 4*2^W := by decide)
    (he : runL S W n a % 3 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%3 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m20480 : QM 20480 2 := advM 0 4096 10 5 0 2 2 m0
def m28672 : QM 28672 0 := advM 20480 4096 10 2 2 1 0 m20480
def m40960 : QM 40960 0 := advM 28672 4096 10 3 0 0 0 m28672
def m57344 : QM 57344 2 := advM 40960 4096 10 4 0 2 2 m40960
def m86016 : QM 86016 1 := advM 57344 4096 10 7 2 2 1 m57344
def m143360 : QM 143360 1 := advM 86016 4096 10 14 1 0 1 m86016
def m274432 : QM 274432 1 := advM 143360 4096 10 32 1 0 1 m143360
def m405504 : QM 405504 1 := advM 274432 4096 10 32 1 0 1 m274432
def m536576 : QM 536576 2 := advM 405504 4096 10 32 1 1 2 m405504
def m667648 : QM 667648 0 := advM 536576 4096 10 32 2 1 0 m536576
def m798720 : QM 798720 2 := advM 667648 4096 10 32 0 2 2 m667648
def m929792 : QM 929792 1 := advM 798720 4096 10 32 2 2 1 m798720
def m1048576 : QM 1048576 0 := advM 929792 4096 10 29 1 2 0 m929792
def m1572864 : QM 1572864 1 := advM 1048576 16384 12 32 0 1 1 m1048576
def m2097152 : QM 2097152 2 := advM 1572864 16384 12 32 1 1 2 m1572864
def m2621440 : QM 2621440 0 := advM 2097152 16384 12 32 2 1 0 m2097152
def m3145728 : QM 3145728 1 := advM 2621440 16384 12 32 0 1 1 m2621440
def m3670016 : QM 3670016 2 := advM 3145728 16384 12 32 1 1 2 m3145728
def m4194304 : QM 4194304 2 := advM 3670016 16384 12 32 2 0 2 m3670016
def m4620288 : QM 4620288 1 := advM 4194304 16384 12 26 2 2 1 m4194304
theorem middle : mid 28006150079 3036 410 % 3 = 1 := by
  have h := finish (x := 28006150079) (y := 3036) (Re := 410) (s := 54) (d := 15) (A := 4620288) (M := 3)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m4620288
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T4
theorem spec_res : Spec (3036+1) 3036 28006150079 % 3 = 2 := by
  have hi := catI_res
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (3036+1) 3036 28006150079) ≡ 9 [ZMOD 3] :=
    (small (fun r => H2Lmo.Inner r (3036+1) 3036 28006150079)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 9 [ZMOD 3]) (h2 : b % 3 = 1) (h3 : c % 3 = 1) :
      (a+b+c) % 3 = 2 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 28006150079) (y := 3036) (Re := 410) (by decide) (by decide)]
  exact combine _ _ _ hsm middle hi
theorem piRes : Nat.primeCounting 28006150079 % 3 = 2 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  unfold remaining at hid
  omega
theorem endpoint : Nat.primeCounting 28006150079 % 3 = 2 := piRes
end H1T4
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
theorem PLy : PrimeList 5894 (primes 5894) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 5894) 0 = true := by decide +kernel
theorem sorted : (primes 5894).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 5895 FL).length = 775 := by decide +kernel
theorem piY : Nat.primeCounting 5894 = 775 :=
  (primeCount_list (okF (k := 5895) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2400 FL).length = 357 := by decide +kernel
theorem piKe : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (okF (k := 2400) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 673 FL).length = 121 := by decide +kernel
theorem piRe : Nat.primeCounting 672 = 121 :=
  (primeCount_list (okF (k := 673) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (22644 + H2Pop.classSum (segTab 131072 131072 (primes 2399) % 2^95190) 24 13 24) % 16777215 = 37550 := by decide +kernel
theorem fcK : Fc 2400 226262 = 37550 := step (t := 95190) fc131072 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 452524 = 37906 :=
  pi_from_fc (z := 452524) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 204778727327 / n) (enumAcc 15 (posMask 5894 75 (primes 5894)) 0 []) = 647150927549 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 204778727327 / n) (enumAcc 15 (negMask 5894 75 (primes 5894)) 0 []) = 647329046756 := by decide +kernel
theorem ord : H2Lmo.Ord (5894+1) 5894 204778727327 = (-178119207 : ℤ) := by
  rw [ord_eq PLy (s := 75) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 204778727327 : ℤ) + remaining 204778727327 5894 452525 = 539995107 := by
  have hc := pi_sub_one (y := 5894) (p := 452525) (by decide)
  change Nat.primeCounting 452524 = Nat.primeCounting 5894 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (5894+1) 452525).filter Nat.Prime).card = 37131 := by omega
  have hr := sum_pi_sub_one 5894 452525
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (5894+1) 452525).filter Nat.Prime, Nat.primeCounting (p-1)) = 718113540 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 452524 : ℤ) - _ - _ = _
  rw [piK]
  decide
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
abbrev C := Q 204778727327 5895 452525 262144 5
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (0:ℤ) ≡ (Nat.primeCounting 5894 : ℤ) [ZMOD 5] := by rw [piY]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 5895 ∨ (t ≤ 5895 ∧ 5895 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (transK 204778727327 5895 452525 5 4 0 2400 16 8192 32 11 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  blockK (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht (by decide) (by decide) (by decide) (by decide) cut (by decide) (by decide) h he
def p1 : C 1 (1,1) := advance 0 1 5895 (0,0) (1,1) p0
def p5 : C 5 (4,3) := advance 1 4 1620 (1,1) (4,3) p1
def p9 : C 9 (3,1) := advance 5 4 2173 (4,3) (3,1) p5
def p13 : C 13 (2,0) := advance 9 4 2611 (3,1) (2,0) p9
def p17 : C 17 (2,3) := advance 13 4 2986 (2,0) (2,3) p13
def p21 : C 21 (4,2) := advance 17 4 3319 (2,3) (4,2) p17
def p25 : C 25 (3,1) := advance 21 4 3621 (4,2) (3,1) p21
def p29 : C 29 (0,1) := advance 25 4 3900 (3,1) (0,1) p25
def p33 : C 33 (2,2) := advance 29 4 4160 (0,1) (2,2) p29
def p37 : C 37 (4,2) := advance 33 4 4405 (2,2) (4,2) p33
def p41 : C 41 (3,1) := advance 37 4 4637 (4,2) (3,1) p37
def p45 : C 45 (4,3) := advance 41 4 4858 (3,1) (4,3) p41
def p49 : C 49 (1,1) := advance 45 4 5069 (4,3) (1,1) p45
def p53 : C 53 (1,3) := advance 49 4 5272 (1,1) (1,3) p49
def p57 : C 57 (1,3) := advance 53 4 5467 (1,3) (1,3) p53
def p61 : C 61 (2,4) := advance 57 4 5656 (1,3) (2,4) p57
def p65 : C 65 (3,0) := advance 61 4 5838 (2,4) (3,0) p61
def p67 : C 67 (0,2) := advance 65 2 5895 (3,0) (0,2) p65
theorem quotient : (∑ p ∈ (Ico (5894+1) 452525).filter Nat.Prime,
    (Nat.primeCounting (204778727327/p) : ℤ)) % 5 = 1 := by
  have h := p2_final p67 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 204778727327) hp.1.1 (by decide : 0 < 5895)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 5894) (p := 452525) (by decide)
  change Nat.primeCounting 452524 = Nat.primeCounting 5894 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (5894+1) 452525).filter Nat.Prime).card = 37131 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (37131+w) % 5 = 2) : w % 5 = 1 := by omega
  exact drop _ h
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
set_option maxRecDepth 100000 in
def vP2 : leafSum 204778727327 5894 75 2 f2 (posMask 5894 75 (primes 5894)) = 14420778050 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 204778727327 5894 75 2 f2 (negMask 5894 75 (primes 5894)) = 14409411620 := by decide +kernel
theorem inner_2 : Inner 2 (5894+1) 5894 204778727327 ≡ 0 [ZMOD 5] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 5
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 204778727327 5894 75 3 f3 (posMask 5894 75 (primes 5894)) = 5514223932 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 204778727327 5894 75 3 f3 (negMask 5894 75 (primes 5894)) = 5864135417 := by decide +kernel
theorem inner_3 : Inner 3 (5894+1) 5894 204778727327 ≡ 0 [ZMOD 5] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 5
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 204778727327 5894 75 5 f5 (posMask 5894 75 (primes 5894)) = 2552206261 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 204778727327 5894 75 5 f5 (negMask 5894 75 (primes 5894)) = 3008908874 := by decide +kernel
theorem inner_5 : Inner 5 (5894+1) 5894 204778727327 ≡ 2 [ZMOD 5] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 5
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 204778727327 5894 75 7 f7 (posMask 5894 75 (primes 5894)) = 1382622970 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 204778727327 5894 75 7 f7 (negMask 5894 75 (primes 5894)) = 1982028757 := by decide +kernel
theorem inner_7 : Inner 7 (5894+1) 5894 204778727327 ≡ 3 [ZMOD 5] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 5
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 204778727327 5894 75 11 f11 (posMask 5894 75 (primes 5894)) = 719268564 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 204778727327 5894 75 11 f11 (negMask 5894 75 (primes 5894)) = 1364854701 := by decide +kernel
theorem inner_11 : Inner 11 (5894+1) 5894 204778727327 ≡ 3 [ZMOD 5] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 5
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 204778727327 5894 75 13 f13 (posMask 5894 75 (primes 5894)) = 449619658 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 204778727327 5894 75 13 f13 (negMask 5894 75 (primes 5894)) = 1128488889 := by decide +kernel
theorem inner_13 : Inner 13 (5894+1) 5894 204778727327 ≡ 4 [ZMOD 5] := by
  have h := level (x := 204778727327) (y := 5894) (s := 75) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 5
  rw [vP13, vN13] at h
  exact h.trans (by decide)
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
abbrev CI := QI 204778727327 5894 673 2400 (2^10) 5
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 204778727327 5894 673 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 204778727327 5894 10 11 5 15 (filt 2400 FL) (filt 5895 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 673) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 5895) (by decide) (by decide)) (sortedF 5895) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i5 : CI 5 (3,4) := advI 0 5 (0,0) (3,4) [(0,5895,5894),(1,5895,5894),(2,5654,5894),(3,4241,5772),(4,3393,4998)] i0
set_option maxRecDepth 200000 in
def i7 : CI 7 (0,0) := advI 5 7 (3,4) (0,0) [(5,2828,4471),(6,2424,4081)] i5
set_option maxRecDepth 200000 in
def i9 : CI 9 (4,2) := advI 7 9 (0,0) (4,2) [(7,2121,3778),(8,1885,3534)] i7
set_option maxRecDepth 200000 in
def i12 : CI 12 (4,1) := advI 9 12 (4,2) (4,1) [(9,1697,3332),(10,1543,3161),(11,1414,3014)] i9
set_option maxRecDepth 200000 in
def i16 : CI 16 (1,3) := advI 12 16 (4,1) (1,3) [(12,1305,2886),(13,1212,2772),(14,1131,2671),(15,1061,2581)] i12
set_option maxRecDepth 200000 in
def i23 : CI 23 (2,2) := advI 16 23 (1,3) (2,2) [(16,998,2499),(17,943,2424),(18,893,2356),(19,849,2293),(20,808,2235),(21,772,2181),(22,738,2131)] i16
set_option maxRecDepth 200000 in
def i38 : CI 38 (3,2) := advI 23 38 (2,2) (3,2) [(23,707,2084),(24,679,2040),(25,673,1999),(26,673,1960),(27,673,1923),(28,673,1889),(29,673,1856),(30,673,1825),(31,673,1795),(32,673,1767),(33,673,1740),(34,673,1714),(35,673,1689),(36,673,1666),(37,673,1643)] i23
set_option maxRecDepth 200000 in
def i86 : CI 86 (2,2) := advI 38 86 (3,2) (2,2) [(38,673,1621),(39,673,1600),(40,673,1580),(41,673,1561),(42,673,1542),(43,673,1524),(44,673,1506),(45,673,1490),(46,673,1473),(47,673,1458),(48,673,1442),(49,673,1427),(50,673,1413),(51,673,1399),(52,673,1386),(53,673,1373),(54,673,1360),(55,673,1347),(56,673,1335),(57,673,1323),(58,673,1312),(59,673,1301),(60,673,1290),(61,673,1279),(62,673,1269),(63,673,1259),(64,673,1249),(65,673,1239),(66,673,1230),(67,673,1221),(68,673,1212),(69,673,1203),(70,673,1194),(71,673,1186),(72,673,1177),(73,673,1169),(74,673,1161),(75,673,1154),(76,673,1146),(77,673,1139),(78,673,1131),(79,673,1124),(80,673,1117),(81,673,1110),(82,673,1103),(83,673,1097),(84,673,1090),(85,673,1084)] i38
set_option maxRecDepth 200000 in
def i134 : CI 134 (1,0) := advI 86 134 (2,2) (1,0) [(86,673,1077),(87,673,1071),(88,673,1065),(89,673,1059),(90,673,1053),(91,673,1047),(92,673,1042),(93,673,1036),(94,673,1030),(95,673,1025),(96,673,1020),(97,673,1014),(98,673,1009),(99,673,1004),(100,673,999),(101,673,994),(102,673,989),(103,673,984),(104,673,980),(105,673,975),(106,673,970),(107,673,966),(108,673,961),(109,673,957),(110,673,952),(111,673,948),(112,673,944),(113,673,940),(114,673,936),(115,673,931),(116,673,927),(117,673,923),(118,673,920),(119,673,916),(120,673,912),(121,673,908),(122,673,904),(123,673,901),(124,673,897),(125,673,893),(126,673,890),(127,673,886),(128,673,883),(129,673,879),(130,673,876),(131,673,873),(132,673,869),(133,673,866)] i86
set_option maxRecDepth 200000 in
def i182 : CI 182 (4,4) := advI 134 182 (1,0) (4,4) [(134,673,863),(135,673,860),(136,673,856),(137,673,853),(138,673,850),(139,673,847),(140,673,844),(141,673,841),(142,673,838),(143,673,835),(144,673,832),(145,673,829),(146,673,827),(147,673,824),(148,673,821),(149,673,818),(150,673,815),(151,673,813),(152,673,810),(153,673,807),(154,673,805),(155,673,802),(156,673,800),(157,673,797),(158,673,795),(159,673,792),(160,673,790),(161,673,787),(162,673,785),(163,673,782),(164,673,780),(165,673,777),(166,673,775),(167,673,773),(168,673,770),(169,673,768),(170,673,766),(171,673,764),(172,673,761),(173,673,759),(174,673,757),(175,673,755),(176,673,753),(177,673,751),(178,673,748),(179,673,746),(180,673,744),(181,673,742)] i134
set_option maxRecDepth 200000 in
def i221 : CI 221 (3,1) := advI 182 221 (4,4) (3,1) [(182,673,740),(183,673,738),(184,673,736),(185,673,734),(186,673,732),(187,673,730),(188,673,728),(189,673,726),(190,673,724),(191,673,723),(192,673,721),(193,673,719),(194,673,717),(195,673,715),(196,673,713),(197,673,711),(198,673,710),(199,673,708),(200,673,706),(201,673,704),(202,673,703),(203,673,701),(204,673,699),(205,673,697),(206,673,696),(207,673,694),(208,673,692),(209,673,691),(210,673,689),(211,673,687),(212,673,686),(213,673,684),(214,673,683),(215,673,681),(216,673,679),(217,673,678),(218,673,676),(219,673,675),(220,673,673)] i182
set_option maxRecDepth 100000 in
theorem cardS : (Sset 673 5894).card = 654 := card_S (a' := 672) (A := 121) (B := 775) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 673 5894, Inner r (5894 + 1) 5894 204778727327) % 5 = 2 := by
  have hU := QI_final i221 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 204778727327 / r / p ≤ 204778727327 / 673 / 673 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (204778727327 / r / p + 1) / 2 ≤ 226061 := by
      have h2 : 204778727327 / 673 / 673 = 452121 := by decide
      omega
    omega)
  have hc := catI (x := 204778727327) (y := 5894) (Re := 673) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2400 : ℕ) - 1 = 2399 from rfl, piKe, piY] at hc
  have hq := sq_sum 654 357 775
  have hU' := (Int.natCast_modEq_iff (n := 5)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 654, (k : ℤ) * ((k : ℤ) + 357 + 1 - 775)) = Q at hc hq
  generalize (∑ r ∈ Sset 673 5894, ∑ p ∈ Pset r 5894, (Fc 2400 (tt 204778727327 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
def PLm : ℕ := 0x2c00460200e080664004864886600268a2ce08080e0e0608cc4040248c84802462a80aaa4ea44acc00a20422ac64000a6446222446226c80804e6440484a4424864ccae622484cc26e82086080606c8a8a260404ac608288ccc2262a4820a20a880cc646aa40c0a2c2202402280204e22022280c080c0408c4804888424c2e0608caa2eaac286c0c084486264a6c642c6a848026e26844e6640c2800a202a84c22860e240e6a048a0426ee0408c06a40e0c4ec20220c882c42e860822e2a0680c280a02846aa2e8888e6c46a440284200cc420806a2ce44e4c0082a4c442a866a200884460a4c028a6c44002446486aa600ae2242284820060ec6828022e480222a0ac024e24888a2644084c2cc640040aca00e088802e602ac2882040080e88280c424a0482c0400a42068662c402040ca04ca0882c860a644e8a022006a02640c06c2600ac82a662a0c086ca4c84c4a4e6608020464aa8c8e880620ceeec602286c220e888e84224a84acce66064c0a860aa4a42c4686062406c8cc062c08884e8a0400a082806a00c80e00e00062000020060206a0e40a8c4c86c8468662acec402022400ea28268e8ac4e0e4a24c0e2c0ca084088400460e82044082caa80e4008288080c6226004ac0e84428ce4e26ca0a82a0404cca002e484006284480ae642c42c04240c82e242caa402ee428a8c2482e80c044206280ae8606a40c8ae0228466e24820888c4668c800aa0c28024ca4e8280c4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x422e80ece60a6c882c6228866886a8040c2022a6c0c0e0e220ae2e42224a6ac28044e044200a80206608e884400a8ec48aa0c0c8a0cc022a4e2080aa24a4aa0a280224008884a00c002cc68a6682806460402ac842866060222c4884868c44e044e22828048a2604288800ec44acca0c86c8c462e4628ac62a46a0648ca240a0c624400040c48262828a68c020808882042a4e48048288088262864a4ce440a0cc28208ac004e240a8c8004aa60e84a40a0002c648a246c0a0028c68c044284c2c264a44884440264608228028e86a46a00a8e4680c00a2002ae0c4a228840804c6e268286422a8448282aac8a88604004e40c0a8c4a4ce68a008646640086e8c44a40aca04a2644c802e28002282e888424620a6466c00e800c6680aae0e06646a00ca4e2082caec42c88488c2060e8e24a220e04c260e088a0446c8ac80ec0aa0c82c86e024440844a286820202a024a0088640ea8240206064688e000020e84482cc2022404ac4a068402000a882e060e0484ac22828084a402220a88266068044e2ca44646e04aa06a0e40aec8ce66e8e48e8e00808e442222804a860804002aa4c848460446804064220a0848a26080c24e60e268ee28202c8aae640044e0266686466e20888cea4060288c420208000e4604aaca0246e0086aee042a80e000a82842e84aa24c0c242048ac002c00424a6402e0e2ac2080c40684800c06406c860880c228e4260a00224ea0402068ca20202c4c28e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 5894 75 (primes 5894) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 5894 75 (primes 5894) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 5894 3 (primes 5894) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 5894) 673 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H2MiddlePrune.fastSweep 204778727327 5894 A S 4 W 11 PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = run 204778727327 5894 673 75 4 11 S W n A := by
  have hb : ∀ a, blockValueL a S W = blockValue 204778727327 5894 673 75 4 11 a S W := by
    intro a; unfold blockValueL blockValue; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (blockValue 204778727327 5894 673 75 4 11 A S W) (run 204778727327 5894 673 75 4 11 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 204778727327 5894 673 75 a ≡ v [ZMOD 5]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hc : S ≤ 4*2^W) (he : runL S W n a % 5 = c)
    (hq : QM a b) (hd : (b+c)%5 = d) : QM (a+n*S) d := by
  have h := chain (x := 204778727327) (Re := 673) (s := 75) (V := 11)
    (by decide) (by decide) sorted (by decide) (by decide) hc
    (by decide) (by decide : 2^4 ≡ 1 [MOD 5]) n a
  have hh : run 204778727327 5894 673 75 4 11 S W n a ≡ c [ZMOD 5] :=
    (Int.mod_modEq _ _).symm.trans (show run 204778727327 5894 673 75 4 11 S W n a % 5 ≡ c [ZMOD 5] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hc : S ≤ 4*2^W := by decide)
    (he : runL S W n a % 5 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%5 = d := by decide) : QM (a+n*S) d :=
  nextM hc he h hd
def m36864 : QM 36864 0 := advM 0 4096 10 9 0 0 0 m0
def m40960 : QM 40960 4 := advM 36864 4096 10 1 0 4 4 m36864
def m45056 : QM 45056 2 := advM 40960 4096 10 1 4 3 2 m40960
def m49152 : QM 49152 1 := advM 45056 4096 10 1 2 4 1 m45056
def m53248 : QM 53248 1 := advM 49152 4096 10 1 1 0 1 m49152
def m61440 : QM 61440 3 := advM 53248 4096 10 2 1 2 3 m53248
def m69632 : QM 69632 0 := advM 61440 4096 10 2 3 2 0 m61440
def m77824 : QM 77824 0 := advM 69632 4096 10 2 0 0 0 m69632
def m86016 : QM 86016 2 := advM 77824 4096 10 2 0 2 2 m77824
def m98304 : QM 98304 1 := advM 86016 4096 10 3 2 4 1 m86016
def m110592 : QM 110592 0 := advM 98304 4096 10 3 1 4 0 m98304
def m126976 : QM 126976 1 := advM 110592 4096 10 4 0 1 1 m110592
def m143360 : QM 143360 2 := advM 126976 4096 10 4 1 1 2 m126976
def m163840 : QM 163840 4 := advM 143360 4096 10 5 2 2 4 m143360
def m188416 : QM 188416 3 := advM 163840 4096 10 6 4 4 3 m163840
def m221184 : QM 221184 1 := advM 188416 4096 10 8 3 3 1 m188416
def m262144 : QM 262144 0 := advM 221184 4096 10 10 1 4 0 m221184
def m319488 : QM 319488 2 := advM 262144 4096 10 14 0 2 2 m262144
def m401408 : QM 401408 4 := advM 319488 4096 10 20 2 2 4 m319488
def m520192 : QM 520192 0 := advM 401408 4096 10 29 4 1 0 m401408
def m651264 : QM 651264 1 := advM 520192 4096 10 32 0 1 1 m520192
def m782336 : QM 782336 3 := advM 651264 4096 10 32 1 2 3 m651264
def m913408 : QM 913408 4 := advM 782336 4096 10 32 3 1 4 m782336
def m1044480 : QM 1044480 4 := advM 913408 4096 10 32 4 0 4 m913408
def m1048576 : QM 1048576 2 := advM 1044480 4096 10 1 4 3 2 m1044480
def m1572864 : QM 1572864 1 := advM 1048576 16384 12 32 2 4 1 m1048576
def m2097152 : QM 2097152 2 := advM 1572864 16384 12 32 1 1 2 m1572864
def m2621440 : QM 2621440 2 := advM 2097152 16384 12 32 2 0 2 m2097152
def m3145728 : QM 3145728 1 := advM 2621440 16384 12 32 2 4 1 m2621440
def m3670016 : QM 3670016 1 := advM 3145728 16384 12 32 1 0 1 m3145728
def m4194304 : QM 4194304 0 := advM 3670016 16384 12 32 1 4 0 m3670016
def m4718592 : QM 4718592 3 := advM 4194304 16384 12 32 0 3 3 m4194304
def m5242880 : QM 5242880 1 := advM 4718592 16384 12 32 3 3 1 m4718592
def m5767168 : QM 5767168 1 := advM 5242880 16384 12 32 1 0 1 m5242880
def m6291456 : QM 6291456 4 := advM 5767168 16384 12 32 1 3 4 m5767168
def m6815744 : QM 6815744 2 := advM 6291456 16384 12 32 4 3 2 m6291456
def m7340032 : QM 7340032 2 := advM 6815744 16384 12 32 2 0 2 m6815744
def m7864320 : QM 7864320 1 := advM 7340032 16384 12 32 2 4 1 m7340032
def m8388608 : QM 8388608 3 := advM 7864320 16384 12 32 1 2 3 m7864320
def m10485760 : QM 10485760 3 := advM 8388608 65536 14 32 3 0 3 m8388608
def m12582912 : QM 12582912 3 := advM 10485760 65536 14 32 3 0 3 m10485760
def m14680064 : QM 14680064 3 := advM 12582912 65536 14 32 3 0 3 m12582912
def m16777216 : QM 16777216 4 := advM 14680064 65536 14 32 3 1 4 m14680064
def m17432576 : QM 17432576 2 := advM 16777216 65536 14 10 4 3 2 m16777216
theorem middle : mid 204778727327 5894 673 % 5 = 2 := by
  have h := finish (x := 204778727327) (y := 5894) (Re := 673) (s := 75) (d := 15) (A := 17432576) (M := 5)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m17432576
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T5
theorem spec_res : Spec (5894+1) 5894 204778727327 % 5 = 1 := by
  have hi := catI_res
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (5894+1) 5894 204778727327) ≡ 12 [ZMOD 5] :=
    (small (fun r => H2Lmo.Inner r (5894+1) 5894 204778727327)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 12 [ZMOD 5]) (h2 : b % 5 = 2) (h3 : c % 5 = 2) :
      (a+b+c) % 5 = 1 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 204778727327) (y := 5894) (Re := 673) (by decide) (by decide)]
  exact combine _ _ _ hsm middle hi
theorem piRes : Nat.primeCounting 204778727327 % 5 = 0 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  unfold remaining at hid
  omega
theorem endpoint : Nat.primeCounting 204778727327 % 5 = 0 := piRes
end H1T5
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
theorem PLy : PrimeList 8218 (primes 8218) := primes_ok (by decide) (by decide)
set_option maxRecDepth 100000 in
def sortedB : incFrom (primes 8218) 0 = true := by decide +kernel
theorem sorted : (primes 8218).Pairwise (· < ·) := (incFrom_spec _ _ sortedB).2
set_option maxRecDepth 100000 in
def piYL : (filt 8219 FL).length = 1029 := by decide +kernel
theorem piY : Nat.primeCounting 8218 = 1029 :=
  (primeCount_list (okF (k := 8219) (by decide) (by decide))).trans piYL
set_option maxRecDepth 100000 in
def piKeL : (filt 2400 FL).length = 357 := by decide +kernel
theorem piKe : Nat.primeCounting 2399 = 357 :=
  (primeCount_list (okF (k := 2400) (by decide) (by decide))).trans piKeL
set_option maxRecDepth 100000 in
def piReL : (filt 864 FL).length = 150 := by decide +kernel
theorem piRe : Nat.primeCounting 863 = 150 :=
  (primeCount_list (okF (k := 864) (by decide) (by decide))).trans piReL
set_option maxRecDepth 100000 in
def segK : (43034 + H2Pop.classSum (segTab 262144 131072 (primes 2399) % 2^110401) 24 13 24) % 16777215 = 59527 := by decide +kernel
theorem fcK : Fc 2400 372545 = 59527 := step (t := 110401) fc262144 (by decide) (by decide) (by decide) segK
theorem piK : Nat.primeCounting 745089 = 59883 :=
  pi_from_fc (z := 745089) (by decide) (by decide) (by decide) (by decide) (by decide) fcK pi2399
end H1T6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
set_option maxRecDepth 100000 in
def pos : lsum (fun n => 555157672301 / n) (enumAcc 15 (posMask 8218 89 (primes 8218)) 0 []) = 1811694142280 := by decide +kernel
set_option maxRecDepth 100000 in
def neg : lsum (fun n => 555157672301 / n) (enumAcc 15 (negMask 8218 89 (primes 8218)) 0 []) = 1810165789099 := by decide +kernel
theorem ord : H2Lmo.Ord (8218+1) 8218 555157672301 = (1528353181 : ℤ) := by
  rw [ord_eq PLy (s := 89) (d := 15) (fun m hm => by nlinarith) (by decide), ← lsum_cast, ← lsum_cast, pos, neg]
  decide
theorem identity : (Nat.primeCounting 555157672301 : ℤ) + remaining 555157672301 8218 745090 = 3320782206 := by
  have hc := pi_sub_one (y := 8218) (p := 745090) (by decide)
  change Nat.primeCounting 745089 = Nat.primeCounting 8218 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (8218+1) 745090).filter Nat.Prime).card = 58854 := by omega
  have hr := sum_pi_sub_one 8218 745090
  rw [hn, piY] at hr
  have hr' : (∑ p ∈ (Ico (8218+1) 745090).filter Nat.Prime, Nat.primeCounting (p-1)) = 1792427997 := by omega
  rw [rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ord, hr', hn]
  change _ + _ + (Nat.primeCounting 745089 : ℤ) - _ - _ = _
  rw [piK]
  decide
end H1T6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
abbrev C := Q 555157672301 8219 745090 262144 6
theorem p0 : C 0 (0,0) := Q_zero _ _ _ _ _
theorem cut : (3:ℤ) ≡ (Nat.primeCounting 8218 : ℤ) [ZMOD 6] := by rw [piY]; decide
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ 8220 := by decide)
    (ht : t = 8219 ∨ (t ≤ 8219 ∧ 8219 ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE 555157672301 8219 745090 262144 6 2400 3 (filt t FL) (filt 2400 FL)) a u n = v := by set_option maxRecDepth 200000 in decide +kernel) :
    C (a+n) v :=
  H1P2E.blockE (okF (k := t) (by omega) hb.2) (okF (k := 2400) (by decide) (by decide)) hb.1 (by decide)
    (by decide) (by decide) ht cut (by decide) (by decide) h he
def p1 : C 1 (2,0) := advance 0 1 8219 (0,0) (2,0) p0
def p5 : C 5 (2,1) := advance 1 4 1620 (2,0) (2,1) p1
def p9 : C 9 (1,0) := advance 5 4 2173 (2,1) (1,0) p5
def p13 : C 13 (5,2) := advance 9 4 2611 (1,0) (5,2) p9
def p17 : C 17 (2,0) := advance 13 4 2986 (5,2) (2,0) p13
def p21 : C 21 (4,2) := advance 17 4 3319 (2,0) (4,2) p17
def p25 : C 25 (4,2) := advance 21 4 3621 (4,2) (4,2) p21
def p29 : C 29 (5,1) := advance 25 4 3900 (4,2) (5,1) p25
def p33 : C 33 (4,0) := advance 29 4 4160 (5,1) (4,0) p29
def p37 : C 37 (2,1) := advance 33 4 4405 (4,0) (2,1) p33
def p41 : C 41 (2,4) := advance 37 4 4637 (2,1) (2,4) p37
def p45 : C 45 (1,2) := advance 41 4 4858 (2,4) (1,2) p41
def p49 : C 49 (0,2) := advance 45 4 5069 (1,2) (0,2) p45
def p53 : C 53 (0,4) := advance 49 4 5272 (0,2) (0,4) p49
def p57 : C 57 (0,3) := advance 53 4 5467 (0,4) (0,3) p53
def p61 : C 61 (5,5) := advance 57 4 5656 (0,3) (5,5) p57
def p65 : C 65 (4,0) := advance 61 4 5838 (5,5) (4,0) p61
def p69 : C 69 (5,2) := advance 65 4 6015 (4,0) (5,2) p65
def p73 : C 73 (2,3) := advance 69 4 6187 (5,2) (2,3) p69
def p77 : C 77 (4,1) := advance 73 4 6354 (2,3) (4,1) p73
def p81 : C 81 (1,1) := advance 77 4 6517 (4,1) (1,1) p77
def p85 : C 85 (3,0) := advance 81 4 6676 (1,1) (3,0) p81
def p89 : C 89 (1,2) := advance 85 4 6831 (3,0) (1,2) p85
def p93 : C 93 (1,5) := advance 89 4 6983 (1,2) (1,5) p89
def p97 : C 97 (1,0) := advance 93 4 7132 (1,5) (1,0) p93
def p101 : C 101 (3,5) := advance 97 4 7277 (1,0) (3,5) p97
def p105 : C 105 (5,1) := advance 101 4 7420 (3,5) (5,1) p101
def p109 : C 109 (0,1) := advance 105 4 7560 (5,1) (0,1) p105
def p113 : C 113 (2,0) := advance 109 4 7698 (0,1) (2,0) p109
def p117 : C 117 (2,3) := advance 113 4 7833 (2,0) (2,3) p113
def p121 : C 121 (4,3) := advance 117 4 7965 (2,3) (4,3) p117
def p125 : C 125 (4,2) := advance 121 4 8096 (4,3) (4,2) p121
def p129 : C 129 (3,1) := advance 125 4 8219 (4,2) (3,1) p125
theorem quotient : (∑ p ∈ (Ico (8218+1) 745090).filter Nat.Prime,
    (Nat.primeCounting (555157672301/p) : ℤ)) % 6 = 1 := by
  have h := p2_final p129 (by
    intro p hp
    simp only [P2set, mem_filter, mem_Ico] at hp
    have h1 := Nat.div_le_div_left (a := 555157672301) hp.1.1 (by decide : 0 < 8219)
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)))
      (by decide))
  have hc := pi_sub_one (y := 8218) (p := 745090) (by decide)
  change Nat.primeCounting 745089 = Nat.primeCounting 8218 + _ at hc
  rw [piK, piY] at hc
  have hn : ((Ico (8218+1) 745090).filter Nat.Prime).card = 58854 := by omega
  simp only [P2set, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Int.ModEq] at h
  rw [hn] at h
  have drop (w : ℤ) (h : (58854+w) % 6 = 1) : w % 6 = 1 := by omega
  exact drop _ h
end H1T6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
set_option maxRecDepth 100000 in
def vP2 : leafSum 555157672301 8218 89 2 f2 (posMask 8218 89 (primes 8218)) = 39415824044 := by decide +kernel
set_option maxRecDepth 100000 in
def vN2 : leafSum 555157672301 8218 89 2 f2 (negMask 8218 89 (primes 8218)) = 38505439993 := by decide +kernel
theorem inner_2 : Inner 2 (8218+1) 8218 555157672301 ≡ 1 [ZMOD 6] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 2) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok2 6
  rw [vP2, vN2] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP3 : leafSum 555157672301 8218 89 3 f3 (posMask 8218 89 (primes 8218)) = 15395612911 := by decide +kernel
set_option maxRecDepth 100000 in
def vN3 : leafSum 555157672301 8218 89 3 f3 (negMask 8218 89 (primes 8218)) = 15549808196 := by decide +kernel
theorem inner_3 : Inner 3 (8218+1) 8218 555157672301 ≡ 5 [ZMOD 6] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 3) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok3 6
  rw [vP3, vN3] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP5 : leafSum 555157672301 8218 89 5 f5 (posMask 8218 89 (primes 8218)) = 7136912784 := by decide +kernel
set_option maxRecDepth 100000 in
def vN5 : leafSum 555157672301 8218 89 5 f5 (negMask 8218 89 (primes 8218)) = 7914829781 := by decide +kernel
theorem inner_5 : Inner 5 (8218+1) 8218 555157672301 ≡ 1 [ZMOD 6] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 5) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok5 6
  rw [vP5, vN5] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP7 : leafSum 555157672301 8218 89 7 f7 (posMask 8218 89 (primes 8218)) = 3919734254 := by decide +kernel
set_option maxRecDepth 100000 in
def vN7 : leafSum 555157672301 8218 89 7 f7 (negMask 8218 89 (primes 8218)) = 5197429940 := by decide +kernel
theorem inner_7 : Inner 7 (8218+1) 8218 555157672301 ≡ 0 [ZMOD 6] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 7) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok7 6
  rw [vP7, vN7] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP11 : leafSum 555157672301 8218 89 11 f11 (posMask 8218 89 (primes 8218)) = 2102302150 := by decide +kernel
set_option maxRecDepth 100000 in
def vN11 : leafSum 555157672301 8218 89 11 f11 (negMask 8218 89 (primes 8218)) = 3528511775 := by decide +kernel
theorem inner_11 : Inner 11 (8218+1) 8218 555157672301 ≡ 5 [ZMOD 6] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 11) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok11 6
  rw [vP11, vN11] at h
  exact h.trans (by decide)
set_option maxRecDepth 100000 in
def vP13 : leafSum 555157672301 8218 89 13 f13 (posMask 8218 89 (primes 8218)) = 1372350672 := by decide +kernel
set_option maxRecDepth 100000 in
def vN13 : leafSum 555157672301 8218 89 13 f13 (negMask 8218 89 (primes 8218)) = 2922398785 := by decide +kernel
theorem inner_13 : Inner 13 (8218+1) 8218 555157672301 ≡ 5 [ZMOD 6] := by
  have h := level (x := 555157672301) (y := 8218) (s := 89) (r := 13) (by decide) (by decide)
    (fun m hm => by nlinarith) (by decide) (by decide) _ ok13 6
  rw [vP13, vN13] at h
  exact h.trans (by decide)
end H1T6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
abbrev CI := QI 555157672301 8218 864 2400 (2^10) 6
theorem i0 : CI 0 (0,0) := QI_zero _ _ _ _ _ _
theorem advI (a b : ℕ) (u v : ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (h : CI a u)
    (hlen : a+l.length=b := by decide)
    (hok : allOk 555157672301 8218 864 10 a l = true := by set_option maxRecDepth 200000 in decide +kernel)
    (he : runI 555157672301 8218 10 11 6 15 (filt 2400 FL) (filt 8219 FL) l u = v := by set_option maxRecDepth 200000 in decide +kernel) : CI b v := by
  have hh := blockI (Re := 864) (ke := 2400) (dd := 15) (g := 11)
    (okF (k := 8219) (by decide) (by decide)) (sortedF 8219) (okF (k := 2400) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) l a u hok h
  rwa [hlen,he] at hh
set_option maxRecDepth 200000 in
def i6 : CI 6 (3,0) := advI 0 6 (0,0) (3,0) [(0,8219,8218),(1,8219,8218),(2,8219,8218),(3,8219,8218),(4,6597,8218),(5,5498,7362)] i0
set_option maxRecDepth 200000 in
def i7 : CI 7 (5,5) := advI 6 7 (3,0) (5,5) [(6,4712,6720)] i6
set_option maxRecDepth 200000 in
def i8 : CI 8 (2,5) := advI 7 8 (5,5) (2,5) [(7,4123,6222)] i7
set_option maxRecDepth 200000 in
def i9 : CI 9 (2,5) := advI 8 9 (2,5) (2,5) [(8,3665,5820)] i8
set_option maxRecDepth 200000 in
def i10 : CI 10 (0,4) := advI 9 10 (2,5) (0,4) [(9,3299,5487)] i9
set_option maxRecDepth 200000 in
def i11 : CI 11 (1,5) := advI 10 11 (0,4) (1,5) [(10,2999,5205)] i10
set_option maxRecDepth 200000 in
def i13 : CI 13 (0,4) := advI 11 13 (1,5) (0,4) [(11,2749,4963),(12,2538,4752)] i11
set_option maxRecDepth 200000 in
def i15 : CI 15 (0,3) := advI 13 15 (0,4) (0,3) [(13,2357,4565),(14,2199,4399)] i13
set_option maxRecDepth 200000 in
def i17 : CI 17 (0,5) := advI 15 17 (0,3) (0,5) [(15,2062,4250),(16,1941,4115)] i15
set_option maxRecDepth 200000 in
def i20 : CI 20 (2,4) := advI 17 20 (0,5) (2,4) [(17,1833,3992),(18,1737,3880),(19,1650,3776)] i17
set_option maxRecDepth 200000 in
def i24 : CI 24 (3,5) := advI 20 24 (2,4) (3,5) [(20,1571,3680),(21,1500,3592),(22,1435,3509),(23,1375,3432)] i20
set_option maxRecDepth 200000 in
def i29 : CI 29 (1,1) := advI 24 29 (3,5) (1,1) [(24,1320,3360),(25,1269,3292),(26,1222,3228),(27,1179,3168),(28,1138,3110)] i24
set_option maxRecDepth 200000 in
def i36 : CI 36 (1,5) := advI 29 36 (1,1) (1,5) [(29,1100,3056),(30,1065,3005),(31,1031,2956),(32,1000,2909),(33,971,2865),(34,943,2823),(35,917,2782)] i29
set_option maxRecDepth 200000 in
def i46 : CI 46 (1,0) := advI 36 46 (1,5) (1,0) [(36,892,2743),(37,869,2706),(38,864,2670),(39,864,2635),(40,864,2602),(41,864,2570),(42,864,2539),(43,864,2510),(44,864,2481),(45,864,2453)] i36
set_option maxRecDepth 200000 in
def i68 : CI 68 (3,1) := advI 46 68 (1,0) (3,1) [(46,864,2427),(47,864,2401),(48,864,2375),(49,864,2351),(50,864,2327),(51,864,2304),(52,864,2282),(53,864,2261),(54,864,2239),(55,864,2219),(56,864,2199),(57,864,2180),(58,864,2161),(59,864,2142),(60,864,2125),(61,864,2107),(62,864,2090),(63,864,2073),(64,864,2057),(65,864,2041),(66,864,2026),(67,864,2010)] i46
set_option maxRecDepth 200000 in
def i116 : CI 116 (2,1) := advI 68 116 (3,1) (2,1) [(68,864,1996),(69,864,1981),(70,864,1967),(71,864,1953),(72,864,1939),(73,864,1926),(74,864,1913),(75,864,1900),(76,864,1888),(77,864,1875),(78,864,1863),(79,864,1851),(80,864,1840),(81,864,1828),(82,864,1817),(83,864,1806),(84,864,1795),(85,864,1785),(86,864,1774),(87,864,1764),(88,864,1754),(89,864,1744),(90,864,1734),(91,864,1725),(92,864,1716),(93,864,1706),(94,864,1697),(95,864,1688),(96,864,1679),(97,864,1671),(98,864,1662),(99,864,1654),(100,864,1645),(101,864,1637),(102,864,1629),(103,864,1621),(104,864,1613),(105,864,1606),(106,864,1598),(107,864,1591),(108,864,1583),(109,864,1576),(110,864,1569),(111,864,1562),(112,864,1555),(113,864,1548),(114,864,1541),(115,864,1534)] i68
set_option maxRecDepth 200000 in
def i164 : CI 164 (3,2) := advI 116 164 (2,1) (3,2) [(116,864,1528),(117,864,1521),(118,864,1515),(119,864,1508),(120,864,1502),(121,864,1496),(122,864,1490),(123,864,1484),(124,864,1478),(125,864,1472),(126,864,1466),(127,864,1460),(128,864,1454),(129,864,1449),(130,864,1443),(131,864,1437),(132,864,1432),(133,864,1427),(134,864,1421),(135,864,1416),(136,864,1411),(137,864,1406),(138,864,1401),(139,864,1395),(140,864,1390),(141,864,1386),(142,864,1381),(143,864,1376),(144,864,1371),(145,864,1366),(146,864,1362),(147,864,1357),(148,864,1352),(149,864,1348),(150,864,1343),(151,864,1339),(152,864,1334),(153,864,1330),(154,864,1326),(155,864,1321),(156,864,1317),(157,864,1313),(158,864,1309),(159,864,1305),(160,864,1301),(161,864,1297),(162,864,1293),(163,864,1289)] i116
set_option maxRecDepth 200000 in
def i212 : CI 212 (5,4) := advI 164 212 (3,2) (5,4) [(164,864,1285),(165,864,1281),(166,864,1277),(167,864,1273),(168,864,1269),(169,864,1265),(170,864,1262),(171,864,1258),(172,864,1254),(173,864,1251),(174,864,1247),(175,864,1244),(176,864,1240),(177,864,1237),(178,864,1233),(179,864,1230),(180,864,1226),(181,864,1223),(182,864,1219),(183,864,1216),(184,864,1213),(185,864,1209),(186,864,1206),(187,864,1203),(188,864,1200),(189,864,1197),(190,864,1193),(191,864,1190),(192,864,1187),(193,864,1184),(194,864,1181),(195,864,1178),(196,864,1175),(197,864,1172),(198,864,1169),(199,864,1166),(200,864,1163),(201,864,1160),(202,864,1157),(203,864,1155),(204,864,1152),(205,864,1149),(206,864,1146),(207,864,1143),(208,864,1141),(209,864,1138),(210,864,1135),(211,864,1132)] i164
set_option maxRecDepth 200000 in
def i260 : CI 260 (5,1) := advI 212 260 (5,4) (5,1) [(212,864,1130),(213,864,1127),(214,864,1124),(215,864,1122),(216,864,1119),(217,864,1117),(218,864,1114),(219,864,1112),(220,864,1109),(221,864,1107),(222,864,1104),(223,864,1102),(224,864,1099),(225,864,1097),(226,864,1094),(227,864,1092),(228,864,1089),(229,864,1087),(230,864,1085),(231,864,1082),(232,864,1080),(233,864,1078),(234,864,1075),(235,864,1073),(236,864,1071),(237,864,1068),(238,864,1066),(239,864,1064),(240,864,1062),(241,864,1060),(242,864,1057),(243,864,1055),(244,864,1053),(245,864,1051),(246,864,1049),(247,864,1047),(248,864,1044),(249,864,1042),(250,864,1040),(251,864,1038),(252,864,1036),(253,864,1034),(254,864,1032),(255,864,1030),(256,864,1028),(257,864,1026),(258,864,1024),(259,864,1022)] i212
set_option maxRecDepth 200000 in
def i308 : CI 308 (0,5) := advI 260 308 (5,1) (0,5) [(260,864,1020),(261,864,1018),(262,864,1016),(263,864,1014),(264,864,1012),(265,864,1010),(266,864,1008),(267,864,1007),(268,864,1005),(269,864,1003),(270,864,1001),(271,864,999),(272,864,997),(273,864,995),(274,864,994),(275,864,992),(276,864,990),(277,864,988),(278,864,986),(279,864,985),(280,864,983),(281,864,981),(282,864,979),(283,864,978),(284,864,976),(285,864,974),(286,864,973),(287,864,971),(288,864,969),(289,864,967),(290,864,966),(291,864,964),(292,864,962),(293,864,961),(294,864,959),(295,864,958),(296,864,956),(297,864,954),(298,864,953),(299,864,951),(300,864,950),(301,864,948),(302,864,946),(303,864,945),(304,864,943),(305,864,942),(306,864,940),(307,864,939)] i260
set_option maxRecDepth 200000 in
def i356 : CI 356 (2,3) := advI 308 356 (0,5) (2,3) [(308,864,937),(309,864,936),(310,864,934),(311,864,933),(312,864,931),(313,864,930),(314,864,928),(315,864,927),(316,864,925),(317,864,924),(318,864,922),(319,864,921),(320,864,919),(321,864,918),(322,864,917),(323,864,915),(324,864,914),(325,864,912),(326,864,911),(327,864,909),(328,864,908),(329,864,907),(330,864,905),(331,864,904),(332,864,903),(333,864,901),(334,864,900),(335,864,899),(336,864,897),(337,864,896),(338,864,895),(339,864,893),(340,864,892),(341,864,891),(342,864,889),(343,864,888),(344,864,887),(345,864,885),(346,864,884),(347,864,883),(348,864,882),(349,864,880),(350,864,879),(351,864,878),(352,864,877),(353,864,875),(354,864,874),(355,864,873)] i308
set_option maxRecDepth 200000 in
def i364 : CI 364 (0,3) := advI 356 364 (2,3) (0,3) [(356,864,872),(357,864,870),(358,864,869),(359,864,868),(360,864,867),(361,864,866),(362,864,864),(363,864,863)] i356
set_option maxRecDepth 100000 in
theorem cardS : (Sset 864 8218).card = 879 := card_S (a' := 863) (A := 150) (B := 1029) (by decide) (by decide) rfl piRe piY
theorem catI_res : (∑ r ∈ Sset 864 8218, Inner r (8218 + 1) 8218 555157672301) % 6 = 5 := by
  have hU := QI_final i364 (by
    intro r hr p hp
    simp only [Sset, Pset, mem_filter, mem_Icc, mem_Ioc] at hr hp
    unfold segOf tt
    have : 555157672301 / r / p ≤ 555157672301 / 864 / 864 :=
      le_trans (Nat.div_le_div_right (Nat.div_le_div_left hr.1.1 (by decide)))
        (Nat.div_le_div_left (by omega) (by decide))
    have : (555157672301 / r / p + 1) / 2 ≤ 371842 := by
      have h2 : 555157672301 / 864 / 864 = 743684 := by decide
      omega
    omega)
  have hc := catI (x := 555157672301) (y := 8218) (Re := 864) (ke := 2400) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [cardS, show (2400 : ℕ) - 1 = 2399 from rfl, piKe, piY] at hc
  have hq := sq_sum 879 357 1029
  have hU' := (Int.natCast_modEq_iff (n := 6)).mpr hU
  unfold Int.ModEq at hU'
  push_cast at hU' hc
  generalize (∑ k ∈ range 879, (k : ℤ) * ((k : ℤ) + 357 + 1 - 1029)) = Q at hc hq
  generalize (∑ r ∈ Sset 864 8218, ∑ p ∈ Pset r 8218, (Fc 2400 (tt 555157672301 r p) : ℤ)) = U at hc hU'
  rw [hc]
  norm_num at hq hU'
  omega
end H1T6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
def PLm : ℕ := 0x288a622e442404e2a4eaae02840646c008a0caa64aa44ecce0606ce8e22e0a8220002844002a628acc404080ec8a406c8c486c828848ac2a2c0c8a0a82420ce442400080c6a0a8c462ec0aa24626040008484800844c04c22020a40c4086c4e0e2c888ac822e2c884e248a2c04e80088cec080aa40a6a6608a464ec482c402ac04a80ee6222ae0ec086e840ae88642cce468222ec0c24208c8604824000600e668c40602642c8680462000c88c042a46a2e048c422a022a4c84a4460c80a444820ccc40242c8a4e26a244e28840000a8026aa0884ca6ca24e804088e802ce6a08488ee0a0ac2480400286c6c40860002860a84082c022cc2484402800aaa2c02c6e802084084e86a8400a62482080a664280ce2226e2a08a0e2a808866e042a4e6082c00460200e080664004864886600268a2ce08080e0e0608cc4040248c84802462a80aaa4ea44acc00a20422ac64000a6446222446226c80804e6440484a4424864ccae622484cc26e82086080606c8a8a260404ac608288ccc2262a4820a20a880cc646aa40c0a2c2202402280204e22022280c080c0408c4804888424c2e0608caa2eaac286c0c084486264a6c642c6a848026e26844e6640c2800a202a84c22860e240e6a048a0426ee0408c06a40e0c4ec20220c882c42e860822e2a0680c280a02846aa2e8888e6c46a440284200cc420806a2ce44e4c0082a4c442a866a200884460a4c028a6c44002446486aa600ae2242284820060ec6828022e480222a0ac024e24888a2644084c2cc640040aca00e088802e602ac2882040080e88280c424a0482c0400a42068662c402040ca04ca0882c860a644e8a022006a02640c06c2600ac82a662a0c086ca4c84c4a4e6608020464aa8c8e880620ceeec602286c220e888e84224a84acce66064c0a860aa4a42c4686062406c8cc062c08884e8a0400a082806a00c80e00e00062000020060206a0e40a8c4c86c8468662acec402022400ea28268e8ac4e0e4a24c0e2c0ca084088400460e82044082caa80e4008288080c6226004ac0e84428ce4e26ca0a82a0404cca002e484006284480ae642c42c04240c82e242caa402ee428a8c2482e80c044206280ae8606a40c8ae0228466e24820888c4668c800aa0c28024ca4e8280c4040804e202422a0c04268284662862004462262240026040068c2e22aac808682cae8a26446a044864640288e2e08a444c0c48acc8e40242a0ac2a6ea0468cc0284006a2080a80ce20080408c84a22486060c8a088644e26422ca240c0e6440a0c488006a08cc6a22c0cc84a2602480a660c8ec6a284a84082000e24c0480020a4a824648686c6a0c0acc262222642a44468e0200842a8884ec4620824480428c6ca8422ec8880440a48628028042ee66e040a860042c806e0620cc88400e8e42422468840ce0460c442
def NLm : ℕ := 0x486640c800a4ae2080804004c2ac0a826c2442448200a8020068a80060040244ccea60228ccc40c2400aea6680060ae02208682646224420442a204a46488e00aac0eae46284642288c00640c88c0e2ca64a6a62a2a82ca20ca8c4ae226280a0a002264426c000246804260c0aa066e06002e4640ac40400e2088a0206828e4426a064008c0800402c60028c00660a0200a824c800c28a462248ea64aaa88ae008008e8cc08804846a0c2e806626884804c06a2284c4a4c0a06a4028824e4aa2686022a602824400c048a8046626aac46ac040e46824020c806e266204ac2004820460064a40c22e2aa8482820c28ceec60e060e6c248800ca422e86ce44442240806a4e0ac4a06042ace48c248e4e0882c2400ccc0084c6060442e068804884008e6422e80ece60a6c882c6228866886a8040c2022a6c0c0e0e220ae2e42224a6ac28044e044200a80206608e884400a8ec48aa0c0c8a0cc022a4e2080aa24a4aa0a280224008884a00c002cc68a6682806460402ac842866060222c4884868c44e044e22828048a2604288800ec44acca0c86c8c462e4628ac62a46a0648ca240a0c624400040c48262828a68c020808882042a4e48048288088262864a4ce440a0cc28208ac004e240a8c8004aa60e84a40a0002c648a246c0a0028c68c044284c2c264a44884440264608228028e86a46a00a8e4680c00a2002ae0c4a228840804c6e268286422a8448282aac8a88604004e40c0a8c4a4ce68a008646640086e8c44a40aca04a2644c802e28002282e888424620a6466c00e800c6680aae0e06646a00ca4e2082caec42c88488c2060e8e24a220e04c260e088a0446c8ac80ec0aa0c82c86e024440844a286820202a024a0088640ea8240206064688e000020e84482cc2022404ac4a068402000a882e060e0484ac22828084a402220a88266068044e2ca44646e04aa06a0e40aec8ce66e8e48e8e00808e442222804a860804002aa4c848460446804064220a0848a26080c24e60e268ee28202c8aae640044e0266686466e20888cea4060288c420208000e4604aaca0246e0086aee042a80e000a82842e84aa24c0c242048ac002c00424a6402e0e2ac2080c40684800c06406c860880c228e4260a00224ea0402068ca20202c4c28e2e2e804ec0c84c2aac0684808c60cae8a8480c8a8cc8e2c8842c0c440246486420044c08280e8a68a0aa0460c0260a8a0e22202060a64284c4284000e086226c2ace00466a04a20c6c0e8a626248c860e84220c668200888cc244aa2400aa6000846ce04a60284c422206a480e82480886220080c6242ac68ee40880ea6c6ca48424a0a280820440a40248c4888844aa2820ccee42c0646a0228864c0a62a02080462c800246e22a4868842c2e8c00800aac46864a824a00e0c80066ae20208c2cc28208e20e08a28ac
def RLm : ℕ := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def MLm : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863]
set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 8218 89 (primes 8218) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 8218 89 (primes 8218) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 8218 3 (primes 8218) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = H2MiddleChain.primesIn (primes 8218) 864 := by decide +kernel
noncomputable def blockValueL (A S W : ℕ) : ℤ :=
  H1Mid6.fastSweep6 555157672301 8218 A S W PLm NLm MLm (Nat.sub (Nat.pow 2 S) 1) RLm
noncomputable def runL (S W : ℕ) (n : ℕ) (A : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0) (fun _ ih a =>
    Int.add (blockValueL a S W) (ih (Nat.add a S))) n A
theorem runL_eq (S W n A : ℕ) : runL S W n A = H1Mid6.run6 555157672301 8218 864 89 S W n A := by
  have hb : ∀ a, blockValueL a S W = H1Mid6.blockValue6 555157672301 8218 864 89 a S W := by
    intro a; unfold blockValueL H1Mid6.blockValue6; rw [PLm_eq, NLm_eq, MLm_eq, RLm_eq]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    show Int.add (blockValueL A S W) (runL S W n (Nat.add A S)) =
      Int.add (H1Mid6.blockValue6 555157672301 8218 864 89 A S W) (H1Mid6.run6 555157672301 8218 864 89 S W n (Nat.add A S))
    rw [hb, ih]
abbrev QM (a : ℕ) (v : ℤ) := state 555157672301 8218 864 89 a ≡ v [ZMOD 6]
theorem m0 : QM 0 0 := by rw [QM, start]
theorem nextM {S W n a : ℕ} {b c d : ℤ} (hs : S ≤ 2^18) (hc : S ≤ 2*2^W) (he : runL S W n a % 6 = c)
    (hq : QM a b) (hd : (b+c)%6 = d) : QM (a+n*S) d := by
  have h := H1Mid6.chain6 (x := 555157672301) (Re := 864) (s := 89)
    (by decide) (by decide) sorted (by decide) hs hc n a
  have hh : H1Mid6.run6 555157672301 8218 864 89 S W n a ≡ c [ZMOD 6] :=
    (Int.mod_modEq _ _).symm.trans (show H1Mid6.run6 555157672301 8218 864 89 S W n a % 6 ≡ c [ZMOD 6] from (runL_eq S W n a) ▸ he ▸ Int.ModEq.refl _)
  exact (h.trans (hq.add hh)).trans ((Int.mod_modEq _ _).symm.trans (hd ▸ Int.ModEq.refl _))
theorem advM (a S W n : ℕ) (b c d : ℤ) (h : QM a b) (hs : S ≤ 2^18 := by decide) (hc : S ≤ 2*2^W := by decide)
    (he : runL S W n a % 6 = c := by set_option maxRecDepth 200000 in decide +kernel) (hd : (b+c)%6 = d := by decide) : QM (a+n*S) d :=
  nextM hs hc he h hd
def m49152 : QM 49152 0 := advM 0 4096 11 12 0 0 0 m0
def m53248 : QM 53248 0 := advM 49152 4096 11 1 0 0 0 m49152
def m57344 : QM 57344 3 := advM 53248 4096 11 1 0 3 3 m53248
def m61440 : QM 61440 4 := advM 57344 4096 11 1 3 1 4 m57344
def m65536 : QM 65536 2 := advM 61440 4096 11 1 4 4 2 m61440
def m69632 : QM 69632 0 := advM 65536 4096 11 1 2 4 0 m65536
def m73728 : QM 73728 1 := advM 69632 4096 11 1 0 1 1 m69632
def m77824 : QM 77824 4 := advM 73728 4096 11 1 1 3 4 m73728
def m81920 : QM 81920 0 := advM 77824 4096 11 1 4 2 0 m77824
def m86016 : QM 86016 3 := advM 81920 4096 11 1 0 3 3 m81920
def m90112 : QM 90112 0 := advM 86016 4096 11 1 3 3 0 m86016
def m94208 : QM 94208 1 := advM 90112 4096 11 1 0 1 1 m90112
def m102400 : QM 102400 0 := advM 94208 4096 11 2 1 5 0 m94208
def m110592 : QM 110592 5 := advM 102400 4096 11 2 0 5 5 m102400
def m118784 : QM 118784 0 := advM 110592 4096 11 2 5 1 0 m110592
def m126976 : QM 126976 2 := advM 118784 4096 11 2 0 2 2 m118784
def m135168 : QM 135168 4 := advM 126976 4096 11 2 2 2 4 m126976
def m143360 : QM 143360 1 := advM 135168 4096 11 2 4 3 1 m135168
def m155648 : QM 155648 1 := advM 143360 4096 11 3 1 0 1 m143360
def m167936 : QM 167936 0 := advM 155648 4096 11 3 1 5 0 m155648
def m180224 : QM 180224 1 := advM 167936 4096 11 3 0 1 1 m167936
def m196608 : QM 196608 4 := advM 180224 4096 11 4 1 3 4 m180224
def m212992 : QM 212992 5 := advM 196608 4096 11 4 4 1 5 m196608
def m229376 : QM 229376 5 := advM 212992 4096 11 4 5 0 5 m212992
def m249856 : QM 249856 4 := advM 229376 4096 11 5 5 5 4 m229376
def m274432 : QM 274432 0 := advM 249856 4096 11 6 4 2 0 m249856
def m303104 : QM 303104 3 := advM 274432 4096 11 7 0 3 3 m274432
def m335872 : QM 335872 4 := advM 303104 4096 11 8 3 1 4 m303104
def m372736 : QM 372736 2 := advM 335872 4096 11 9 4 4 2 m335872
def m417792 : QM 417792 5 := advM 372736 4096 11 11 2 3 5 m372736
def m471040 : QM 471040 2 := advM 417792 4096 11 13 5 3 2 m417792
def m536576 : QM 536576 5 := advM 471040 4096 11 16 2 3 5 m471040
def m618496 : QM 618496 3 := advM 536576 4096 11 20 5 4 3 m536576
def m724992 : QM 724992 2 := advM 618496 4096 11 26 3 5 2 m618496
def m856064 : QM 856064 5 := advM 724992 4096 11 32 2 3 5 m724992
def m987136 : QM 987136 4 := advM 856064 4096 11 32 5 5 4 m856064
def m1048576 : QM 1048576 3 := advM 987136 4096 11 15 4 5 3 m987136
def m1294336 : QM 1294336 3 := advM 1048576 16384 13 15 3 0 3 m1048576
def m1654784 : QM 1654784 2 := advM 1294336 16384 13 22 3 5 2 m1294336
def m2179072 : QM 2179072 5 := advM 1654784 16384 13 32 2 3 5 m1654784
def m2703360 : QM 2703360 0 := advM 2179072 16384 13 32 5 1 0 m2179072
def m3227648 : QM 3227648 0 := advM 2703360 16384 13 32 0 0 0 m2703360
def m3751936 : QM 3751936 2 := advM 3227648 16384 13 32 0 2 2 m3227648
def m4276224 : QM 4276224 5 := advM 3751936 16384 13 32 2 3 5 m3751936
def m4800512 : QM 4800512 2 := advM 4276224 16384 13 32 5 3 2 m4276224
def m5324800 : QM 5324800 5 := advM 4800512 16384 13 32 2 3 5 m4800512
def m5849088 : QM 5849088 2 := advM 5324800 16384 13 32 5 3 2 m5324800
def m6373376 : QM 6373376 0 := advM 5849088 16384 13 32 2 4 0 m5849088
def m6897664 : QM 6897664 2 := advM 6373376 16384 13 32 0 2 2 m6373376
def m7421952 : QM 7421952 4 := advM 6897664 16384 13 32 2 2 4 m6897664
def m7946240 : QM 7946240 1 := advM 7421952 16384 13 32 4 3 1 m7421952
def m8388608 : QM 8388608 1 := advM 7946240 16384 13 27 1 0 1 m7946240
def m10485760 : QM 10485760 5 := advM 8388608 65536 15 32 1 4 5 m8388608
def m12582912 : QM 12582912 3 := advM 10485760 65536 15 32 5 4 3 m10485760
def m14680064 : QM 14680064 5 := advM 12582912 65536 15 32 3 2 5 m12582912
def m16777216 : QM 16777216 4 := advM 14680064 65536 15 32 5 5 4 m14680064
def m18874368 : QM 18874368 3 := advM 16777216 65536 15 32 4 5 3 m16777216
def m20971520 : QM 20971520 1 := advM 18874368 65536 15 32 3 4 1 m18874368
def m23068672 : QM 23068672 0 := advM 20971520 65536 15 32 1 5 0 m20971520
def m25165824 : QM 25165824 1 := advM 23068672 65536 15 32 0 1 1 m23068672
def m27262976 : QM 27262976 1 := advM 25165824 65536 15 32 1 0 1 m25165824
def m29360128 : QM 29360128 5 := advM 27262976 65536 15 32 1 4 5 m27262976
def m31457280 : QM 31457280 3 := advM 29360128 65536 15 32 5 4 3 m29360128
def m33554432 : QM 33554432 3 := advM 31457280 65536 15 32 3 0 3 m31457280
def m33816576 : QM 33816576 3 := advM 33554432 262144 17 1 3 0 3 m33554432
theorem middle : mid 555157672301 8218 864 % 6 = 3 := by
  have h := finish (x := 555157672301) (y := 8218) (Re := 864) (s := 89) (d := 15) (A := 33816576) (M := 6)
    (by decide) (by decide) (by decide) (fun n hn => by nlinarith) (by decide) (by decide)
  exact h.trans m33816576
end H1T6
end

section
open Finset H2Lmo H2EasyI H2Masks H2TargetOrd H2TargetRank H2P2 H2Blocks H2Rank H2Glue H2Enum H2SegT H2Cursor H1Gen H2MiddleChain H2MiddleRun H2MiddleTotal H2Levels H2EasyIFinal H2MiddleSweep
namespace H1T6
theorem spec_res : Spec (8218+1) 8218 555157672301 % 6 = 1 := by
  have hi := catI_res
  have hs := (((((inner_2.add inner_3).add inner_5).add inner_7).add inner_11).add inner_13)
  have hsm : (∑ r ∈ (range 17).filter Nat.Prime, H2Lmo.Inner r (8218+1) 8218 555157672301) ≡ 17 [ZMOD 6] :=
    (small (fun r => H2Lmo.Inner r (8218+1) 8218 555157672301)).symm ▸ hs
  have combine (a b c : ℤ) (h1 : a ≡ 17 [ZMOD 6]) (h2 : b % 6 = 3) (h3 : c % 6 = 5) :
      (a+b+c) % 6 = 1 := by unfold Int.ModEq at h1; omega
  rw [parts (x := 555157672301) (y := 8218) (Re := 864) (by decide) (by decide)]
  exact combine _ _ _ hsm middle hi
theorem piRes : Nat.primeCounting 555157672301 % 6 = 4 := by
  have hq := quotient
  have hs := spec_res
  have hid := identity
  unfold remaining at hid
  omega
theorem endpoint : Nat.primeCounting 555157672301 % 6 = 4 := piRes
end H1T6
end

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H1 :=
  ⟨H1T1.endpoint, H1T2.endpoint, H1T3.endpoint, H1T4.endpoint, H1T5.endpoint, H1T6.endpoint⟩
