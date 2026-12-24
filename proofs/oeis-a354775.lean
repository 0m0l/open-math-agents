/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Garth Jager (upstream commit fd332de0390b1aa99d6307fa6825dac477411fa6).
Proof from @pramakaisar (PR #140797, commit 225be8f5387d5bf55c04ce9291a234af6be0878a).
Source: https://github.com/lefttosolve2/open-math-agents/blob/225be8f5387d5bf55c04ce9291a234af6be0878a/proofs/oeis-a354775.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a354775
import Mathlib

namespace A354775
open OMA.S_oeis_a354775

theorem pl_succ (n : ℕ) : ∃ h : ∃ m, Admissible (prefixList n) m,
    prefixList (n+1) = prefixList n ++ [Nat.find h] := ⟨_, rfl⟩

theorem pl_length (n : ℕ) : (prefixList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨h, e⟩ := pl_succ n; rw [e]; simp [ih]

theorem a_spec (n : ℕ) : prefixList (n+1) = prefixList n ++ [a n] ∧
    Admissible (prefixList n) (a n) ∧ ∀ m < a n, ¬Admissible (prefixList n) m := by
  obtain ⟨h, e⟩ := pl_succ n
  have ha : a n = Nat.find h := by
    unfold a; rw [e]; simp [pl_length]
  rw [ha]
  exact ⟨e, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

theorem pl_eq (n : ℕ) : prefixList n = (List.range n).map a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(a_spec n).1, ih, List.range_succ, List.map_append]; rfl

def Used (n m : ℕ) : Prop := ∃ s, s < n ∧ a s = m

theorem mem_pl (n x : ℕ) : x ∈ prefixList n ↔ Used n x := by
  rw [pl_eq]; simp [Used]

theorem getD_pl (n s : ℕ) (h : s < n) : (prefixList n).getD s 0 = a s := by
  rw [pl_eq]; simp [h]

theorem mem_drop_pl (n k x : ℕ) : x ∈ (prefixList n).drop k ↔ ∃ s, k ≤ s ∧ s < n ∧ a s = x := by
  rw [pl_eq, List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp at hi
    exact ⟨k + i, by omega, by omega, by simp⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨s - k, by simp; omega, by simp; congr 1; omega⟩

theorem and_zero_iff (m x : ℕ) : m &&& x = 0 ↔
    ∀ b, m.testBit b = true → x.testBit b = true → False := by
  constructor
  · intro h b hb hx
    have := congrArg (fun z => z.testBit b) h
    simp [Nat.testBit_and, hb, hx] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_contra hc
    simp at hc
    exact h i hc.1 hc.2

def WB (n b : ℕ) : Prop := ∃ s, (n+1)/2 ≤ s ∧ s < n ∧ (a s).testBit b = true

theorem adm_iff (n m : ℕ) : Admissible (prefixList n) m ↔
    ¬Used n m ∧ ∀ b, m.testBit b = true → ¬WB n b := by
  unfold Admissible
  rw [mem_pl, pl_length]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro b hb ⟨s, hs1, hs2, hs3⟩
    exact (and_zero_iff _ _).1 (h2 (a s) ((mem_drop_pl _ _ _).2 ⟨s, hs1, hs2, rfl⟩)) b hb hs3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨s, hs1, hs2, rfl⟩ := (mem_drop_pl _ _ _).1 hx
    exact (and_zero_iff _ _).2 (fun b hb hx => h2 b hb ⟨s, hs1, hs2, hx⟩)

theorem step (n c : ℕ) (hu : ¬Used n c) (hw : ∀ b, c.testBit b = true → ¬WB n b)
    (hmin : ∀ m, m < c → (∀ b, m.testBit b = true → ¬WB n b) → Used n m) : a n = c := by
  obtain ⟨-, h1, h2⟩ := a_spec n
  rcases lt_trichotomy (a n) c with h | h | h
  · exfalso
    rw [adm_iff] at h1
    exact h1.1 (hmin _ h h1.2)
  · exact h
  · exact absurd ((adm_iff n c).2 ⟨hu, hw⟩) (h2 c h)

theorem disj (s t b : ℕ) (h1 : (s+1)/2 ≤ t) (h2 : t < s) (hs : (a s).testBit b = true)
    (ht : (a t).testBit b = true) : False := by
  obtain ⟨-, h, -⟩ := a_spec s
  rw [adm_iff] at h
  exact h.2 b hs ⟨t, h1, h2, ht⟩

theorem not_used_self (n : ℕ) : ¬Used n (a n) := by
  obtain ⟨-, h, -⟩ := a_spec n
  rw [adm_iff] at h
  exact h.1

theorem WB_even (t b : ℕ) : WB (2*t+2) b ↔ (WB (2*t+1) b ∨ (a (2*t+1)).testBit b = true) := by
  unfold WB
  have e1 : (2*t+2+1)/2 = t+1 := by omega
  have e2 : (2*t+1+1)/2 = t+1 := by omega
  rw [e1, e2]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    by_cases hs : s = 2*t+1
    · right; rw [← hs]; exact h3
    · left; exact ⟨s, h1, by omega, h3⟩
  · rintro (⟨s, h1, h2, h3⟩ | h)
    · exact ⟨s, h1, by omega, h3⟩
    · exact ⟨2*t+1, by omega, by omega, h⟩

theorem WB_odd (t b : ℕ) : WB (2*t+1) b ↔
    ((WB (2*t) b ∧ ¬ (a t).testBit b = true) ∨ (a (2*t)).testBit b = true) := by
  unfold WB
  have e1 : (2*t+1+1)/2 = t+1 := by omega
  have e2 : (2*t+1)/2 = t := by omega
  rw [e1, e2]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    by_cases hs : s = 2*t
    · right; rw [← hs]; exact h3
    · left
      refine ⟨⟨s, by omega, by omega, h3⟩, fun ht => ?_⟩
      exact disj s t b (by omega) (by omega) h3 ht
  · rintro (⟨⟨s, h1, h2, h3⟩, h4⟩ | h)
    · have : s ≠ t := by rintro rfl; exact h4 h3
      exact ⟨s, by omega, by omega, h3⟩
    · rcases Nat.eq_zero_or_pos t with rfl | ht
      · exfalso
        have h0 : a 0 = 0 := by
          apply step
          · rintro ⟨s, hs, -⟩; omega
          · intro b hb; simp at hb
          · intro m hm; omega
        rw [h0] at h; simp at h
      · exact ⟨2*t, by omega, by omega, h⟩


/-! ### bit lemmas -/

theorem tb_pow (x b : ℕ) : (2^x).testBit b = true ↔ b = x := by
  rw [Nat.testBit_two_pow]; simp [eq_comm]

theorem bit_lt {m K b : ℕ} (h : m < 2^K) (hb : m.testBit b = true) : b < K := by
  by_contra hc
  have h1 : 2^b ≤ m := Nat.ge_two_pow_of_testBit hb
  have h2 : 2^K ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem lt_of_bits {m K : ℕ} (h : ∀ b, m.testBit b = true → b < K) : m < 2^K := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra hc
  have := h i (by simpa using hc)
  omega

theorem tb_add_top (m z b : ℕ) (h : m < 2^z) :
    (m + 2^z).testBit b = true ↔ (m.testBit b = true ∨ b = z) := by
  have e : m + 2^z = 2^z * 1 ||| m := by
    rw [← Nat.two_pow_add_eq_or_of_lt h 1]; ring
  rw [e, Nat.testBit_or, mul_one]
  simp only [Bool.or_eq_true, tb_pow]
  tauto

theorem pow_lt_pair {x y : ℕ} (h : x < y) : 2^x < 2^y := Nat.pow_lt_pow_right (by norm_num) h

theorem tb_pair (x y b : ℕ) (h : x < y) : (2^x + 2^y).testBit b = true ↔ (b = x ∨ b = y) := by
  rw [tb_add_top _ _ _ (pow_lt_pair h), tb_pow]

theorem pair_ne_pow (x y k : ℕ) (h : x < y) : 2^x + 2^y ≠ 2^k := by
  intro e
  have h1 := (tb_pair x y x h).2 (Or.inl rfl)
  have h2 := (tb_pair x y y h).2 (Or.inr rfl)
  rw [e, tb_pow] at h1 h2
  omega

theorem pair_inj (x y x' y' : ℕ) (h : x < y) (h' : x' < y') (e : 2^x + 2^y = 2^x' + 2^y') :
    x = x' ∧ y = y' := by
  have h1 := (tb_pair x y x h).2 (Or.inl rfl)
  have h2 := (tb_pair x y y h).2 (Or.inr rfl)
  have h3 := (tb_pair x' y' x' h').2 (Or.inl rfl)
  have h4 := (tb_pair x' y' y' h').2 (Or.inr rfl)
  rw [e, tb_pair _ _ _ h'] at h1 h2
  rw [← e, tb_pair _ _ _ h] at h3 h4
  omega

theorem clear_bit (m z : ℕ) (P : ℕ → Prop) (h : ∀ b, m.testBit b = true → b = z ∨ P b)
    (hP : ∀ b, P b → b < z) :
    ∃ m', (∀ b, m'.testBit b = true → P b) ∧ (m = m' ∨ m = m' + 2^z) := by
  by_cases hz : m.testBit z = true
  · refine ⟨m ^^^ 2^z, ?_, Or.inr ?_⟩
    · intro b hb
      rw [Nat.testBit_xor] at hb
      by_cases hbz : b = z
      · subst hbz; rw [hz, (tb_pow b b).2 rfl] at hb; simp at hb
      · have : (2^z).testBit b = false := by
          rw [Bool.eq_false_iff]; intro hh; exact hbz ((tb_pow _ _).1 hh)
        rw [this] at hb
        simp at hb
        rcases h b hb with h1 | h1
        · exact absurd h1 hbz
        · exact h1
    · have hlt : m ^^^ 2^z < 2^z := by
        apply lt_of_bits
        intro b hb
        rw [Nat.testBit_xor] at hb
        by_cases hbz : b = z
        · subst hbz; rw [hz, (tb_pow b b).2 rfl] at hb; simp at hb
        · have : (2^z).testBit b = false := by
            rw [Bool.eq_false_iff]; intro hh; exact hbz ((tb_pow _ _).1 hh)
          rw [this] at hb
          simp at hb
          rcases h b hb with h1 | h1
          · exact absurd h1 hbz
          · exact hP b h1
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Bool.eq_iff_iff, tb_add_top _ _ _ hlt, Nat.testBit_xor]
      by_cases hiz : i = z
      · subst hiz; simp [hz]
      · have : (2^z).testBit i = false := by
          rw [Bool.eq_false_iff]; intro hh; exact hiz ((tb_pow _ _).1 hh)
        simp [this, hiz]
  · refine ⟨m, ?_, Or.inl rfl⟩
    intro b hb
    rcases h b hb with h1 | h1
    · subst h1; exact absurd hb hz
    · exact h1

def subsums : List ℕ → List ℕ
  | [] => [0]
  | x :: xs => subsums xs ++ (subsums xs).map (fun m => m + 2^x)

theorem mem_subsums : ∀ (F : List ℕ) (m : ℕ), F.Pairwise (fun x y => y < x) →
    (∀ b, m.testBit b = true → b ∈ F) → m ∈ subsums F
  | [], m, _, h => by
    have : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit, Bool.eq_false_iff]
      intro hi
      exact absurd (h i hi) (by simp)
    simp [subsums, this]
  | z :: xs, m, hp, h => by
    rw [List.pairwise_cons] at hp
    obtain ⟨m', h1, h2⟩ := clear_bit m z (fun b => b ∈ xs)
      (fun b hb => by simpa using h b hb) (fun b hb => hp.1 b hb)
    have := mem_subsums xs m' hp.2 h1
    simp only [subsums, List.mem_append, List.mem_map]
    rcases h2 with rfl | rfl
    · exact Or.inl this
    · exact Or.inr ⟨m', this, rfl⟩

/-! ### state -/

def St (n K : ℕ) (F : ℕ → Prop) : Prop :=
  (∀ b, WB n b ↔ (b < K ∧ ¬F b)) ∧ (∀ b, F b → b < K) ∧ (∀ s, s < n → a s < 2^K) ∧
  (∀ b, b < K → Used n (2^b)) ∧ Used n 0

theorem St_congr {n K : ℕ} {F G : ℕ → Prop} (h : ∀ b, F b ↔ G b) (hs : St n K F) : St n K G := by
  have : F = G := funext (fun b => propext (h b))
  rw [← this]; exact hs

theorem Used_mono {n n' m : ℕ} (h : Used n m) (hn : n ≤ n') : Used n' m := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, by omega, h2⟩

theorem Used_succ (n m : ℕ) : Used (n+1) m ↔ (Used n m ∨ a n = m) := by
  constructor
  · rintro ⟨s, h1, h2⟩
    by_cases hs : s = n
    · right; rw [← hs]; exact h2
    · left; exact ⟨s, by omega, h2⟩
  · rintro (h | h)
    · exact Used_mono h (by omega)
    · exact ⟨n, by omega, h⟩

theorem newv {n K : ℕ} {F : ℕ → Prop} (h : St n K F) (L : List ℕ)
    (hs : L.Pairwise (fun x y => y < x)) (hF : ∀ b, F b → b ∈ L)
    (hu : ∀ m, m ∈ subsums L → Used n m) : a n = 2^K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  apply step
  · rintro ⟨s, hs1, hs2⟩
    have := h3 s hs1
    omega
  · intro b hb hw
    rw [tb_pow] at hb
    have := ((h1 b).1 hw).1
    omega
  · intro m hm hb
    apply hu
    apply mem_subsums _ _ hs
    intro b hbm
    apply hF
    by_contra hc
    exact hb b hbm ((h1 b).2 ⟨bit_lt hm hbm, hc⟩)

theorem pairv {n K : ℕ} {F : ℕ → Prop} (h : St n K F) (L : List ℕ)
    (hs : L.Pairwise (fun x y => y < x)) (hF : ∀ b, F b → b ∈ L) (x y : ℕ) (hxy : x < y)
    (hx : F x) (hy : F y) (hnu : ¬Used n (2^x + 2^y))
    (hu : ∀ m, m ∈ subsums L → m < 2^x + 2^y → Used n m) : a n = 2^x + 2^y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  apply step
  · exact hnu
  · intro b hb hw
    rw [tb_pair _ _ _ hxy] at hb
    have := ((h1 b).1 hw).2
    rcases hb with rfl | rfl
    · exact this hx
    · exact this hy
  · intro m hm hb
    apply hu _ _ hm
    apply mem_subsums _ _ hs
    intro b hbm
    apply hF
    by_contra hc
    have hyK := h2 y hy
    have hlt : m < 2^K := by
      have e1 : 2^x < 2^y := pow_lt_pair hxy
      have e2 : 2^(y+1) ≤ 2^K := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e3 : 2^(y+1) = 2 * 2^y := by ring
      omega
    exact hb b hbm ((h1 b).2 ⟨bit_lt hlt hbm, hc⟩)

theorem trans_even {t K : ℕ} {F : ℕ → Prop} (h : St (2*t) K F) (ht : 0 < t)
    (e : a (2*t) = 2^K) : St (2*t+1) (K+1) (fun b => F b ∨ (a t).testBit b = true) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hat : a t < 2^K := h3 t (by omega)
  refine ⟨?_, ?_, ?_, ?_, Used_mono h5 (by omega)⟩
  · intro b
    rw [WB_odd, h1, e, tb_pow]
    constructor
    · rintro (⟨⟨h6, h7⟩, h8⟩ | rfl)
      · exact ⟨by omega, by tauto⟩
      · refine ⟨by omega, ?_⟩
        rintro (h6 | h6)
        · have := h2 _ h6; omega
        · have := bit_lt hat h6; omega
    · rintro ⟨h6, h7⟩
      by_cases hb : b = K
      · right; exact hb
      · left; exact ⟨⟨by omega, by tauto⟩, by tauto⟩
  · rintro b (h6 | h6)
    · have := h2 _ h6; omega
    · have := bit_lt hat h6; omega
  · intro s hs
    have e2 : 2^(K+1) = 2 * 2^K := by ring
    have e3 := Nat.two_pow_pos K
    by_cases hs2 : s = 2*t
    · rw [hs2, e]; omega
    · have := h3 s (by omega); omega
  · intro b hb
    by_cases hbK : b = K
    · rw [hbK]; exact ⟨2*t, by omega, e⟩
    · exact Used_mono (h4 b (by omega)) (by omega)

theorem trans_new {n K : ℕ} {F : ℕ → Prop} (t : ℕ) (hn : n = 2*t+1) (h : St n K F)
    (e : a n = 2^K) : St (n+1) (K+1) F := by
  subst hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, Used_mono h5 (by omega)⟩
  · intro b
    show WB (2*t+2) b ↔ _
    rw [WB_even, h1, e, tb_pow]
    constructor
    · rintro (⟨h6, h7⟩ | rfl)
      · exact ⟨by omega, h7⟩
      · exact ⟨by omega, fun h6 => by have := h2 _ h6; omega⟩
    · rintro ⟨h6, h7⟩
      by_cases hb : b = K
      · right; exact hb
      · left; exact ⟨by omega, h7⟩
  · intro b h6
    have := h2 _ h6; omega
  · intro s hs
    have e2 : 2^(K+1) = 2 * 2^K := by ring
    have e3 := Nat.two_pow_pos K
    by_cases hs2 : s = 2*t+1
    · rw [hs2, e]; omega
    · have := h3 s (by omega); omega
  · intro b hb
    by_cases hbK : b = K
    · rw [hbK]; exact ⟨2*t+1, by omega, e⟩
    · exact Used_mono (h4 b (by omega)) (by omega)

theorem trans_pair {n K : ℕ} {F : ℕ → Prop} (t : ℕ) (hn : n = 2*t+1) (h : St n K F)
    (hc : ∀ b, (a n).testBit b = true → F b) :
    St (n+1) K (fun b => F b ∧ ¬ (a n).testBit b = true) := by
  subst hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, Used_mono h5 (by omega)⟩
  · intro b
    show WB (2*t+2) b ↔ _
    rw [WB_even, h1]
    constructor
    · rintro (⟨h6, h7⟩ | h6)
      · exact ⟨h6, by tauto⟩
      · exact ⟨h2 _ (hc _ h6), by tauto⟩
    · rintro ⟨h6, h7⟩
      by_cases hb : (a (2*t+1)).testBit b = true
      · right; exact hb
      · left; exact ⟨h6, by tauto⟩
  · intro b h6
    exact h2 _ h6.1
  · intro s hs
    by_cases hs2 : s = 2*t+1
    · rw [hs2]; exact lt_of_bits (fun b hb => h2 _ (hc _ hb))
    · exact h3 s (by omega)
  · intro b hb
    exact Used_mono (h4 b hb) (by omega)

def Fresh (n b : ℕ) : Prop := ∀ s, s < n → (a s).testBit b = true → a s = 2^b

def Intro (t y : ℕ) : Prop := a t = 2^y ∧ ∀ s, s < t → a s < 2^y

theorem fresh_of_intro {t y : ℕ} (h : Intro t y) : Fresh (2*t+1) y := by
  intro s hs hb
  rcases lt_trichotomy s t with h1 | h1 | h1
  · have := Nat.testBit_lt_two_pow (h.2 s h1)
    rw [this] at hb; simp at hb
  · rw [h1]; exact h.1
  · exfalso
    exact disj s t y (by omega) h1 hb (by rw [h.1, tb_pow])

theorem fresh_mono {n n' y : ℕ} (h : Fresh n y) (hn : n' ≤ n) : Fresh n' y :=
  fun s hs hb => h s (by omega) hb

theorem fresh_succ_pow {n y k : ℕ} (h : Fresh n y) (e : a n = 2^k) : Fresh (n+1) y := by
  intro s hs hb
  by_cases hsn : s = n
  · subst hsn
    rw [e, tb_pow] at hb
    rw [e, hb]
  · exact h s (by omega) hb

theorem fresh_not_used {n x y : ℕ} (h : Fresh n y) (hxy : x < y) : ¬Used n (2^x + 2^y) := by
  rintro ⟨s, hs, e⟩
  have := h s hs (by rw [e, tb_pair _ _ _ hxy]; right; rfl)
  rw [e] at this
  exact pair_ne_pow _ _ _ hxy this

theorem semi {t b : ℕ} (h : Fresh t b) (hb : (a t).testBit b = true) :
    ∀ s, s < 2*t+1 → (a s).testBit b = true → a s = 2^b ∨ a s = a t := by
  intro s hs hsb
  rcases lt_trichotomy s t with h1 | h1 | h1
  · left; exact h s h1 hsb
  · right; rw [h1]
  · exfalso
    exact disj s t b (by omega) h1 hsb hb


/-! ### double steps -/

theorem intro_of_St {n K : ℕ} {F : ℕ → Prop} (h : St n K F) (e : a n = 2^K) : Intro n K :=
  ⟨e, h.2.2.1⟩

theorem D1 {t n n1 n2 K K2 w y : ℕ} (hn : n = 2*t) (hn1 : n1 = n+1) (hn2 : n2 = n+2)
    (hK : K2 = K+1) (ht : 0 < t)
    (h : St n K (fun b => b = w)) (hat : a t = 2^y) (hwy : w < y) (hf : Fresh n y) :
    Intro n K ∧ a n1 = 2^w + 2^y ∧ St n2 K2 (fun _ => False) := by
  subst hn hn1 hn2 hK
  have hw : w < K := h.2.1 w rfl
  have e0 : a (2*t) = 2^K := newv h [w] (by simp) (by intro b hb; simp [hb]) (by
    intro m hm
    simp [subsums] at hm
    rcases hm with rfl | rfl
    · exact h.2.2.2.2
    · exact h.2.2.2.1 w hw)
  have h1 : St (2*t+1) (K+1) (fun b => b = y ∨ b = w) :=
    St_congr (by intro b; rw [hat, tb_pow]; tauto) (trans_even h ht e0)
  have hy : y < K+1 := h1.2.1 y (Or.inl rfl)
  have e1 : a (2*t+1) = 2^w + 2^y := pairv h1 [y, w] (by simp [hwy])
    (by intro b hb; simp; tauto) w y hwy (Or.inr rfl) (Or.inl rfl)
    (fresh_not_used (fresh_succ_pow hf e0) hwy) (by
      intro m hm hlt
      simp [subsums] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact h1.2.2.2.2
      · exact h1.2.2.2.1 w (by omega)
      · exact h1.2.2.2.1 y hy
      · omega)
  refine ⟨intro_of_St h e0, e1, ?_⟩
  have h2 := trans_pair t rfl h1 (by intro b hb; rw [e1, tb_pair _ _ _ hwy] at hb; tauto)
  exact St_congr (by intro b; rw [e1, tb_pair _ _ _ hwy]; constructor
                     · rintro ⟨h3, h4⟩; omega
                     · exact False.elim) h2

theorem D2 {t n n1 n2 K K1 K2 u v : ℕ} (hn : n = 2*t) (hn1 : n1 = n+1) (hn2 : n2 = n+2)
    (hK1 : K1 = K+1) (hK : K2 = K+2) (ht : 0 < t)
    (h : St n K (fun _ => False)) (hat : a t = 2^u + 2^v) (huv : u < v) :
    Intro n K ∧ Intro n1 K1 ∧ St n2 K2 (fun b => b = u ∨ b = v) := by
  subst hn hn1 hn2 hK hK1
  have e0 : a (2*t) = 2^K := newv h [] (by simp) (by intro b hb; exact hb.elim) (by
    intro m hm
    simp [subsums] at hm
    rw [hm]; exact h.2.2.2.2)
  have h1 : St (2*t+1) (K+1) (fun b => b = v ∨ b = u) :=
    St_congr (by intro b; rw [hat, tb_pair _ _ _ huv]; tauto) (trans_even h ht e0)
  have hv : v < K+1 := h1.2.1 v (Or.inl rfl)
  have e1 : a (2*t+1) = 2^(K+1) := newv h1 [v, u] (by simp [huv])
    (by intro b hb; simp; tauto) (by
      intro m hm
      simp [subsums] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact h1.2.2.2.2
      · exact h1.2.2.2.1 u (by omega)
      · exact h1.2.2.2.1 v hv
      · exact ⟨t, by omega, hat⟩)
  refine ⟨intro_of_St h e0, intro_of_St h1 e1, ?_⟩
  exact St_congr (by intro b; tauto) (trans_new t rfl h1 e1)

theorem D4 {t n n1 n2 K K1 K2 y : ℕ} (hn : n = 2*t) (hn1 : n1 = n+1) (hn2 : n2 = n+2)
    (hK1 : K1 = K+1) (hK : K2 = K+2) (ht : 0 < t)
    (h : St n K (fun _ => False)) (hat : a t = 2^y) :
    Intro n K ∧ Intro n1 K1 ∧ St n2 K2 (fun b => b = y) := by
  subst hn hn1 hn2 hK hK1
  have e0 : a (2*t) = 2^K := newv h [] (by simp) (by intro b hb; exact hb.elim) (by
    intro m hm
    simp [subsums] at hm
    rw [hm]; exact h.2.2.2.2)
  have h1 : St (2*t+1) (K+1) (fun b => b = y) :=
    St_congr (by intro b; rw [hat, tb_pow]; tauto) (trans_even h ht e0)
  have hy : y < K+1 := h1.2.1 y rfl
  have e1 : a (2*t+1) = 2^(K+1) := newv h1 [y] (by simp)
    (by intro b hb; simp [hb]) (by
      intro m hm
      simp [subsums] at hm
      rcases hm with rfl | rfl
      · exact h1.2.2.2.2
      · exact h1.2.2.2.1 y hy)
  exact ⟨intro_of_St h e0, intro_of_St h1 e1, trans_new t rfl h1 e1⟩

/-- odd step with free set `{u, v, y}`, `u + v` used, `y` fresh. -/
theorem oddU {t K u v y : ℕ} (h1 : St (2*t+1) K (fun b => b = y ∨ b = v ∨ b = u))
    (huv : u < v) (hvy : v < y) (hU : Used (2*t+1) (2^u + 2^v)) (hf : Fresh (2*t+1) y) :
    a (2*t+1) = 2^u + 2^y ∧ St (2*t+2) K (fun b => b = v) := by
  have hy : y < K := h1.2.1 y (Or.inl rfl)
  have huy : u < y := by omega
  have p1 := pow_lt_pair huv
  have e1 : a (2*t+1) = 2^u + 2^y := pairv h1 [y, v, u] (by simp [huv, hvy, huy])
    (by intro b hb; simp; tauto) u y huy (Or.inr (Or.inr rfl)) (Or.inl rfl)
    (fresh_not_used hf huy) (by
      intro m hm hlt
      simp [subsums] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.2.2.2.2
      · exact h1.2.2.2.1 u (by omega)
      · exact h1.2.2.2.1 v (by omega)
      · exact hU
      · exact h1.2.2.2.1 y hy
      · omega
      · omega
      · have := Nat.two_pow_pos u; omega)
  refine ⟨e1, ?_⟩
  have h2 := trans_pair t rfl h1 (by intro b hb; rw [e1, tb_pair _ _ _ huy] at hb; tauto)
  exact St_congr (by intro b; rw [e1, tb_pair _ _ _ huy]; constructor
                     · rintro ⟨h3, h4⟩; omega
                     · rintro rfl; omega) h2

theorem D3 {t n n1 n2 K K2 u v y : ℕ} (hn : n = 2*t) (hn1 : n1 = n+1) (hn2 : n2 = n+2)
    (hK : K2 = K+1) (ht : 0 < t)
    (h : St n K (fun b => b = u ∨ b = v)) (huv : u < v) (hvy : v < y)
    (hU : Used n (2^u + 2^v)) (hat : a t = 2^y) (hf : Fresh n y) :
    Intro n K ∧ a n1 = 2^u + 2^y ∧ St n2 K2 (fun b => b = v) := by
  subst hn hn1 hn2 hK
  have hu : u < K := h.2.1 u (Or.inl rfl)
  have hv : v < K := h.2.1 v (Or.inr rfl)
  have e0 : a (2*t) = 2^K := newv h [v, u] (by simp [huv]) (by intro b hb; simp; tauto) (by
    intro m hm
    simp [subsums] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact h.2.2.2.2
    · exact h.2.2.2.1 u hu
    · exact h.2.2.2.1 v hv
    · exact hU)
  have h1 : St (2*t+1) (K+1) (fun b => b = y ∨ b = v ∨ b = u) :=
    St_congr (by intro b; rw [hat, tb_pow]; tauto) (trans_even h ht e0)
  have := oddU h1 huv hvy (Used_mono hU (by omega)) (fresh_succ_pow hf e0)
  exact ⟨intro_of_St h e0, this.1, this.2⟩

theorem D5 {t n n1 n2 K K2 u v y : ℕ} (hn : n = 2*t) (hn1 : n1 = n+1) (hn2 : n2 = n+2)
    (hK : K2 = K+1) (ht : 0 < t)
    (h : St n K (fun b => b = y)) (huv : u < v) (hvy : v < y)
    (hat : a t = 2^u + 2^v) (hf : Fresh n y) :
    Intro n K ∧ a n1 = 2^u + 2^y ∧ St n2 K2 (fun b => b = v) := by
  subst hn hn1 hn2 hK
  have hy : y < K := h.2.1 y rfl
  have e0 : a (2*t) = 2^K := newv h [y] (by simp) (by intro b hb; simp [hb]) (by
    intro m hm
    simp [subsums] at hm
    rcases hm with rfl | rfl
    · exact h.2.2.2.2
    · exact h.2.2.2.1 y hy)
  have h1 : St (2*t+1) (K+1) (fun b => b = y ∨ b = v ∨ b = u) :=
    St_congr (by intro b; rw [hat, tb_pair _ _ _ huv]; tauto) (trans_even h ht e0)
  have := oddU h1 huv hvy ⟨t, by omega, hat⟩ (fresh_succ_pow hf e0)
  exact ⟨intro_of_St h e0, this.1, this.2⟩

theorem D6 {t n n1 n2 K K2 v u' v' : ℕ} (hn : n = 2*t) (hn1 : n1 = n+1) (hn2 : n2 = n+2)
    (hK : K2 = K+1) (ht : 0 < t)
    (h : St n K (fun b => b = v)) (hne : v ≠ u') (hvv : v < v') (huv : u' < v')
    (hU : Used n (2^v + 2^u')) (hat : a t = 2^u' + 2^v') (hf : Fresh t v') :
    Intro n K ∧ a n1 = 2^v + 2^v' ∧ St n2 K2 (fun b => b = u') := by
  subst hn hn1 hn2 hK
  have hv : v < K := h.2.1 v rfl
  have e0 : a (2*t) = 2^K := newv h [v] (by simp) (by intro b hb; simp [hb]) (by
    intro m hm
    simp [subsums] at hm
    rcases hm with rfl | rfl
    · exact h.2.2.2.2
    · exact h.2.2.2.1 v hv)
  have h1 : St (2*t+1) (K+1) (fun b => b = v' ∨ b = v ∨ b = u') :=
    St_congr (by intro b; rw [hat, tb_pair _ _ _ huv]; tauto) (trans_even h ht e0)
  have hv' : v' < K+1 := h1.2.1 v' (Or.inl rfl)
  have hU1 : Used (2*t+1) (2^v + 2^u') := Used_mono hU (by omega)
  have hU2 : Used (2*t+1) (2^u' + 2^v) := by rw [add_comm (2^u')]; exact hU1
  have hU3 : Used (2*t+1) (2^u' + 2^v') := ⟨t, by omega, hat⟩
  have p1 := pow_lt_pair hvv
  have p2 := pow_lt_pair huv
  have p3 := Nat.two_pow_pos v
  have p4 := Nat.two_pow_pos u'
  have hnu : ¬Used (2*t+1) (2^v + 2^v') := by
    rintro ⟨s, hs, e⟩
    have hb : (a s).testBit v' = true := by rw [e, tb_pair _ _ _ hvv]; right; rfl
    rcases semi hf (by rw [hat, tb_pair _ _ _ huv]; right; rfl) s hs hb with h3 | h3
    · rw [e] at h3; exact pair_ne_pow _ _ _ hvv h3
    · rw [e, hat] at h3
      exact hne (pair_inj _ _ _ _ hvv huv h3).1
  have hsub : ∀ m, (m = 0 ∨ m = 2^v ∨ m = 2^u' ∨ m = 2^v + 2^u' ∨ m = 2^u' + 2^v ∨ m = 2^v'
      ∨ m = 2^v + 2^v' ∨ m = 2^u' + 2^v' ∨ m = 2^v + 2^u' + 2^v' ∨ m = 2^u' + 2^v + 2^v') →
      m < 2^v + 2^v' → Used (2*t+1) m := by
    intro m hm hlt
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.2.2.2.2
    · exact h1.2.2.2.1 v (by omega)
    · exact h1.2.2.2.1 u' (by omega)
    · exact hU1
    · exact hU2
    · exact h1.2.2.2.1 v' hv'
    · omega
    · exact hU3
    · omega
    · omega
  have e1 : a (2*t+1) = 2^v + 2^v' := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact pairv h1 [v', u', v] (by simp [hvv, huv, hlt])
        (by intro b hb; simp; tauto) v v' hvv (Or.inr (Or.inl rfl)) (Or.inl rfl) hnu (by
          intro m hm hlt
          simp [subsums] at hm
          exact hsub m (by tauto) hlt)
    · exact pairv h1 [v', v, u'] (by simp [hvv, huv, hlt])
        (by intro b hb; simp; tauto) v v' hvv (Or.inr (Or.inl rfl)) (Or.inl rfl) hnu (by
          intro m hm hlt
          simp [subsums] at hm
          exact hsub m (by tauto) hlt)
  refine ⟨intro_of_St h e0, e1, ?_⟩
  have h2 := trans_pair t rfl h1 (by intro b hb; rw [e1, tb_pair _ _ _ hvv] at hb; tauto)
  exact St_congr (by intro b; rw [e1, tb_pair _ _ _ hvv]; constructor
                     · rintro ⟨h3, h4⟩; omega
                     · rintro rfl; omega) h2


/-! ### block structure -/

def IsLast (q : ℕ) : Prop := ∃ j, q + 1 = 2^j ∨ q + 1 = 3 * 2^j

theorem isLast_odd (p : ℕ) : IsLast (2*p+1) ↔ IsLast p := by
  constructor
  · rintro ⟨j, h⟩
    cases j with
    | zero => simp at h
    | succ j => rw [pow_succ] at h; exact ⟨j, by omega⟩
  · rintro ⟨j, h⟩
    exact ⟨j+1, by rw [pow_succ]; omega⟩

theorem not_isLast_even (p : ℕ) (hp : 2 ≤ p) : ¬IsLast (2*p) := by
  rintro ⟨j, h⟩
  cases j with
  | zero => simp at h; omega
  | succ j => rw [pow_succ] at h; omega

def Reg (p : ℕ) : Prop := ∀ n k, n = 6*p → k = 4*p → ∃ u v u' v',
  Intro n (k+1) ∧ a (n+1) = 2^u + 2^v ∧ Intro (n+2) (k+2) ∧ Intro (n+3) (k+3) ∧
  Intro (n+4) (k+4) ∧ a (n+5) = 2^u' + 2^v' ∧ u < v ∧ v ≤ 2*p+2 ∧ u' < v' ∧ v' ≤ 2*p+2

def Last (p : ℕ) : Prop := ∀ n k, n = 6*p → k = 4*p → ∃ u v u' v',
  Intro n (k+1) ∧ a (n+1) = 2^u + 2^v ∧ Intro (n+2) (k+2) ∧ a (n+3) = 2^u' + 2^v' ∧
  Intro (n+4) (k+3) ∧ Intro (n+5) (k+4) ∧ u < v ∧ v ≤ p+1 ∧ u' < v' ∧ v' = 2*p+1 ∧ v ≠ u' ∧
  Used (n+3) (2^v + 2^u') ∧ Fresh (n+3) v'

def GS (p : ℕ) : Prop := ∀ n k, n = 12*p → k = 8*p → ∃ w, St n (k+1) (fun b => b = w) ∧
  (IsLast (p-1) → w = 4*p) ∧ (¬IsLast (p-1) → w ≤ 2*p)

def TermCls (p : ℕ) : Prop := ∀ n, 12*p ≤ n → n < 12*p+12 →
  (IsTerm n ↔ (n = 12*p+1 ∧ IsLast (p-1)))

theorem isTerm_pow {n k : ℕ} (h : a n = 2^k) : ¬IsTerm n := by
  rintro ⟨j, hj⟩
  rw [h] at hj
  exact pair_ne_pow j (j+1) k (by omega) hj.symm

theorem isTerm_pair {n x y : ℕ} (h : a n = 2^x + 2^y) (hxy : x < y) : IsTerm n ↔ y = x+1 := by
  constructor
  · rintro ⟨j, hj⟩
    rw [h] at hj
    have := pair_inj x y j (j+1) hxy (by omega) hj
    omega
  · rintro rfl
    exact ⟨x, h⟩

theorem first_half (p w u v : ℕ) (hp : 8 ≤ p) (hs : St (12*p) (8*p+1) (fun b => b = w))
    (hw : w ≤ 4*p) (i0 : Intro (6*p) (4*p+1)) (e1 : a (6*p+1) = 2^u + 2^v) (huv : u < v)
    (hv : v ≤ 2*p+2) (i2 : Intro (6*p+2) (4*p+2)) :
    Intro (12*p) (8*p+1) ∧ a (12*p+1) = 2^w + 2^(4*p+1) ∧ Intro (12*p+2) (8*p+2) ∧
    Intro (12*p+3) (8*p+3) ∧ Intro (12*p+4) (8*p+4) ∧ a (12*p+5) = 2^u + 2^(4*p+2) ∧
    St (12*p+6) (8*p+5) (fun b => b = v) := by
  obtain ⟨a0, a1, s2⟩ := D1 (t := 6*p) (n := 12*p) (n1 := 12*p+1) (n2 := 12*p+2) (K := 8*p+1)
    (K2 := 8*p+2) (w := w) (y := 4*p+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    hs i0.1 (by omega) (fresh_mono (fresh_of_intro i0) (by omega))
  obtain ⟨a2, a3, s4⟩ := D2 (t := 6*p+1) (n := 12*p+2) (n1 := 12*p+3) (n2 := 12*p+4)
    (K := 8*p+2) (K1 := 8*p+3) (K2 := 8*p+4) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) s2 e1 huv
  obtain ⟨a4, a5, s6⟩ := D3 (t := 6*p+2) (n := 12*p+4) (n1 := 12*p+5) (n2 := 12*p+6)
    (K := 8*p+4) (K2 := 8*p+5) (y := 4*p+2) (by omega) (by omega) (by omega) (by omega)
    (by omega) s4 huv (by omega) ⟨6*p+1, by omega, e1⟩ i2.1
    (fresh_mono (fresh_of_intro i2) (by omega))
  exact ⟨a0, a1, a2, a3, a4, a5, s6⟩

theorem step_reg (p : ℕ) (hp : 8 ≤ p) (hg : GS p) (hr : Reg p) (hl : ¬IsLast p) :
    Reg (2*p) ∧ Reg (2*p+1) ∧ GS (p+1) ∧ TermCls p := by
  obtain ⟨w, hs, hw1, hw2⟩ := hg (12*p) (8*p) rfl rfl
  obtain ⟨u, v, u', v', i0, e1, i2, i3, i4, e5, huv, hv, huv', hv'⟩ := hr (6*p) (4*p) rfl rfl
  have hw : w ≤ 4*p := by
    by_cases h : IsLast (p-1)
    · have := hw1 h; omega
    · have := hw2 h; omega
  obtain ⟨a0, a1, a2, a3, a4, a5, s6⟩ := first_half p w u v hp hs hw i0 e1 huv hv i2
  obtain ⟨a6, a7, s8⟩ := D1 (t := 6*p+3) (n := 12*p+6) (n1 := 12*p+7) (n2 := 12*p+8)
    (K := 8*p+5) (K2 := 8*p+6) (w := v) (y := 4*p+3) (by omega) (by omega) (by omega)
    (by omega) (by omega) s6 i3.1 (by omega) (fresh_mono (fresh_of_intro i3) (by omega))
  obtain ⟨a8, a9, s10⟩ := D4 (t := 6*p+4) (n := 12*p+8) (n1 := 12*p+9) (n2 := 12*p+10)
    (K := 8*p+6) (K1 := 8*p+7) (K2 := 8*p+8) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) s8 i4.1
  have hf : Fresh (12*p+10) (4*p+4) :=
    fresh_mono (fresh_succ_pow (fresh_mono (fresh_of_intro i4) (by omega)) a9.1) (by omega)
  obtain ⟨a10, a11, s12⟩ := D5 (t := 6*p+5) (n := 12*p+10) (n1 := 12*p+11) (n2 := 12*p+12)
    (K := 8*p+8) (K2 := 8*p+9) (y := 4*p+4) (by omega) (by omega) (by omega) (by omega)
    (by omega) s10 huv' (by omega) e5 hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k hn hk
    obtain rfl : n = 12*p := by omega
    obtain rfl : k = 8*p := by omega
    exact ⟨w, 4*p+1, u, 4*p+2, a0, a1, a2, a3, a4, a5, by omega, by omega, by omega, by omega⟩
  · intro n k hn hk
    obtain rfl : n = 12*p+6 := by omega
    obtain rfl : k = 8*p+4 := by omega
    exact ⟨v, 4*p+3, u', 4*p+4, a6, a7, a8, a9, a10, a11, by omega, by omega, by omega,
      by omega⟩
  · intro n k hn hk
    obtain rfl : n = 12*p+12 := by omega
    obtain rfl : k = 8*p+8 := by omega
    simp only [Nat.add_sub_cancel]
    exact ⟨v', s12, fun h => absurd h hl, fun _ => by omega⟩
  · intro n h1 h2
    have hc : n = 12*p ∨ n = 12*p+1 ∨ n = 12*p+2 ∨ n = 12*p+3 ∨ n = 12*p+4 ∨ n = 12*p+5 ∨
      n = 12*p+6 ∨ n = 12*p+7 ∨ n = 12*p+8 ∨ n = 12*p+9 ∨ n = 12*p+10 ∨ n = 12*p+11 := by
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_false (isTerm_pow a0.1) (fun h => by omega)
    · rw [isTerm_pair a1 (by omega)]
      constructor
      · intro h
        refine ⟨rfl, ?_⟩
        by_contra hc
        have := hw2 hc; omega
      · rintro ⟨-, h⟩
        have := hw1 h; omega
    · exact iff_of_false (isTerm_pow a2.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a3.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a4.1) (fun h => by omega)
    · exact iff_of_false (fun h => by have := (isTerm_pair a5 (by omega)).1 h; omega)
        (fun h => by omega)
    · exact iff_of_false (isTerm_pow a6.1) (fun h => by omega)
    · exact iff_of_false (fun h => by have := (isTerm_pair a7 (by omega)).1 h; omega)
        (fun h => by omega)
    · exact iff_of_false (isTerm_pow a8.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a9.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a10.1) (fun h => by omega)
    · exact iff_of_false (fun h => by have := (isTerm_pair a11 (by omega)).1 h; omega)
        (fun h => by omega)

theorem step_last (p : ℕ) (hp : 8 ≤ p) (hg : GS p) (hr : Last p) (hl : IsLast p) :
    Reg (2*p) ∧ Last (2*p+1) ∧ GS (p+1) ∧ TermCls p := by
  obtain ⟨w, hs, hw1, hw2⟩ := hg (12*p) (8*p) rfl rfl
  obtain ⟨u, v, u', v', i0, e1, i2, e3, i4, i5, huv, hv, huv', hv', hne, hU, hfr⟩ :=
    hr (6*p) (4*p) rfl rfl
  have hw : w ≤ 4*p := by
    by_cases h : IsLast (p-1)
    · have := hw1 h; omega
    · have := hw2 h; omega
  obtain ⟨a0, a1, a2, a3, a4, a5, s6⟩ :=
    first_half p w u v hp hs hw i0 e1 huv (by omega) i2
  obtain ⟨a6, a7, s8⟩ := D6 (t := 6*p+3) (n := 12*p+6) (n1 := 12*p+7) (n2 := 12*p+8)
    (K := 8*p+5) (K2 := 8*p+6) (by omega) (by omega) (by omega)
    (by omega) (by omega) s6 hne (by omega) huv' (Used_mono hU (by omega)) e3 hfr
  obtain ⟨a8, a9, s10⟩ := D1 (t := 6*p+4) (n := 12*p+8) (n1 := 12*p+9) (n2 := 12*p+10)
    (K := 8*p+6) (K2 := 8*p+7) (w := u') (y := 4*p+3) (by omega) (by omega) (by omega)
    (by omega) (by omega) s8 i4.1 (by omega) (fresh_mono (fresh_of_intro i4) (by omega))
  obtain ⟨a10, a11, s12⟩ := D4 (t := 6*p+5) (n := 12*p+10) (n1 := 12*p+11) (n2 := 12*p+12)
    (K := 8*p+7) (K1 := 8*p+8) (K2 := 8*p+9) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) s10 i5.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k hn hk
    obtain rfl : n = 12*p := by omega
    obtain rfl : k = 8*p := by omega
    exact ⟨w, 4*p+1, u, 4*p+2, a0, a1, a2, a3, a4, a5, by omega, by omega, by omega, by omega⟩
  · intro n k hn hk
    obtain rfl : n = 12*p+6 := by omega
    obtain rfl : k = 8*p+4 := by omega
    refine ⟨v, v', u', 4*p+3, a6, a7, a8, a9, a10, a11, by omega, by omega, by omega,
      by omega, by omega, ?_, ?_⟩
    · exact ⟨6*p+3, by omega, by rw [e3, add_comm]⟩
    · exact fresh_mono (fresh_of_intro i4) (by omega)
  · intro n k hn hk
    obtain rfl : n = 12*p+12 := by omega
    obtain rfl : k = 8*p+8 := by omega
    simp only [Nat.add_sub_cancel]
    exact ⟨4*p+4, s12, fun _ => by omega, fun h => absurd hl h⟩
  · intro n h1 h2
    have hc : n = 12*p ∨ n = 12*p+1 ∨ n = 12*p+2 ∨ n = 12*p+3 ∨ n = 12*p+4 ∨ n = 12*p+5 ∨
      n = 12*p+6 ∨ n = 12*p+7 ∨ n = 12*p+8 ∨ n = 12*p+9 ∨ n = 12*p+10 ∨ n = 12*p+11 := by
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_false (isTerm_pow a0.1) (fun h => by omega)
    · rw [isTerm_pair a1 (by omega)]
      constructor
      · intro h
        refine ⟨rfl, ?_⟩
        by_contra hc
        have := hw2 hc; omega
      · rintro ⟨-, h⟩
        have := hw1 h; omega
    · exact iff_of_false (isTerm_pow a2.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a3.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a4.1) (fun h => by omega)
    · exact iff_of_false (fun h => by have := (isTerm_pair a5 (by omega)).1 h; omega)
        (fun h => by omega)
    · exact iff_of_false (isTerm_pow a6.1) (fun h => by omega)
    · exact iff_of_false (fun h => by have := (isTerm_pair a7 (by omega)).1 h; omega)
        (fun h => by omega)
    · exact iff_of_false (isTerm_pow a8.1) (fun h => by omega)
    · exact iff_of_false (fun h => by have := (isTerm_pair a9 (by omega)).1 h; omega)
        (fun h => by omega)
    · exact iff_of_false (isTerm_pow a10.1) (fun h => by omega)
    · exact iff_of_false (isTerm_pow a11.1) (fun h => by omega)

def C (q : ℕ) : Prop := (IsLast q ∧ Last q) ∨ (¬IsLast q ∧ Reg q)

theorem main_ind (hb : GS 8 ∧ ∀ q, 8 ≤ q → q < 16 → C q) : ∀ p, 8 ≤ p →
    GS p ∧ (∀ q, 8 ≤ q → q < 2*p → C q) ∧ (∀ p', 8 ≤ p' → p' < p → TermCls p') := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => exact ⟨hb.1, hb.2, fun p' h1 h2 => by omega⟩
  | succ p hp ih =>
    obtain ⟨hg, hc, ht⟩ := ih
    have key : C (2*p) ∧ C (2*p+1) ∧ GS (p+1) ∧ TermCls p := by
      rcases hc p hp (by omega) with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · obtain ⟨h1, h2, h3, h4⟩ := step_last p hp hg hr hl
        exact ⟨Or.inr ⟨not_isLast_even p (by omega), h1⟩,
          Or.inl ⟨(isLast_odd p).2 hl, h2⟩, h3, h4⟩
      · obtain ⟨h1, h2, h3, h4⟩ := step_reg p hp hg hr hl
        exact ⟨Or.inr ⟨not_isLast_even p (by omega), h1⟩,
          Or.inr ⟨fun h => hl ((isLast_odd p).1 h), h2⟩, h3, h4⟩
    obtain ⟨k1, k2, k3, k4⟩ := key
    refine ⟨k3, ?_, ?_⟩
    · intro q h1 h2
      by_cases e1 : q = 2*p
      · rw [e1]; exact k1
      · by_cases e2 : q = 2*p+1
        · rw [e2]; exact k2
        · exact hc q h1 (by omega)
    · intro p' h1 h2
      by_cases e1 : p' = p
      · rw [e1]; exact k4
      · exact ht p' h1 (by omega)


/-! ### base: the first 96 terms -/

def L : List ℕ := [
  0, 1, 2, 4, 8, 3, 16, 32, 64, 12, 128, 256, 512, 17, 1024, 34, 2048, 4096, 8192, 68, 16384,
  136, 32768, 65536, 131072, 768, 262144, 524288, 1048576, 1025, 2097152, 18, 4194304, 2080,
  8388608, 16777216, 33554432, 12288, 67108864, 134217728, 268435456, 16388, 536870912, 72,
  1073741824, 32896, 2147483648, 4294967296, 8589934592, 196608, 17179869184, 34359738368,
  68719476736, 262400, 137438953472, 524800, 274877906944, 549755813888, 1099511627776, 1048577,
  2199023255552, 2098176, 4398046511104, 8796093022208, 17592186044416, 4194306, 35184372088832,
  48, 70368744177664, 8390656, 140737488355328, 281474976710656, 562949953421312, 50331648,
  1125899906842624, 2251799813685248, 4503599627370496, 67112960, 9007199254740992, 134225920,
  18014398509481984, 36028797018963968, 72057594037927936, 268435460, 144115188075855872,
  536887296, 288230376151711744, 576460752303423488, 1152921504606846976, 1073741832,
  2305843009213693952, 192, 4611686018427387904, 2147516416, 9223372036854775808,
  18446744073709551616]

def Ks : List ℕ := [
  0, 0, 1, 2, 3, 2, 4, 5, 6, 4, 7, 8, 9, 5, 10, 6, 11, 12, 13, 7, 14, 8, 15, 16, 17, 10, 18, 19,
  20, 11, 21, 5, 22, 12, 23, 24, 25, 14, 26, 27, 28, 15, 29, 7, 30, 16, 31, 32, 33, 18, 34, 35,
  36, 19, 37, 20, 38, 39, 40, 21, 41, 22, 42, 43, 44, 23, 45, 6, 46, 24, 47, 48, 49, 26, 50, 51,
  52, 27, 53, 28, 54, 55, 56, 29, 57, 30, 58, 59, 60, 31, 61, 8, 62, 32, 63, 64]

def Fs : List (List ℕ) := [
  [], [], [], [0], [0], [1, 0], [], [2], [2], [3, 2], [], [1, 0], [1, 0], [4, 1, 0], [1], [5, 1],
  [], [6], [6], [6, 3, 2], [3], [7, 3], [], [8], [8], [9, 8], [], [4, 0], [4, 0], [10, 4, 0],
  [4], [4, 1], [5], [11, 5], [], [12], [12], [13, 12], [], [6, 2], [6, 2], [14, 6, 2], [6],
  [6, 3], [7], [15, 7], [], [16], [16], [17, 16], [], [9, 8], [9, 8], [18, 9, 8], [9], [19, 9],
  [], [20], [20], [20, 10, 0], [10], [21, 10], [], [4, 1], [4, 1], [22, 4, 1], [4], [5, 4], [11],
  [23, 11], [], [24], [24], [25, 24], [], [13, 12], [13, 12], [26, 13, 12], [13], [27, 13], [],
  [28], [28], [28, 14, 2], [14], [29, 14], [], [6, 3], [6, 3], [30, 6, 3], [6], [7, 6], [15],
  [31, 15], [], [32]]

theorem base_step (l : List ℕ) (n : ℕ) (h : prefixList n = l) (c k : ℕ) (F : List ℕ)
    (h1 : Admissible l c) (h2 : c ≤ 2^k) (hs : F.Pairwise (fun x y => y < x))
    (h3 : ∀ b, b < k → b ∈ F ∨ ∃ x ∈ l.drop ((l.length+1)/2), x.testBit b = true)
    (h4 : ∀ m ∈ subsums F, m < c → m ∈ l) : prefixList (n+1) = l ++ [c] := by
  obtain ⟨e, s1, s2⟩ := a_spec n
  rw [e, h]
  rw [h] at s1 s2
  congr
  rcases lt_trichotomy (a n) c with hlt | hlt | hlt
  · exfalso
    apply s1.1
    apply h4 _ _ hlt
    apply mem_subsums _ _ hs
    intro b hb
    rcases h3 b (bit_lt (lt_of_lt_of_le hlt h2) hb) with h5 | ⟨x, hx, hxb⟩
    · exact h5
    · exact ((and_zero_iff _ _).1 (s1.2 x hx) b hb hxb).elim
  · exact hlt
  · exact absurd h1 (s2 c hlt)

def Cert (i : ℕ) : Prop :=
  Admissible (L.take i) (L.getD i 0) ∧ L.getD i 0 ≤ 2^(Ks.getD i 0) ∧
  (Fs.getD i []).Pairwise (fun x y => y < x) ∧
  (∀ b, b < Ks.getD i 0 → b ∈ Fs.getD i [] ∨
    ∃ x ∈ (L.take i).drop (((L.take i).length+1)/2), x.testBit b = true) ∧
  ∀ m ∈ subsums (Fs.getD i []), m < L.getD i 0 → m ∈ L.take i

set_option maxRecDepth 100000 in
theorem cert_all : ∀ i, i < 96 → Cert i := by
  unfold Cert
  decide

theorem base_all : ∀ i, i ≤ 96 → prefixList i = L.take i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨c1, c2, c3, c4, c5⟩ := cert_all i (by omega)
    rw [base_step (L.take i) i (ih (by omega)) (L.getD i 0) (Ks.getD i 0) (Fs.getD i [])
      c1 c2 c3 c4 c5]
    have hl : i < L.length := by
      have : L.length = 96 := rfl
      omega
    rw [List.take_add_one, List.getD_eq_getElem _ _ hl, List.getElem?_eq_getElem hl]
    rfl

theorem aL (s : ℕ) (hs : s < 96) : a s = L.getD s 0 := by
  rw [← getD_pl 96 s hs, base_all 96 le_rfl]
  rfl


theorem intro_dec (t y : ℕ) (ht : t < 96)
    (h : L.getD t 0 = 2^y ∧ ∀ s, s < t → L.getD s 0 < 2^y) : Intro t y := by
  refine ⟨by rw [aL t ht]; exact h.1, fun s hs => ?_⟩
  rw [aL s (by omega)]; exact h.2 s hs

theorem reg_dec (p u v u' v' : ℕ) (hp : 6*p+6 ≤ 96)
    (h0 : L.getD (6*p) 0 = 2^(4*p+1) ∧ ∀ s, s < 6*p → L.getD s 0 < 2^(4*p+1))
    (h1 : L.getD (6*p+1) 0 = 2^u + 2^v)
    (h2 : L.getD (6*p+2) 0 = 2^(4*p+2) ∧ ∀ s, s < 6*p+2 → L.getD s 0 < 2^(4*p+2))
    (h3 : L.getD (6*p+3) 0 = 2^(4*p+3) ∧ ∀ s, s < 6*p+3 → L.getD s 0 < 2^(4*p+3))
    (h4 : L.getD (6*p+4) 0 = 2^(4*p+4) ∧ ∀ s, s < 6*p+4 → L.getD s 0 < 2^(4*p+4))
    (h5 : L.getD (6*p+5) 0 = 2^u' + 2^v')
    (h6 : u < v) (h7 : v ≤ 2*p+2) (h8 : u' < v') (h9 : v' ≤ 2*p+2) : Reg p := by
  intro n k hn hk
  subst hn hk
  exact ⟨u, v, u', v', intro_dec _ _ (by omega) h0, by rw [aL _ (by omega)]; exact h1,
    intro_dec _ _ (by omega) h2, intro_dec _ _ (by omega) h3, intro_dec _ _ (by omega) h4,
    by rw [aL _ (by omega)]; exact h5, h6, h7, h8, h9⟩

theorem last_dec (p u v u' v' : ℕ) (hp : 6*p+6 ≤ 96)
    (h0 : L.getD (6*p) 0 = 2^(4*p+1) ∧ ∀ s, s < 6*p → L.getD s 0 < 2^(4*p+1))
    (h1 : L.getD (6*p+1) 0 = 2^u + 2^v)
    (h2 : L.getD (6*p+2) 0 = 2^(4*p+2) ∧ ∀ s, s < 6*p+2 → L.getD s 0 < 2^(4*p+2))
    (h3 : L.getD (6*p+3) 0 = 2^u' + 2^v')
    (h4 : L.getD (6*p+4) 0 = 2^(4*p+3) ∧ ∀ s, s < 6*p+4 → L.getD s 0 < 2^(4*p+3))
    (h5 : L.getD (6*p+5) 0 = 2^(4*p+4) ∧ ∀ s, s < 6*p+5 → L.getD s 0 < 2^(4*p+4))
    (h6 : u < v) (h7 : v ≤ p+1) (h8 : u' < v') (h9 : v' = 2*p+1) (h10 : v ≠ u')
    (h11 : ∃ s, s < 6*p+3 ∧ L.getD s 0 = 2^v + 2^u')
    (h12 : ∀ s, s < 6*p+3 → (L.getD s 0).testBit v' = true → L.getD s 0 = 2^v') : Last p := by
  intro n k hn hk
  subst hn hk
  refine ⟨u, v, u', v', intro_dec _ _ (by omega) h0, by rw [aL _ (by omega)]; exact h1,
    intro_dec _ _ (by omega) h2, by rw [aL _ (by omega)]; exact h3,
    intro_dec _ _ (by omega) h4, intro_dec _ _ (by omega) h5, h6, h7, h8, h9, h10, ?_, ?_⟩
  · obtain ⟨s, hs, e⟩ := h11
    exact ⟨s, hs, by rw [aL s (by omega)]; exact e⟩
  · intro s hs hb
    rw [aL s (by omega)] at hb ⊢
    exact h12 s hs hb

theorem not_isLast_small (q : ℕ) (hq : q < 31)
    (h : ∀ j, j < 5 → ¬(q + 1 = 2^j ∨ q + 1 = 3 * 2^j)) : ¬IsLast q := by
  rintro ⟨j, hj⟩
  by_cases hj5 : j < 5
  · exact h j hj5 hj
  · have : 2^5 ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

set_option maxRecDepth 100000 in
theorem base_C : ∀ q, 8 ≤ q → q < 16 → C q := by
  intro q h1 h2
  have hc : q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨not_isLast_small 8 (by norm_num) (by decide),
      reg_dec 8 16 17 8 18 (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inr ⟨not_isLast_small 9 (by norm_num) (by decide),
      reg_dec 9 9 19 0 20 (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inr ⟨not_isLast_small 10 (by norm_num) (by decide),
      reg_dec 10 10 21 1 22 (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inl ⟨⟨2, Or.inr rfl⟩, last_dec 11 4 5 11 23 (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inr ⟨not_isLast_small 12 (by norm_num) (by decide),
      reg_dec 12 24 25 12 26 (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inr ⟨not_isLast_small 13 (by norm_num) (by decide),
      reg_dec 13 13 27 2 28 (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inr ⟨not_isLast_small 14 (by norm_num) (by decide),
      reg_dec 14 14 29 3 30 (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inl ⟨⟨4, Or.inl rfl⟩, last_dec 15 6 7 15 31 (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

set_option maxRecDepth 100000 in
theorem base_GS : GS 8 := by
  intro n k hn hk
  subst hn hk
  have H1 : ∀ b, b < 65 → ((∃ s, s < 96 ∧ 48 ≤ s ∧ (L.getD s 0).testBit b = true) ↔ ¬ b = 32) := by
    decide
  have H2 : ∀ s, s < 96 → L.getD s 0 < 2^65 := by decide
  have H3 : ∀ b, b < 65 → ∃ s, s < 96 ∧ L.getD s 0 = 2^b := by decide
  refine ⟨32, ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, fun h => absurd ⟨3, Or.inl rfl⟩ h⟩
  · intro b
    constructor
    · rintro ⟨s, hs1, hs2, hs3⟩
      rw [aL s hs2] at hs3
      have hb : b < 65 := bit_lt (H2 s hs2) hs3
      exact ⟨hb, (H1 b hb).1 ⟨s, hs2, by omega, hs3⟩⟩
    · rintro ⟨hb, hne⟩
      obtain ⟨s, hs1, hs2, hs3⟩ := (H1 b hb).2 hne
      exact ⟨s, by omega, hs1, by rw [aL s hs1]; exact hs3⟩
  · rintro b rfl; norm_num
  · intro s hs
    rw [aL s hs]; exact H2 s hs
  · intro b hb
    obtain ⟨s, hs, e⟩ := H3 b hb
    exact ⟨s, hs, by rw [aL s hs]; exact e⟩
  · exact ⟨0, by norm_num, by rw [aL 0 (by norm_num)]; rfl⟩

theorem all_groups : ∀ p, 8 ≤ p → TermCls p := fun p hp =>
  (main_ind ⟨base_GS, base_C⟩ (p+1) (by omega)).2.2 p hp (by omega)

set_option maxRecDepth 100000 in
theorem small_terms : ∀ n, n < 96 → (IsTerm n ↔ n ∈ [5, 9, 25, 37, 49, 67, 73, 91]) := by
  have H2 : ∀ s, s < 96 → L.getD s 0 < 2^65 := by decide
  have H4 : ∀ n, n < 96 → ((∃ k, k < 70 ∧ L.getD n 0 = 2^k + 2^(k+1)) ↔
      n ∈ [5, 9, 25, 37, 49, 67, 73, 91]) := by decide
  intro n hn
  rw [← H4 n hn]
  constructor
  · rintro ⟨k, hk⟩
    rw [aL n hn] at hk
    refine ⟨k, ?_, hk⟩
    have := H2 n hn
    by_contra hc
    have h5 : 2^65 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 := Nat.two_pow_pos (k+1)
    omega
  · rintro ⟨k, -, hk⟩
    exact ⟨k, by rw [aL n hn]; exact hk⟩

theorem large_terms (n : ℕ) (hn : 96 ≤ n) :
    IsTerm n ↔ ∃ p j, n = 12*p+1 ∧ (p = 2^j ∨ p = 3 * 2^j) := by
  have hT := all_groups (n/12) (by omega) n (by omega) (by omega)
  rw [hT]
  constructor
  · rintro ⟨h1, j, h2⟩
    exact ⟨n/12, j, h1, by omega⟩
  · rintro ⟨p, j, h1, h2⟩
    have : n / 12 = p := by omega
    rw [this]
    exact ⟨h1, j, by omega⟩

def e (i : ℕ) : ℕ := if i % 2 = 0 then 96 * 2^(i/2) + 1 else 144 * 2^(i/2) + 1

theorem e_even (k : ℕ) : e (2*k) = 96 * 2^k + 1 := by
  unfold e
  rw [if_pos (by omega)]
  congr 3; omega

theorem e_odd (k : ℕ) : e (2*k+1) = 144 * 2^k + 1 := by
  unfold e
  rw [if_neg (by omega)]
  congr 3; omega

theorem e_term (i : ℕ) : IsTerm (e i) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
  · rw [e_even]
    have := Nat.two_pow_pos k
    rw [large_terms _ (by omega)]
    exact ⟨2^(k+3), k+3, by rw [pow_add]; omega, Or.inl rfl⟩
  · rw [e_odd]
    have := Nat.two_pow_pos k
    rw [large_terms _ (by omega)]
    exact ⟨3 * 2^(k+2), k+2, by rw [pow_add]; omega, Or.inr rfl⟩

theorem pow_gap (k j c : ℕ) : 2^j ≤ 2^c * 2^k ∨ 2 * (2^c * 2^k) ≤ 2^j := by
  rcases le_or_gt j (k+c) with h | h
  · left
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
    rw [pow_add] at this
    rw [mul_comm]; exact this
  · right
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k+c+1 ≤ j by omega)
    rw [pow_succ, pow_add] at this
    rw [mul_comm, mul_comm (2^c)]; exact this

theorem e_gap (i n : ℕ) (h1 : e i < n) (h2 : n < e (i+1)) : ¬IsTerm n := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
  · rw [e_even] at h1
    rw [e_odd] at h2
    have := Nat.two_pow_pos k
    rw [large_terms _ (by omega)]
    rintro ⟨p, j, rfl, hj | hj⟩
    · have := pow_gap k j 3
      norm_num at this
      omega
    · have := pow_gap k j 1
      have := pow_gap k j 2
      norm_num at *
      omega
  · have e2 : 2*k+1+1 = 2*(k+1) := by ring
    rw [e_odd] at h1
    rw [e2, e_even, pow_succ] at h2
    have := Nat.two_pow_pos k
    rw [large_terms _ (by omega)]
    rintro ⟨p, j, rfl, hj | hj⟩
    · have := pow_gap k j 3
      norm_num at this
      omega
    · have := pow_gap k j 2
      norm_num at this
      omega

theorem count_gap (p : ℕ → Prop) [DecidablePred p] (x : ℕ) : ∀ y, x ≤ y →
    (∀ n, x ≤ n → n < y → ¬p n) → Nat.count p y = Nat.count p x := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => intro _; rfl
  | succ y hy ih =>
    intro h
    rw [Nat.count_succ, if_neg (h y hy (by omega)), add_zero]
    exact ih (fun n h1 h2 => h n h1 (by omega))

theorem nth_eq (i : ℕ) : Nat.nth IsTerm (8 + i) = e i := by
  classical
  have h0 : Nat.count IsTerm 96 = 8 := by
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range 96).filter IsTerm = {5, 9, 25, 37, 49, 67, 73, 91} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        have := (small_terms n h1).1 h2
        simpa using this
      · intro h
        have h1 : n < 96 := by
          simp at h; omega
        exact ⟨h1, (small_terms n h1).2 (by simpa using h)⟩
    rw [this]; rfl
  have hc : ∀ i, Nat.count IsTerm (e i) = 8 + i := by
    intro i
    induction i with
    | zero =>
      have : e 0 = 96 + 1 := by rw [show (0:ℕ) = 2*0 from rfl, e_even]; norm_num
      rw [this, Nat.count_succ, h0, if_neg, add_zero]
      rw [large_terms 96 le_rfl]
      rintro ⟨p, j, h, -⟩
      omega
    | succ i ih =>
      have hlt : e i + 1 ≤ e (i+1) := by
        obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
        · have := Nat.two_pow_pos k
          rw [e_even, e_odd]; omega
        · have := Nat.two_pow_pos k
          have e2 : 2*k+1+1 = 2*(k+1) := by ring
          rw [e2, e_odd, e_even, pow_succ]; omega
      rw [count_gap IsTerm (e i + 1) (e (i+1)) hlt (fun n h1 h2 => e_gap i n (by omega) h2),
        Nat.count_succ, if_pos (e_term i), ih]
      ring
  rw [← hc i]
  exact Nat.nth_count (e_term i)

end A354775

theorem OMA.solution : type_of% @OMA.S_oeis_a354775.main := by
  intro j
  have h1 : 9 + j = 8 + (j + 1) := by ring
  rw [h1, A354775.nth_eq, A354775.nth_eq]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j/2, by omega⟩
  · rw [A354775.e_odd, A354775.e_even]
    have : 2 * k / 2 = k := by omega
    rw [this]; omega
  · have e2 : 2*k+1+1 = 2*(k+1) := by ring
    rw [e2, A354775.e_odd, A354775.e_even, pow_succ]
    have : (2 * k + 1) / 2 = k := by omega
    rw [this]; omega
