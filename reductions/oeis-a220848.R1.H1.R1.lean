import OMAReductions.R_oeis_a220848_R1
import Mathlib

/-!
# Reduction of `oeis-a220848.R1.H1`: the small-index corner, closed by kernel computation

Credit: @MBimrose

Parent step: `OMA.R_oeis_a220848_R1.H1` of the merged reduction `reductions/oeis-a220848.R1.lean`.
It says: for `m < n` with `n` composite, `σ₀ n < σ₀ m`, `6 ≤ σ₀ m`,
`m ^ σ₀ m < n ^ σ₀ n < (m+1) ^ σ₀ m` and `σ₀ n` even, one has `a m ≠ a n`, where
`a n = Σ_{d ∣ n} Π_{d' ∣ n, d' ≤ d} d'` (A220848) and `σ₀ n = n.divisors.card`.

This file closes the small-index corner `m ∈ {12, 18, 20, 24}` of that step.  Two things are proved
here and nothing is assumed about them:

* `small_even`, `odd_small` and `n_le_624`: in a parity-empty configuration every `m ≤ 24`
  satisfying the hypotheses is one of `12, 18, 20, 24`, and then the squeeze
  `n ^ σ₀ n < (m+1) ^ σ₀ m` forces `n ≤ 624`.
* `corner`: the parent step on that explicit bounded box, decided by the kernel (`corner_decide`).
  The box is nonvacuous: `(m,n) = (12,46), (18,82), (20,94), (24,586), (24,614), (24,622)` all
  satisfy every hypothesis of the parent step, and the kernel checks `a m ≠ a n` at each of them.

`main` rebuilds the parent step: configurations in which `a m` and `a n` have different parity are
closed outright (the parity lemmas are adapted from `proofs/oeis-a220848.R1.H1.lean`, same author);
the parity-empty configurations are exactly `Resid`, and those with `m ≤ 24` are dispatched to the
proved corner while the unbounded rest is the single hypothesis `H2` (`m > 24`).

`H1` is *proved* in this file; `H2` is the one open statement and is disjoint from `H1`.
-/

namespace OMA.R_oeis_a220848_R1_H1_R1

open Finset OMA.S_oeis_a220848

/-- The hypothesis bundle of the parent step `H1`. -/
private def Hyps (m n : ℕ) : Prop :=
  0 < m ∧ m < n ∧ ¬ n.Prime ∧ n.divisors.card < m.divisors.card ∧
    6 ≤ m.divisors.card ∧ m ^ m.divisors.card < n ^ n.divisors.card ∧
      n ^ n.divisors.card < (m + 1) ^ m.divisors.card ∧ Even n.divisors.card

/-- The configurations in which the 2-adic information about `a` is empty. -/
private def Resid (m n : ℕ) : Prop :=
  (Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd m.divisors.card) ∨
    (Odd m ∧ Odd n ∧ Even m.divisors.card)

/-! ### Parity of `a` (adapted from `proofs/oeis-a220848.R1.H1.lean`) -/

/-- A product of odd natural numbers is odd. -/
private lemma odd_prod : ∀ t : Finset ℕ, (∀ e ∈ t, Odd e) → Odd (∏ e ∈ t, e) := by
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun e he => h e (Finset.mem_insert_of_mem he))

/-- `n` odd: `a n` has the same parity as the number of divisors of `n`. -/
private lemma a_mod_two_of_odd {n : ℕ} (ho : Odd n) : a n % 2 = n.divisors.card % 2 := by
  have hall : ∀ d ∈ n.divisors, Odd (∏ e ∈ n.divisors.filter (· ≤ d), e) := by
    intro d _
    refine odd_prod _ fun e he => ?_
    exact ho.of_dvd_nat (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
  have hiff : Odd (a n) ↔ Odd n.divisors.card := by
    rw [a]
    refine (Finset.odd_sum_iff_odd_card_odd
      (fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e)).trans ?_
    rw [filter_true_of_mem hall]
  by_cases h : Odd (a n)
  · rw [Nat.odd_iff.mp h, Nat.odd_iff.mp (hiff.mp h)]
  · rw [Nat.even_iff.mp (Nat.not_odd_iff_even.mp h),
      Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt hiff.mpr h))]

/-- `n ≥ 2` even: `a n` is odd (every summand but the one at `d = 1` carries the factor `2`). -/
private lemma a_odd_of_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) : Odd (a n) := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0
  have h2 : 2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp he, hn0⟩
  have hterm1 : (∏ e ∈ n.divisors.filter (· ≤ 1), e) = 1 := by
    have hfil : n.divisors.filter (· ≤ 1) = {1} := by
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨he, hle⟩
        have := Nat.pos_of_mem_divisors he
        omega
      · rintro rfl
        exact ⟨h1, le_rfl⟩
    rw [hfil]
    simp
  have hother : ∀ d ∈ n.divisors.erase 1, Even (∏ e ∈ n.divisors.filter (· ≤ d), e) := by
    intro d hd
    obtain ⟨hdne, hdmem⟩ := mem_erase.mp hd
    have hdle : 2 ≤ d := by
      have hpos := Nat.pos_of_mem_divisors hdmem
      omega
    have h2f : 2 ∈ n.divisors.filter (· ≤ d) := mem_filter.mpr ⟨h2, hdle⟩
    exact even_iff_two_dvd.mpr (Finset.dvd_prod_of_mem id h2f)
  have hmain : a n = 1 + ∑ d ∈ n.divisors.erase 1, ∏ e ∈ n.divisors.filter (· ≤ d), e := by
    rw [a, ← Finset.add_sum_erase n.divisors
      (fun d => ∏ e ∈ n.divisors.filter (· ≤ d), e) h1, hterm1]
  rw [hmain]
  exact (Finset.even_sum _ hother).one_add

/-! ### Bounds: the corner is the whole of `m ≤ 24` in the parity-empty case -/

/-- `n ≥ 2` composite: at least three divisors. -/
private lemma three_le_card {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) : 3 ≤ n.divisors.card := by
  obtain ⟨x, hxdvd, hx2, hxn⟩ := Nat.exists_dvd_of_not_prime2 hn hp
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hx : x ∈ n.divisors := Nat.mem_divisors.mpr ⟨hxdvd, by omega⟩
  have hn' : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hsub : ({1, x, n} : Finset ℕ) ⊆ n.divisors := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact h1
    · exact hx
    · exact hn'
  have hcard : ({1, x, n} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  calc (3 : ℕ) = ({1, x, n} : Finset ℕ).card := hcard.symm
    _ ≤ n.divisors.card := card_le_card hsub

/-- `σ₀ n ≥ 4` when `n` is composite and `σ₀ n` is even. -/
private lemma four_le_card {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) (he : Even n.divisors.card) :
    4 ≤ n.divisors.card := by
  have h3 := three_le_card hn hp
  obtain ⟨k, hk⟩ := he
  omega

/-- `σ₀ m ≤ 8` for `m ≤ 24`. -/
private lemma card_le_eight {m : ℕ} (hm : m ≤ 24) : m.divisors.card ≤ 8 := by
  interval_cases m <;> decide

/-- `m < n` with `m > 0` forces `2 ≤ n`. -/
private lemma two_le_of_lt {m n : ℕ} (hm : 0 < m) (hlt : m < n) : 2 ≤ n := by omega

/-- `m < n` with `m > 0` forces `1 ≤ n`. -/
private lemma one_le_of_lt {m n : ℕ} (hm : 0 < m) (hlt : m < n) : 1 ≤ n := by omega

/-- An even positive `m` is at least `2`. -/
private lemma two_le_of_even {m : ℕ} (hm : 0 < m) (he : Even m) : 2 ≤ m := by
  obtain ⟨k, rfl⟩ := he
  omega

/-- With `σ₀ m ≥ 6` and `m ≤ 24`, an even `m` is one of `12, 18, 20, 24`. -/
private lemma small_even : ∀ m ∈ Finset.Icc 1 24, Even m → 6 ≤ m.divisors.card →
    (m = 12 ∨ m = 18 ∨ m = 20 ∨ m = 24) := by
  decide

/-- With `σ₀ m ≥ 6` and `m ≤ 24`, `m` cannot be odd. -/
private lemma odd_small : ∀ m ∈ Finset.Icc 1 24, Odd m → ¬ (6 ≤ m.divisors.card) := by
  decide

/-- The squeeze bounds `n` in the corner: `n ≤ 624`. -/
private lemma n_le_624 {m n : ℕ} (hm : m ≤ 24) (hn : 2 ≤ n) (hp : ¬ n.Prime)
    (hev : Even n.divisors.card) (hhi : n ^ n.divisors.card < (m + 1) ^ m.divisors.card) :
    n ≤ 624 := by
  have hk8 : m.divisors.card ≤ 8 := card_le_eight hm
  have hl4 : 4 ≤ n.divisors.card := four_le_card hn hp hev
  have hpow : n ^ 4 ≤ n ^ n.divisors.card := Nat.pow_le_pow_right (by omega) hl4
  have hbase : (m + 1) ^ m.divisors.card ≤ 25 ^ 8 :=
    (Nat.pow_le_pow_left (by omega : m + 1 ≤ 25) _).trans
      (Nat.pow_le_pow_right (by norm_num) hk8)
  have hlt : n ^ 4 < 625 ^ 4 := by
    have h1 : n ^ 4 < (m + 1) ^ m.divisors.card := lt_of_le_of_lt hpow hhi
    have h2 : (625 : ℕ) ^ 4 = 25 ^ 8 := by norm_num
    rw [h2]
    exact h1.trans_le hbase
  by_contra h
  have h625 : 625 ≤ n := by omega
  exact absurd (Nat.pow_le_pow_left h625 4) (not_le.mpr hlt)

/-! ### The corner: kernel computation on the explicit box -/

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
/-- Kernel check of the parent step on the whole box `m ∈ {12,18,20,24}`, `n ≤ 624`. -/
private lemma corner_decide :
    ∀ m ∈ ({12, 18, 20, 24} : Finset ℕ), ∀ n ∈ Finset.Icc 1 624,
    (0 < m ∧ m < n ∧ ¬ n.Prime ∧ n.divisors.card < m.divisors.card ∧
      6 ≤ m.divisors.card ∧ m ^ m.divisors.card < n ^ n.divisors.card ∧
      n ^ n.divisors.card < (m + 1) ^ m.divisors.card ∧ Even n.divisors.card) →
    ((Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd m.divisors.card) ∨
      (Odd m ∧ Odd n ∧ Even m.divisors.card)) → a m ≠ a n := by
  decide

/-- The corner: the parent step on `m ∈ {12, 18, 20, 24}`, `n ≤ 624`. -/
private lemma corner {m n : ℕ} (hm : m = 12 ∨ m = 18 ∨ m = 20 ∨ m = 24)
    (hH : Hyps m n) (hR : Resid m n) (hn : n ≤ 624) : a m ≠ a n := by
  have hn1 : 1 ≤ n := one_le_of_lt hH.1 hH.2.1
  have hmem : n ∈ Finset.Icc 1 624 := by
    simp only [Finset.mem_Icc]; exact ⟨hn1, hn⟩
  rcases hm with rfl | rfl | rfl | rfl
  · exact corner_decide 12 (by decide) n hmem hH hR
  · exact corner_decide 18 (by decide) n hmem hH hR
  · exact corner_decide 20 (by decide) n hmem hH hR
  · exact corner_decide 24 (by decide) n hmem hH hR

/-- The corner statement, proved in this file (`corner`). -/
def H1 : Prop := ∀ m n : ℕ, (m = 12 ∨ m = 18 ∨ m = 20 ∨ m = 24) → Hyps m n → Resid m n →
  n ≤ 624 → a m ≠ a n

/-- The one open statement: the parity-empty configurations with `m > 24`, unbounded. -/
def H2 : Prop := ∀ m n : ℕ, Hyps m n → Resid m n → 24 < m → a m ≠ a n

/-- The parent step, from the parity lemmas, the proved corner `H1` and the tail hypothesis `H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a220848_R1.H1 := by
  intro h1 h2 m n hm0 hlt hnp hc hk hlo hhi hev
  have hn2 : 2 ≤ n := two_le_of_lt hm0 hlt
  have hm_even_par : Odd m → Even m.divisors.card → Even (a m) := by
    intro ho hkc
    have h := a_mod_two_of_odd ho
    rw [Nat.even_iff.mp hkc] at h
    exact Nat.even_iff.mpr h
  have hm_odd_par : Odd m → Odd m.divisors.card → Odd (a m) := by
    intro ho hkc
    have h := a_mod_two_of_odd ho
    rw [Nat.odd_iff.mp hkc] at h
    exact Nat.odd_iff.mpr h
  have hn_even_par : Odd n → Even (a n) := by
    intro ho
    have h := a_mod_two_of_odd ho
    rw [Nat.even_iff.mp hev] at h
    exact Nat.even_iff.mpr h
  have hH : Hyps m n := ⟨hm0, hlt, hnp, hc, hk, hlo, hhi, hev⟩
  have hpos1 : 1 ≤ m := Nat.succ_le_iff.mpr hm0
  have dispatch : Resid m n → a m ≠ a n := by
    intro hR
    by_cases hm24 : m ≤ 24
    · have hnotodd : ¬ Odd m := by
        intro ho
        have hpos : m ∈ Finset.Icc 1 24 := by
          simp only [Finset.mem_Icc]; exact ⟨hpos1, hm24⟩
        exact odd_small m hpos ho hk
      have hme : Even m := Nat.not_odd_iff_even.mp hnotodd
      have hpos : m ∈ Finset.Icc 1 24 := by
        simp only [Finset.mem_Icc]; exact ⟨hpos1, hm24⟩
      have htab := small_even m hpos hme hk
      have hn624 : n ≤ 624 := n_le_624 hm24 hn2 hnp hev hhi
      exact h1 m n htab hH hR hn624
    · exact h2 m n hH hR (not_le.mp hm24)
  rcases Nat.even_or_odd m with hme | hmo
  · rcases Nat.even_or_odd n with hne | hno
    · exact dispatch (Or.inl ⟨hme, hne⟩)
    · have hm2 : 2 ≤ m := two_le_of_even hm0 hme
      intro heq
      exact (Nat.not_odd_iff_even.mpr (hn_even_par hno)) (heq ▸ a_odd_of_even hm2 hme)
  · rcases Nat.even_or_odd n with hne | hno
    · rcases Nat.even_or_odd m.divisors.card with hke | hko
      · intro heq
        exact (Nat.not_even_iff_odd.mpr (a_odd_of_even hn2 hne)) (heq ▸ hm_even_par hmo hke)
      · exact dispatch (Or.inr (Or.inl ⟨hmo, hne, hko⟩))
    · rcases Nat.even_or_odd m.divisors.card with hke | hko
      · exact dispatch (Or.inr (Or.inr ⟨hmo, hno, hke⟩))
      · intro heq
        exact (Nat.not_odd_iff_even.mpr (hn_even_par hno)) (heq ▸ hm_odd_par hmo hko)

end OMA.R_oeis_a220848_R1_H1_R1
