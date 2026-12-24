import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# OEIS A266191: odd-ray recurrence, unconditional growth bounds, and reduction

Source: https://oeis.org/A266191

The admissible-multiple construction and injectivity proof are adapted from the
accepted first reduction `reductions/oeis-a266191.R1.lean` (PR 138224, by @JensFred).
The halving downward-closure lemma and cofinal compatibility fairness argument are
adapted from the closed, unverified draft `reductions/oeis-a266191.R2.lean`
(PR 240814, by @AtTheGallows).

Beyond those ingredients, this file formalizes:
1. Exact period-3 residue law modulo 4: for all `n ≥ 2`, `oddPart (a n) % 4` equals
   `1` when `n % 3 = 2` and `3` otherwise.
2. Sharp doubling upper bounds: for all `n ≥ 2`, `a (n + 3) ≤ 2 * a n` when `n % 3 = 2`,
   and `a (n + 3) ≤ 4 * a n` always.
3. Infinitely many actual odd terms congruent to `3 (mod 4)` occur in `a`.
4. A uniform elementary base-4 subset-sum theorem: for every odd `d ≥ 3`, every residue
   class modulo `d` is a subset sum of `{4^0, ..., 4^(tBound d - 1)}` where
   `tBound d = (Nat.log 4 d + 2) * (70 * (Nat.log 2 (Nat.log 4 d + 2) + 1) + 420)`
   (`O(log d * log log d)`), proved via cosine bounds, AM-GM across blocks, and base-4
   digit transition counting.
5. An explicit step upper bound `a n ≤ 16 * n^2 * 4^(tBound d_n)` and an unconditional
   explicit lower bound on `B3 N`, the largest odd part `≡ 3 (mod 4)` among `a(1), ..., a(N)`
   (of order `N / (log N * (log log N)^2)`).

The remaining open conjecture is split into three strictly sharper hypotheses:
- `H1`: every odd integer `u ≡ 1 (mod 4)` with `u ≥ 5` occurs as the odd part of some term.
- `H2`: every odd integer `u ≡ 3 (mod 4)` with `u ≥ 7` occurs as the odd part of some term.
- `H3`: every odd value already selected is compatible with the last pair at arbitrarily
  late stages.
-/

namespace OMA.R_oeis_a266191_R2

open OMA.S_oeis_a266191

/-! ## Section 1: Admissible multiples, well-definedness, and injectivity -/

/-- If the odd bits are zero, multiplying by four and appending a base-four digit
of zero or one keeps them zero. -/
private theorem append_spaced (x d : ℕ) (hd : d ≤ 1)
    (hx : ∀ i : ℕ, x.testBit (2 * i + 1) = false) :
    ∀ i : ℕ, (4 * x + d).testBit (2 * i + 1) = false := by
  intro i
  cases i with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by decide, Nat.testBit_eq_decide_div_mod_eq]
    have h : (4 * x + d) / 2 ^ 1 = 2 * x := by norm_num; omega
    rw [h]
    simp
  | succ i =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, Nat.testBit_add]
    have h : (4 * x + d) / 2 ^ 2 = x := by norm_num; omega
    simpa only [h] using hx i

private theorem fibbinary_of_spaced (x : ℕ)
    (h : ∀ i : ℕ, x.testBit (2 * i + 1) = false) : IsFibbinary x := by
  unfold IsFibbinary
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Nat.add_comm 1, h]; simp
  · rw [h]; simp

private theorem subset_sum_four_spaced (s : Finset ℕ) :
    ∀ i : ℕ, (∑ j ∈ s, 4 ^ j).testBit (2 * i + 1) = false := by
  intro i
  have haux : ∀ m : ℕ, ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
      ∀ i : ℕ, (∑ j ∈ s, 4 ^ j).testBit (2 * i + 1) = false := by
    intro m
    induction m with
    | zero =>
      intro s hs i
      have : s = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := hs j hj; omega)
      subst this
      simp
    | succ m ih =>
      intro s hs i
      let s' := (s.erase 0).image (· - 1)
      have hs' : ∀ j ∈ s', j < m := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hkm : k < m + 1 := hs k (Finset.mem_erase.mp hk).2
        omega
      have heq : ∑ j ∈ s, 4 ^ j =
          4 * (∑ j ∈ s', 4 ^ j) + if 0 ∈ s then 1 else 0 := by
        have hsum_er : ∑ j ∈ s.erase 0, 4 ^ j = 4 * ∑ j ∈ s', 4 ^ j := by
          rw [Finset.mul_sum]
          rw [show s' = (s.erase 0).image (· - 1) from rfl]
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          · intro a ha b hb hab
            have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
            have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
            dsimp only at hab
            omega
        by_cases h0 : 0 ∈ s
        · rw [if_pos h0, ← hsum_er, ← Finset.add_sum_erase s _ h0]
          simp [add_comm]
        · rw [if_neg h0, add_zero, ← hsum_er, Finset.erase_eq_of_notMem h0]
      rw [heq]
      exact append_spaced _ _ (by split_ifs <;> decide) (ih s' hs') i
  exact haux (s.sup id + 1) s (fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) i

theorem subset_sum_four_fibbinary (s : Finset ℕ) :
    IsFibbinary (∑ j ∈ s, 4 ^ j) :=
  fibbinary_of_spaced _ (subset_sum_four_spaced s)

/-- A block of even-position ones, shifted by an even number of places, is fibbinary. -/
private theorem block_fibbinary (d l : ℕ) :
    IsFibbinary ((∑ j ∈ Finset.range d, 4 ^ j) * 4 ^ l) := by
  have heq : (∑ j ∈ Finset.range d, 4 ^ j) * 4 ^ l =
      ∑ j ∈ (Finset.range d).image (· + l), 4 ^ j := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add])
  rw [heq]
  exact subset_sum_four_fibbinary _

/-- Pigeonhole among binary alternating blocks produces arbitrarily large multiples. -/
private theorem arbitrarily_large_multiple (c B : ℕ) :
    ∃ m : ℕ, B < m ∧ IsFibbinary (m * c) := by
  by_cases hc : c = 0
  · subst c
    exact ⟨B + 1, by omega, by simp [IsFibbinary]⟩
  have hc0 : 0 < c := Nat.pos_of_ne_zero hc
  let r (n : ℕ) := ∑ j ∈ Finset.range n, 4 ^ j
  let f : Fin (c + 1) → Fin c := fun i => ⟨r i.val % c, Nat.mod_lt _ hc0⟩
  have noninjective : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨x, y, he, hd⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra hcon
    apply noninjective
    intro x y he
    by_contra hne
    exact hcon ⟨x, y, he, hne⟩
  have he' : r x.val ≡ r y.val [MOD c] := congrArg Fin.val he
  have hd' : x.val ≠ y.val := fun h => hd (Fin.ext h)
  have hxy : ∃ i j : ℕ, i < j ∧ r j ≡ r i [MOD c] := by
    rcases lt_or_gt_of_ne hd' with h | h
    · exact ⟨x.val, y.val, h, he'.symm⟩
    · exact ⟨y.val, x.val, h, he'⟩
  obtain ⟨i, j, hij, h⟩ := hxy
  let d := j - i
  have hd0 : 0 < d := by dsimp [d]; omega
  have hsplit : r j = r i + r d * 4 ^ i := by
    have hj : j = i + d := by dsimp [d]; omega
    rw [hj]
    unfold r
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add]; ring)
  have hdiv : c ∣ r d * 4 ^ i := by
    have hh : (r d * 4 ^ i + r i) ≡ 0 + r i [MOD c] := by
      simpa only [hsplit, add_comm, zero_add] using h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (r i) hh)
  let L := c * (B + 1)
  obtain ⟨m, hm⟩ := Dvd.dvd.mul_right hdiv (4 ^ L)
  have hme : r d * 4 ^ (i + L) = c * m := by
    rw [pow_add, ← mul_assoc]
    exact hm
  have hr1 : 1 ≤ r d := by
    unfold r
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd0
    have hsingle := Finset.single_le_sum (f := fun j : ℕ => 4 ^ j)
      (fun j _ => Nat.zero_le _) h0
    simpa using hsingle
  have hL : c * B < 4 ^ (i + L) := by
    have hp : (i + L) < 4 ^ (i + L) :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := i + L))
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    dsimp [L] at hp
    nlinarith
  have hmul : c * B < c * m := by
    rw [← hme]
    exact hL.trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < r d))
  refine ⟨m, Nat.lt_of_mul_lt_mul_left hmul, ?_⟩
  rw [mul_comm, ← hme]
  exact block_fibbinary d (i + L)

private theorem next_spec (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧
      IsFibbinary (next L * L.getLastD 0 * L.dropLast.getLastD 0) := by
  let c := L.getLastD 0 * L.dropLast.getLastD 0
  obtain ⟨m, hm, hp⟩ := arbitrarily_large_multiple c L.sum
  have mpos : 0 < m := by omega
  have member_bound : ∀ (l : List ℕ) (v : ℕ), v ∈ l → v ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tail ih =>
      intro v hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · simp
      · have h := ih v hv
        simp only [List.sum_cons]
        omega
  have mfree : m ∉ L := fun h => (not_lt_of_ge (member_bound L m h)) hm
  have hs : {m : ℕ | 0 < m ∧ m ∉ L ∧
      IsFibbinary (m * L.getLastD 0 * L.dropLast.getLastD 0)}.Nonempty :=
    ⟨m, mpos, mfree, by simpa only [c, Nat.mul_assoc] using hp⟩
  exact Nat.sInf_mem hs

theorem length_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_append, List.length_singleton, ih]

theorem nodup_terms (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [terms, List.nodup_append, ih]
    intro x hx he
    exact (next_spec _).2.1 (he ▸ hx)

theorem prefix_value {i n m : ℕ} (h : n ≤ m) (hi : i < n + 3) :
    (terms m).getD i 0 = (terms n).getD i 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hi' : i < (terms m).length := by rw [length_terms]; omega
    have hi'' : i < (terms m ++ [next (terms m)]).length := by simp; omega
    rw [terms, List.getD_eq_getElem _ 0 hi'', List.getElem_append_left hi',
      ← List.getD_eq_getElem _ 0 hi', ih]

theorem terms_getD_eq_a {i n : ℕ} (hi : i < n + 3) :
    (terms n).getD i 0 = a (i + 1) := by
  change (terms n).getD i 0 = (terms i).getD i 0
  rcases le_total i n with hle | hle
  · exact prefix_value hle (by omega)
  · exact (prefix_value hle hi).symm

theorem a_eq_next {n : ℕ} (hn : 4 ≤ n) : a n = next (terms (n - 4)) := by
  have h1 : a n = (terms (n - 3)).getD (n - 1) 0 := by
    rw [terms_getD_eq_a (by omega), show n - 1 + 1 = n by omega]
  rw [h1, show n - 3 = (n - 4) + 1 by omega, terms]
  have hlen : (terms (n - 4)).length = n - 1 := by rw [length_terms]; omega
  rw [List.getD_eq_getElem _ 0 (by simp [hlen])]
  simp [hlen]

theorem terms_getLastD {n : ℕ} : (terms n).getLastD 0 = a (n + 3) := by
  have hlen : (terms n).length = n + 3 := length_terms n
  have hne : terms n ≠ [] := by intro h; simp [h] at hlen
  have hlast : (terms n).getLastD 0 = (terms n).getLast hne := by
    rw [List.getLastD_eq_getLast?]
    simp [List.getLast?_eq_getLast_of_ne_nil hne]
  rw [hlast, List.getLast_eq_getElem, ← List.getD_eq_getElem _ 0 (by omega)]
  simpa only [hlen, show n + 3 - 1 = n + 2 by omega] using
    (terms_getD_eq_a (i := n + 2) (n := n) (by omega))

theorem terms_dropLast_getLastD {n : ℕ} : (terms n).dropLast.getLastD 0 = a (n + 2) := by
  have hlen : (terms n).dropLast.length = n + 2 := by
    rw [List.length_dropLast, length_terms]; omega
  have hne : (terms n).dropLast ≠ [] := by intro h; simp [h] at hlen
  have hlast : (terms n).dropLast.getLastD 0 = (terms n).dropLast.getLast hne := by
    rw [List.getLastD_eq_getLast?]
    simp [List.getLast?_eq_getLast_of_ne_nil hne]
  rw [hlast, List.getLast_eq_getElem]
  have hget : (terms n).dropLast[(terms n).dropLast.length - 1]'(by omega) =
      (terms n)[n + 1]'(by rw [length_terms]; omega) := by
    simp only [hlen, show n + 2 - 1 = n + 1 by omega, List.getElem_dropLast]
  rw [hget, ← List.getD_eq_getElem _ 0 (by rw [length_terms]; omega)]
  exact terms_getD_eq_a (i := n + 1) (n := n) (by omega)

theorem injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm h
  let M := max (n - 1) (m - 1)
  have hnval := prefix_value (i := n - 1) (n := n - 1) (m := M) (le_max_left _ _) (by omega)
  have hmval := prefix_value (i := m - 1) (n := m - 1) (m := M) (le_max_right _ _) (by omega)
  change (terms (n - 1)).getD (n - 1) 0 = (terms (m - 1)).getD (m - 1) 0 at h
  have eq := hnval.trans (h.trans hmval.symm)
  have hni : n - 1 < (terms M).length := by rw [length_terms]; omega
  have hmi : m - 1 < (terms M).length := by rw [length_terms]; omega
  rw [List.getD_eq_getElem _ 0 hni, List.getD_eq_getElem _ 0 hmi] at eq
  have hidx := (nodup_terms M).getElem_inj_iff.mp eq
  omega

theorem a_one : a 1 = 1 := rfl
theorem a_two : a 2 = 2 := by
  change (terms 1).getD 1 0 = 2
  rw [terms_getD_eq_a (i := 1) (n := 1) (by omega)]
  exact (prefix_value (i := 1) (n := 0) (m := 1) (by omega) (by omega)).trans rfl
theorem a_three : a 3 = 3 := by
  change (terms 2).getD 2 0 = 3
  rw [terms_getD_eq_a (i := 2) (n := 2) (by omega)]
  exact (prefix_value (i := 2) (n := 0) (m := 2) (by omega) (by omega)).trans rfl

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h4 : 4 ≤ n
  · rw [a_eq_next h4]; exact (next_spec _).1
  · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [a_one]; decide
    · rw [a_two]; decide
    · rw [a_three]; decide

theorem mem_terms_iff_exists_a {k n : ℕ} :
    k ∈ terms n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 3 ∧ a i = k := by
  constructor
  · intro hk
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hk
    have hlen := length_terms n
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [← terms_getD_eq_a (n := n) (i := j) (by omega), List.getD_eq_getElem _ 0 hj, he]
  · rintro ⟨i, hi1, hin, rfl⟩
    have hj : i - 1 < (terms n).length := by rw [length_terms]; omega
    refine List.mem_iff_getElem.mpr ⟨i - 1, hj, ?_⟩
    rw [← List.getD_eq_getElem _ 0 hj, terms_getD_eq_a (by omega), show i - 1 + 1 = i by omega]

private lemma index_of_mem {k n : ℕ} (h : k ∈ terms n) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = k := by
  obtain ⟨i, hi1, _, he⟩ := mem_terms_iff_exists_a.mp h
  exact ⟨i, hi1, he⟩

theorem triple_fibbinary {n : ℕ} (hn : 1 ≤ n) :
    IsFibbinary (a (n + 3) * a (n + 2) * a (n + 1)) := by
  have heq : a (n + 3) = next (terms (n - 1)) := by
    rw [a_eq_next (by omega), show n + 3 - 4 = n - 1 by omega]
  have hs := (next_spec (terms (n - 1))).2.2
  rw [terms_getLastD, terms_dropLast_getLastD,
    show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega] at hs
  rwa [heq]

/-! ## Section 2: Odd parts, halving downward closure, and cofinal fairness -/

/-- Dropping a final zero bit cannot introduce adjacent ones. -/
lemma fibbinary_half {x : ℕ} (h : IsFibbinary (2 * x)) : IsFibbinary x := by
  rw [IsFibbinary, Nat.shiftRight_eq_div_pow, pow_one] at h ⊢
  have hx : 2 * x / 2 = x := by omega
  rw [hx] at h
  have h' : (2 * x &&& x) / 2 = 0 / 2 := congrArg (fun z : ℕ => z / 2) h
  simpa only [Nat.and_div_two, hx, Nat.zero_div] using h'

/-- Appending a zero bit also preserves the absence of adjacent ones. -/
lemma fibbinary_double {x : ℕ} (h : IsFibbinary x) : IsFibbinary (2 * x) := by
  rw [IsFibbinary, Nat.shiftRight_eq_div_pow, pow_one] at h ⊢
  have hx : 2 * x / 2 = x := by omega
  rw [hx]
  have hdiv : (2 * x &&& x) / 2 = 0 := by
    simpa only [Nat.and_div_two, hx] using h
  have hmod : (2 * x &&& x) % 2 ≠ 1 := by
    intro ho
    have hm := (Nat.and_mod_two_eq_one.mp ho).1
    omega
  omega

lemma fibbinary_two_mul_iff {x : ℕ} : IsFibbinary (2 * x) ↔ IsFibbinary x :=
  ⟨fibbinary_half, fibbinary_double⟩

lemma fibbinary_pow_two_mul (j x : ℕ) (h : IsFibbinary x) :
    IsFibbinary (2 ^ j * x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simpa only [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (fibbinary_double ih)

lemma fibbinary_pow_two_mul_iff (j x : ℕ) :
    IsFibbinary (2 ^ j * x) ↔ IsFibbinary x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : 2 ^ (j + 1) * x = 2 * (2 ^ j * x) := by rw [pow_succ]; ring
    rw [this, fibbinary_two_mul_iff, ih]

/-- The odd part of a natural number (`oddPart 0 = 0`). -/
private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      oddPart ((n + 1) / 2)
    else
      n + 1
termination_by n => n
decreasing_by omega

lemma oddPart_zero : oddPart 0 = 0 := by rw [oddPart]

lemma oddPart_of_odd {k : ℕ} (hk : Odd k) : oddPart k = k := by
  cases k with
  | zero => obtain ⟨r, hr⟩ := hk; omega
  | succ n =>
    rw [oddPart]
    have hmod : (n + 1) % 2 ≠ 0 := by obtain ⟨r, hr⟩ := hk; omega
    simp [hmod]

lemma oddPart_two_mul (k : ℕ) : oddPart (2 * k) = oddPart k := by
  cases k with
  | zero => simp [oddPart_zero]
  | succ n =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, oddPart]
    have hmod : ((2 * n + 1) + 1) % 2 = 0 := by omega
    rw [if_pos hmod, show ((2 * n + 1) + 1) / 2 = n + 1 by omega]

lemma oddPart_pow_two_mul (j k : ℕ) : oddPart (2 ^ j * k) = oddPart k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 ^ (j + 1) * k = 2 * (2 ^ j * k) by rw [pow_succ]; ring, oddPart_two_mul, ih]

lemma eq_pow_two_mul_oddPart {k : ℕ} (hk : 0 < k) :
    ∃ j : ℕ, k = 2 ^ j * oddPart k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨v, hv⟩ := he
      have hk2 : k = 2 * v := by omega
      obtain ⟨j, hj⟩ := ih v (by omega) (by omega)
      refine ⟨j + 1, ?_⟩
      rw [hk2, oddPart_two_mul]
      calc
        2 * v = 2 * (2 ^ j * oddPart v) := by rw [← hj]
        _ = 2 ^ (j + 1) * oddPart v := by rw [pow_succ]; ring
    · exact ⟨0, by rw [pow_zero, one_mul, oddPart_of_odd ho]⟩

lemma oddPart_odd {k : ℕ} (hk : 0 < k) : Odd (oddPart k) := by
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart hk
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨v, hv⟩ := he
      have hk2 : k = 2 * v := by omega
      rw [hk2, oddPart_two_mul]
      obtain ⟨j', hj'⟩ := eq_pow_two_mul_oddPart (k := v) (by omega)
      exact ih v (by omega) (by omega) j' hj'
    · rw [oddPart_of_odd ho]; exact ho

lemma oddPart_pos {k : ℕ} (hk : 0 < k) : 0 < oddPart k := by
  obtain ⟨r, hr⟩ := oddPart_odd hk; omega

lemma oddPart_le (k : ℕ) : oddPart k ≤ k := by
  cases k with
  | zero => simp [oddPart_zero]
  | succ n =>
    obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart (k := n + 1) (by omega)
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    calc
      oddPart (n + 1) = 1 * oddPart (n + 1) := by ring
      _ ≤ 2 ^ j * oddPart (n + 1) := Nat.mul_le_mul_right _ hpos
      _ = n + 1 := hj.symm

lemma oddPart_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    oddPart (x * y) = oddPart x * oddPart y := by
  obtain ⟨i, hi⟩ := eq_pow_two_mul_oddPart hx
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart hy
  have hxy : x * y = 2 ^ (i + j) * (oddPart x * oddPart y) := by
    calc
      x * y = (2 ^ i * oddPart x) * (2 ^ j * oddPart y) := by rw [← hi, ← hj]
      _ = 2 ^ (i + j) * (oddPart x * oddPart y) := by rw [pow_add]; ring
  rw [hxy, oddPart_pow_two_mul, oddPart_of_odd ((oddPart_odd hx).mul (oddPart_odd hy))]

lemma fibbinary_mul_oddPart_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    IsFibbinary (x * y) ↔ IsFibbinary (oddPart x * oddPart y) := by
  obtain ⟨i, hi⟩ := eq_pow_two_mul_oddPart hx
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart hy
  have hxy : x * y = 2 ^ (i + j) * (oddPart x * oddPart y) := by
    calc
      x * y = (2 ^ i * oddPart x) * (2 ^ j * oddPart y) := by rw [← hi, ← hj]
      _ = 2 ^ (i + j) * (oddPart x * oddPart y) := by rw [pow_add]; ring
  rw [hxy, fibbinary_pow_two_mul_iff]

lemma fibbinary_triple_oddPart_iff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IsFibbinary (x * y * z) ↔ IsFibbinary (oddPart x * oddPart y * oddPart z) := by
  rw [fibbinary_mul_oddPart_iff (Nat.mul_pos hx hy) hz, oddPart_mul hx hy]

/-- Before the greedy rule appends a positive even value, its half already occurs. -/
lemma half_before_append (L : List ℕ) {k : ℕ} (hk : 0 < k) (h : 2 * k = next L) :
    k ∈ L := by
  by_contra hmissing
  have ha := (next_spec L).2.2
  rw [← h] at ha
  have hf : IsFibbinary (k * L.getLastD 0 * L.dropLast.getLastD 0) := by
    apply fibbinary_half
    simpa only [Nat.mul_assoc] using ha
  have hmin : next L ≤ k := by
    unfold next
    exact Nat.sInf_le ⟨hk, hmissing, hf⟩
  omega

/-- At every finite stage, membership of a positive even integer implies membership of its half. -/
lemma half_mem (n k : ℕ) (hk : 0 < k) (h : 2 * k ∈ terms n) : k ∈ terms n := by
  induction n with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  | succ n ih =>
    simp only [terms, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | h
    · exact Or.inl (ih h)
    · exact Or.inl (half_before_append _ hk h)

/-- All earlier powers of two on a given odd ray occur once a higher one occurs. -/
lemma drop_twos (n k e : ℕ) (hk : 0 < k) :
    2 ^ e * k ∈ terms n → k ∈ terms n := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro h
    apply ih
    apply half_mem n (2 ^ e * k) (by positivity)
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- A positive multiple `2^e * a n` (`e ≥ 1`) cannot appear among the first `n` terms. -/
lemma pow_two_mul_a_not_mem_before {n e : ℕ} (hn : 4 ≤ n) (_he : 1 ≤ e) :
    2 ^ e * a n ∉ terms (n - 4) := by
  intro hmem
  have hdown : a n ∈ terms (n - 4) := drop_twos (n - 4) (a n) e (a_pos (by omega)) hmem
  obtain ⟨j, hj1, hjn, hjv⟩ := mem_terms_iff_exists_a.mp hdown
  have hje : j = n := injection j n hj1 (by omega) hjv
  omega

lemma pow_two_mul_a_not_mem_prev {n e : ℕ} (hn : 2 ≤ n) (he : 1 ≤ e) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n → a j ≠ 2 ^ e * a n := by
  intro j hj1 hjn heq
  by_cases hn4 : 4 ≤ n
  · rcases eq_or_lt_of_le hjn with rfl | hjlt
    · have hp : 0 < a j := a_pos (by omega)
      have h2 : 2 ≤ 2 ^ e := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
      nlinarith
    · have hmem' : 2 ^ e * a n ∈ terms (n - 4) :=
        mem_terms_iff_exists_a.mpr ⟨j, hj1, by omega, heq⟩
      exact pow_two_mul_a_not_mem_before hn4 he hmem'
  · have hcases : n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl
    · have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl
      · rw [a_one, a_two] at heq
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he; omega
      · rw [a_two] at heq
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he; omega
    · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [a_one, a_three] at heq
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he; omega
      · rw [a_two, a_three] at heq
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he; omega
      · rw [a_three] at heq
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he; omega

/-- Extending the greedy sequence never removes an earlier term. -/
private theorem fairness_prefix_mem {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  induction hij with
  | refl => exact hx
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

/-- A single prefix already contains all values below `B` which ever appear. -/
private theorem fairness_prefix_cutoff (B : ℕ) :
    ∃ N : ℕ, ∀ x < B, (∃ t : ℕ, x ∈ terms t) → x ∈ terms N := by
  induction B with
  | zero =>
    exact ⟨0, fun x hx => by omega⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hb : ∃ t : ℕ, B ∈ terms t
    · obtain ⟨t, ht⟩ := hb
      refine ⟨max N t, ?_⟩
      intro x hx hseen
      by_cases heq : x = B
      · subst x
        exact fairness_prefix_mem (Nat.le_max_right N t) ht
      · exact fairness_prefix_mem (Nat.le_max_left N t) (hN x (by omega) hseen)
    · refine ⟨N, ?_⟩
      intro x hx hseen
      have hne : x ≠ B := by
        rintro rfl
        exact hb hseen
      exact hN x (by omega) hseen

/-- A positive integer compatible with the last pair at arbitrarily late
stages must occur in the greedy sequence. -/
theorem occurs_of_cofinally_fibbinary {k : ℕ} (hk : 0 < k)
    (hrec : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      IsFibbinary (k * (terms n).getLastD 0 * (terms n).dropLast.getLastD 0)) :
    ∃ n : ℕ, k ∈ terms n := by
  classical
  by_contra hnever
  obtain ⟨N, hN⟩ := fairness_prefix_cutoff (k + 1)
  obtain ⟨n, hn, hadm⟩ := hrec N
  let S : Set ℕ := {m | 0 < m ∧ m ∉ terms n ∧
    IsFibbinary (m * (terms n).getLastD 0 * (terms n).dropLast.getLastD 0)}
  have hkS : k ∈ S := ⟨hk, fun hmem => hnever ⟨n, hmem⟩, hadm⟩
  have hnext : next (terms n) ∈ S := Nat.sInf_mem ⟨k, hkS⟩
  have hle : next (terms n) ≤ k := Nat.sInf_le hkS
  have hseen : next (terms n) ∈ terms (n + 1) := by
    change next (terms n) ∈ terms n ++ [next (terms n)]
    exact List.mem_append.mpr (Or.inr (by simp))
  exact hnext.2.1 (fairness_prefix_mem hn
    (hN (next (terms n)) (by omega) ⟨n + 1, hseen⟩))

lemma all_powers_of_cofinally_fibbinary {u : ℕ} (hu : 0 < u)
    (hrec : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      IsFibbinary (u * (terms n).getLastD 0 * (terms n).dropLast.getLastD 0))
    (j : ℕ) : ∃ m : ℕ, 2 ^ j * u ∈ terms m := by
  apply occurs_of_cofinally_fibbinary (k := 2 ^ j * u) (by positivity)
  intro B
  obtain ⟨m, hm, ha⟩ := hrec B
  refine ⟨m, hm, ?_⟩
  simpa only [Nat.mul_assoc] using (fibbinary_pow_two_mul j _ ha)

/-! ## Section 3: Period-3 mod-4 law and sharp doubling upper bounds -/

/-- Every odd fibbinary number is congruent to `1 (mod 4)`. -/
lemma odd_fibbinary_mod_four {x : ℕ} (hx : Odd x) (hf : IsFibbinary x) : x % 4 = 1 := by
  have hb0 : x.testBit 0 = true := by
    rw [Nat.testBit_zero]
    obtain ⟨r, hr⟩ := hx
    simp; omega
  have hbit := congrArg (fun z : ℕ => z.testBit 0) hf
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, hb0] at hbit
  simp only [Bool.true_and] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  simp only [decide_eq_false_iff_not] at hbit
  obtain ⟨r, hr⟩ := hx
  omega

/-- Exact period-3 residue pattern modulo 4: from `n = 2` onward, `oddPart (a n) % 4`
repeats `1, 3, 3`. -/
theorem oddPart_a_mod_four {n : ℕ} (hn : 2 ≤ n) :
    oddPart (a n) % 4 = if n % 3 = 2 then 1 else 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst h2; rw [a_two, show (2 : ℕ) = 2 * 1 by decide, oddPart_two_mul,
        oddPart_of_odd (by decide : Odd 1)]; decide
    by_cases h3 : n = 3
    · subst h3; rw [a_three, oddPart_of_odd (by decide : Odd 3)]; decide
    have hn4 : 4 ≤ n := by omega
    have ht : IsFibbinary (a n * a (n - 1) * a (n - 2)) := by
      have := triple_fibbinary (n := n - 3) (by omega)
      simpa only [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
        show n - 3 + 1 = n - 2 by omega] using this
    have hp0 := a_pos (n := n) (by omega)
    have hp1 := a_pos (n := n - 1) (by omega)
    have hp2 := a_pos (n := n - 2) (by omega)
    rw [fibbinary_triple_oddPart_iff hp0 hp1 hp2] at ht
    have ho0 := oddPart_odd hp0
    have ho1 := oddPart_odd hp1
    have ho2 := oddPart_odd hp2
    have hprod1 : (oddPart (a n) * oddPart (a (n - 1)) * oddPart (a (n - 2))) % 4 = 1 :=
      odd_fibbinary_mod_four ((ho0.mul ho1).mul ho2) ht
    have hpm : (oddPart (a n) % 4 * (oddPart (a (n - 1)) % 4) *
        (oddPart (a (n - 2)) % 4)) % 4 = 1 := by
      calc (oddPart (a n) % 4 * (oddPart (a (n - 1)) % 4) *
              (oddPart (a (n - 2)) % 4)) % 4
          = ((oddPart (a n) * oddPart (a (n - 1))) % 4 * (oddPart (a (n - 2)) % 4)) % 4 := by
              rw [Nat.mul_mod (oddPart (a n)) (oddPart (a (n - 1))) 4, Nat.mod_mul_mod]
        _ = (oddPart (a n) * oddPart (a (n - 1)) * oddPart (a (n - 2))) % 4 := by
              rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
        _ = 1 := hprod1
    have h1 := ih (n - 1) (by omega) (by omega)
    have h2' := ih (n - 2) (by omega) (by omega)
    rw [h1, h2'] at hpm
    obtain ⟨r, hr⟩ := ho0
    have hr3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr3 with hm | hm | hm
    · simp only [hm, if_neg (by omega : ¬ 0 = 2),
        if_pos (by omega : (n - 1) % 3 = 2),
        if_neg (by omega : ¬ (n - 2) % 3 = 2)] at hpm ⊢; omega
    · simp only [hm, if_neg (by omega : ¬ 1 = 2),
        if_neg (by omega : ¬ (n - 1) % 3 = 2),
        if_pos (by omega : (n - 2) % 3 = 2)] at hpm ⊢; omega
    · simp only [hm, if_neg (by omega : ¬ (n - 1) % 3 = 2),
        if_neg (by omega : ¬ (n - 2) % 3 = 2), ↓reduceIte] at hpm ⊢; omega

/-- For `n ≥ 2` with `n % 3 = 2`, the term `2 * a n` is eligible and unused at step `n + 3`. -/
theorem sharp_step_bound_two {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    a (n + 3) ≤ 2 * a n := by
  have hnext : a (n + 3) = next (terms (n - 1)) := by
    rw [a_eq_next (by omega), show n + 3 - 4 = n - 1 by omega]
  have hfib : IsFibbinary ((2 * a n) * (terms (n - 1)).getLastD 0 *
      (terms (n - 1)).dropLast.getLastD 0) := by
    rw [terms_getLastD, terms_dropLast_getLastD,
      show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega]
    have ht' := triple_fibbinary (n := n - 1) (by omega)
    rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega,
      show n - 1 + 1 = n by omega] at ht'
    have heq : 2 * a n * a (n + 2) * a (n + 1) = 2 * (a (n + 2) * a (n + 1) * a n) := by ring
    rw [heq]
    exact fibbinary_double ht'
  have hnot : 2 * a n ∉ terms (n - 1) := by
    intro hmem
    obtain ⟨j, hj1, hjn, hjv⟩ := mem_terms_iff_exists_a.mp hmem
    by_cases hle : j ≤ n
    · exact pow_two_mul_a_not_mem_prev hn (e := 1) (by decide) j hj1 hle (by simpa using hjv)
    · have hcase : j = n + 1 ∨ j = n + 2 := by omega
      have hmn := oddPart_a_mod_four hn
      rw [if_pos hmod] at hmn
      have hmj : oddPart (a j) % 4 = 1 := by
        rw [hjv, oddPart_two_mul, hmn]
      have hmj' := oddPart_a_mod_four (n := j) (by omega)
      rcases hcase with rfl | rfl
      · rw [if_neg (by omega)] at hmj'; omega
      · rw [if_neg (by omega)] at hmj'; omega
  rw [hnext]
  exact Nat.sInf_le ⟨by have := a_pos (n := n) (by omega); omega, hnot, hfib⟩

/-- For every `n ≥ 2`, at least one of `2 * a n` and `4 * a n` is unused and eligible
at step `n + 3`, giving `a (n + 3) ≤ 4 * a n`. -/
theorem sharp_step_bound_four {n : ℕ} (hn : 2 ≤ n) : a (n + 3) ≤ 4 * a n := by
  by_cases hmod : n % 3 = 2
  · have := sharp_step_bound_two hn hmod; omega
  have hnext : a (n + 3) = next (terms (n - 1)) := by
    rw [a_eq_next (by omega), show n + 3 - 4 = n - 1 by omega]
  have ht' := triple_fibbinary (n := n - 1) (by omega)
  rw [show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega,
    show n - 1 + 1 = n by omega] at ht'
  have hfib : ∀ e : ℕ, IsFibbinary ((2 ^ e * a n) * (terms (n - 1)).getLastD 0 *
      (terms (n - 1)).dropLast.getLastD 0) := by
    intro e
    rw [terms_getLastD, terms_dropLast_getLastD,
      show n - 1 + 3 = n + 2 by omega, show n - 1 + 2 = n + 1 by omega]
    have heq : 2 ^ e * a n * a (n + 2) * a (n + 1) =
        2 ^ e * (a (n + 2) * a (n + 1) * a n) := by ring
    rw [heq]
    exact fibbinary_pow_two_mul e _ ht'
  have hnot_one : ∀ e : ℕ, 1 ≤ e → 2 ^ e * a n ∉ terms (n - 1) → a (n + 3) ≤ 2 ^ e * a n := by
    intro e he hnm
    rw [hnext]
    exact Nat.sInf_le ⟨by have := a_pos (n := n) (by omega); positivity, hnm, hfib e⟩
  by_cases h1 : 2 ^ 1 * a n ∈ terms (n - 1)
  · by_cases h2 : 2 ^ 2 * a n ∈ terms (n - 1)
    · obtain ⟨j1, hj1_1, hj1_le, hj1_v⟩ := mem_terms_iff_exists_a.mp h1
      obtain ⟨j2, hj2_1, hj2_le, hj2_v⟩ := mem_terms_iff_exists_a.mp h2
      have hgt1 : n < j1 := by
        by_contra h; exact pow_two_mul_a_not_mem_prev hn (e := 1) (by decide) j1 hj1_1 (by omega) hj1_v
      have hgt2 : n < j2 := by
        by_contra h; exact pow_two_mul_a_not_mem_prev hn (e := 2) (by decide) j2 hj2_1 (by omega) hj2_v
      have hne12 : j1 ≠ j2 := by
        intro heq; subst heq
        have := hj1_v.symm.trans hj2_v
        have := a_pos (n := n) (by omega)
        omega
      have hpair : (j1 = n + 1 ∧ j2 = n + 2) ∨ (j1 = n + 2 ∧ j2 = n + 1) := by omega
      have hmn := oddPart_a_mod_four hn
      rw [if_neg hmod] at hmn
      have hm1 : oddPart (a j1) % 4 = 3 := by rw [hj1_v, oddPart_pow_two_mul, hmn]
      have hm2 : oddPart (a j2) % 4 = 3 := by rw [hj2_v, oddPart_pow_two_mul, hmn]
      have hm1' := oddPart_a_mod_four (n := j1) (by omega)
      have hm2' := oddPart_a_mod_four (n := j2) (by omega)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hmod' : (n + 1) % 3 = 2 ∨ (n + 2) % 3 = 2 := by omega
        rcases hmod' with hm | hm
        · rw [if_pos hm] at hm1'; omega
        · rw [if_pos hm] at hm2'; omega
      · have hmod' : (n + 2) % 3 = 2 ∨ (n + 1) % 3 = 2 := by omega
        rcases hmod' with hm | hm
        · rw [if_pos hm] at hm1'; omega
        · rw [if_pos hm] at hm2'; omega
    · simpa using hnot_one 2 (by decide) h2
  · have := hnot_one 1 (by decide) h1; norm_num at this; omega

/-! ## Section 4: Infinitely many odd terms congruent to `3 (mod 4)` -/

private lemma repunit_mul_eq (m : ℕ) : 3 * (∑ i ∈ Finset.range m, 4 ^ i) + 1 = 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- For any positive odd `d`, taking `h = φ(3d)` produces an infinite strictly increasing
family of positive odd numbers `k j = (4^(h*j) - 1) / (3d)` with `k j ≡ d (mod 4)` and
`IsFibbinary (k j * d)`. -/
private lemma repunit_family {d : ℕ} (hd_odd : Odd d) (hd_pos : 0 < d) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j : ℕ, 1 ≤ j →
      0 < k j ∧ Odd (k j) ∧ k j % 4 = d % 4 ∧ IsFibbinary (k j * d) := by
  let h := Nat.totient (3 * d)
  have hcop : Nat.Coprime 4 (3 * d) := by
    have h2 : Nat.Coprime 2 (3 * d) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨r, hr⟩ := hd_odd; omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
  have hh_pos : 0 < h := Nat.totient_pos.mpr (by omega)
  have hpow1 : 4 ^ h ≡ 1 [MOD 3 * d] := Nat.ModEq.pow_totient hcop
  have hdvd : ∀ j : ℕ, 3 * d ∣ 4 ^ (h * j) - 1 := by
    intro j
    have hp : 4 ^ (h * j) ≡ 1 [MOD 3 * d] := by
      rw [pow_mul]
      simpa only [one_pow] using hpow1.pow j
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hp.symm
  let k : ℕ → ℕ := fun j => (4 ^ (h * j) - 1) / (3 * d)
  have hmul : ∀ j : ℕ, k j * d = ∑ i ∈ Finset.range (h * j), 4 ^ i := by
    intro j
    have h1 : 3 * (k j * d) = 3 * d * k j := by ring
    have h2 : 3 * d * k j = 4 ^ (h * j) - 1 := Nat.mul_div_cancel' (hdvd j)
    have h3 := repunit_mul_eq (h * j)
    have h4 : 1 ≤ 4 ^ (h * j) := Nat.one_le_pow _ _ (by decide)
    omega
  refine ⟨k, ?_, ?_⟩
  · intro i j hij
    have h1 : 4 ^ (h * i) < 4 ^ (h * j) :=
      Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.mul_lt_mul_of_pos_left hij hh_pos)
    have he1 := Nat.mul_div_cancel' (hdvd i)
    have he2 := Nat.mul_div_cancel' (hdvd j)
    have hpos1 : 1 ≤ 4 ^ (h * i) := Nat.one_le_pow _ _ (by decide)
    have hlt : 3 * d * k i < 3 * d * k j := by
      dsimp only [k] at *
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro j hj
    have hmj := hmul j
    have hhj : 1 ≤ h * j := Nat.mul_pos hh_pos hj
    have hrep_pos : 0 < ∑ i ∈ Finset.range (h * j), 4 ^ i := by
      have := repunit_mul_eq (h * j)
      have := Nat.pow_le_pow_right (by decide : 0 < 4) hhj
      omega
    have hk_pos : 0 < k j := by
      by_contra h0
      have : k j = 0 := by omega
      rw [this, zero_mul] at hmj
      omega
    have hfib : IsFibbinary (k j * d) := by
      rw [hmj]
      exact subset_sum_four_fibbinary _
    have hrep_mod4 : (∑ i ∈ Finset.range (h * j), 4 ^ i) % 4 = 1 := by
      have hsplit : h * j = (h * j - 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ']
      simp only [pow_zero]
      have hd4 : 4 ∣ ∑ i ∈ Finset.range (h * j - 1), 4 ^ (i + 1) :=
        Finset.dvd_sum (fun i _ => by rw [pow_succ]; exact dvd_mul_left 4 _)
      omega
    have hkd_mod4 : (k j * d) % 4 = 1 := by rwa [hmj]
    have hkm : (k j % 4 * (d % 4)) % 4 = 1 := by rwa [← Nat.mul_mod]
    obtain ⟨r, hr⟩ := hd_odd
    have hdm : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hk_mod4 : k j % 4 = d % 4 := by
      rcases hdm with hdm | hdm <;> (rw [hdm] at hkm; omega)
    have hk_odd : Odd (k j) := by
      rw [Nat.odd_iff]; omega
    exact ⟨hk_pos, hk_odd, hk_mod4, hfib⟩

/-- Infinitely many actual odd terms congruent to `3 (mod 4)` appear in A266191. -/
theorem infinitely_many_odd_three_mod_four :
    ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ Odd (a n) ∧ a n % 4 = 3 ∧ B < a n := by
  intro B
  by_contra hnone
  push Not at hnone
  have hbound3 : ∀ n : ℕ, 1 ≤ n → oddPart (a n) % 4 = 3 → oddPart (a n) ≤ B := by
    intro n hn hm3
    have hmem : a n ∈ terms (n - 1) :=
      mem_terms_iff_exists_a.mpr ⟨n, hn, by omega, rfl⟩
    obtain ⟨e, he⟩ := eq_pow_two_mul_oddPart (a_pos hn)
    rw [he] at hmem
    have hdrop := drop_twos (n - 1) (oddPart (a n)) e (oddPart_pos (a_pos hn)) hmem
    obtain ⟨i, hi1, _, hiv⟩ := mem_terms_iff_exists_a.mp hdrop
    have hodd_i : Odd (a i) := by rw [hiv]; exact oddPart_odd (a_pos hn)
    have hmod_i : a i % 4 = 3 := by rw [hiv]; exact hm3
    rw [← hiv]
    exact hnone i hi1 hodd_i hmod_i
  let p : ℕ → Fin (B + 1) × Fin (B + 1) := fun t =>
    (⟨oddPart (a (3 * t + 3)), Nat.lt_succ_of_le (hbound3 (3 * t + 3) (by omega) (by
        rw [oddPart_a_mod_four (by omega), if_neg (by omega)]))⟩,
     ⟨oddPart (a (3 * t + 4)), Nat.lt_succ_of_le (hbound3 (3 * t + 4) (by omega) (by
        rw [oddPart_a_mod_four (by omega), if_neg (by omega)]))⟩)
  obtain ⟨⟨fx, fy⟩, hinf_p⟩ := Finite.exists_infinite_fiber p
  let x := fx.val
  let y := fy.val
  have hpair_inf : ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧
      oddPart (a (3 * t + 3)) = x ∧ oddPart (a (3 * t + 4)) = y := by
    intro M
    have hs : (p ⁻¹' {(fx, fy)}).Infinite := Set.infinite_coe_iff.mp hinf_p
    obtain ⟨t, ht_mem, ht_gt⟩ := Set.infinite_iff_exists_gt.mp hs M
    have hpt : p t = (fx, fy) := ht_mem
    refine ⟨t, by omega, ?_, ?_⟩
    · exact congrArg (fun z : Fin (B + 1) × Fin (B + 1) => z.1.val) hpt
    · exact congrArg (fun z : Fin (B + 1) × Fin (B + 1) => z.2.val) hpt
  obtain ⟨t0, _, hx0, hy0⟩ := hpair_inf 0
  have hx_odd : Odd x := by rw [← hx0]; exact oddPart_odd (a_pos (by omega))
  have hy_odd : Odd y := by rw [← hy0]; exact oddPart_odd (a_pos (by omega))
  have hx_pos : 0 < x := by rw [← hx0]; exact oddPart_pos (a_pos (by omega))
  have hy_pos : 0 < y := by rw [← hy0]; exact oddPart_pos (a_pos (by omega))
  have hx_mod3 : x % 4 = 3 := by
    rw [← hx0, oddPart_a_mod_four (by omega), if_neg (by omega)]
  have hy_mod3 : y % 4 = 3 := by
    rw [← hy0, oddPart_a_mod_four (by omega), if_neg (by omega)]
  have hd_odd : Odd (x * y) := hx_odd.mul hy_odd
  have hd_pos : 0 < x * y := Nat.mul_pos hx_pos hy_pos
  obtain ⟨kfam, _, hkfam⟩ := repunit_family hd_odd hd_pos
  let k1 := kfam 1
  obtain ⟨hk1_pos, hk1_odd, hk1_mod, hk1_fib⟩ := hkfam 1 le_rfl
  have hk1_mod1 : k1 % 4 = 1 := by
    rw [hk1_mod]
    have : (x * y) % 4 = (x % 4 * (y % 4)) % 4 := Nat.mul_mod x y 4
    rw [this, hx_mod3, hy_mod3]
  have hk1_all : ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2 ^ e * k1 := by
    intro e
    have hmem : ∃ m : ℕ, 2 ^ e * k1 ∈ terms m := by
      apply all_powers_of_cofinally_fibbinary hk1_pos
      intro M
      obtain ⟨t, htM, htx, hty⟩ := hpair_inf M
      refine ⟨3 * t + 1, by omega, ?_⟩
      rw [terms_getLastD, terms_dropLast_getLastD,
        show 3 * t + 1 + 3 = 3 * t + 4 by omega, show 3 * t + 1 + 2 = 3 * t + 3 by omega]
      rw [fibbinary_triple_oddPart_iff hk1_pos (a_pos (by omega)) (a_pos (by omega)),
        oddPart_of_odd hk1_odd, hty, htx]
      rwa [show k1 * y * x = k1 * (x * y) by ring]
    obtain ⟨m, hm⟩ := hmem
    exact index_of_mem hm
  choose pos hpos1 hpos_eq using hk1_all
  have hpos_inj : Function.Injective pos := by
    intro e1 e2 heq
    have hv : 2 ^ e1 * k1 = 2 ^ e2 * k1 := by rw [← hpos_eq e1, ← hpos_eq e2, heq]
    have hp : 2 ^ e1 = 2 ^ e2 := Nat.eq_of_mul_eq_mul_right hk1_pos hv
    exact Nat.pow_right_injective (by decide : 1 < 2) hp
  have hpos_ge2 : ∀ e : ℕ, 2 ≤ pos (e + 1) := by
    intro e
    have h1 := hpos1 (e + 1)
    by_contra hlt
    have heq1 : pos (e + 1) = 1 := by omega
    have hv := hpos_eq (e + 1)
    rw [heq1, a_one] at hv
    have h2 : 2 ≤ 2 ^ (e + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos e)
    nlinarith
  have hpos_mod2 : ∀ e : ℕ, pos (e + 1) % 3 = 2 := by
    intro e
    have ho : oddPart (a (pos (e + 1))) = k1 := by
      rw [hpos_eq (e + 1), oddPart_pow_two_mul, oddPart_of_odd hk1_odd]
    have hm := oddPart_a_mod_four (n := pos (e + 1)) (hpos_ge2 e)
    rw [ho, hk1_mod1] at hm
    by_contra hne
    rw [if_neg hne] at hm
    omega
  let q : ℕ → Fin (B + 1) := fun e =>
    ⟨oddPart (a (pos (e + 1) + 1)), Nat.lt_succ_of_le (hbound3 (pos (e + 1) + 1)
      (by have := hpos_ge2 e; omega)
      (by
        rw [oddPart_a_mod_four (by have := hpos_ge2 e; omega),
          if_neg (by have := hpos_mod2 e; omega)]))⟩
  obtain ⟨fy', hinf_q⟩ := Finite.exists_infinite_fiber q
  let y' := fy'.val
  have hmix_inf : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      oddPart (a (m + 2)) = k1 ∧ oddPart (a (m + 3)) = y' := by
    intro M
    have hpos_inf : (Set.image (fun e => pos (e + 1)) (q ⁻¹' {fy'})).Infinite :=
      (Set.infinite_coe_iff.mp hinf_q).image (fun e1 _ e2 _ heq => by
        have := hpos_inj heq; omega)
    obtain ⟨idx, hidx_mem, hidx_gt⟩ := Set.infinite_iff_exists_gt.mp hpos_inf (M + 2)
    rcases hidx_mem with ⟨e, he_fib, rfl⟩
    have hidx_gt' : M + 2 < pos (e + 1) := hidx_gt
    refine ⟨pos (e + 1) - 2, by omega, ?_, ?_⟩
    · rw [show pos (e + 1) - 2 + 2 = pos (e + 1) by have := hpos_ge2 e; omega,
        hpos_eq (e + 1), oddPart_pow_two_mul, oddPart_of_odd hk1_odd]
    · rw [show pos (e + 1) - 2 + 3 = pos (e + 1) + 1 by have := hpos_ge2 e; omega]
      exact congrArg Fin.val he_fib
  obtain ⟨m0, _, hxm0, hym0⟩ := hmix_inf 0
  have hy'_odd : Odd y' := by rw [← hym0]; exact oddPart_odd (a_pos (by omega))
  have hy'_pos : 0 < y' := by rw [← hym0]; exact oddPart_pos (a_pos (by omega))
  have hy'_mod3 : y' % 4 = 3 := by
    rw [← hym0, oddPart_a_mod_four (by omega), if_neg (by
      have h1 : oddPart (a (m0 + 2)) % 4 = 1 := by rw [hxm0, hk1_mod1]
      have h2 := oddPart_a_mod_four (n := m0 + 2) (by omega)
      rw [h1] at h2
      have hmod2 : (m0 + 2) % 3 = 2 := by
        by_contra hne; rw [if_neg hne] at h2; omega
      omega)]
  have hd'_odd : Odd (k1 * y') := hk1_odd.mul hy'_odd
  have hd'_pos : 0 < k1 * y' := Nat.mul_pos hk1_pos hy'_pos
  obtain ⟨kfam', hk'_strict, hkfam'⟩ := repunit_family hd'_odd hd'_pos
  let target := kfam' (B + 1)
  obtain ⟨ht_pos, ht_odd, ht_mod, ht_fib⟩ := hkfam' (B + 1) (by omega)
  have ht_mod3 : target % 4 = 3 := by
    rw [ht_mod]
    have : (k1 * y') % 4 = (k1 % 4 * (y' % 4)) % 4 := Nat.mul_mod k1 y' 4
    rw [this, hk1_mod1, hy'_mod3]
  have ht_gt_B : B < target := by
    have hge : ∀ j : ℕ, 1 ≤ j → j ≤ kfam' j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact (hkfam' 1 le_rfl).1
      | succ j hj ih =>
        have hlt : kfam' j < kfam' (j + 1) := hk'_strict (Nat.lt_succ_self j)
        omega
    have := hge (B + 1) (by omega)
    dsimp only [target]; omega
  have ht_occurs : ∃ m : ℕ, target ∈ terms m := by
    apply occurs_of_cofinally_fibbinary ht_pos
    intro M
    obtain ⟨m, hmM, hm2, hm3⟩ := hmix_inf M
    refine ⟨m, hmM, ?_⟩
    rw [terms_getLastD, terms_dropLast_getLastD,
      fibbinary_triple_oddPart_iff ht_pos (a_pos (by omega)) (a_pos (by omega)),
      oddPart_of_odd ht_odd, hm3, hm2]
    rwa [show target * y' * k1 = target * (k1 * y') by ring]
  obtain ⟨m, hm⟩ := ht_occurs
  obtain ⟨i, hi1, hiv⟩ := index_of_mem hm
  have hle_B := hnone i hi1 (by rwa [hiv]) (by rwa [hiv])
  omega

/-! ## Section 5: Uniform base-4 subset-sum theorem and unconditional B3 lower bound -/

/-- Elementary bound `cos (π / 16) ≤ 99 / 100`, obtained from `cos (π / 4) = √2 / 2`
by applying the double-angle formula twice. -/
private lemma cos_pi_div_16_le : Real.cos (Real.pi / 16) ≤ 99 / 100 := by
  have h4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have h4_le : Real.cos (Real.pi / 4) ≤ 72 / 100 := by
    rw [h4]
    have hsq : Real.sqrt 2 ≤ 144 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have h8_nn : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h8_sq : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.cos (Real.pi / 4)) / 2 := by
    have := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at this
    linarith
  have h8_le : Real.cos (Real.pi / 8) ≤ 93 / 100 := by nlinarith
  have h16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h16_sq : Real.cos (Real.pi / 16) ^ 2 = (1 + Real.cos (Real.pi / 8)) / 2 := by
    have := Real.cos_two_mul (Real.pi / 16)
    rw [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] at this
    linarith
  nlinarith

private lemma norm_one_add_exp_I_div_two (θ : ℝ) :
    ‖(1 + Complex.exp (Complex.I * (θ : ℂ))) / 2‖ = |Real.cos (θ / 2)| := by
  have he : 1 + Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * (Real.cos (θ / 2) : ℂ)) := by
    have hcos_eq : (Real.cos (θ / 2) : ℂ) =
        (Complex.exp ((θ / 2 : ℝ) * Complex.I) + Complex.exp (-(θ / 2 : ℝ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
    rw [hcos_eq, show Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (2 * ((Complex.exp ((θ / 2 : ℝ) * Complex.I) +
          Complex.exp (-(θ / 2 : ℝ) * Complex.I)) / 2)) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp ((θ / 2 : ℝ) * Complex.I) +
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (-(θ / 2 : ℝ) * Complex.I) by ring]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.I * ((θ / 2 : ℝ) : ℂ) + (θ / 2 : ℝ) * Complex.I =
        Complex.I * (θ : ℂ) := by push_cast; ring
    have h2 : Complex.I * ((θ / 2 : ℝ) : ℂ) + -(θ / 2 : ℝ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero, add_comm]
  rw [he]
  have h2 : (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * (Real.cos (θ / 2) : ℂ))) / 2 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) := by ring
  rw [h2, norm_mul, show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_cos_pi_div_add_nat (k : ℕ) (y : ℝ) :
    |Real.cos (Real.pi * ((k : ℝ) + y))| = |Real.cos (Real.pi * y)| := by
  have heq : Real.pi * ((k : ℝ) + y) = Real.pi * y + k * Real.pi := by ring
  rw [heq, Real.cos_add_nat_mul_pi]
  simp [abs_mul]

private def b4Word (d L ξ : ℕ) (j : Fin L) : Fin 4 :=
  ⟨((ξ * 4 ^ (j.val + 1)) / d) % 4, Nat.mod_lt _ (by decide)⟩

private def b4Active (L : ℕ) (w : Fin L → Fin 4) (j : Fin (L - 1)) : Prop :=
  w ⟨j.val, by omega⟩ = 1 ∨ w ⟨j.val, by omega⟩ = 2 ∨
    w ⟨j.val, by omega⟩ ≠ w ⟨j.val + 1, by omega⟩

private noncomputable def b4ActCnt (L : ℕ) (w : Fin L → Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter (b4Active L w)).card

private lemma b4Word_eq_rem (d L ξ : ℕ) (hd : 0 < d) (j : Fin L) :
    (b4Word d L ξ j).val = (4 * ((ξ * 4 ^ j.val) % d)) / d := by
  dsimp only [b4Word]
  have hdiv : ξ * 4 ^ j.val = d * ((ξ * 4 ^ j.val) / d) + (ξ * 4 ^ j.val) % d :=
    (Nat.div_add_mod _ _).symm
  have hmul : ξ * 4 ^ (j.val + 1) =
      d * (4 * ((ξ * 4 ^ j.val) / d)) + 4 * ((ξ * 4 ^ j.val) % d) := by
    rw [pow_succ]; linarith
  rw [hmul, Nat.mul_add_div hd]
  rw [show 4 * ((ξ * 4 ^ j.val) / d) + (4 * ((ξ * 4 ^ j.val) % d)) / d =
      (4 * ((ξ * 4 ^ j.val) % d)) / d + 4 * ((ξ * 4 ^ j.val) / d) by ring,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    have := Nat.mod_lt (ξ * 4 ^ j.val) hd; omega))

private lemma b4Word_val_sum (d L ξ : ℕ) (hd : 0 < d) (hξ : ξ < d) :
    ∑ j : Fin L, (b4Word d L ξ j).val * 4 ^ (L - 1 - j.val) = (ξ * 4 ^ L) / d := by
  induction L with
  | zero =>
    simp [Nat.div_eq_of_lt hξ]
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ i : Fin L, (b4Word d (L + 1) ξ i.castSucc).val *
        4 ^ (L + 1 - 1 - i.castSucc.val) =
        4 * ∑ i : Fin L, (b4Word d L ξ i).val * 4 ^ (L - 1 - i.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hw : (b4Word d (L + 1) ξ i.castSucc).val = (b4Word d L ξ i).val := rfl
      rw [hw]
      have he : L + 1 - 1 - i.castSucc.val = (L - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [he, pow_succ]; ring
    rw [hfirst, ih]
    have hlast_pow : L + 1 - 1 - (Fin.last L).val = 0 := by simp [Fin.last]
    rw [hlast_pow, pow_zero, mul_one]
    dsimp only [b4Word]
    simp only [Fin.val_last]
    have hq_eq : (ξ * 4 ^ (L + 1)) / d = 4 * ((ξ * 4 ^ L) / d) +
        (4 * ((ξ * 4 ^ L) % d)) / d := by
      have hdiv := (Nat.div_add_mod (ξ * 4 ^ L) d).symm
      have hmul : ξ * 4 ^ (L + 1) =
          d * (4 * ((ξ * 4 ^ L) / d)) + 4 * ((ξ * 4 ^ L) % d) := by
        rw [pow_succ]; linarith
      rw [hmul, Nat.mul_add_div hd]
    have hlt4 : (4 * ((ξ * 4 ^ L) % d)) / d < 4 :=
      Nat.div_lt_of_lt_mul (by
        have := Nat.mod_lt (ξ * 4 ^ L) hd; omega)
    rw [hq_eq]
    have hmod : (4 * ((ξ * 4 ^ L) / d) + (4 * ((ξ * 4 ^ L) % d)) / d) % 4 =
        (4 * ((ξ * 4 ^ L) % d)) / d := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt4]
    rw [hmod, add_comm]

private lemma b4Word_inj {d L : ℕ} (hd : 0 < d) (hL : d < 4 ^ L) :
    Set.InjOn (b4Word d L) (Finset.Ico 1 d : Set ℕ) := by
  intro x hx y hy heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
  have hsx := b4Word_val_sum d L x hd hx.2
  have hsy := b4Word_val_sum d L y hd hy.2
  rw [heq] at hsx
  have hq : (x * 4 ^ L) / d = (y * 4 ^ L) / d := hsx.symm.trans hsy
  have hx1 := Nat.div_add_mod (x * 4 ^ L) d
  have hx2 := Nat.mod_lt (x * 4 ^ L) hd
  have hy1 := Nat.div_add_mod (y * 4 ^ L) d
  have hy2 := Nat.mod_lt (y * 4 ^ L) hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hstep : (x + 1) * 4 ^ L ≤ y * 4 ^ L := Nat.mul_le_mul_right _ h
    have hstep2 : x * 4 ^ L + 4 ^ L ≤ y * 4 ^ L := by linarith
    have hle1 : d * (x * 4 ^ L / d) ≤ x * 4 ^ L := by omega
    have hstep3 : d * (x * 4 ^ L / d) + d ≤ d * (y * 4 ^ L / d) + y * 4 ^ L % d := by omega
    rw [hq] at hstep3; omega
  · have hstep : (y + 1) * 4 ^ L ≤ x * 4 ^ L := Nat.mul_le_mul_right _ h
    have hstep2 : y * 4 ^ L + 4 ^ L ≤ x * 4 ^ L := by linarith
    have hle1 : d * (y * 4 ^ L / d) ≤ y * 4 ^ L := by omega
    have hstep3 : d * (y * 4 ^ L / d) + d ≤ d * (x * 4 ^ L / d) + x * 4 ^ L % d := by omega
    rw [hq] at hstep3; omega

private lemma b4Word_ne_const_zero {d L ξ : ℕ} (hd : 0 < d) (hL : d < 4 ^ L)
    (hx1 : 1 ≤ ξ) (hx2 : ξ < d) : b4Word d L ξ ≠ (fun _ => 0) := by
  intro heq
  have hs := b4Word_val_sum d L ξ hd hx2
  rw [heq] at hs
  simp only [Fin.val_zero, zero_mul, Finset.sum_const_zero] at hs
  have hpos : 0 < (ξ * 4 ^ L) / d :=
    Nat.div_pos (by nlinarith) hd
  omega

private lemma b4Word_ne_const_three {d L ξ : ℕ} (hd : 0 < d) (hL : d < 4 ^ L)
    (hx2 : ξ < d) : b4Word d L ξ ≠ (fun _ => 3) := by
  intro heq
  have hs := b4Word_val_sum d L ξ hd hx2
  rw [heq] at hs
  have hsum3 : ∑ j : Fin L, (3 : Fin 4).val * 4 ^ (L - 1 - j.val) = 4 ^ L - 1 := by
    have hbij : ∑ j : Fin L, 4 ^ (L - 1 - j.val) = ∑ i ∈ Finset.range L, 4 ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) (fun i _ => by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1; omega)
    have h3 : ∑ j : Fin L, (3 : Fin 4).val * 4 ^ (L - 1 - j.val) =
        3 * ∑ j : Fin L, 4 ^ (L - 1 - j.val) := by
      rw [Finset.mul_sum]; rfl
    rw [h3, hbij]
    have := repunit_mul_eq L
    omega
  rw [hsum3] at hs
  have hdiv : (4 ^ L - 1) * d ≤ ξ * 4 ^ L := by
    rw [hs]; exact Nat.div_mul_le_self _ _
  have h1 : 1 ≤ 4 ^ L := Nat.one_le_pow _ _ (by decide)
  have hmul : (4 ^ L - 1) * d + d = 4 ^ L * d := by
    calc (4 ^ L - 1) * d + d = ((4 ^ L - 1) + 1) * d := by ring
      _ = 4 ^ L * d := by rw [Nat.sub_add_cancel h1]
  have hlt : ξ * 4 ^ L + 4 ^ L ≤ d * 4 ^ L := by
    calc ξ * 4 ^ L + 4 ^ L = (ξ + 1) * 4 ^ L := by ring
      _ ≤ d * 4 ^ L := Nat.mul_le_mul_right _ hx2
  linarith

private lemma blockProd_le_pow_actCnt {d L ξ : ℕ} (hd : 0 < d) :
    ∏ j ∈ Finset.range L, |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)| ≤
      (99 / 100 : ℝ) ^ b4ActCnt L (b4Word d L ξ) := by
  classical
  have hcos16 := cos_pi_div_16_le
  have hcos16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hstep : ∀ j : Fin (L - 1), b4Active L (b4Word d L ξ) j →
      |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| ≤ 99 / 100 := by
    intro j hact
    let r := (ξ * 4 ^ j.val) % d
    have hr_lt : r < d := Nat.mod_lt _ hd
    have hq_eq : ((ξ * 4 ^ j.val : ℕ) : ℝ) / d =
        (((ξ * 4 ^ j.val) / d : ℕ) : ℝ) + (r : ℝ) / d := by
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hdm : ξ * 4 ^ j.val = d * ((ξ * 4 ^ j.val) / d) + r :=
        (Nat.div_add_mod (ξ * 4 ^ j.val) d).symm
      field_simp [hd_ne]
      exact_mod_cast hdm
    rw [show Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d =
        Real.pi * (((ξ * 4 ^ j.val : ℕ) : ℝ) / d) by ring,
      hq_eq, abs_cos_pi_div_add_nat]
    have hdj : (b4Word d L ξ ⟨j.val, by omega⟩).val = (4 * r) / d :=
      b4Word_eq_rem d L ξ hd ⟨j.val, by omega⟩
    have hdj1 : (b4Word d L ξ ⟨j.val + 1, by omega⟩).val = (4 * ((4 * r) % d)) / d := by
      have he := b4Word_eq_rem d L ξ hd ⟨j.val + 1, by omega⟩
      have hm : (ξ * 4 ^ (j.val + 1)) % d = (4 * r) % d := by
        dsimp only [r]
        rw [pow_succ, show ξ * (4 ^ j.val * 4) = 4 * (ξ * 4 ^ j.val) by ring,
          Nat.mul_mod, Nat.mul_mod 4 ((ξ * 4 ^ j.val) % d), Nat.mod_mod]
      rwa [hm] at he
    have hd_pos_r : (0 : ℝ) < d := by exact_mod_cast hd
    have hbound : Real.pi / 16 ≤ Real.pi * ((r : ℝ) / d) ∧
        Real.pi * ((r : ℝ) / d) ≤ 15 * Real.pi / 16 := by
      have h0 : 4 * r = d * ((4 * r) / d) + (4 * r) % d := (Nat.div_add_mod _ _).symm
      have h0' : 4 * ((4 * r) % d) =
          d * ((4 * ((4 * r) % d)) / d) + (4 * ((4 * r) % d)) % d :=
        (Nat.div_add_mod _ _).symm
      have hmod1 : (4 * r) % d < d := Nat.mod_lt _ hd
      have hmod2 : (4 * ((4 * r) % d)) % d < d := Nat.mod_lt _ hd
      have hd_r : d ≤ 16 * r ∧ 16 * r ≤ 15 * d := by
        rcases hact with h1 | h2 | hne
        · have hv : (4 * r) / d = 1 := by rw [← hdj, h1]; rfl
          rw [hv] at h0; omega
        · have hv : (4 * r) / d = 2 := by rw [← hdj, h2]; rfl
          rw [hv] at h0; omega
        · have hv_ne : (4 * r) / d ≠ (4 * ((4 * r) % d)) / d := by
            intro he; apply hne; apply Fin.ext; rw [hdj, hdj1, he]
          have hv_lt1 : (4 * r) / d < 4 := by
            rw [← hdj]; exact (b4Word d L ξ ⟨j.val, by omega⟩).isLt
          have hv_lt2 : (4 * ((4 * r) % d)) / d < 4 := by
            rw [← hdj1]; exact (b4Word d L ξ ⟨j.val + 1, by omega⟩).isLt
          have hqcases : (4 * r) / d = 0 ∨ (4 * r) / d = 1 ∨ (4 * r) / d = 2 ∨ (4 * r) / d = 3 := by omega
          rcases hqcases with hq0 | hq1 | hq2 | hq3
          · have hq2ge : 1 ≤ (4 * ((4 * r) % d)) / d := by omega
            have hdm : d ≤ 4 * ((4 * r) % d) := by
              have := Nat.mul_le_mul_left d hq2ge; omega
            rw [hq0] at h0; omega
          · rw [hq1] at h0; omega
          · rw [hq2] at h0; omega
          · have hq2le : (4 * ((4 * r) % d)) / d ≤ 2 := by omega
            have hdm : 4 * ((4 * r) % d) ≤ 3 * d := by
              have := Nat.mul_le_mul_left d hq2le; omega
            rw [hq3] at h0; omega
      constructor
      · have : (1 : ℝ) / 16 ≤ (r : ℝ) / d := by
          rw [div_le_div_iff₀ (by norm_num) hd_pos_r]
          exact_mod_cast (by linarith [hd_r.1] : 1 * d ≤ r * 16)
        nlinarith [Real.pi_pos]
      · have : (r : ℝ) / d ≤ 15 / 16 := by
          rw [div_le_div_iff₀ hd_pos_r (by norm_num)]
          exact_mod_cast (by linarith [hd_r.2] : r * 16 ≤ 15 * d)
        nlinarith [Real.pi_pos]
    have hcos_le : |Real.cos (Real.pi * ((r : ℝ) / d))| ≤ Real.cos (Real.pi / 16) := by
      have hsub : Real.pi * ((r : ℝ) / d) ≤ Real.pi - Real.pi / 16 := by linarith [hbound.2]
      by_cases hmid : Real.pi * ((r : ℝ) / d) ≤ Real.pi / 2
      · rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hmid⟩)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos, hbound.1], by linarith [Real.pi_pos]⟩ hbound.1
      · rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos]))]
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hbound.1], by linarith [Real.pi_pos]⟩ hsub
        rw [Real.cos_pi_sub] at hanti
        linarith
    exact hcos_le.trans hcos16
  have hfin : ∏ j ∈ Finset.range L, |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)| =
      ∏ j : Fin L, |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| :=
    (Fin.prod_univ_eq_prod_range
      (fun j => |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)|) L).symm
  rw [hfin]
  have hsub : (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
      (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have h1 : ∏ j : Fin L, |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| ≤
      ∏ j ∈ (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
        (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
        |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| := by
    rw [← Finset.prod_sdiff hsub]
    have hrest_le : ∏ j ∈ Finset.univ \
        (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
          (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
        |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
    have himg_nn : 0 ≤ ∏ j ∈ (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
        (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
        |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| :=
      Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    calc
      (∏ j ∈ Finset.univ \ _, _) * (∏ j ∈ _, _) ≤ 1 * (∏ j ∈ _, _) :=
        mul_le_mul_of_nonneg_right hrest_le himg_nn
      _ = _ := one_mul _
  calc
    ∏ j : Fin L, |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)|
      ≤ ∏ j ∈ (Finset.univ.filter (b4Active L (b4Word d L ξ))).image
          (fun j : Fin (L - 1) => (⟨j.val, by omega⟩ : Fin L)),
          |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| := h1
    _ = ∏ j ∈ Finset.univ.filter (b4Active L (b4Word d L ξ)),
          |Real.cos (Real.pi * ((ξ * 4 ^ j.val : ℕ) : ℝ) / d)| := by
        rw [Finset.prod_image]
        intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    _ ≤ ∏ _j ∈ Finset.univ.filter (b4Active L (b4Word d L ξ)), (99 / 100 : ℝ) := by
        exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j hj =>
          hstep j (Finset.mem_filter.mp hj).2)
    _ = (99 / 100 : ℝ) ^ b4ActCnt L (b4Word d L ξ) := by
        rw [Finset.prod_const]; rfl

private lemma word_weight_sum_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    ∑ w ∈ (Finset.univ.filter (fun w : Fin (n + 1) → Fin 4 =>
        w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt (n + 1) w ≤
      (7 / 2 : ℝ) * ((1 + 4 * x) ^ n - 1) := by
  classical
  let nonconst (m : ℕ) : Finset (Fin (m + 1) → Fin 4) :=
    Finset.univ.filter (fun w => w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))
  have hsnoc_act : ∀ (m : ℕ) (w : Fin (m + 1) → Fin 4) (c : Fin 4),
      b4ActCnt (m + 2) (Fin.snoc w c) = b4ActCnt (m + 1) w +
        if (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c) then 1 else 0 := by
    intro m w c
    unfold b4ActCnt
    have hsplit : (Finset.univ.filter (b4Active (m + 2) (Fin.snoc w c))) =
        (Finset.univ.filter (b4Active (m + 1) w)).image (fun j : Fin m =>
          (⟨j.val, by omega⟩ : Fin (m + 1))) ∪
        (if (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c)
          then {Fin.last m} else ∅) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      by_cases hlast : j = Fin.last m
      · subst hlast
        have hnot_img : ¬ ∃ a : Fin m, b4Active (m + 1) w a ∧
            (⟨a.val, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          rintro ⟨a, _, ha⟩
          have := congrArg Fin.val ha
          simp [Fin.last] at this
          omega
        simp only [hnot_img, false_or]
        have hact_eq : b4Active (m + 2) (Fin.snoc w c) (Fin.last m) ↔
            (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c) := by
          unfold b4Active
          have h1 : Fin.snoc (α := fun _ => Fin 4) w c ⟨(Fin.last m).val, by simp⟩ = w (Fin.last m) := by
            have := Fin.snoc_castSucc (α := fun _ => Fin 4) c w (Fin.last m)
            simpa [Fin.last] using this
          have h2 : Fin.snoc (α := fun _ => Fin 4) w c ⟨(Fin.last m).val + 1, by simp⟩ = c := by
            have := Fin.snoc_last (α := fun _ => Fin 4) c w
            simpa [Fin.last] using this
          rw [h1, h2]
        rw [hact_eq]
        by_cases hcond : w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c
        · simp [hcond]
        · simp [hcond]
      · have hjlt : j.val < m := by
          have := j.isLt
          have : j.val ≠ m := fun h => hlast (Fin.ext h)
          omega
        have hnot_last : j ∉ (if (w (Fin.last m) = 1 ∨ w (Fin.last m) = 2 ∨ w (Fin.last m) ≠ c)
            then ({Fin.last m} : Finset (Fin (m + 1))) else ∅) := by
          split_ifs <;> simp [hlast]
        simp only [hnot_last, or_false]
        constructor
        · intro ha
          refine ⟨⟨j.val, hjlt⟩, ?_, Fin.ext rfl⟩
          unfold b4Active at ha ⊢
          have h1 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val, by omega⟩ = w ⟨j.val, by omega⟩ :=
            Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val, by omega⟩ : Fin (m + 1))
          have h2 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val + 1, by omega⟩ = w ⟨j.val + 1, by omega⟩ :=
            Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val + 1, by omega⟩ : Fin (m + 1))
          rwa [h1, h2] at ha
        · rintro ⟨a, ha, heq⟩
          have hav : a.val = j.val := congrArg Fin.val heq
          unfold b4Active at ha ⊢
          have h1 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val, by omega⟩ = w ⟨a.val, by omega⟩ := by
            have hs : Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc =
                w ⟨j.val, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val, by omega⟩ : Fin (m + 1))
            change Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc = _
            rw [hs]; congr 1; exact Fin.ext hav.symm
          have h2 : Fin.snoc (α := fun _ => Fin 4) w c ⟨j.val + 1, by omega⟩ = w ⟨a.val + 1, by omega⟩ := by
            have hs : Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val + 1, by omega⟩ : Fin (m + 1)).castSucc =
                w ⟨j.val + 1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin 4) c w (⟨j.val + 1, by omega⟩ : Fin (m + 1))
            change Fin.snoc (α := fun _ => Fin 4) w c (⟨j.val + 1, by omega⟩ : Fin (m + 1)).castSucc = _
            rw [hs]; congr 1; exact Fin.ext (show j.val + 1 = a.val + 1 by omega)
          rwa [h1, h2]
    rw [hsplit, Finset.card_union_of_disjoint]
    · have hcimg : ((Finset.univ.filter (b4Active (m + 1) w)).image
          (fun j : Fin m => (⟨j.val, by omega⟩ : Fin (m + 1)))).card =
          (Finset.univ.filter (b4Active (m + 1) w)).card :=
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      rw [hcimg]
      split_ifs <;> simp
    · split_ifs
      · simp only [Finset.disjoint_singleton_right, Finset.mem_image, not_exists, not_and]
        intro a _ ha
        have hv : a.val = m := congrArg Fin.val ha
        exact absurd hv (Nat.ne_of_lt a.isLt)
      · exact Finset.disjoint_empty_right _
  have hrec : ∀ m : ℕ, 1 ≤ m →
      ∑ w ∈ nonconst (m + 1), x ^ b4ActCnt (m + 2) w ≤
        (1 + 4 * x) * (∑ w ∈ nonconst m, x ^ b4ActCnt (m + 1) w) + 6 * x := by
    intro m _
    have hbij : ∑ w ∈ nonconst (m + 1), x ^ b4ActCnt (m + 2) w =
        ∑ p ∈ (Finset.univ : Finset ((Fin (m + 1) → Fin 4) × Fin 4)).filter
          (fun p => Fin.snoc (α := fun _ => Fin 4) p.1 p.2 ≠ (fun _ => 0) ∧
                    Fin.snoc (α := fun _ => Fin 4) p.1 p.2 ≠ (fun _ => 3)),
          x ^ b4ActCnt (m + 2) (Fin.snoc (α := fun _ => Fin 4) p.1 p.2) := by
      refine Finset.sum_nbij (fun w => (Fin.init w, w (Fin.last (m + 1)))) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [Fin.snoc_init_self] using hw
      · intro w1 _ w2 _ h
        have h1 : Fin.init w1 = Fin.init w2 := congrArg Prod.fst h
        have h2 : w1 (Fin.last (m + 1)) = w2 (Fin.last (m + 1)) := congrArg Prod.snd h
        rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, h1, h2]
      · intro p hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_image, nonconst,
          Finset.mem_univ, true_and] at hp ⊢
        refine ⟨Fin.snoc (α := fun _ => Fin 4) p.1 p.2, hp, ?_⟩
        exact Prod.ext (Fin.init_snoc (α := fun _ => Fin 4) p.2 p.1)
          (Fin.snoc_last (α := fun _ => Fin 4) p.2 p.1)
      · intro w _
        simp [Fin.snoc_init_self]
    rw [hbij]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    let snoc4 : (Fin (m + 1) → Fin 4) → Fin 4 → (Fin (m + 2) → Fin 4) :=
      fun w c => Fin.snoc (α := fun _ => Fin 4) w c
    let term : (Fin (m + 1) → Fin 4) → Fin 4 → ℝ := fun w c =>
      if snoc4 w c ≠ (fun _ => 0) ∧ snoc4 w c ≠ (fun _ => 3)
      then x ^ b4ActCnt (m + 2) (snoc4 w c) else 0
    let w0 : Fin (m + 1) → Fin 4 := fun _ => 0
    let w3 : Fin (m + 1) → Fin 4 := fun _ => 3
    have hsplit_w : ∑ w : Fin (m + 1) → Fin 4, ∑ c : Fin 4, term w c =
        (∑ w ∈ nonconst m, ∑ c : Fin 4, term w c) +
        (∑ c : Fin 4, term w0 c) + (∑ c : Fin 4, term w3 c) := by
      have h03 : w0 ≠ w3 := by
        intro h; have := congrFun h 0; exact (by decide : (0 : Fin 4) ≠ 3) this
      have huniv : (Finset.univ : Finset (Fin (m + 1) → Fin 4)) =
          insert w3 (insert w0 (nonconst m)) := by
        ext w; simp only [nonconst, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, w0, w3]; tauto
      rw [huniv, Finset.sum_insert, Finset.sum_insert]
      · ring
      · simp [nonconst, w0]
      · simp [nonconst, w0, w3, h03.symm]
    change ∑ w : Fin (m + 1) → Fin 4, ∑ c : Fin 4, term w c ≤ _
    rw [hsplit_w]
    have hconst_act0 : b4ActCnt (m + 1) w0 = 0 := by simp [b4ActCnt, b4Active, w0]
    have hconst_act3 : b4ActCnt (m + 1) w3 = 0 := by simp [b4ActCnt, b4Active, w3]
    have hterm0 : (∑ c : Fin 4, term w0 c) = 3 * x := by
      rw [Fin.sum_univ_four]
      have hc0 : snoc4 w0 0 = (fun _ => 0) := by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp [snoc4, w0]
      have hc1 : snoc4 w0 1 ≠ (fun _ => 0) ∧ snoc4 w0 1 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc2 : snoc4 w0 2 ≠ (fun _ => 0) ∧ snoc4 w0 2 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc3 : snoc4 w0 3 ≠ (fun _ => 0) ∧ snoc4 w0 3 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h 0
          change snoc4 w0 3 (0 : Fin (m + 1)).castSucc = (3 : Fin 4) at this
          rw [show snoc4 w0 3 (0 : Fin (m + 1)).castSucc = w0 0 from
            Fin.snoc_castSucc (α := fun _ => Fin 4) 3 w0 0] at this
          exact (by decide : (0 : Fin 4) ≠ 3) this
      dsimp only [term]
      rw [if_neg (by tauto), if_pos hc1, if_pos hc2, if_pos hc3]
      simp [snoc4, hsnoc_act, hconst_act0, w0]; ring
    have hterm3 : (∑ c : Fin 4, term w3 c) = 3 * x := by
      rw [Fin.sum_univ_four]
      have hc3 : snoc4 w3 3 = (fun _ => 3) := by
        funext i; refine Fin.lastCases ?_ ?_ i <;> simp [snoc4, w3]
      have hc0 : snoc4 w3 0 ≠ (fun _ => 0) ∧ snoc4 w3 0 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h 0
          change snoc4 w3 0 (0 : Fin (m + 1)).castSucc = (0 : Fin 4) at this
          rw [show snoc4 w3 0 (0 : Fin (m + 1)).castSucc = w3 0 from
            Fin.snoc_castSucc (α := fun _ => Fin 4) 0 w3 0] at this
          exact (by decide : (3 : Fin 4) ≠ 0) this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc1 : snoc4 w3 1 ≠ (fun _ => 0) ∧ snoc4 w3 1 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      have hc2 : snoc4 w3 2 ≠ (fun _ => 0) ∧ snoc4 w3 2 ≠ (fun _ => 3) := by
        constructor <;> intro h
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
        · have := congrFun h (Fin.last (m + 1)); simp [snoc4] at this
      dsimp only [term]
      rw [if_pos hc0, if_pos hc1, if_pos hc2, if_neg (by tauto)]
      simp [snoc4, hsnoc_act, hconst_act3, w3]; ring
    have hmain_le : (∑ w ∈ nonconst m, ∑ c : Fin 4, term w c) ≤
        (1 + 4 * x) * ∑ w ∈ nonconst m, x ^ b4ActCnt (m + 1) w := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      have hle_sum : (∑ c : Fin 4, term w c) ≤ ∑ c : Fin 4, x ^ b4ActCnt (m + 2) (snoc4 w c) :=
        Finset.sum_le_sum (fun c _ => by
          dsimp only [term]; split_ifs
          · exact le_rfl
          · exact pow_nonneg hx _)
      refine hle_sum.trans ?_
      rw [Fin.sum_univ_four]
      simp only [snoc4, hsnoc_act]
      have hpow_nn : 0 ≤ x ^ b4ActCnt (m + 1) w := pow_nonneg hx _
      cases hlast : w (Fin.last m) using Fin.cases with
      | zero => simp [pow_succ]; nlinarith
      | succ d =>
        cases d using Fin.cases with
        | zero => simp [pow_succ]; nlinarith
        | succ d =>
          cases d using Fin.cases with
          | zero => simp [pow_succ]; nlinarith
          | succ d =>
            have hd0 : d = 0 := Fin.ext (by have := d.isLt; omega)
            subst hd0
            simp [pow_succ]; nlinarith
    linarith
  induction n, hn using Nat.le_induction with
  | base =>
    -- n = 1, so L = 2: 14 non-constant words, each with actCnt = 1!
    have hsum : ∑ w ∈ nonconst 1, x ^ b4ActCnt 2 w = 14 * x := by
      have heq_f : ∀ w ∈ nonconst 1, x ^ b4ActCnt 2 w = x := by
        intro w hw
        simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hact1 : b4ActCnt 2 w = 1 := by
          unfold b4ActCnt
          have hcard : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
          have hne : b4Active 2 w 0 := by
            unfold b4Active
            by_contra hcon; push Not at hcon
            have h0 : w 0 = 0 ∨ w 0 = 3 := by
              have h1ne : w 0 ≠ 1 := hcon.1
              have h2ne : w 0 ≠ 2 := hcon.2.1
              have hlt : (w 0).val < 4 := (w 0).isLt
              have hne1 : (w 0).val ≠ 1 := fun e => h1ne (Fin.ext e)
              have hne2 : (w 0).val ≠ 2 := fun e => h2ne (Fin.ext e)
              have hv : (w 0).val = 0 ∨ (w 0).val = 3 := by omega
              rcases hv with hv | hv
              · exact Or.inl (Fin.ext hv)
              · exact Or.inr (Fin.ext hv)
            have h1 : w 0 = w 1 := hcon.2.2
            rcases h0 with h0 | h0
            · apply hw.1; funext i; fin_cases i
              · exact h0
              · exact h1.symm.trans h0
            · apply hw.2; funext i; fin_cases i
              · exact h0
              · exact h1.symm.trans h0
          have : Finset.univ.filter (b4Active 2 w) = Finset.univ := by
            ext i; fin_cases i; simp [hne]
          rw [this, hcard]
        rw [hact1, pow_one]
      rw [Finset.sum_congr rfl heq_f, Finset.sum_const, nsmul_eq_mul]
      have hcard : (nonconst 1).card = 14 := by
        have htot : Fintype.card (Fin 2 → Fin 4) = 16 := by simp
        have h03 : (fun _ : Fin 2 => (0 : Fin 4)) ≠ (fun _ => 3) := by
          intro h; have := congrFun h 0; exact (by decide : (0 : Fin 4) ≠ 3) this
        have hcompl : (Finset.univ : Finset (Fin 2 → Fin 4)) =
            insert (fun _ => 3) (insert (fun _ => 0) (nonconst 1)) := by
          ext w; simp only [nonconst, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and]; tauto
        have hc : (Finset.univ : Finset (Fin 2 → Fin 4)).card = (nonconst 1).card + 2 := by
          rw [hcompl, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
          · simp [nonconst]
          · simp [nonconst, h03.symm]
        simp only [Finset.card_univ, htot] at hc
        omega
      rw [hcard]; norm_num
    change ∑ w ∈ nonconst 1, x ^ b4ActCnt 2 w ≤ _
    rw [hsum]; ring_nf; linarith
  | succ m hm ih =>
    have hstep := hrec m hm
    have hfactor : 0 ≤ 1 + 4 * x := by linarith
    have h1 := mul_le_mul_of_nonneg_left ih hfactor
    have hpow : (1 + 4 * x) * (1 + 4 * x) ^ m = (1 + 4 * x) ^ (m + 1) := by
      rw [pow_succ']
    change ∑ w ∈ nonconst (m + 1), x ^ b4ActCnt (m + 2) w ≤ _
    nlinarith

/-- Explicit `O(log d * log log d)` length for the uniform base-4 subset-sum theorem. -/
private def tBound (d : ℕ) : ℕ :=
  let L := Nat.log 4 d + 2
  L * (70 * (Nat.log 2 L + 1) + 420)

lemma tBound_mono : Monotone tBound := by
  intro a b hab
  dsimp only [tBound]
  have hL : Nat.log 4 a + 2 ≤ Nat.log 4 b + 2 :=
    Nat.add_le_add_right (Nat.log_mono_right hab) 2
  have hlog2 : Nat.log 2 (Nat.log 4 a + 2) ≤ Nat.log 2 (Nat.log 4 b + 2) :=
    Nat.log_mono_right hL
  exact Nat.mul_le_mul hL (by omega)

/-- **Uniform Base-4 Subset-Sum Theorem**: for every odd `d ≥ 3` and every residue `r`,
there is a subset `s ⊆ Finset.range (tBound d)` whose sum of powers of 4 is congruent
to `r` modulo `d`. -/
theorem base_four_subset_sum {d : ℕ} (hd_odd : Odd d) (hd3 : 3 ≤ d) (r : ℕ) :
    ∃ s ∈ (Finset.range (tBound d)).powerset, (∑ j ∈ s, 4 ^ j) % d = r % d := by
  classical
  have hd_pos : 0 < d := by omega
  let L := Nat.log 4 d + 2
  let K := 70 * (Nat.log 2 L + 1) + 420
  have hL_ge2 : 2 ≤ L := by dsimp [L]; omega
  have hd_lt_4L : d < 4 ^ L := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 4) d
    exact this.trans (Nat.pow_lt_pow_right (by decide : 1 < 4) (by dsimp [L]; omega))
  have hK_pos : 0 < K := by dsimp [K]; omega
  have ht_eq : tBound d = K * L := by dsimp [tBound, L, K]; ring
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hζ_d : ζ ^ d = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hd_ne]
    rw [this, Complex.exp_two_pi_mul_I]
  have horth : ∀ a : ℤ, ∑ ξ ∈ Finset.range d, ζ ^ ((ξ : ℤ) * a) =
      if (d : ℤ) ∣ a then (d : ℂ) else 0 := by
    intro a
    by_cases hdiv : (d : ℤ) ∣ a
    · rw [if_pos hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      have h1 : ∀ ξ : ℕ, ζ ^ ((ξ : ℤ) * ((d : ℤ) * q)) = 1 := by
        intro ξ
        rw [show (ξ : ℤ) * ((d : ℤ) * q) = (d : ℤ) * ((ξ : ℤ) * q) by ring,
          zpow_mul, zpow_natCast, hζ_d, one_zpow]
      simp [h1]
    · rw [if_neg hdiv]
      have hne1 : ζ ^ a ≠ 1 := by
        intro heq
        dsimp only [ζ] at heq
        rw [← Complex.exp_int_mul] at heq
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
        have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h1 : (a : ℂ) = (d : ℂ) * (k : ℂ) := by
          field_simp [hd_ne] at hk
          exact_mod_cast hk
        have h2 : a = (d : ℤ) * k := by exact_mod_cast h1
        exact hdiv ⟨k, h2⟩
      have hsum : ∑ ξ ∈ Finset.range d, ζ ^ ((ξ : ℤ) * a) =
          ∑ ξ ∈ Finset.range d, (ζ ^ a) ^ ξ := by
        apply Finset.sum_congr rfl
        intro ξ _
        rw [mul_comm, zpow_mul, zpow_natCast]
      rw [hsum, geom_sum_eq hne1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hζ_d, one_zpow, sub_self, zero_div]
  let cnt : ℂ := ∑ s ∈ (Finset.range (tBound d)).powerset,
    if (∑ j ∈ s, 4 ^ j) % d = r % d then (1 : ℂ) else 0
  have hfourier : (d : ℂ) * cnt = ∑ ξ ∈ Finset.range d,
      ζ ^ (-((ξ : ℤ) * (r : ℤ))) * ∏ j ∈ Finset.range (tBound d), (1 + ζ ^ (ξ * 4 ^ j)) := by
    dsimp only [cnt]
    rw [Finset.mul_sum]
    have hterm : ∀ s : Finset ℕ,
        (d : ℂ) * (if (∑ j ∈ s, 4 ^ j) % d = r % d then (1 : ℂ) else 0) =
        ∑ ξ ∈ Finset.range d, ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
          ζ ^ ((ξ : ℤ) * ((∑ j ∈ s, 4 ^ j : ℕ) : ℤ)) := by
      intro s
      have hiff : (∑ j ∈ s, 4 ^ j) % d = r % d ↔
          (d : ℤ) ∣ (((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) - (r : ℤ)) := by
        constructor
        · intro h
          have hm : ((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] := by exact_mod_cast h
          exact Int.modEq_iff_dvd.mp hm.symm
        · intro h
          have hm : ((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD (d : ℤ)] :=
            (Int.modEq_iff_dvd.mpr h).symm
          exact_mod_cast hm
      have hl : (d : ℂ) * (if (∑ j ∈ s, 4 ^ j) % d = r % d then (1 : ℂ) else 0) =
          if (d : ℤ) ∣ (((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) - (r : ℤ)) then (d : ℂ) else 0 := by
        by_cases h1 : (∑ j ∈ s, 4 ^ j) % d = r % d
        · rw [if_pos h1, if_pos (hiff.mp h1), mul_one]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), mul_zero]
      rw [hl, ← horth (((∑ j ∈ s, 4 ^ j : ℕ) : ℤ) - (r : ℤ))]
      apply Finset.sum_congr rfl
      intro ξ _
      rw [mul_sub, sub_eq_add_neg, zpow_add₀ (Complex.exp_ne_zero _), mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [← Finset.mul_sum]
    congr 1
    rw [show ∏ j ∈ Finset.range (tBound d), (1 + ζ ^ (ξ * 4 ^ j)) =
        ∏ j ∈ Finset.range (tBound d), (ζ ^ (ξ * 4 ^ j) + 1) from
        Finset.prod_congr rfl (fun _ _ => add_comm _ _), Finset.prod_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
    rw [← zpow_natCast]
    congr 1
    have hms : ∑ i ∈ s, ξ * 4 ^ i = ξ * ∑ i ∈ s, 4 ^ i := (Finset.mul_sum s _ ξ).symm
    exact_mod_cast hms.symm
  -- Bound the non-zero Fourier modes by AM-GM across K blocks of length L
  have hnorm_sum : ∑ ξ ∈ Finset.Ico 1 d,
      ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ < 1 := by
    have hmode : ∀ ξ : ℕ, ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ =
        ∏ b ∈ Finset.range K,
          ∏ j ∈ Finset.range L, |Real.cos (Real.pi * (((ξ * 4 ^ (b * L)) * 4 ^ j : ℕ) : ℝ) / d)| := by
      intro ξ
      rw [norm_prod]
      have hfactor : ∀ j : ℕ,
          ‖(1 + ζ ^ (ξ * 4 ^ j)) / 2‖ = |Real.cos (Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d)| := by
        intro j
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : ((ξ * 4 ^ j : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) =
            Complex.I * ((2 * Real.pi * ((ξ * 4 ^ j : ℕ) : ℝ) / d : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, norm_one_add_exp_I_div_two]
        congr 1; congr 1; ring
      simp_rw [hfactor]
      rw [ht_eq]
      clear hfactor
      have hblk : ∀ m : ℕ,
          ∏ x ∈ Finset.range (m * L), |Real.cos (Real.pi * ((ξ * 4 ^ x : ℕ) : ℝ) / d)| =
          ∏ b ∈ Finset.range m,
            ∏ j ∈ Finset.range L, |Real.cos (Real.pi * (((ξ * 4 ^ (b * L)) * 4 ^ j : ℕ) : ℝ) / d)| := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, Finset.prod_range_add, Finset.prod_range_succ (n := m), ih]
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          congr 4
          rw [pow_add]; ring
      exact hblk K
    let f : ℕ → ℝ := fun y =>
      ∏ j ∈ Finset.range L, |Real.cos (Real.pi * ((y * 4 ^ j : ℕ) : ℝ) / d)|
    have hf_nn : ∀ y : ℕ, 0 ≤ f y := fun y => Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hf_mod : ∀ y : ℕ, f (y % d) = f y := by
      intro y
      apply Finset.prod_congr rfl
      intro j _
      have hy := (Nat.div_add_mod y d).symm
      have heq : ((y * 4 ^ j : ℕ) : ℝ) / d =
          (((y / d) * 4 ^ j : ℕ) : ℝ) + (((y % d) * 4 ^ j : ℕ) : ℝ) / d := by
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        field_simp [hd_ne]
        exact_mod_cast (by linarith [congrArg (· * 4 ^ j) hy] :
          y * 4 ^ j = d * (y / d * 4 ^ j) + y % d * 4 ^ j)
      rw [show Real.pi * ((y * 4 ^ j : ℕ) : ℝ) / d =
          Real.pi * (((y * 4 ^ j : ℕ) : ℝ) / d) by ring,
        heq, abs_cos_pi_div_add_nat]
      congr 1; congr 1; ring
    have hamgm : ∀ ξ : ℕ, ∏ b ∈ Finset.range K, f (ξ * 4 ^ (b * L)) ≤
        (1 / (K : ℝ)) * ∑ b ∈ Finset.range K, (f (ξ * 4 ^ (b * L))) ^ K := by
      intro ξ
      have hK_r : (0 : ℝ) < K := by exact_mod_cast hK_pos
      have h := Real.geom_mean_le_arith_mean_weighted (Finset.range K)
        (fun _ => (1 / (K : ℝ))) (fun b => (f (ξ * 4 ^ (b * L))) ^ K)
        (fun _ _ => by positivity)
        (by simp [hK_r.ne'])
        (fun b _ => pow_nonneg (hf_nn _) K)
      have hlhs : ∏ b ∈ Finset.range K, ((f (ξ * 4 ^ (b * L))) ^ K) ^ (1 / (K : ℝ)) =
          ∏ b ∈ Finset.range K, f (ξ * 4 ^ (b * L)) := by
        apply Finset.prod_congr rfl
        intro b _
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn _),
          mul_one_div_cancel hK_r.ne', Real.rpow_one]
      rw [hlhs, ← Finset.mul_sum] at h
      exact h
    have hsum1 : ∑ ξ ∈ Finset.Ico 1 d,
        ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ ≤
        ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K := by
      calc
        ∑ ξ ∈ Finset.Ico 1 d,
            ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖
          = ∑ ξ ∈ Finset.Ico 1 d, ∏ b ∈ Finset.range K, f (ξ * 4 ^ (b * L)) := by
              apply Finset.sum_congr rfl; intro ξ _; exact hmode ξ
        _ ≤ ∑ ξ ∈ Finset.Ico 1 d, (1 / (K : ℝ)) *
              ∑ b ∈ Finset.range K, (f (ξ * 4 ^ (b * L))) ^ K :=
              Finset.sum_le_sum (fun ξ _ => hamgm ξ)
        _ = (1 / (K : ℝ)) * ∑ b ∈ Finset.range K,
              ∑ ξ ∈ Finset.Ico 1 d, (f (ξ * 4 ^ (b * L))) ^ K := by
              rw [← Finset.mul_sum]
              refine congrArg ((1 / (K : ℝ)) * ·) ?_
              exact Finset.sum_comm
        _ = (1 / (K : ℝ)) * ∑ _b ∈ Finset.range K,
              ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K := by
              refine congrArg ((1 / (K : ℝ)) * ·) ?_
              apply Finset.sum_congr rfl
              intro b _
              have hcop : Nat.Coprime (4 ^ (b * L)) d := by
                have h2 : Nat.Coprime 2 d :=
                  Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨r, hr⟩ := hd_odd; omega)
                have h4 : Nat.Coprime 4 d := by
                  simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
                exact h4.pow_left _
              refine Finset.sum_nbij (fun ξ => (ξ * 4 ^ (b * L)) % d) ?_ ?_ ?_ ?_
              · intro ξ hξ
                simp only [Finset.mem_Ico] at hξ ⊢
                refine ⟨?_, Nat.mod_lt _ hd_pos⟩
                by_contra h0
                have hdvd : d ∣ ξ * 4 ^ (b * L) := Nat.dvd_of_mod_eq_zero (by omega)
                have hdvd' : d ∣ ξ := hcop.symm.dvd_of_dvd_mul_right hdvd
                have := Nat.le_of_dvd (by omega) hdvd'
                omega
              · intro ξ1 hξ1 ξ2 hξ2 heq
                simp only [Finset.coe_Ico, Set.mem_Ico] at hξ1 hξ2
                have hm : ξ1 * 4 ^ (b * L) ≡ ξ2 * 4 ^ (b * L) [MOD d] := heq
                have hm' : ξ1 ≡ ξ2 [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hm
                exact hm'.eq_of_lt_of_lt hξ1.2 hξ2.2
              · intro y hy
                simp only [Finset.coe_Ico, Set.mem_Ico, Set.mem_image] at hy ⊢
                let inv := Nat.gcdA (4 ^ (b * L)) d
                let x := (((y : ℤ) * inv) % (d : ℤ)).toNat
                have hx_lt : x < d := by
                  have hnn : 0 ≤ ((y : ℤ) * inv) % (d : ℤ) :=
                    Int.emod_nonneg _ (by exact_mod_cast hd_pos.ne')
                  have hlt : ((y : ℤ) * inv) % (d : ℤ) < (d : ℤ) :=
                    Int.emod_lt_of_pos _ (by exact_mod_cast hd_pos)
                  omega
                have hx_mod : (x * 4 ^ (b * L)) % d = y := by
                  have hbez : ((4 ^ (b * L) : ℕ) : ℤ) * inv + (d : ℤ) * Nat.gcdB (4 ^ (b * L)) d = 1 := by
                    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (4 ^ (b * L)) d).symm
                  have h1 : (((x * 4 ^ (b * L) : ℕ) : ℤ)) ≡ (y : ℤ) [ZMOD (d : ℤ)] := by
                    have hnn : 0 ≤ ((y : ℤ) * inv) % (d : ℤ) :=
                      Int.emod_nonneg _ (by exact_mod_cast hd_pos.ne')
                    have hxc : (x : ℤ) = ((y : ℤ) * inv) % (d : ℤ) := Int.toNat_of_nonneg hnn
                    rw [Nat.cast_mul, hxc]
                    have hstep := Int.mod_modEq ((y : ℤ) * inv) (d : ℤ)
                    have hm := hstep.mul_right ((4 ^ (b * L) : ℕ) : ℤ)
                    refine hm.trans ?_
                    have hinv : (y : ℤ) * inv * ((4 ^ (b * L) : ℕ) : ℤ) =
                        (y : ℤ) - (d : ℤ) * ((y : ℤ) * Nat.gcdB (4 ^ (b * L)) d) := by
                      calc (y : ℤ) * inv * ((4 ^ (b * L) : ℕ) : ℤ)
                          = (y : ℤ) * (((4 ^ (b * L) : ℕ) : ℤ) * inv) := by ring
                        _ = (y : ℤ) * (1 - (d : ℤ) * Nat.gcdB (4 ^ (b * L)) d) := by
                            rw [show ((4 ^ (b * L) : ℕ) : ℤ) * inv =
                              1 - (d : ℤ) * Nat.gcdB (4 ^ (b * L)) d by linarith]
                        _ = (y : ℤ) - (d : ℤ) * ((y : ℤ) * Nat.gcdB (4 ^ (b * L)) d) := by ring
                    rw [hinv]
                    exact Int.modEq_iff_dvd.mpr ⟨(y : ℤ) * Nat.gcdB (4 ^ (b * L)) d, by ring⟩
                  have h2 : (x * 4 ^ (b * L)) % d = y % d := by
                    have := Int.ModEq.eq h1
                    exact_mod_cast this
                  rwa [Nat.mod_eq_of_lt hy.2] at h2
                have hx_pos : 1 ≤ x := by
                  by_contra h0
                  have : x = 0 := by omega
                  rw [this, zero_mul, Nat.zero_mod] at hx_mod
                  omega
                exact ⟨x, ⟨hx_pos, hx_lt⟩, hx_mod⟩
              · intro ξ _
                rw [hf_mod]
        _ = ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K := by
              have hK_r : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
              simp [hK_r]
    -- Bound each term by x ^ actCnt and sum over non-constant base-4 words
    let x : ℝ := (99 / 100 : ℝ) ^ K
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / (64 * (L : ℝ)) := by
      dsimp only [x, K]
      rw [pow_add, pow_mul]
      have h70 : ((99 / 100 : ℝ) ^ 70) ≤ 1 / 2 := by norm_num
      have h420 : ((99 / 100 : ℝ) ^ 420) ≤ 1 / 64 := by
        have : (420 : ℕ) = 70 * 6 := by decide
        rw [this, pow_mul]
        calc
          ((99 / 100 : ℝ) ^ 70) ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := by gcongr
          _ = 1 / 64 := by norm_num
      have hpow : ((99 / 100 : ℝ) ^ 70) ^ (Nat.log 2 L + 1) ≤ (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) := by
        gcongr
      have hL2 : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L) * 2 := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
        rw [pow_succ] at this
        exact_mod_cast this.le
      have hhalf : (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 1 / (L : ℝ) := by
        rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hL2' : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
        linarith
      calc
        ((99 / 100 : ℝ) ^ 70) ^ (Nat.log 2 L + 1) * (99 / 100 : ℝ) ^ 420
          ≤ (1 / (L : ℝ)) * (1 / 64) :=
              mul_le_mul (hpow.trans hhalf) h420 (by positivity) (by positivity)
        _ = 1 / (64 * (L : ℝ)) := by ring
    have hsum2 : ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K ≤
        ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
          w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w := by
      have hterm : ∀ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K ≤ x ^ b4ActCnt L (b4Word d L ξ) := by
        intro ξ _
        have h1 := blockProd_le_pow_actCnt (d := d) (L := L) (ξ := ξ) hd_pos
        calc
          (f ξ) ^ K ≤ ((99 / 100 : ℝ) ^ b4ActCnt L (b4Word d L ξ)) ^ K :=
              pow_le_pow_left₀ (hf_nn ξ) h1 K
          _ = x ^ b4ActCnt L (b4Word d L ξ) := by
              dsimp only [x]; rw [← pow_mul, ← pow_mul, mul_comm]
      calc
        ∑ ξ ∈ Finset.Ico 1 d, (f ξ) ^ K
          ≤ ∑ ξ ∈ Finset.Ico 1 d, x ^ b4ActCnt L (b4Word d L ξ) := Finset.sum_le_sum hterm
        _ = ∑ w ∈ (Finset.Ico 1 d).image (b4Word d L), x ^ b4ActCnt L w := by
            rw [Finset.sum_image (b4Word_inj hd_pos hd_lt_4L)]
        _ ≤ ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
              w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hx_nn _)
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨ξ, hξ, rfl⟩
            simp only [Finset.mem_Ico] at hξ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨b4Word_ne_const_zero hd_pos hd_lt_4L hξ.1 hξ.2,
                   b4Word_ne_const_three hd_pos hd_lt_4L hξ.2⟩
    have hsum3 : ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
        w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w < 1 := by
      have hwb := word_weight_sum_bound (L - 1) (by omega) x hx_nn
      rw [show L - 1 + 1 = L by omega] at hwb
      have hexp1 : (1 + 4 * x) ^ (L - 1) ≤ Real.exp (1 / 16) := by
        calc
          (1 + 4 * x) ^ (L - 1) ≤ (Real.exp (4 * x)) ^ (L - 1) :=
              pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (4 * x)) (L - 1)
          _ = Real.exp ((L - 1 : ℕ) * (4 * x)) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (1 / 16) := by
              apply Real.exp_le_exp.mpr
              have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
              have hLm : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
              calc
                ((L - 1 : ℕ) : ℝ) * (4 * x) ≤ (L : ℝ) * (4 * (1 / (64 * (L : ℝ)))) :=
                    mul_le_mul hLm (mul_le_mul_of_nonneg_left hx_le (by norm_num))
                      (by positivity) hL_pos.le
                _ = 1 / 16 := by field_simp [hL_pos.ne']; norm_num
      have hexp2 : Real.exp (1 / 16) < 9 / 8 := by
        have h16 : (Real.exp (1 / 16)) ^ 16 < (9 / 8 : ℝ) ^ 16 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact Real.exp_one_lt_d9.trans (by norm_num)
        by_contra hcon
        push Not at hcon
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 9 / 8) hcon 16
        linarith
      calc
        ∑ w ∈ (Finset.univ.filter (fun w : Fin L → Fin 4 =>
            w ≠ (fun _ => 0) ∧ w ≠ (fun _ => 3))), x ^ b4ActCnt L w
          ≤ (7 / 2 : ℝ) * ((1 + 4 * x) ^ (L - 1) - 1) := hwb
        _ ≤ (7 / 2 : ℝ) * (Real.exp (1 / 16) - 1) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hexp1 1) (by norm_num)
        _ < (7 / 2 : ℝ) * (9 / 8 - 1) :=
            mul_lt_mul_of_pos_left (sub_lt_sub_right hexp2 1) (by norm_num)
        _ < 1 := by norm_num
    exact (hsum1.trans hsum2).trans_lt hsum3
  -- Conclude cnt ≠ 0 from the real part of hfourier / 2^(tBound d)
  have hcnt_pos : 0 < cnt.re := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ tBound d := by positivity
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hdiv : ((d : ℂ) * cnt) / ((2 : ℂ) ^ tBound d) =
        1 + ∑ ξ ∈ Finset.Ico 1 d,
          ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
            ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2) := by
      rw [hfourier, Finset.sum_div]
      have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
        ext ξ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      · simp only [Nat.cast_zero, zero_mul, neg_zero, zpow_zero, one_mul, pow_zero,
          Finset.prod_const, Finset.card_range]
        rw [show (1 + 1 : ℂ) = 2 by norm_num, div_self (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]
      · apply Finset.sum_congr rfl
        intro ξ _
        rw [mul_div_assoc]
        congr 1
        have h2p : (2 : ℂ) ^ tBound d = ∏ _j ∈ Finset.range (tBound d), (2 : ℂ) := by
          simp [Finset.prod_const]
        rw [h2p, ← Finset.prod_div_distrib]
    have hre_eq : (d : ℝ) * cnt.re / (2 : ℝ) ^ tBound d =
        1 + (∑ ξ ∈ Finset.Ico 1 d,
          ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
            ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)).re := by
      have := congrArg Complex.re hdiv
      have hl : (((d : ℂ) * cnt) / ((2 : ℂ) ^ tBound d)).re =
          (d : ℝ) * cnt.re / (2 : ℝ) ^ tBound d := by
        rw [show ((2 : ℂ) ^ tBound d) = (((2 : ℝ) ^ tBound d : ℝ) : ℂ) by push_cast; rfl,
          Complex.div_ofReal_re]
        congr 1
        rw [show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      rw [hl] at this
      simpa using this
    have hbound_re : |(∑ ξ ∈ Finset.Ico 1 d,
        ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
          ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)).re| < 1 := by
      calc
        |(∑ ξ ∈ Finset.Ico 1 d,
            ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
              ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)).re| ≤
            ‖∑ ξ ∈ Finset.Ico 1 d,
            ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
              ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∑ ξ ∈ Finset.Ico 1 d,
            ‖ζ ^ (-((ξ : ℤ) * (r : ℤ))) *
              ∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ :=
            norm_sum_le _ _
        _ = ∑ ξ ∈ Finset.Ico 1 d,
            ‖∏ j ∈ Finset.range (tBound d), ((1 + ζ ^ (ξ * 4 ^ j)) / 2)‖ := by
            apply Finset.sum_congr rfl
            intro ξ _
            have hζn : ‖ζ‖ = 1 := by
              dsimp only [ζ]
              have : 2 * (Real.pi : ℂ) * Complex.I / (d : ℂ) =
                  ((2 * Real.pi / d : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_zpow, hζn, one_zpow, one_mul]
        _ < 1 := hnorm_sum
    have hpos_div : 0 < (d : ℝ) * cnt.re / (2 : ℝ) ^ tBound d := by
      have := (abs_lt.mp hbound_re).1; linarith
    have hprod_pos : 0 < (d : ℝ) * cnt.re := (div_pos_iff_of_pos_right h2pos).mp hpos_div
    exact (mul_pos_iff_of_pos_left hd_r).mp hprod_pos
  by_contra hnone
  push Not at hnone
  have hzero : cnt = 0 := by
    dsimp only [cnt]
    exact Finset.sum_eq_zero (fun s hs => if_neg (hnone s hs))
  rw [hzero] at hcnt_pos
  simp at hcnt_pos

/-- Explicit step upper bound from the base-4 subset-sum theorem: for every `n ≥ 4`,
`a n ≤ 16 * n^2 * 4^(tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))))`. -/
theorem step_upper_of_subset_sum {n : ℕ} (hn : 4 ≤ n) :
    a n ≤ 16 * n ^ 2 * 4 ^ tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))) := by
  let d := oddPart (a (n - 2)) * oddPart (a (n - 1))
  have hd_odd : Odd d := (oddPart_odd (a_pos (by omega))).mul (oddPart_odd (a_pos (by omega)))
  have hd_pos : 0 < d := Nat.mul_pos (oddPart_pos (a_pos (by omega))) (oddPart_pos (a_pos (by omega)))
  by_cases hd1 : d = 1
  · -- If d = 1, the first n odd fibbinary numbers below 4^(Nat.log 2 n + 2) suffice.
    let L := Nat.log 2 n + 2
    have hcard_ge : n ≤ 2 ^ (L - 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
      rw [hsub]; omega
    let cand : Finset ℕ := ((Finset.range (L - 1)).powerset).image
      (fun s => 1 + ∑ j ∈ s, 4 ^ (j + 1))
    have hcand_card : cand.card = 2 ^ (L - 1) := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro s1 hs1 s2 hs2 heq
        have heq' : ∑ j ∈ s1, 4 ^ (j + 1) = ∑ j ∈ s2, 4 ^ (j + 1) := by
          dsimp only at heq; omega
        -- Uniqueness of binary/base-4 expansion with digits in {0, 1}
        have huniq : ∀ m : ℕ, ∀ a b : Finset ℕ, (∀ j ∈ a, j < m) → (∀ j ∈ b, j < m) →
            ∑ j ∈ a, 4 ^ j = ∑ j ∈ b, 4 ^ j → a = b := by
          intro m
          induction m with
          | zero =>
            intro a b ha hb _
            have ea : a = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := ha j hj; omega)
            have eb : b = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := hb j hj; omega)
            rw [ea, eb]
          | succ m ih =>
            intro a b ha hb hs
            have hbound : ∀ s : Finset ℕ, (∀ j ∈ s, j < m) → ∑ j ∈ s, 4 ^ j < 4 ^ m := by
              intro s hsm
              calc
                ∑ j ∈ s, 4 ^ j ≤ ∑ j ∈ Finset.range m, 4 ^ j :=
                  Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.mpr (hsm j hj))
                _ < 4 ^ m := by have := repunit_mul_eq m; omega
            have hm_iff : m ∈ a ↔ m ∈ b := by
              constructor <;> intro hm
              · by_contra hnb
                have hb' : ∑ j ∈ b, 4 ^ j < 4 ^ m := hbound b (fun j hj => by
                  have := hb j hj; have : j ≠ m := fun h => hnb (h ▸ hj); omega)
                have ha' : 4 ^ m ≤ ∑ j ∈ a, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
              · by_contra hna
                have ha' : ∑ j ∈ a, 4 ^ j < 4 ^ m := hbound a (fun j hj => by
                  have := ha j hj; have : j ≠ m := fun h => hna (h ▸ hj); omega)
                have hb' : 4 ^ m ≤ ∑ j ∈ b, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
            have her : ∑ j ∈ a.erase m, 4 ^ j = ∑ j ∈ b.erase m, 4 ^ j := by
              by_cases hm : m ∈ a
              · have hmb := hm_iff.mp hm
                have hae := Finset.add_sum_erase a (fun j => 4 ^ j) hm
                have hbe := Finset.add_sum_erase b (fun j => 4 ^ j) hmb
                omega
              · have hmb : m ∉ b := fun h => hm (hm_iff.mpr h)
                rwa [Finset.erase_eq_of_notMem hm, Finset.erase_eq_of_notMem hmb]
            have hea : a.erase m = b.erase m := ih (a.erase m) (b.erase m)
              (fun j hj => by have := ha j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              (fun j hj => by have := hb j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              her
            ext j
            by_cases hjm : j = m
            · subst hjm; exact hm_iff
            · have := congrArg (j ∈ ·) hea; simpa [hjm] using this
        have h4 : ∑ j ∈ s1, 4 ^ j = ∑ j ∈ s2, 4 ^ j := by
          have h1 : ∑ j ∈ s1, 4 ^ (j + 1) = 4 * ∑ j ∈ s1, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          have h2 : ∑ j ∈ s2, 4 ^ (j + 1) = 4 * ∑ j ∈ s2, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          omega
        exact huniq (L - 1) s1 s2
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs1 hj))
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs2 hj)) h4
    have hprev_card : (terms (n - 4)).toFinset.card ≤ n - 1 := by
      calc
        (terms (n - 4)).toFinset.card ≤ (terms (n - 4)).length := List.toFinset_card_le _
        _ = n - 1 := by rw [length_terms]; omega
    obtain ⟨m, hm_cand, hm_free⟩ : ∃ m ∈ cand, m ∉ terms (n - 4) := by
      by_contra hcon; push Not at hcon
      have hsub : cand ⊆ (terms (n - 4)).toFinset :=
        fun m hm => List.mem_toFinset.mpr (hcon m hm)
      have := Finset.card_le_card hsub
      omega
    rcases Finset.mem_image.mp hm_cand with ⟨s, hs, rfl⟩
    have hm_fib : IsFibbinary (1 + ∑ j ∈ s, 4 ^ (j + 1)) := by
      have : 1 + ∑ j ∈ s, 4 ^ (j + 1) = ∑ j ∈ insert 0 (s.image (· + 1)), 4 ^ j := by
        rw [Finset.sum_insert (by simp), pow_zero,
          Finset.sum_image (fun a _ b _ h => by omega)]
      rw [this]
      exact subset_sum_four_fibbinary _
    have hm_compat : IsFibbinary ((1 + ∑ j ∈ s, 4 ^ (j + 1)) *
        (terms (n - 4)).getLastD 0 * (terms (n - 4)).dropLast.getLastD 0) := by
      rw [terms_getLastD, terms_dropLast_getLastD,
        show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega]
      rw [fibbinary_triple_oddPart_iff (by omega) (a_pos (by omega)) (a_pos (by omega))]
      have hmul_d : oddPart (1 + ∑ j ∈ s, 4 ^ (j + 1)) * oddPart (a (n - 1)) *
          oddPart (a (n - 2)) = 1 + ∑ j ∈ s, 4 ^ (j + 1) := by
        have hodd_m : Odd (1 + ∑ j ∈ s, 4 ^ (j + 1)) := by
          have : 2 ∣ ∑ j ∈ s, 4 ^ (j + 1) :=
            Finset.dvd_sum (fun j _ => by rw [pow_succ]; exact ⟨2 * 4 ^ j, by ring⟩)
          rw [Nat.odd_iff]; omega
        rw [oddPart_of_odd hodd_m, mul_assoc, mul_comm (oddPart (a (n - 1))),
          show oddPart (a (n - 2)) * oddPart (a (n - 1)) = d from rfl, hd1, mul_one]
      rwa [hmul_d]
    have hle_m : a n ≤ 1 + ∑ j ∈ s, 4 ^ (j + 1) := by
      rw [a_eq_next hn]
      exact Nat.sInf_le ⟨by omega, hm_free, hm_compat⟩
    have hm_lt : 1 + ∑ j ∈ s, 4 ^ (j + 1) ≤ 4 ^ L := by
      have hsub : 1 + ∑ j ∈ s, 4 ^ (j + 1) ≤ ∑ j ∈ Finset.range L, 4 ^ j := by
        have heq : 1 + ∑ j ∈ s, 4 ^ (j + 1) = ∑ j ∈ insert 0 (s.image (· + 1)), 4 ^ j := by
          rw [Finset.sum_insert (by simp), pow_zero,
            Finset.sum_image (fun a _ b _ h => by omega)]
        rw [heq]
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_range.mpr (by dsimp [L]; omega)
        · rcases Finset.mem_image.mp hj' with ⟨k, hk, rfl⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hs hk)
          exact Finset.mem_range.mpr (by omega)
      have := repunit_mul_eq L
      omega
    have h4L_le : 4 ^ L ≤ 16 * n ^ 2 := by
      have h2L : 2 ^ (L - 1) ≤ 2 * n := by
        have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
        rw [hsub, pow_succ]
        have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        omega
      have hsq : 4 ^ (L - 1) ≤ 4 * n ^ 2 := by
        calc
          4 ^ (L - 1) = (2 ^ (L - 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2L 2
          _ = 4 * n ^ 2 := by ring
      have : 4 ^ L = 4 * 4 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 from (Nat.sub_add_cancel (by dsimp [L]; omega : 1 ≤ L)).symm, pow_succ]
        ring
      omega
    calc
      a n ≤ 16 * n ^ 2 := hle_m.trans (hm_lt.trans h4L_le)
      _ ≤ 16 * n ^ 2 * 4 ^ tBound d := Nat.le_mul_of_pos_right _ (by positivity)
  · have hd3 : 3 ≤ d := by obtain ⟨r, hr⟩ := hd_odd; omega
    let L := Nat.log 2 n + 2
    have hL_ge : n ≤ 2 ^ (L - 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
      rw [hsub]; omega
    let T := tBound d
    have hchoose : ∀ s ∈ (Finset.range (L - 1)).powerset,
        ∃ t ∈ (Finset.range T).powerset,
          ((1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ t, 4 ^ j) % d = 0 := by
      intro s _
      let low := 1 + ∑ j ∈ s, 4 ^ (j + 1)
      have hcop : Nat.Coprime (4 ^ L) d := by
        have h2 : Nat.Coprime 2 d :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨r, hr⟩ := hd_odd; omega)
        have h4 : Nat.Coprime 4 d := by
          simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
        exact h4.pow_left L
      let inv := Nat.gcdA (4 ^ L) d
      let target := ((-((low : ℤ) * inv)) % (d : ℤ)).toNat
      obtain ⟨t, ht_mem, ht_mod⟩ := base_four_subset_sum hd_odd hd3 target
      refine ⟨t, ht_mem, ?_⟩
      have hbez : ((4 ^ L : ℕ) : ℤ) * inv + (d : ℤ) * Nat.gcdB (4 ^ L) d = 1 := by
        simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab (4 ^ L) d).symm
      have hnn : 0 ≤ (-((low : ℤ) * inv)) % (d : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hd_pos.ne')
      have htc : (target : ℤ) = (-((low : ℤ) * inv)) % (d : ℤ) := Int.toNat_of_nonneg hnn
      have hsum_z : ((∑ j ∈ t, 4 ^ j : ℕ) : ℤ) ≡ -((low : ℤ) * inv) [ZMOD (d : ℤ)] := by
        have h1 : ((∑ j ∈ t, 4 ^ j : ℕ) : ℤ) ≡ (target : ℤ) [ZMOD (d : ℤ)] := by
          exact_mod_cast ht_mod
        exact h1.trans (htc ▸ Int.mod_modEq _ _)
      have hmul_z := hsum_z.mul_left ((4 ^ L : ℕ) : ℤ)
      have hadd_z : ((low + 4 ^ L * ∑ j ∈ t, 4 ^ j : ℕ) : ℤ) ≡ 0 [ZMOD (d : ℤ)] := by
        rw [Nat.cast_add, Nat.cast_mul]
        refine (hmul_z.add_left (low : ℤ)).trans ?_
        have hcancel : (low : ℤ) + ((4 ^ L : ℕ) : ℤ) * -((low : ℤ) * inv) =
            (d : ℤ) * ((low : ℤ) * Nat.gcdB (4 ^ L) d) := by
          calc (low : ℤ) + ((4 ^ L : ℕ) : ℤ) * -((low : ℤ) * inv)
              = (low : ℤ) * (1 - ((4 ^ L : ℕ) : ℤ) * inv) := by ring
            _ = (low : ℤ) * ((d : ℤ) * Nat.gcdB (4 ^ L) d) := by
                rw [show 1 - ((4 ^ L : ℕ) : ℤ) * inv = (d : ℤ) * Nat.gcdB (4 ^ L) d by linarith]
            _ = (d : ℤ) * ((low : ℤ) * Nat.gcdB (4 ^ L) d) := by ring
        rw [hcancel]
        exact Int.modEq_iff_dvd.mpr ⟨-((low : ℤ) * Nat.gcdB (4 ^ L) d), by ring⟩
      have h0 : ((low + 4 ^ L * ∑ j ∈ t, 4 ^ j) % d : ℕ) = 0 := by
        have := Int.ModEq.eq hadd_z
        exact_mod_cast this
      exact h0
    choose tf htf_mem htf_div using hchoose
    let mkX : Finset ℕ → ℕ := fun s =>
      if hs : s ∈ (Finset.range (L - 1)).powerset then
        (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j
      else 0
    let cand : Finset ℕ := (Finset.range (L - 1)).powerset.image (fun s => mkX s / d)
    have hlow_lt : ∀ s ∈ (Finset.range (L - 1)).powerset, 1 + ∑ j ∈ s, 4 ^ (j + 1) < 4 ^ L := by
      intro s hs
      have hsub : 1 + ∑ j ∈ s, 4 ^ (j + 1) ≤ ∑ j ∈ Finset.range L, 4 ^ j := by
        have heq : 1 + ∑ j ∈ s, 4 ^ (j + 1) = ∑ j ∈ insert 0 (s.image (· + 1)), 4 ^ j := by
          rw [Finset.sum_insert (by simp), pow_zero,
            Finset.sum_image (fun a _ b _ h => by omega)]
        rw [heq]
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_range.mpr (by dsimp [L]; omega)
        · rcases Finset.mem_image.mp hj' with ⟨k, hk, rfl⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hs hk)
          exact Finset.mem_range.mpr (by omega)
      have := repunit_mul_eq L
      omega
    have hcand_card : cand.card = 2 ^ (L - 1) := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro s1 hs1 s2 hs2 heq
        have hs1' : s1 ∈ (Finset.range (L - 1)).powerset := Finset.mem_coe.mp hs1
        have hs2' : s2 ∈ (Finset.range (L - 1)).powerset := Finset.mem_coe.mp hs2
        have hd1' : d ∣ mkX s1 := by
          dsimp only [mkX]; rw [dif_pos hs1']; exact Nat.dvd_of_mod_eq_zero (htf_div s1 hs1')
        have hd2' : d ∣ mkX s2 := by
          dsimp only [mkX]; rw [dif_pos hs2']; exact Nat.dvd_of_mod_eq_zero (htf_div s2 hs2')
        have hdiv_eq : mkX s1 / d = mkX s2 / d := heq
        have hxeq : mkX s1 = mkX s2 := by
          calc
            mkX s1 = d * (mkX s1 / d) := (Nat.mul_div_cancel' hd1').symm
            _ = d * (mkX s2 / d) := by rw [hdiv_eq]
            _ = mkX s2 := Nat.mul_div_cancel' hd2'
        dsimp only [mkX] at hxeq
        rw [dif_pos hs1', dif_pos hs2'] at hxeq
        have hmod := congrArg (· % 4 ^ L) hxeq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hlow_lt s1 hs1), Nat.mod_eq_of_lt (hlow_lt s2 hs2)] at hmod
        have h4 : ∑ j ∈ s1, 4 ^ j = ∑ j ∈ s2, 4 ^ j := by
          have h1 : ∑ j ∈ s1, 4 ^ (j + 1) = 4 * ∑ j ∈ s1, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          have h2 : ∑ j ∈ s2, 4 ^ (j + 1) = 4 * ∑ j ∈ s2, 4 ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          omega
        have huniq : ∀ m : ℕ, ∀ a b : Finset ℕ, (∀ j ∈ a, j < m) → (∀ j ∈ b, j < m) →
            ∑ j ∈ a, 4 ^ j = ∑ j ∈ b, 4 ^ j → a = b := by
          intro m
          induction m with
          | zero =>
            intro a b ha hb _
            have ea : a = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := ha j hj; omega)
            have eb : b = ∅ := Finset.eq_empty_of_forall_notMem (fun j hj => by have := hb j hj; omega)
            rw [ea, eb]
          | succ m ih =>
            intro a b ha hb hs
            have hbound : ∀ s : Finset ℕ, (∀ j ∈ s, j < m) → ∑ j ∈ s, 4 ^ j < 4 ^ m := by
              intro s hsm
              calc
                ∑ j ∈ s, 4 ^ j ≤ ∑ j ∈ Finset.range m, 4 ^ j :=
                  Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.mpr (hsm j hj))
                _ < 4 ^ m := by have := repunit_mul_eq m; omega
            have hm_iff : m ∈ a ↔ m ∈ b := by
              constructor <;> intro hm
              · by_contra hnb
                have hb' := hbound b (fun j hj => by
                  have := hb j hj; have : j ≠ m := fun h => hnb (h ▸ hj); omega)
                have ha' : 4 ^ m ≤ ∑ j ∈ a, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
              · by_contra hna
                have ha' := hbound a (fun j hj => by
                  have := ha j hj; have : j ≠ m := fun h => hna (h ▸ hj); omega)
                have hb' : 4 ^ m ≤ ∑ j ∈ b, 4 ^ j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
                omega
            have her : ∑ j ∈ a.erase m, 4 ^ j = ∑ j ∈ b.erase m, 4 ^ j := by
              by_cases hm : m ∈ a
              · have hmb := hm_iff.mp hm
                have hae := Finset.add_sum_erase a (fun j => 4 ^ j) hm
                have hbe := Finset.add_sum_erase b (fun j => 4 ^ j) hmb
                omega
              · have hmb : m ∉ b := fun h => hm (hm_iff.mpr h)
                rwa [Finset.erase_eq_of_notMem hm, Finset.erase_eq_of_notMem hmb]
            have hea : a.erase m = b.erase m := ih (a.erase m) (b.erase m)
              (fun j hj => by have := ha j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              (fun j hj => by have := hb j (Finset.mem_erase.mp hj).2; have := (Finset.mem_erase.mp hj).1; omega)
              her
            ext j
            by_cases hjm : j = m
            · subst hjm; exact hm_iff
            · have := congrArg (j ∈ ·) hea; simpa [hjm] using this
        exact huniq (L - 1) s1 s2
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs1 hj))
          (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hs2 hj)) h4
    have hprev_card : (terms (n - 4)).toFinset.card ≤ n - 1 := by
      calc
        (terms (n - 4)).toFinset.card ≤ (terms (n - 4)).length := List.toFinset_card_le _
        _ = n - 1 := by rw [length_terms]; omega
    obtain ⟨m, hm_cand, hm_free⟩ : ∃ m ∈ cand, m ∉ terms (n - 4) := by
      by_contra hcon; push Not at hcon
      have hsub : cand ⊆ (terms (n - 4)).toFinset :=
        fun m hm => List.mem_toFinset.mpr (hcon m hm)
      have := Finset.card_le_card hsub
      omega
    rcases Finset.mem_image.mp hm_cand with ⟨s, hs, rfl⟩
    have hd_x : d ∣ mkX s := by
      dsimp only [mkX]; rw [dif_pos hs]; exact Nat.dvd_of_mod_eq_zero (htf_div s hs)
    have hx_eq : (mkX s / d) * d = mkX s := by
      rw [mul_comm]; exact Nat.mul_div_cancel' hd_x
    have hx_pos : 0 < mkX s := by
      dsimp only [mkX]; rw [dif_pos hs]; omega
    have hm_pos : 0 < mkX s / d := by
      by_contra h0
      have hzero : mkX s / d = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero, zero_mul] at hx_eq; omega
    have hx_odd : Odd (mkX s) := by
      dsimp only [mkX]; rw [dif_pos hs]
      have h1 : 2 ∣ ∑ j ∈ s, 4 ^ (j + 1) :=
        Finset.dvd_sum (fun j _ => by rw [pow_succ]; exact ⟨2 * 4 ^ j, by ring⟩)
      have h2 : 2 ∣ 4 ^ L := by
        have : L ≥ 1 := by dsimp [L]; omega
        rw [show L = (L - 1) + 1 by omega, pow_succ]
        exact ⟨2 * 4 ^ (L - 1), by ring⟩
      have h3 : 2 ∣ 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j := dvd_mul_of_dvd_left h2 _
      rw [Nat.odd_iff]; omega
    have hm_odd : Odd (mkX s / d) := by
      rw [← hx_eq] at hx_odd
      exact Nat.odd_mul.mp hx_odd |>.1
    have hx_fib : IsFibbinary (mkX s) := by
      dsimp only [mkX]; rw [dif_pos hs]
      let Sset : Finset ℕ := insert 0 (s.image (· + 1)) ∪ (tf s hs).image (· + L)
      have hdisj : Disjoint (insert 0 (s.image (· + 1))) ((tf s hs).image (· + L)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Finset.mem_image.mp hj2 with ⟨k, _, rfl⟩
        rcases Finset.mem_insert.mp hj1 with h0 | hj1'
        · dsimp [L] at h0; omega
        · rcases Finset.mem_image.mp hj1' with ⟨k', hk', heq⟩
          have := Finset.mem_range.mp (Finset.mem_powerset.mp hs hk')
          omega
      have heq_sum : (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j =
          ∑ j ∈ Sset, 4 ^ j := by
        dsimp only [Sset]
        rw [Finset.sum_union hdisj, Finset.sum_insert (by simp), pow_zero,
          Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]; ring
      rw [heq_sum]
      exact subset_sum_four_fibbinary Sset
    have hm_compat : IsFibbinary ((mkX s / d) *
        (terms (n - 4)).getLastD 0 * (terms (n - 4)).dropLast.getLastD 0) := by
      rw [terms_getLastD, terms_dropLast_getLastD,
        show n - 4 + 3 = n - 1 by omega, show n - 4 + 2 = n - 2 by omega]
      rw [fibbinary_triple_oddPart_iff hm_pos (a_pos (by omega)) (a_pos (by omega)),
        oddPart_of_odd hm_odd, mul_assoc, mul_comm (oddPart (a (n - 1))),
        show oddPart (a (n - 2)) * oddPart (a (n - 1)) = d from rfl, hx_eq]
      exact hx_fib
    have hle_m : a n ≤ mkX s / d := by
      rw [a_eq_next hn]
      exact Nat.sInf_le ⟨hm_pos, hm_free, hm_compat⟩
    have hx_le : mkX s ≤ 4 ^ (L + T) := by
      dsimp only [mkX]; rw [dif_pos hs]
      have h1 := hlow_lt s hs
      have h2 : ∑ j ∈ tf s hs, 4 ^ j < 4 ^ T := by
        calc
          ∑ j ∈ tf s hs, 4 ^ j ≤ ∑ j ∈ Finset.range T, 4 ^ j :=
            Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp (htf_mem s hs))
          _ < 4 ^ T := by have := repunit_mul_eq T; omega
      have h3 : (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j ≤
          4 ^ L * (∑ j ∈ tf s hs, 4 ^ j + 1) := by linarith
      have h4 : 4 ^ L * (∑ j ∈ tf s hs, 4 ^ j + 1) ≤ 4 ^ L * 4 ^ T :=
        Nat.mul_le_mul_left _ h2
      calc
        (1 + ∑ j ∈ s, 4 ^ (j + 1)) + 4 ^ L * ∑ j ∈ tf s hs, 4 ^ j
          ≤ 4 ^ L * (∑ j ∈ tf s hs, 4 ^ j + 1) := h3
        _ ≤ 4 ^ L * 4 ^ T := h4
        _ = 4 ^ (L + T) := (pow_add 4 L T).symm
    have h4L_le : 4 ^ L ≤ 16 * n ^ 2 := by
      have h2L : 2 ^ (L - 1) ≤ 2 * n := by
        have hsub : L - 1 = Nat.log 2 n + 1 := by dsimp only [L]; omega
        rw [hsub, pow_succ]
        have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        omega
      have hsq : 4 ^ (L - 1) ≤ 4 * n ^ 2 := by
        calc
          4 ^ (L - 1) = (2 ^ (L - 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2L 2
          _ = 4 * n ^ 2 := by ring
      have : 4 ^ L = 4 * 4 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 from (Nat.sub_add_cancel (by dsimp [L]; omega : 1 ≤ L)).symm, pow_succ]
        ring
      omega
    calc
      a n ≤ mkX s / d := hle_m
      _ ≤ mkX s := Nat.div_le_self _ _
      _ ≤ 4 ^ (L + T) := hx_le
      _ = 4 ^ L * 4 ^ T := pow_add 4 L T
      _ ≤ 16 * n ^ 2 * 4 ^ T := Nat.mul_le_mul_right _ h4L_le

/-- The maximum odd part congruent to `3 (mod 4)` among `a(1), ..., a(N)`. -/
private noncomputable def B3 (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => oddPart (a n) % 4 = 3)).sup (fun n => oddPart (a n))

/-- Unconditional explicit lower bound on `B3 N` of order `N / (log N * (log log N)^2)`. -/
theorem max_odd_three_mod_four_lower {N : ℕ} (hN : 4 ≤ N) :
    2 * (N / 3) - 1 ≤
      (B3 N + 1) * (2 * Nat.log 2 N + 2 * tBound (16 * N ^ 3 * 4 ^ tBound (N ^ 2)) + 6) := by
  by_cases hbig : N ≤ B3 N
  · have hpos : 1 ≤ 2 * Nat.log 2 N + 2 * tBound (16 * N ^ 3 * 4 ^ tBound (N ^ 2)) + 6 := by omega
    calc 2 * (N / 3) - 1 ≤ N := by omega
      _ ≤ B3 N + 1 := by omega
      _ = (B3 N + 1) * 1 := (mul_one _).symm
      _ ≤ (B3 N + 1) * _ := Nat.mul_le_mul_left _ hpos
  have hB3_le : B3 N ≤ N := by omega
  let T1 := tBound (N ^ 2)
  let M1 := 16 * N ^ 2 * 4 ^ T1
  let T3 := tBound (16 * N ^ 3 * 4 ^ T1)
  let M3 := 16 * N ^ 2 * 4 ^ T3
  have hodd3_le : ∀ n : ℕ, 1 ≤ n → n ≤ N → oddPart (a n) % 4 = 3 → oddPart (a n) ≤ B3 N := by
    intro n hn1 hnN hm3
    exact Finset.le_sup (f := fun k => oddPart (a k))
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, hm3⟩)
  -- Bound every a n with n ≤ N and n % 3 = 2 by M1.
  have hM1 : ∀ n : ℕ, 1 ≤ n → n ≤ N → n % 3 = 2 → a n ≤ M1 := by
    intro n hn1 hnN hm2
    by_cases hn4 : n < 4
    · have : n = 2 := by omega
      subst this
      rw [a_two]
      dsimp only [M1]
      have : 1 ≤ 4 ^ T1 := Nat.one_le_pow _ _ (by decide)
      nlinarith
    · have hst := step_upper_of_subset_sum (n := n) (by omega)
      have ho1 : oddPart (a (n - 2)) ≤ B3 N := hodd3_le (n - 2) (by omega) (by omega) (by
        rw [oddPart_a_mod_four (by omega), if_neg (by omega)])
      have ho2 : oddPart (a (n - 1)) ≤ B3 N := hodd3_le (n - 1) (by omega) (by omega) (by
        rw [oddPart_a_mod_four (by omega), if_neg (by omega)])
      have hd_le : oddPart (a (n - 2)) * oddPart (a (n - 1)) ≤ N ^ 2 := by
        calc
          oddPart (a (n - 2)) * oddPart (a (n - 1)) ≤ N * N :=
            Nat.mul_le_mul (ho1.trans hB3_le) (ho2.trans hB3_le)
          _ = N ^ 2 := by ring
      have htb : tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))) ≤ T1 := tBound_mono hd_le
      calc
        a n ≤ 16 * n ^ 2 * 4 ^ tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))) := hst
        _ ≤ 16 * N ^ 2 * 4 ^ T1 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
              (Nat.pow_le_pow_right (by decide) htb)
  -- Bound every a n with n ≤ N and n % 3 ≠ 2 by M3.
  have hM3 : ∀ n : ℕ, 1 ≤ n → n ≤ N → n % 3 ≠ 2 → a n ≤ M3 := by
    intro n hn1 hnN hnm2
    by_cases hn4 : n < 4
    · have hcases : n = 1 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl
      · rw [a_one]; dsimp only [M3]
        have : 1 ≤ 4 ^ T3 := Nat.one_le_pow _ _ (by decide); nlinarith
      · rw [a_three]; dsimp only [M3]
        have : 1 ≤ 4 ^ T3 := Nat.one_le_pow _ _ (by decide); nlinarith
    · have hst := step_upper_of_subset_sum (n := n) (by omega)
      have hd_le : oddPart (a (n - 2)) * oddPart (a (n - 1)) ≤ 16 * N ^ 3 * 4 ^ T1 := by
        by_cases hm : (n - 2) % 3 = 2
        · have h1 : oddPart (a (n - 2)) ≤ M1 := (oddPart_le _).trans (hM1 (n - 2) (by omega) (by omega) hm)
          have h2 : oddPart (a (n - 1)) ≤ N := (hodd3_le (n - 1) (by omega) (by omega) (by
            rw [oddPart_a_mod_four (by omega), if_neg (by omega)])).trans hB3_le
          calc
            oddPart (a (n - 2)) * oddPart (a (n - 1)) ≤ M1 * N := Nat.mul_le_mul h1 h2
            _ = 16 * N ^ 3 * 4 ^ T1 := by dsimp [M1]; ring
        · have hm' : (n - 1) % 3 = 2 := by omega
          have h1 : oddPart (a (n - 2)) ≤ N := (hodd3_le (n - 2) (by omega) (by omega) (by
            rw [oddPart_a_mod_four (by omega), if_neg hm])).trans hB3_le
          have h2 : oddPart (a (n - 1)) ≤ M1 := (oddPart_le _).trans (hM1 (n - 1) (by omega) (by omega) hm')
          calc
            oddPart (a (n - 2)) * oddPart (a (n - 1)) ≤ N * M1 := Nat.mul_le_mul h1 h2
            _ = 16 * N ^ 3 * 4 ^ T1 := by dsimp [M1]; ring
      have htb : tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))) ≤ T3 := tBound_mono hd_le
      calc
        a n ≤ 16 * n ^ 2 * 4 ^ tBound (oddPart (a (n - 2)) * oddPart (a (n - 1))) := hst
        _ ≤ 16 * N ^ 2 * 4 ^ T3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hnN 2))
              (Nat.pow_le_pow_right (by decide) htb)
  -- Count indices n ∈ [3, N] with n % 3 ≠ 2.
  let idx := (Finset.Icc 3 N).filter (fun n => n % 3 ≠ 2)
  have hidx_card : 2 * (N / 3) - 1 ≤ idx.card := by
    let pairs := ((Finset.range (N / 3)).image (fun k => 3 * k + 3)) ∪
      ((Finset.range (N / 3)).image (fun k => 3 * k + 4)).erase (N + 1)
    have hsub : pairs ⊆ idx := by
      intro n hn
      simp only [pairs, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_erase, idx, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      rcases hn with ⟨k, hk, rfl⟩ | ⟨hne, k, hk, rfl⟩ <;> omega
    have hdisj : Disjoint ((Finset.range (N / 3)).image (fun k => 3 * k + 3))
        (((Finset.range (N / 3)).image (fun k => 3 * k + 4)).erase (N + 1)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase] at h1 h2
      rcases h1 with ⟨k1, _, rfl⟩
      rcases h2 with ⟨_, k2, _, heq⟩
      omega
    have hc1 : ((Finset.range (N / 3)).image (fun k => 3 * k + 3)).card = N / 3 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hc2 : (((Finset.range (N / 3)).image (fun k => 3 * k + 4)).erase (N + 1)).card ≥
        N / 3 - 1 := by
      have hc : ((Finset.range (N / 3)).image (fun k => 3 * k + 4)).card = N / 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
      by_cases hm : N + 1 ∈ (Finset.range (N / 3)).image (fun k => 3 * k + 4)
      · rw [Finset.card_erase_of_mem hm, hc]
      · rw [Finset.erase_eq_of_notMem hm, hc]; omega
    have hpcard := Finset.card_union_of_disjoint hdisj
    have hle_idx := Finset.card_le_card hsub
    dsimp only [pairs] at hle_idx
    rw [hpcard, hc1] at hle_idx
    omega
  have hlogM3 : Nat.log 2 M3 + 1 ≤ 2 * Nat.log 2 N + 2 * T3 + 6 := by
    have hN2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hM3_lt : M3 < 2 ^ (2 * Nat.log 2 N + 2 * T3 + 6) := by
      dsimp only [M3]
      have hsq : N ^ 2 < (2 ^ (Nat.log 2 N + 1)) ^ 2 := Nat.pow_lt_pow_left hN2 (by decide)
      have h4T : 4 ^ T3 = 2 ^ (2 * T3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      calc
        16 * N ^ 2 * 4 ^ T3 < 16 * (2 ^ (Nat.log 2 N + 1)) ^ 2 * 2 ^ (2 * T3) := by
          rw [h4T]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by positivity)
        _ = 2 ^ (2 * Nat.log 2 N + 2 * T3 + 6) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hle_log : Nat.log 2 M3 < 2 * Nat.log 2 N + 2 * T3 + 6 :=
      Nat.log_lt_of_lt_pow (by
        dsimp [M3]; have := Nat.one_le_pow T3 4 (by decide); nlinarith) hM3_lt
    omega
  let target := (Finset.range (B3 N + 1)) ×ˢ (Finset.range (Nat.log 2 M3 + 1))
  have hcard_le : idx.card ≤ target.card := by
    let f : ℕ → ℕ × ℕ := fun n => (oddPart (a n), Nat.log 2 (a n / oddPart (a n)))
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hnI := Finset.mem_Icc.mp hn'.1
      have hnm2 : n % 3 ≠ 2 := hn'.2
      apply Finset.mem_coe.mpr
      simp only [target, Finset.mem_product, Finset.mem_range, f]
      have ho_le : oddPart (a n) ≤ B3 N := hodd3_le n (by omega) hnI.2 (by
        rw [oddPart_a_mod_four (by omega), if_neg hnm2])
      have ha_le : a n ≤ M3 := hM3 n (by omega) hnI.2 hnm2
      have hq_le : a n / oddPart (a n) ≤ M3 := (Nat.div_le_self _ _).trans ha_le
      exact ⟨by omega, Nat.lt_succ_of_le (Nat.log_mono_right hq_le)⟩
    · intro n1 hn1 n2 hn2 heq
      have hn1' := Finset.mem_filter.mp (Finset.mem_coe.mp hn1)
      have hn1I := Finset.mem_Icc.mp hn1'.1
      have hn2' := Finset.mem_filter.mp (Finset.mem_coe.mp hn2)
      have hn2I := Finset.mem_Icc.mp hn2'.1
      have heq' : (oddPart (a n1), Nat.log 2 (a n1 / oddPart (a n1))) =
          (oddPart (a n2), Nat.log 2 (a n2 / oddPart (a n2))) := heq
      have ho_eq : oddPart (a n1) = oddPart (a n2) := (Prod.mk.inj heq').1
      have he_eq : Nat.log 2 (a n1 / oddPart (a n1)) = Nat.log 2 (a n2 / oddPart (a n2)) :=
        (Prod.mk.inj heq').2
      obtain ⟨e1, h1⟩ := eq_pow_two_mul_oddPart (a_pos (n := n1) (by omega))
      obtain ⟨e2, h2⟩ := eq_pow_two_mul_oddPart (a_pos (n := n2) (by omega))
      have hq1 : a n1 / oddPart (a n1) = 2 ^ e1 := by
        conv_lhs => arg 1; rw [h1]
        exact Nat.mul_div_cancel _ (oddPart_pos (a_pos (n := n1) (by omega)))
      have hq2 : a n2 / oddPart (a n2) = 2 ^ e2 := by
        conv_lhs => arg 1; rw [h2]
        exact Nat.mul_div_cancel _ (oddPart_pos (a_pos (n := n2) (by omega)))
      rw [hq1, hq2, Nat.log_pow (by decide : 1 < 2), Nat.log_pow (by decide : 1 < 2)] at he_eq
      have ha_eq : a n1 = a n2 := by rw [h1, h2, ho_eq, he_eq]
      exact injection n1 n2 (by omega) (by omega) ha_eq
  have htarget_card : target.card = (B3 N + 1) * (Nat.log 2 M3 + 1) := by
    simp [target, Finset.card_product]
  calc
    2 * (N / 3) - 1 ≤ idx.card := hidx_card
    _ ≤ target.card := hcard_le
    _ = (B3 N + 1) * (Nat.log 2 M3 + 1) := htarget_card
    _ ≤ (B3 N + 1) * (2 * Nat.log 2 N + 2 * T3 + 6) := Nat.mul_le_mul_left _ hlogM3

/-! ## Section 6: Reduction hypotheses and main theorem -/

/-- Every odd integer `u ≡ 1 (mod 4)` with `u ≥ 5` occurs as the odd part of some selected term. -/
def H1 : Prop := ∀ u : ℕ, u % 4 = 1 → 5 ≤ u → ∃ j n : ℕ, 2 ^ j * u ∈ terms n

/-- Every odd integer `u ≡ 3 (mod 4)` with `u ≥ 7` occurs as the odd part of some selected term. -/
def H2 : Prop := ∀ u : ℕ, u % 4 = 3 → 7 ≤ u → ∃ j n : ℕ, 2 ^ j * u ∈ terms n

/-- For each odd value already selected, its product with the last two values is fibbinary
at arbitrarily late stages. By halving, this suffices to cover the entire ray `{2^j * u}`. -/
def H3 : Prop := ∀ u n : ℕ, Odd u → u ∈ terms n →
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    IsFibbinary (u * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a266191.main := by
  intro hit1 hit3 later
  refine ⟨injection, ?_⟩
  intro k hk
  obtain ⟨j, hj⟩ := eq_pow_two_mul_oddPart (k := k) (by omega)
  let u := oddPart k
  have hu_odd : Odd u := oddPart_odd (by omega)
  have hu_pos : 0 < u := oddPart_pos (by omega)
  have hhit : ∃ i n : ℕ, 2 ^ i * u ∈ terms n := by
    obtain ⟨r, hr⟩ := hu_odd
    have hmod : u % 4 = 1 ∨ u % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · by_cases hu5 : 5 ≤ u
      · exact hit1 u h1 hu5
      · have : u = 1 := by omega
        exact ⟨0, 0, by rw [this]; simp [terms]⟩
    · by_cases hu7 : 7 ≤ u
      · exact hit3 u h3 hu7
      · have : u = 3 := by omega
        exact ⟨0, 0, by rw [this]; simp [terms]⟩
  obtain ⟨i, n, hn⟩ := hhit
  have hbase : u ∈ terms n := drop_twos n u i hu_pos hn
  obtain ⟨m, hm⟩ := all_powers_of_cofinally_fibbinary hu_pos (later u n hu_odd hbase) j
  rw [hj]
  exact index_of_mem hm

end OMA.R_oeis_a266191_R2
