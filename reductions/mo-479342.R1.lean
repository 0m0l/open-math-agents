import OMAStatements.S_mo_479342

-- Reduction mo-479342.R1 of mo-479342
-- Credit: Sudharsan Rajendiran

/-!
Zhi-Wei Sun's Partition-Polynomial Turan Conjecture:
Exact Extremal Partition Counts, Boundary Vanishing, Small-Order Proofs, and Degree Split

Credit: Sudharsan Rajendiran

This reduction establishes unconditional partition-count and polynomial-coefficient identities for
`OMA.S_mo_479342.pnk` and `OMA.S_mo_479342.pPoly`, proves exact vanishing of the Turan difference
`pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)` at `i = 0` and for all `i ≥ 4 * n - 3`
(for `n ≥ 2`), resolves `n = 1` and `n = 2` completely across all `i : ℕ`, and splits the remaining
interior degrees `1 ≤ i ≤ 4 * n - 4` (`3 ≤ n`) into lower and upper halves:

1. **Multiset extremal lemmas and exact values of `pnk`
   (`multiset_card_le_sum`, `multiset_eq_replicate_one`, `multiset_eq_two_cons_replicate`,
   `pnk_eq_zero_of_lt`, `pnk_one`, `pnk_self`, `pnk_pred`)**:
   - `pnk m k = 0` whenever `m < k`;
   - `pnk m 1 = 1` and `pnk m m = 1` for all `1 ≤ m`;
   - `pnk m (m - 1) = 1` for all `2 ≤ m` (unique `(m - 1)`-part partition `2 ::ₘ replicate (m - 2) 1`).
2. **Explicit coefficient & antidiagonal convolution formula
   (`coeff_pPoly`, `coeff_diff_eq`)**:
   `(pPoly m).coeff j = if 1 ≤ m ∧ j < m then (pnk m (j + 1) : ℤ) else 0`, reducing every
   coefficient of `pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)` to a finite
   computable sum over `Finset.HasAntidiagonal.antidiagonal i`.
3. **Unconditional boundary vanishing across all `n` and complete `n = 1, 2` verification
   (`coeff_diff_zero`, `coeff_diff_eq_zero_of_large`, `coeff_diff_four_mul_sub_two`,
   `coeff_diff_four_mul_sub_three`, `nonneg_of_eq_one`, `nonneg_of_eq_two`)**.
4. **2-way interior degree split for `3 ≤ n`**:
   - `H1`: lower interior degrees `1 ≤ i ≤ 2 * n - 2`.
   - `H2`: upper interior degrees `2 * n - 1 ≤ i ≤ 4 * n - 4`.
-/

namespace OMA.R_mo_479342_R1

open OMA.S_mo_479342

private lemma multiset_card_le_sum (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs : s.card ≤ s.sum := ih fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma multiset_eq_replicate_one (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (heq : s.card = s.sum) : s = Multiset.replicate s.card 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hs_le : s.card ≤ s.sum := multiset_card_le_sum s hs_pos
    simp only [Multiset.card_cons, Multiset.sum_cons] at heq ⊢
    have ha1 : a = 1 := by omega
    have hs_eq : s.card = s.sum := by omega
    conv_lhs => rw [ha1, ih hs_pos hs_eq]
    rw [← Multiset.replicate_succ]

private lemma multiset_eq_two_cons_replicate (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (heq : s.card + 1 = s.sum) : s = 2 ::ₘ Multiset.replicate (s.card - 1) 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    simp at heq
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hs_le : s.card ≤ s.sum := multiset_card_le_sum s hs_pos
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_sub_cancel] at heq ⊢
    rcases (by omega : (a = 2 ∧ s.card = s.sum) ∨ (a = 1 ∧ s.card + 1 = s.sum)) with
      ⟨rfl, hs_eq⟩ | ⟨rfl, hs_eq1⟩
    · conv_lhs => rw [multiset_eq_replicate_one s hs_pos hs_eq]
    · have hcard_pos : 1 ≤ s.card := by
        rcases Nat.eq_zero_or_pos s.card with h0 | hp
        · have hs0 : s = 0 := Multiset.card_eq_zero.mp h0
          rw [hs0] at hs_eq1
          simp at hs_eq1
        · exact hp
      have hs_form := ih hs_pos hs_eq1
      conv_lhs => rw [hs_form]
      rw [Multiset.cons_swap 1 2, ← Multiset.replicate_succ]
      have hsub : s.card - 1 + 1 = s.card := by omega
      rw [hsub]

private lemma pnk_eq_zero_of_lt {m k : ℕ} (hmk : m < k) : pnk m k = 0 := by
  unfold pnk
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  intro p _ hcard
  have hle : p.parts.card ≤ p.parts.sum := multiset_card_le_sum p.parts fun _ hx => p.parts_pos hx
  rw [p.parts_sum, hcard] at hle
  omega

private lemma pnk_one {m : ℕ} (hm : 1 ≤ m) : pnk m 1 = 1 := by
  unfold pnk
  let p₀ : Nat.Partition m := {
    parts := {m}
    parts_pos := by
      intro i hi
      simp only [Multiset.mem_singleton] at hi
      omega
    parts_sum := by simp
  }
  have hset : (Finset.univ : Finset (Nat.Partition m)).filter (fun p => p.parts.card = 1) =
      {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hcard
      have hx_eq : x = m := by
        have hs := p.parts_sum
        rw [hx, Multiset.sum_singleton] at hs
        exact hs
      apply Nat.Partition.ext
      rw [hx, hx_eq]
    · rintro rfl
      simp [p₀]
  rw [hset, Finset.card_singleton]

private lemma pnk_self (m : ℕ) : pnk m m = 1 := by
  unfold pnk
  let p₀ : Nat.Partition m := {
    parts := Multiset.replicate m 1
    parts_pos := by
      intro i hi
      rw [Multiset.mem_replicate] at hi
      omega
    parts_sum := by simp
  }
  have hset : (Finset.univ : Finset (Nat.Partition m)).filter (fun p => p.parts.card = m) =
      {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      apply Nat.Partition.ext
      have heq : p.parts.card = p.parts.sum := by rw [hcard, p.parts_sum]
      have hr := multiset_eq_replicate_one p.parts (fun _ hx => p.parts_pos hx) heq
      rw [hcard] at hr
      exact hr
    · rintro rfl
      simp [p₀]
  rw [hset, Finset.card_singleton]

private lemma pnk_pred {m : ℕ} (hm : 2 ≤ m) : pnk m (m - 1) = 1 := by
  unfold pnk
  let p₀ : Nat.Partition m := {
    parts := 2 ::ₘ Multiset.replicate (m - 2) 1
    parts_pos := by
      intro i hi
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi
      rcases hi with rfl | ⟨_, rfl⟩ <;> omega
    parts_sum := by
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega
  }
  have hset : (Finset.univ : Finset (Nat.Partition m)).filter (fun p => p.parts.card = m - 1) =
      {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      apply Nat.Partition.ext
      have heq : p.parts.card + 1 = p.parts.sum := by
        rw [hcard, p.parts_sum]
        omega
      have hr := multiset_eq_two_cons_replicate p.parts (fun _ hx => p.parts_pos hx) heq
      have hsub : p.parts.card - 1 = m - 2 := by omega
      rw [hsub] at hr
      exact hr
    · rintro rfl
      simp only [p₀, Multiset.card_cons, Multiset.card_replicate]
      omega
  rw [hset, Finset.card_singleton]

private lemma coeff_pPoly (m j : ℕ) :
    (pPoly m).coeff j = if 1 ≤ m ∧ j < m then (pnk m (j + 1) : ℤ) else 0 := by
  unfold pPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : 1 ≤ m ∧ j < m
  · rw [if_pos hj]
    have hmem : j + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (j + 1)]
    · simp
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hj_ne : j ≠ k - 1 := by omega
      exact if_neg hj_ne
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_b := Finset.mem_Icc.mp hk
    have hj_ne : j ≠ k - 1 := by omega
    exact if_neg hj_ne

private lemma mem_antidiagonal_iff {i : ℕ} {p : ℕ × ℕ} :
    p ∈ Finset.HasAntidiagonal.antidiagonal i ↔ p.1 + p.2 = i := by
  rw [Finset.Nat.antidiagonal_eq_map, Finset.mem_map]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hkp⟩
    have h1 : k = p.1 := congrArg Prod.fst hkp
    have h2 : i - k = p.2 := congrArg Prod.snd hkp
    omega
  · intro hsum
    exact ⟨p.1, by omega, Prod.ext rfl (by change i - p.1 = p.2; omega)⟩

private lemma coeff_diff_eq (n i : ℕ) :
    (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff i =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        (if 1 ≤ 2 * n ∧ p.1 < 2 * n then (pnk (2 * n) (p.1 + 1) : ℤ) else 0) *
        (if 1 ≤ 2 * n ∧ p.2 < 2 * n then (pnk (2 * n) (p.2 + 1) : ℤ) else 0)) -
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        (if 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1 then (pnk (2 * n - 1) (p.1 + 1) : ℤ) else 0) *
        (if 1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1 then (pnk (2 * n + 1) (p.2 + 1) : ℤ) else 0)) := by
  rw [Polynomial.coeff_sub, sq, Polynomial.coeff_mul, Polynomial.coeff_mul]
  simp_rw [coeff_pPoly]

private lemma coeff_diff_zero {n : ℕ} (hn : 1 ≤ n) :
    (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff 0 = 0 := by
  have ha0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
  rw [coeff_diff_eq, ha0, Finset.sum_singleton, Finset.sum_singleton]
  have h1 : 1 ≤ 2 * n ∧ 0 < 2 * n := ⟨by omega, by omega⟩
  have h2 : 1 ≤ 2 * n - 1 ∧ 0 < 2 * n - 1 := ⟨by omega, by omega⟩
  have h3 : 1 ≤ 2 * n + 1 ∧ 0 < 2 * n + 1 := ⟨by omega, by omega⟩
  simp only [h1, h2, h3, and_self, ↓reduceIte, zero_add]
  rw [pnk_one (by omega), pnk_one (by omega), pnk_one (by omega)]
  norm_num

private lemma coeff_diff_eq_zero_of_large {n i : ℕ} (hn : 1 ≤ n) (hi : 4 * n - 1 ≤ i) :
    (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff i = 0 := by
  rw [coeff_diff_eq]
  have hs1 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
      (if 1 ≤ 2 * n ∧ p.1 < 2 * n then (pnk (2 * n) (p.1 + 1) : ℤ) else 0) *
      (if 1 ≤ 2 * n ∧ p.2 < 2 * n then (pnk (2 * n) (p.2 + 1) : ℤ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = i := mem_antidiagonal_iff.mp hp
    by_cases hp1 : 1 ≤ 2 * n ∧ p.1 < 2 * n
    · have hp2 : ¬ (1 ≤ 2 * n ∧ p.2 < 2 * n) := by omega
      rw [if_neg hp2, mul_zero]
    · rw [if_neg hp1, zero_mul]
  have hs2 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
      (if 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1 then (pnk (2 * n - 1) (p.1 + 1) : ℤ) else 0) *
      (if 1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1 then (pnk (2 * n + 1) (p.2 + 1) : ℤ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = i := mem_antidiagonal_iff.mp hp
    by_cases hp1 : 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1
    · have hp2 : ¬ (1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1) := by omega
      rw [if_neg hp2, mul_zero]
    · rw [if_neg hp1, zero_mul]
  rw [hs1, hs2, sub_self]

private lemma coeff_diff_four_mul_sub_two {n : ℕ} (hn : 1 ≤ n) :
    (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff (4 * n - 2) = 0 := by
  rw [coeff_diff_eq]
  have hs1 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (4 * n - 2),
      (if 1 ≤ 2 * n ∧ p.1 < 2 * n then (pnk (2 * n) (p.1 + 1) : ℤ) else 0) *
      (if 1 ≤ 2 * n ∧ p.2 < 2 * n then (pnk (2 * n) (p.2 + 1) : ℤ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (2 * n - 1, 2 * n - 1)]
    · have hc : 1 ≤ 2 * n ∧ 2 * n - 1 < 2 * n := ⟨by omega, by omega⟩
      have hidx : 2 * n - 1 + 1 = 2 * n := by omega
      simp only [hc, and_self, ↓reduceIte, hidx, pnk_self]
      norm_num
    · intro p hp hne
      have hsum : p.1 + p.2 = 4 * n - 2 := mem_antidiagonal_iff.mp hp
      by_cases hp1 : 1 ≤ 2 * n ∧ p.1 < 2 * n
      · by_cases hp2 : 1 ≤ 2 * n ∧ p.2 < 2 * n
        · exfalso
          apply hne
          ext <;> omega
        · rw [if_neg hp2, mul_zero]
      · rw [if_neg hp1, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      rw [mem_antidiagonal_iff]
      omega
  have hs2 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (4 * n - 2),
      (if 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1 then (pnk (2 * n - 1) (p.1 + 1) : ℤ) else 0) *
      (if 1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1 then (pnk (2 * n + 1) (p.2 + 1) : ℤ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (2 * n - 2, 2 * n)]
    · have hc1 : 1 ≤ 2 * n - 1 ∧ 2 * n - 2 < 2 * n - 1 := ⟨by omega, by omega⟩
      have hc2 : 1 ≤ 2 * n + 1 ∧ 2 * n < 2 * n + 1 := ⟨by omega, by omega⟩
      have hidx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      simp only [hc1, hc2, and_self, ↓reduceIte, hidx, pnk_self]
      norm_num
    · intro p hp hne
      have hsum : p.1 + p.2 = 4 * n - 2 := mem_antidiagonal_iff.mp hp
      by_cases hp1 : 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1
      · by_cases hp2 : 1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1
        · exfalso
          apply hne
          ext <;> omega
        · rw [if_neg hp2, mul_zero]
      · rw [if_neg hp1, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      rw [mem_antidiagonal_iff]
      omega
  rw [hs1, hs2, sub_self]

private lemma coeff_diff_four_mul_sub_three {n : ℕ} (hn : 2 ≤ n) :
    (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff (4 * n - 3) = 0 := by
  rw [coeff_diff_eq]
  let p₁ : ℕ × ℕ := (2 * n - 2, 2 * n - 1)
  let p₂ : ℕ × ℕ := (2 * n - 1, 2 * n - 2)
  have hp12_ne : p₁ ≠ p₂ := fun h => by
    have h1 := congrArg Prod.fst h
    dsimp [p₁, p₂] at h1
    omega
  have hp_sub : ({p₁, p₂} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (4 * n - 3) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_antidiagonal_iff]
    rcases hp with rfl | rfl <;> dsimp [p₁, p₂] <;> omega
  have hs1 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (4 * n - 3),
      (if 1 ≤ 2 * n ∧ p.1 < 2 * n then (pnk (2 * n) (p.1 + 1) : ℤ) else 0) *
      (if 1 ≤ 2 * n ∧ p.2 < 2 * n then (pnk (2 * n) (p.2 + 1) : ℤ) else 0)) = 2 := by
    rw [← Finset.sum_subset hp_sub]
    · rw [Finset.sum_pair hp12_ne]
      have hc_a : 1 ≤ 2 * n ∧ 2 * n - 2 < 2 * n := ⟨by omega, by omega⟩
      have hc_b : 1 ≤ 2 * n ∧ 2 * n - 1 < 2 * n := ⟨by omega, by omega⟩
      have ha_idx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      have hb_idx : 2 * n - 1 + 1 = 2 * n := by omega
      have hp2n : pnk (2 * n) (2 * n - 1) = 1 := @pnk_pred (2 * n) (by omega)
      dsimp only [p₁, p₂]
      simp only [hc_a, hc_b, and_self, ↓reduceIte, ha_idx, hb_idx, pnk_self, hp2n]
      norm_num
    · intro p hp hnot
      have hsum : p.1 + p.2 = 4 * n - 3 := mem_antidiagonal_iff.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      by_cases hp1 : 1 ≤ 2 * n ∧ p.1 < 2 * n
      · by_cases hp2 : 1 ≤ 2 * n ∧ p.2 < 2 * n
        · exfalso
          rcases (by omega : (p.1 = 2 * n - 2 ∧ p.2 = 2 * n - 1) ∨
              (p.1 = 2 * n - 1 ∧ p.2 = 2 * n - 2)) with h_a | h_b
          · exact hnot (Or.inl (Prod.ext h_a.1 h_a.2))
          · exact hnot (Or.inr (Prod.ext h_b.1 h_b.2))
        · rw [if_neg hp2, mul_zero]
      · rw [if_neg hp1, zero_mul]
  let q₁ : ℕ × ℕ := (2 * n - 3, 2 * n)
  let q₂ : ℕ × ℕ := (2 * n - 2, 2 * n - 1)
  have hq12_ne : q₁ ≠ q₂ := fun h => by
    have h1 := congrArg Prod.fst h
    dsimp [q₁, q₂] at h1
    omega
  have hq_sub : ({q₁, q₂} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal (4 * n - 3) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [mem_antidiagonal_iff]
    rcases hq with rfl | rfl <;> dsimp [q₁, q₂] <;> omega
  have hs2 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (4 * n - 3),
      (if 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1 then (pnk (2 * n - 1) (p.1 + 1) : ℤ) else 0) *
      (if 1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1 then (pnk (2 * n + 1) (p.2 + 1) : ℤ) else 0)) = 2 := by
    rw [← Finset.sum_subset hq_sub]
    · rw [Finset.sum_pair hq12_ne]
      have hc1 : 1 ≤ 2 * n - 1 ∧ 2 * n - 3 < 2 * n - 1 := ⟨by omega, by omega⟩
      have hc2 : 1 ≤ 2 * n + 1 ∧ 2 * n < 2 * n + 1 := ⟨by omega, by omega⟩
      have hc3 : 1 ≤ 2 * n - 1 ∧ 2 * n - 2 < 2 * n - 1 := ⟨by omega, by omega⟩
      have hc4 : 1 ≤ 2 * n + 1 ∧ 2 * n - 1 < 2 * n + 1 := ⟨by omega, by omega⟩
      have hidx1 : 2 * n - 3 + 1 = (2 * n - 1) - 1 := by omega
      have hidx2 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      have hidx3 : 2 * n - 1 + 1 = 2 * n := by omega
      have hp_a : pnk (2 * n - 1) ((2 * n - 1) - 1) = 1 := @pnk_pred (2 * n - 1) (by omega)
      have hp_b : pnk (2 * n + 1) (2 * n) = 1 := by
        simpa only [Nat.add_sub_cancel] using @pnk_pred (2 * n + 1) (by omega)
      dsimp only [q₁, q₂]
      simp only [hc1, hc2, hc3, hc4, and_self, ↓reduceIte, hidx1, hidx2, hidx3,
        pnk_self, hp_a, hp_b]
      norm_num
    · intro p hp hnot
      have hsum : p.1 + p.2 = 4 * n - 3 := mem_antidiagonal_iff.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
      by_cases hp1 : 1 ≤ 2 * n - 1 ∧ p.1 < 2 * n - 1
      · by_cases hp2 : 1 ≤ 2 * n + 1 ∧ p.2 < 2 * n + 1
        · exfalso
          rcases (by omega : (p.1 = 2 * n - 3 ∧ p.2 = 2 * n) ∨
              (p.1 = 2 * n - 2 ∧ p.2 = 2 * n - 1)) with h_a | h_b
          · exact hnot (Or.inl (Prod.ext h_a.1 h_a.2))
          · exact hnot (Or.inr (Prod.ext h_b.1 h_b.2))
        · rw [if_neg hp2, mul_zero]
      · rw [if_neg hp1, zero_mul]
  rw [hs1, hs2, sub_self]

private lemma multiset_card_two_eq (s : Multiset ℕ) (h : s.card = 2) :
    ∃ a b : ℕ, s = a ::ₘ {b} := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s₁ _ =>
    simp only [Multiset.card_cons] at h
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (by omega : s₁.card = 1)
    exact ⟨a, b, rfl⟩

private lemma multiset_card_three_eq (s : Multiset ℕ) (h : s.card = 3) :
    ∃ a b c : ℕ, s = a ::ₘ b ::ₘ {c} := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s₁ _ =>
    simp only [Multiset.card_cons] at h
    obtain ⟨b, c, rfl⟩ := multiset_card_two_eq s₁ (by omega)
    exact ⟨a, b, c, rfl⟩

private lemma pnk_four_two : pnk 4 2 = 2 := by
  unfold pnk
  let p₁ : Nat.Partition 4 := ⟨3 ::ₘ {1}, by decide, by decide⟩
  let p₂ : Nat.Partition 4 := ⟨2 ::ₘ {2}, by decide, by decide⟩
  have hp12 : p₁ ≠ p₂ := fun h => absurd (congrArg Nat.Partition.parts h) (by decide)
  have hset : (Finset.univ : Finset (Nat.Partition 4)).filter (fun p => p.parts.card = 2) =
      {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨a, b, hab⟩ := multiset_card_two_eq p.parts hcard
      have ha : 0 < a := p.parts_pos (by rw [hab]; simp)
      have hb : 0 < b := p.parts_pos (by rw [hab]; simp)
      have hs : a + b = 4 := by
        have hsum := p.parts_sum
        rw [hab, Multiset.sum_cons, Multiset.sum_singleton] at hsum
        exact hsum
      rcases (by omega : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Nat.Partition.ext (hab.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext hab)
      · exact Or.inl (Nat.Partition.ext hab)
    · rintro (rfl | rfl) <;> decide
  rw [hset, Finset.card_pair hp12]

private lemma pnk_five_two : pnk 5 2 = 2 := by
  unfold pnk
  let p₁ : Nat.Partition 5 := ⟨4 ::ₘ {1}, by decide, by decide⟩
  let p₂ : Nat.Partition 5 := ⟨3 ::ₘ {2}, by decide, by decide⟩
  have hp12 : p₁ ≠ p₂ := fun h => absurd (congrArg Nat.Partition.parts h) (by decide)
  have hset : (Finset.univ : Finset (Nat.Partition 5)).filter (fun p => p.parts.card = 2) =
      {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨a, b, hab⟩ := multiset_card_two_eq p.parts hcard
      have ha : 0 < a := p.parts_pos (by rw [hab]; simp)
      have hb : 0 < b := p.parts_pos (by rw [hab]; simp)
      have hs : a + b = 5 := by
        have hsum := p.parts_sum
        rw [hab, Multiset.sum_cons, Multiset.sum_singleton] at hsum
        exact hsum
      rcases (by omega : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
          (a = 4 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Nat.Partition.ext (hab.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext (hab.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext hab)
      · exact Or.inl (Nat.Partition.ext hab)
    · rintro (rfl | rfl) <;> decide
  rw [hset, Finset.card_pair hp12]

private lemma pnk_five_three : pnk 5 3 = 2 := by
  unfold pnk
  let p₁ : Nat.Partition 5 := ⟨3 ::ₘ 1 ::ₘ {1}, by decide, by decide⟩
  let p₂ : Nat.Partition 5 := ⟨2 ::ₘ 2 ::ₘ {1}, by decide, by decide⟩
  have hp12 : p₁ ≠ p₂ := fun h => absurd (congrArg Nat.Partition.parts h) (by decide)
  have hset : (Finset.univ : Finset (Nat.Partition 5)).filter (fun p => p.parts.card = 3) =
      {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨a, b, c, habc⟩ := multiset_card_three_eq p.parts hcard
      have ha : 0 < a := p.parts_pos (by rw [habc]; simp)
      have hb : 0 < b := p.parts_pos (by rw [habc]; simp)
      have hc : 0 < c := p.parts_pos (by rw [habc]; simp)
      have hs : a + (b + c) = 5 := by
        have hsum := p.parts_sum
        rw [habc, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
        exact hsum
      rcases (by omega : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨
          (a = 1 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨
          (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 2)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl (Nat.Partition.ext habc)
      · exact Or.inl (Nat.Partition.ext (habc.trans (by decide)))
      · exact Or.inl (Nat.Partition.ext (habc.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext habc)
      · exact Or.inr (Nat.Partition.ext (habc.trans (by decide)))
      · exact Or.inr (Nat.Partition.ext (habc.trans (by decide)))
    · rintro (rfl | rfl) <;> decide
  rw [hset, Finset.card_pair hp12]

private lemma sum_antidiagonal_eq_range (i : ℕ) (g : ℕ × ℕ → ℤ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, g p) =
      ∑ k ∈ Finset.range (i + 1), g (k, i - k) := by
  rw [Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  rfl

private lemma nonneg_of_eq_one (i : ℕ) :
    0 ≤ (pPoly (2 * 1) ^ 2 - pPoly (2 * 1 - 1) * pPoly (2 * 1 + 1)).coeff i := by
  by_cases hi3 : 3 ≤ i
  · rw [coeff_diff_eq_zero_of_large (le_refl 1) hi3]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [coeff_diff_zero (le_refl 1)]
    · have hp11 : pnk 1 1 = 1 := pnk_self 1
      have hp21 : pnk 2 1 = 1 := pnk_one (by decide)
      have hp22 : pnk 2 2 = 1 := pnk_self 2
      have hp31 : pnk 3 1 = 1 := pnk_one (by decide)
      have hp32 : pnk 3 2 = 1 := pnk_pred (by decide)
      rw [coeff_diff_eq, sum_antidiagonal_eq_range, sum_antidiagonal_eq_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [hp11, hp21, hp22, hp31, hp32]
    · exact le_of_eq (coeff_diff_four_mul_sub_two (le_refl 1)).symm

private lemma nonneg_of_eq_two (i : ℕ) :
    0 ≤ (pPoly (2 * 2) ^ 2 - pPoly (2 * 2 - 1) * pPoly (2 * 2 + 1)).coeff i := by
  by_cases hi7 : 7 ≤ i
  · rw [coeff_diff_eq_zero_of_large (by decide : 1 ≤ 2) hi7]
  · have hp31 : pnk 3 1 = 1 := pnk_one (by decide)
    have hp32 : pnk 3 2 = 1 := pnk_pred (by decide)
    have hp33 : pnk 3 3 = 1 := pnk_self 3
    have hp41 : pnk 4 1 = 1 := pnk_one (by decide)
    have hp43 : pnk 4 3 = 1 := pnk_pred (by decide)
    have hp44 : pnk 4 4 = 1 := pnk_self 4
    have hp51 : pnk 5 1 = 1 := pnk_one (by decide)
    have hp54 : pnk 5 4 = 1 := pnk_pred (by decide)
    have hp55 : pnk 5 5 = 1 := pnk_self 5
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [coeff_diff_zero (by decide)]
    · rw [coeff_diff_eq, sum_antidiagonal_eq_range, sum_antidiagonal_eq_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [hp31, hp32, hp33, hp41, pnk_four_two, hp43, hp44, hp51, pnk_five_two,
        pnk_five_three, hp54, hp55]
    · rw [coeff_diff_eq, sum_antidiagonal_eq_range, sum_antidiagonal_eq_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [hp31, hp32, hp33, hp41, pnk_four_two, hp43, hp44, hp51, pnk_five_two,
        pnk_five_three, hp54, hp55]
    · rw [coeff_diff_eq, sum_antidiagonal_eq_range, sum_antidiagonal_eq_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [hp31, hp32, hp33, hp41, pnk_four_two, hp43, hp44, hp51, pnk_five_two,
        pnk_five_three, hp54, hp55]
    · rw [coeff_diff_eq, sum_antidiagonal_eq_range, sum_antidiagonal_eq_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [hp31, hp32, hp33, hp41, pnk_four_two, hp43, hp44, hp51, pnk_five_two,
        pnk_five_three, hp54, hp55]
    · exact le_of_eq (coeff_diff_four_mul_sub_three (by decide : 2 ≤ 2)).symm
    · exact le_of_eq (coeff_diff_four_mul_sub_two (by decide : 1 ≤ 2)).symm

/-- Nonnegativity of the lower interior coefficients (`1 ≤ i ≤ 2 * n - 2`) of
`pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)` for `3 ≤ n`. -/
def H1 : Prop :=
  ∀ n i : ℕ, 3 ≤ n → 1 ≤ i → i ≤ 2 * n - 2 →
    0 ≤ (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff i

/-- Nonnegativity of the upper interior coefficients (`2 * n - 1 ≤ i ≤ 4 * n - 4`) of
`pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)` for `3 ≤ n`. -/
def H2 : Prop :=
  ∀ n i : ℕ, 3 ≤ n → 2 * n - 1 ≤ i → i ≤ 4 * n - 4 →
    0 ≤ (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff i

theorem main : H1 → H2 → type_of% @OMA.S_mo_479342.main := by
  intro h1 h2 n hn i
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · exact nonneg_of_eq_one i
  · exact nonneg_of_eq_two i
  · rcases (by omega : i = 0 ∨ (1 ≤ i ∧ i ≤ 2 * n - 2) ∨ (2 * n - 1 ≤ i ∧ i ≤ 4 * n - 4) ∨
        i = 4 * n - 3 ∨ i = 4 * n - 2 ∨ 4 * n - 1 ≤ i) with
      rfl | ⟨hi1, hile⟩ | ⟨hige, hile⟩ | rfl | rfl | hi_large
    · rw [coeff_diff_zero (by omega)]
    · exact h1 n i hn3 hi1 hile
    · exact h2 n i hn3 hige hile
    · rw [coeff_diff_four_mul_sub_three (by omega)]
    · rw [coeff_diff_four_mul_sub_two (by omega)]
    · rw [coeff_diff_eq_zero_of_large (by omega) hi_large]

end OMA.R_mo_479342_R1
