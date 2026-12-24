import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1
import Mathlib

-- Credit: @Qwert-ly
-- Reduction target: https://lefttosolve.com/p/ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H1

/-
Five additional normalized quaternary Legendre pairs at lengths 16, 22, 28, 32, and 34,
completely resolving all even lengths below 70.

The digits 0, 1, 2, 3 encode the fourth roots of unity `1, i, -1, -i`.
Pairs at lengths 16 and 22 are from Kotsireas and Winterhof,
*Quaternary Legendre Pairs* (arXiv:2212.10953), and pairs at lengths 28, 32, and 34
are from Kotsireas, Koutschan, and Winterhof, *Quaternary Legendre pairs II*
(arXiv:2408.16318).

Combined with the 31 odd prime-power Paley lengths below 123, the 8 lengths in
`{42, 46, 52, 58, 64, 66, 72, 80}`, and the 4 lengths in `{10, 38, 82, 122}`,
every positive even `l < 123` is settled except the 13 open lengths, cleanly split into
`H1` (`{70, 76, 88, 92, 94, 100}`, the six open lengths at most 100) and
`H2` (`{102, 104, 106, 108, 110, 112, 118}`, the seven open lengths in `(100, 123)`).

The Gaussian-integer certificate checker follows the design in R2.H3.R1.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1

open scoped BigOperators

section Helpers

private def fourthRoot : ℕ → GaussianInt
  | 0 => 1
  | 1 => ⟨0, 1⟩
  | 2 => -1
  | _ => ⟨0, -1⟩

private theorem fourthRoot_pow_four (c : ℕ) : fourthRoot c ^ 4 = 1 := by
  unfold fourthRoot
  split <;> decide

private def word {n : ℕ} (digits : ℕ) (j : Fin n) : GaussianInt :=
  fourthRoot (digits / 10 ^ (n - 1 - j.val) % 10)

private def correlation {n : ℕ} (a b : Fin n → GaussianInt) (s : Fin n) : GaussianInt :=
  (List.ofFn (fun j : Fin n => a j * star (a (j + s)) + b j * star (b (j + s)))).sum

private def checkCorrelations {n : ℕ} [NeZero n] (a b : Fin n → GaussianInt) : Bool :=
  (List.finRange n).all fun s =>
    if s = 0 ∨ n / 2 < s.val then true else decide (correlation a b s = -2)

private theorem correlation_neg {n : ℕ} [NeZero n] (a b : Fin n → GaussianInt) (s : Fin n) :
    correlation a b (-s) = star (correlation a b s) := by
  simp only [correlation, List.sum_ofFn, star_sum, star_add, star_mul, star_star]
  refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ (fun j => ?_)
  simp only [Equiv.coe_addRight, neg_add_cancel_right]

private theorem correlation_of_check {n : ℕ} [NeZero n] {a b : Fin n → GaussianInt}
    (h : checkCorrelations a b = true) (s : Fin n) (hs : s ≠ 0) :
    correlation a b s = -2 := by
  have checked (t : Fin n) (ht : t ≠ 0) (hle : t.val ≤ n / 2) : correlation a b t = -2 := by
    have hguard : ¬ (t = 0 ∨ n / 2 < t.val) := not_or_intro ht (Nat.not_lt_of_ge hle)
    simpa only [if_neg hguard, decide_eq_true_eq] using
      (List.all_eq_true.mp h) t (List.mem_finRange t)
  by_cases hle : s.val ≤ n / 2
  · exact checked s hs hle
  · have hneg : (-s).val ≤ n / 2 := by
      rw [Fin.val_neg, if_neg hs]
      omega
    have hc := checked (-s) (neg_ne_zero.mpr hs) hneg
    rw [← neg_neg s, correlation_neg, hc, star_neg, star_ofNat]

private def HasNormalizedPair (n : ℕ) : Prop :=
  ∃ a b : Fin n → ℂ,
    (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
    (∑ j, a j) = 0 ∧
    (∑ j, b j) = 1 + Complex.I ∧
    ∀ i k : Fin n, i ≠ k →
      (∑ j : Fin n, (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k)))) = -2

private theorem of_certificate (n : ℕ) [NeZero n] (a b : ℕ)
    (ha : (List.ofFn (word (n := n) a)).sum = 0)
    (hb : (List.ofFn (word (n := n) b)).sum = ⟨1, 1⟩)
    (hc : checkCorrelations (word (n := n) a) (word b) = true) : HasNormalizedPair n := by
  let A (j : Fin n) := GaussianInt.toComplex (word a j)
  let B (j : Fin n) := GaussianInt.toComplex (word b j)
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor <;> simp only [A, B, word, ← map_pow, fourthRoot_pow_four, map_one]
  · simpa only [A, List.sum_ofFn, map_sum, map_zero] using congrArg GaussianInt.toComplex ha
  · have hOneI : GaussianInt.toComplex ⟨1, 1⟩ = 1 + Complex.I := by
      simp only [GaussianInt.toComplex_def', Int.cast_one, one_mul]
    simpa only [B, List.sum_ofFn, map_sum, hOneI] using congrArg GaussianInt.toComplex hb
  · intro i k hik
    have hs : k - i ≠ 0 := sub_ne_zero.mpr hik.symm
    have hCorr := correlation_of_check hc (k - i) hs
    have shift (j : Fin n) : j + i + (k - i) = j + k := by
      rw [add_assoc, add_comm i, sub_add_cancel]
    calc
      _ = ∑ j : Fin n, (A j * star (A (j + (k - i))) + B j * star (B (j + (k - i)))) := by
        refine Fintype.sum_equiv (Equiv.addRight i) _ _ (fun j => ?_)
        simp only [Equiv.coe_addRight, shift]
      _ = -2 := by
        simpa only [A, B, correlation, List.sum_ofFn, map_sum, map_mul, map_add, map_neg,
          map_ofNat, GaussianInt.toComplex_star, Complex.star_def] using
          congrArg GaussianInt.toComplex hCorr

private theorem pair16 : HasNormalizedPair 16 :=
  of_certificate 16
    0002321012123313
    0002002021332112
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair22 : HasNormalizedPair 22 :=
  of_certificate 22
    0000222020231022313311
    0000200230311123213212
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair28 : HasNormalizedPair 28 :=
  of_certificate 28
    2232333013201032211131001130
    2130131112303211313030023210
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair32 : HasNormalizedPair 32 :=
  of_certificate 32
    03112110032123002130202013213233
    10001002321220133220323130112200
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem pair34 : HasNormalizedPair 34 :=
  of_certificate 34
    2122300101331333320013313131112113
    2321011323100331213011321131300331
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def paleyTable : List (ℕ × ℕ × ℕ) :=
  [(2, 5, 1), (4, 3, 2), (6, 13, 1), (8, 17, 1), (12, 5, 2), (14, 29, 1),
   (18, 37, 1), (20, 41, 1), (24, 7, 2), (26, 53, 1), (30, 61, 1), (36, 73, 1),
   (40, 3, 4), (44, 89, 1), (48, 97, 1), (50, 101, 1), (54, 109, 1), (56, 113, 1),
   (60, 11, 2), (62, 5, 3), (68, 137, 1), (74, 149, 1), (78, 157, 1), (84, 13, 2),
   (86, 173, 1), (90, 181, 1), (96, 193, 1), (98, 197, 1), (114, 229, 1),
   (116, 233, 1), (120, 241, 1)]

private def checkPaleyEntry (e : ℕ × ℕ × ℕ) : Bool :=
  decide (e.2.1.Prime ∧ e.2.1 ≠ 2 ∧ 0 < e.2.2 ∧ 2 * (e.1 + 1) = e.2.1 ^ e.2.2 + 1)

set_option maxRecDepth 20000 in
private theorem paleyTable_sound :
    ∀ e ∈ paleyTable,
      e.2.1.Prime ∧ e.2.1 ≠ 2 ∧ 0 < e.2.2 ∧ 2 * (e.1 + 1) = e.2.1 ^ e.2.2 + 1 := by
  have hall : paleyTable.all checkPaleyEntry = true := by decide +kernel
  intro e he
  have h := (List.all_eq_true.mp hall) e he
  simpa only [checkPaleyEntry, decide_eq_true_eq] using h

private def prev1List : List ℕ := [42, 46, 52, 58, 64, 66, 72, 80]
private def prev2List : List ℕ := [10, 38, 82, 122]
private def solvedList : List ℕ := [16, 22, 28, 32, 34]
private def open1List : List ℕ := [70, 76, 88, 92, 94, 100]
private def open2List : List ℕ := [102, 104, 106, 108, 110, 112, 118]

private def coveredEven (l : ℕ) : Bool :=
  paleyTable.any (fun e => decide (e.1 = l)) ||
  decide (l ∈ prev1List) ||
  decide (l ∈ prev2List) ||
  decide (l ∈ solvedList) ||
  decide (l ∈ open1List) ||
  decide (l ∈ open2List)

set_option maxRecDepth 20000 in
private theorem coveredEven_all :
    (List.range 61).all (fun m => coveredEven (2 * (m + 1))) = true := by
  decide +kernel

private theorem even_lt_123_classify (l : ℕ) (hPos : 0 < l) (hEven : Even l) (hLt : l < 123)
    (hPaley : ¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * (l + 1) = p ^ k + 1)
    (hPrev1 : l ∉ ({42, 46, 52, 58, 64, 66, 72, 80} : Finset ℕ))
    (hPrev2 : l ∉ ({10, 38, 82, 122} : Finset ℕ)) :
    l ∈ solvedList ∨
    l ∈ ({70, 76, 88, 92, 94, 100} : Finset ℕ) ∨
    l ∈ ({102, 104, 106, 108, 110, 112, 118} : Finset ℕ) := by
  rcases hEven with ⟨k, rfl⟩
  have hkPos : 0 < k := by omega
  have hmLt : k - 1 < 61 := by omega
  have hlEq : 2 * (k - 1 + 1) = k + k := by omega
  have hcov : coveredEven (k + k) = true := by
    rw [← hlEq]
    exact (List.all_eq_true.mp coveredEven_all) (k - 1) (List.mem_range.mpr hmLt)
  simp only [coveredEven, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with (((((⟨e, he, hEq⟩ | hp1) | hp2) | hs) | ho1) | ho2)
  · exfalso
    have hsound := paleyTable_sound e he
    rw [hEq] at hsound
    exact hPaley ⟨e.2.1, e.2.2, hsound⟩
  · exfalso
    apply hPrev1
    simp only [prev1List, List.mem_cons, List.not_mem_nil, or_false] at hp1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hp1
  · exfalso
    apply hPrev2
    simp only [prev2List, List.mem_cons, List.not_mem_nil, or_false] at hp2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hp2
  · exact Or.inl hs
  · right
    left
    simp only [open1List, List.mem_cons, List.not_mem_nil, or_false] at ho1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ho1
  · right
    right
    simp only [open2List, List.mem_cons, List.not_mem_nil, or_false] at ho2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ho2

end Helpers

/-- The six remaining open even lengths at most 100. -/
def H1 : Prop :=
  ∀ l : ℕ, l ∈ ({70, 76, 88, 92, 94, 100} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

/-- The seven remaining open even lengths in `(100, 123)`. -/
def H2 : Prop :=
  ∀ l : ℕ, l ∈ ({102, 104, 106, 108, 110, 112, 118} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

theorem main : H1 → H2 →
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1.H1 := by
  intro h1 h2 l hPos hEven hLt hPaley hPrev1 hPrev2
  rcases even_lt_123_classify l hPos hEven hLt hPaley hPrev1 hPrev2 with hs | ho1 | ho2
  · change HasNormalizedPair l
    simp only [solvedList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact pair16
    · exact pair22
    · exact pair28
    · exact pair32
    · exact pair34
  · exact h1 l ho1
  · exact h2 l ho2

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1
