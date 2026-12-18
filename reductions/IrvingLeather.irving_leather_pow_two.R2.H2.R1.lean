import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R2
import Mathlib.Tactic

/-!
For a family of matchings, give column `w` weight `2 ^ (n - 1 - w.val)`.
If the furthest backward displacement in row `i` is `d i`, its total
partner weight is at most `2 ^ (d i + 1)` times the weight of column `i`.
The weighted premise of the parent reduction thus bounds the square of the
family cardinality by `2 ^ (n + ∑ i, d i)`. Comparing this with the
Irving–Leather recurrence rules out all families of small total displacement.
-/

open scoped BigOperators
open StableMarriage IrvingLeather

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1

variable {n : ℕ}

/-- Furthest backward displacement in one row of the triangular labeling. -/
private def backward (s : Finset (Matching n)) (i : Fin n) : ℕ :=
  s.sup fun a => i.val - (a i).val

/-- Sum of the row displacements. -/
private def totalBackward (s : Finset (Matching n)) : ℕ := ∑ i : Fin n, backward s i

private def reverseIndex (n : ℕ) : Fin n ↪ ℕ where
  toFun w := n - 1 - w.val
  inj' := by
    intro w v h
    apply Fin.ext
    have hw := w.isLt
    have hv := v.isLt
    change n - 1 - w.val = n - 1 - v.val at h
    omega

private def weight (n : ℕ) (w : Fin n) : ℕ := 2 ^ reverseIndex n w

private theorem sum_powers_two_le (e : ℕ) :
    (∑ j ∈ Finset.range e, (2 : ℕ) ^ j) ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem row_weight_le (s : Finset (Matching n)) (i : Fin n) :
    (∑ w ∈ s.image (fun a => a i), weight n w) ≤ 2 ^ (backward s i + 1) * weight n i := by
  classical
  let opts : Finset (Fin n) := s.image (fun a => a i)
  let e := (backward s i + 1) + reverseIndex n i
  have hsubset : opts.map (reverseIndex n) ⊆ Finset.range e := by
    intro j hj
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    have hd : i.val - (a i).val ≤ backward s i :=
      Finset.le_sup (f := fun b : Matching n => i.val - (b i).val) ha
    have hi := i.isLt
    have hw := (a i).isLt
    apply Finset.mem_range.mpr
    change n - 1 - (a i).val < (backward s i + 1) + (n - 1 - i.val)
    omega
  change (∑ w ∈ opts, weight n w) ≤ _
  calc
    _ = ∑ j ∈ opts.map (reverseIndex n), (2 : ℕ) ^ j :=
      (Finset.sum_map opts (reverseIndex n) (fun j => (2 : ℕ) ^ j)).symm
    _ ≤ ∑ j ∈ Finset.range e, (2 : ℕ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by simp)
    _ ≤ (2 : ℕ) ^ e := sum_powers_two_le e
    _ = _ := pow_add _ _ _

/-- A bound for the full family using one explicit choice of weights. -/
theorem card_sq_le (s : Finset (Matching n))
    (h : ∀ z : Fin n → ℕ,
      s.card ^ 2 * (∏ w, z w) ≤ ∏ i, ∑ w ∈ s.image (fun a => a i), z w) :
    s.card ^ 2 ≤ 2 ^ (n + totalBackward s) := by
  classical
  have hp : 0 < ∏ w : Fin n, weight n w := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (by decide : 0 < (2 : ℕ)) _
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ ∏ i, ∑ w ∈ s.image (fun a => a i), weight n w := h (weight n)
    _ ≤ ∏ i : Fin n, (2 : ℕ) ^ (backward s i + 1) * weight n i :=
      Finset.prod_le_prod' fun i _ => row_weight_le s i
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      simp [Finset.sum_add_distrib, totalBackward, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/IrvingLeather.irving_leather_pow_two.R2.lean
-- The recurrence estimate in the parent reduction is credited there to @tatashbar's R1.H1.
private theorem count_growth (k : ℕ) :
    1 ≤ irvingLeatherCount k ∧ 2 * irvingLeatherCount k ^ 2 ≤ irvingLeatherCount (k + 1) := by
  induction k with
  | zero => simp [irvingLeatherCount]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hy4 : 2 * irvingLeatherCount k ^ 4 ≤ irvingLeatherCount (k + 1) ^ 2 := by
      have : 2 * irvingLeatherCount k ^ 2 * (2 * irvingLeatherCount k ^ 2) ≤
          irvingLeatherCount (k + 1) * irvingLeatherCount (k + 1) := Nat.mul_le_mul h2 h2
      nlinarith
    refine ⟨by nlinarith, ?_⟩
    change _ ≤ 3 * irvingLeatherCount (k + 1) ^ 2 - 2 * irvingLeatherCount k ^ 4
    apply Nat.le_sub_of_add_le
    linarith

private theorem count_lower (j : ℕ) :
    (2 : ℕ) ^ (9 * 2 ^ j - 1) ≤ irvingLeatherCount (j + 3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have he : 9 * 2 ^ (j + 1) - 1 = (9 * 2 ^ j - 1) * 2 + 1 := by
      rw [pow_succ]
      have hp : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
      omega
    calc
      _ = 2 * ((2 : ℕ) ^ (9 * 2 ^ j - 1)) ^ 2 := by
        rw [he, pow_succ, pow_mul]
        ac_rfl
      _ ≤ 2 * irvingLeatherCount (j + 3) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ih 2)
      _ ≤ _ := (count_growth (j + 3)).2

/-- Displacement budget excluded for sizes `2 ^ k` with `k ≥ 3`. -/
private def budget (k : ℕ) : ℕ := 2 ^ k + 2 * 2 ^ (k - 3) - 2

private theorem card_le_count (j : ℕ) (s : Finset (Matching (2 ^ (j + 3))))
    (hs : totalBackward s ≤ budget (j + 3))
    (h : s.card ^ 2 ≤ 2 ^ (2 ^ (j + 3) + totalBackward s)) :
    s.card ≤ irvingLeatherCount (j + 3) := by
  have he : 2 ^ (j + 3) + budget (j + 3) = (9 * 2 ^ j - 1) * 2 := by
    unfold budget
    have hsub : j + 3 - 3 = j := by omega
    rw [hsub, pow_add (2 : ℕ) j 3]
    have hp : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
    change 2 ^ j * 8 + (2 ^ j * 8 + 2 * 2 ^ j - 2) = (9 * 2 ^ j - 1) * 2
    omega
  have hpow : s.card ^ 2 ≤ ((2 : ℕ) ^ (9 * 2 ^ j - 1)) ^ 2 := by
    rw [← pow_mul, ← he]
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs _))
  exact ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hpow).trans (count_lower j)

/-- The smaller residual, at four agents on each side. -/
def H1 : Prop :=
  ∀ (s : Finset (Matching 4)) (r : Fin 4 → Equiv.Perm (Fin 4)),
    s.card = 11 →
    (∀ i j, i ≤ j → ∃ a ∈ s, a i = j) →
    (∀ i j, i ≠ j → r i j < r i i) →
    (∀ t ⊆ s, ∀ z : Fin 4 → ℕ,
      t.card ^ 2 * (∏ w, z w) ≤ ∏ i, ∑ w ∈ t.image (fun a => a i), z w) →
    2 < (∑ i : Fin 4, s.sup fun a => i.val - (a i).val) →
    ∃ w, ¬ WellFounded (fun j m => ∃ a ∈ s, a j = w ∧ r m w < r m (a m))

/-- The residual at larger powers of two, with strictly larger displacement. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∀ (s : Finset (Matching (2 ^ k))) (r : Fin (2 ^ k) → Equiv.Perm (Fin (2 ^ k))),
      s.card = irvingLeatherCount k + 1 →
      (∀ i j, i ≤ j → ∃ a ∈ s, a i = j) →
      (∀ i j, i ≠ j → r i j < r i i) →
      (∀ t ⊆ s, ∀ z : Fin (2 ^ k) → ℕ,
        t.card ^ 2 * (∏ w, z w) ≤ ∏ i, ∑ w ∈ t.image (fun a => a i), z w) →
      2 ^ k + 2 * 2 ^ (k - 3) - 2 < (∑ i : Fin (2 ^ k), s.sup fun a => i.val - (a i).val) →
      ∃ w, ¬ WellFounded (fun j m => ∃ a ∈ s, a j = w ∧ r m w < r m (a m))

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R2.H2 := by
  classical
  intro h1 h2 k s r hc htri hdiag hweight
  have hbd := card_sq_le s (hweight s (by intro a ha; exact ha))
  have hAll : s.card ≤ (2 ^ k).factorial := by
    have h := Finset.card_le_univ s
    rwa [Fintype.card_perm, Fintype.card_fin] at h
  rcases k with _ | _ | _ | j
  · have hs : s.card = 2 := hc
    have hall : s.card ≤ 1 := hAll
    omega
  · have hs : s.card = 3 := hc
    have hall : s.card ≤ 2 := hAll
    omega
  · have hs : s.card = 11 := hc
    by_cases h : totalBackward s ≤ 2
    · have hp : s.card ^ 2 ≤ (2 : ℕ) ^ 6 := hbd.trans
        (Nat.pow_le_pow_right (by decide) (show 4 + totalBackward s ≤ 6 by omega))
      rw [hs] at hp
      norm_num at hp
    · exact h1 s r hs htri hdiag hweight (show 2 < totalBackward s by omega)
  · by_cases h : totalBackward s ≤ budget (j + 3)
    · have hs := card_le_count j s h hbd
      change s.card = irvingLeatherCount (j + 3) + 1 at hc
      omega
    · exact h2 (j + 3) (by omega) s r hc htri hdiag hweight
        (show budget (j + 3) < totalBackward s by omega)

end OMA.R_IrvingLeather_irving_leather_pow_two_R2_H2_R1
