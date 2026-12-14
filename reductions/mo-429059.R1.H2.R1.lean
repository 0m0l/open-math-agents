import OMAReductions.R_mo_429059_R1

-- Credit: @kimihiro64
/-!
# Empirical marginals and a quadratic discrepancy test for smooth pairs

For the sieve in @artnoage's PR 180823, fix each local weight at the
frequency of divisibility in A, so all singleton discrepancies vanish.
Take the largest allowed odd truncation. H1 is a lower bound on the product
of the complementary marginal probabilities. H2 is a weighted second
moment, suitable for expanding the squares into counts of pairs in A.

For a subset S with model weight w, an error E contributes E^2 / w.
When w vanishes, so does the actual intersection count. Cauchy-Schwarz
thus bounds the square of the total absolute error by the second moment
times the total model mass, which is at most 1 / V. The same V controls
the truncation loss by (1 + 2g)(1 - g)^2 ≤ 1.

This gives sufficient conditions. Neither analytic estimate is assumed
to follow from distribution of primes in arithmetic progressions.
-/

namespace OMA.R_mo_429059_R1_H2_R1

open Finset
open scoped Classical

private theorem mass (P : Finset ℕ) (g : ℕ → ℝ) (k : ℕ)
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k), ∏ p ∈ S, g p) *
      (∏ p ∈ P, (1 - g p)) ≤ 1 := by
  have hle : (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k), ∏ p ∈ S, g p) ≤
      ∏ p ∈ P, (1 + g p) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun S _ _ => prod_nonneg fun p _ => (hg p).1)
  apply le_trans (mul_le_mul_of_nonneg_right hle
    (prod_nonneg fun p _ => sub_nonneg.mpr (hg p).2))
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _p ∈ P, (1 : ℝ) := by
      apply prod_le_prod
      · intro p _
        have := hg p
        exact mul_nonneg (by linarith) (sub_nonneg.mpr this.2)
      · intro p _
        nlinarith [sq_nonneg (g p)]
    _ = 1 := by simp

private theorem tail (P : Finset ℕ) (g : ℕ → ℝ) (k : ℕ)
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hv : 0 < ∏ p ∈ P, (1 - g p))
    (hb : 4 ≤ (2 : ℝ) ^ k * (∏ p ∈ P, (1 - g p)) ^ 3) :
    (∏ p ∈ P, (1 + 2 * g p)) ≤ (2 : ℝ) ^ k * (∏ p ∈ P, (1 - g p)) / 4 := by
  have h : (∏ p ∈ P, (1 + 2 * g p)) * (∏ p ∈ P, (1 - g p)) ^ 2 ≤ 1 := by
    rw [← prod_pow, ← prod_mul_distrib]
    calc
      _ ≤ ∏ _p ∈ P, (1 : ℝ) := by
        apply prod_le_prod
        · intro p _
          exact mul_nonneg (by linarith [(hg p).1]) (sq_nonneg _)
        · intro p _
          have h := mul_nonneg (sq_nonneg (g p)) (show 0 ≤ 3 - 2 * g p by linarith [(hg p).2])
          nlinarith only [h]
      _ = 1 := by simp
  apply le_of_mul_le_mul_right _ (pow_pos hv 2)
  apply h.trans
  nlinarith only [hb]

private theorem moment (T : Finset (Finset ℕ)) (w E : Finset ℕ → ℝ)
    (N V : ℝ) (hn : 0 ≤ N) (hv : 0 < V)
    (hw : ∀ S, 0 ≤ w S) (hz : ∀ S, w S = 0 → E S = 0)
    (massBound : (∑ S ∈ T, w S) * V ≤ 1)
    (variance : (∑ S ∈ T, (E S) ^ 2 / w S) ≤ N ^ 2 * V ^ 3 / 16) :
    (∑ S ∈ T, |E S|) ≤ N * V / 4 := by
  let f (S) := E S ^ 2 / w S
  have hf (S) : 0 ≤ f S := div_nonneg (sq_nonneg _) (hw S)
  have h := Real.sum_sqrt_mul_sqrt_le T hw hf
  have eq (S) : Real.sqrt (w S) * Real.sqrt (f S) = |E S| := by
    rw [← Real.sqrt_mul (hw S)]
    have aux : w S * f S = E S ^ 2 := by
      by_cases z : w S = 0
      · rw [z, hz S z]
        simp
      · dsimp [f]
        field_simp
    rw [aux, Real.sqrt_sq_eq_abs]
  simp_rw [eq] at h
  apply h.trans
  rw [← Real.sqrt_mul (sum_nonneg fun S _ => hw S)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (∑ S ∈ T, w S) * (N ^ 2 * V ^ 3 / 16) :=
      mul_le_mul_of_nonneg_left variance (sum_nonneg fun S _ => hw S)
    _ = (N * V / 4) ^ 2 * ((∑ S ∈ T, w S) * V) := by ring
    _ ≤ (N * V / 4) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) massBound

def H1 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    let P := (Finset.range z).filter Nat.Prime
    let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
    let V := ∏ p ∈ P, (1 - g p)
    let k := 2 * Nat.sqrt (Nat.log2 X) + 1
    4 ≤ (2 : ℝ) ^ k * V ^ 3

def H2 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    let P := (Finset.range z).filter Nat.Prime
    let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
    let V := ∏ p ∈ P, (1 - g p)
    let k := 2 * Nat.sqrt (Nat.log2 X) + 1
    (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k),
      (((A.filter fun n ↦ ∀ p ∈ S, p ∣ n * (2 * n + 1)).card : ℝ) -
        A.card * ∏ p ∈ S, g p) ^ 2 / (∏ p ∈ S, g p)) ≤ (A.card : ℝ) ^ 2 * V ^ 3 / 16

theorem main : H1 → H2 → OMA.R_mo_429059_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b, ?_⟩
  intro X hx
  have h := ha X (le_trans (le_max_left a b) hx)
  have h' := hb X (le_trans (le_max_right a b) hx)
  let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
  let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
  let A := (Finset.Icc X (2 * X)).filter fun n ↦
    ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
  let P := (Finset.range z).filter Nat.Prime
  let g := fun p : ℕ ↦ ((A.filter fun n ↦ p ∣ n * (2 * n + 1)).card : ℝ) / A.card
  let V := ∏ p ∈ P, (1 - g p)
  let k := 2 * Nat.sqrt (Nat.log2 X) + 1
  have hg (p : ℕ) : 0 ≤ g p ∧ g p ≤ 1 := by
    dsimp [g]
    refine ⟨by positivity, ?_⟩
    by_cases he : A.card = 0
    · simp [he]
    · apply (div_le_iff₀ (show 0 < (A.card : ℝ) by exact_mod_cast Nat.pos_of_ne_zero he)).mpr
      rw [one_mul]
      exact_mod_cast Finset.card_filter_le A _
  change 4 ≤ (2 : ℝ) ^ k * V ^ 3 at h
  have hv0 : 0 ≤ V := prod_nonneg fun p _ => sub_nonneg.mpr (hg p).2
  have hv : 0 < V := by
    refine lt_of_le_of_ne hv0 ?_
    intro eq
    rw [← eq] at h
    norm_num at h
  refine ⟨g, k, ?_, ⟨Nat.sqrt (Nat.log2 X), rfl⟩, le_rfl, tail P g k hg hv h, ?_⟩
  · intro p hp
    refine ⟨(hg p).1, lt_of_le_of_ne (hg p).2 ?_⟩
    intro one
    exact hv.ne' (Finset.prod_eq_zero hp (sub_eq_zero.mpr one.symm))
  let w := fun S : Finset ℕ ↦ ∏ p ∈ S, g p
  let E := fun S : Finset ℕ ↦
    ((A.filter fun n ↦ ∀ p ∈ S, p ∣ n * (2 * n + 1)).card : ℝ) - A.card * w S
  have hw (S) : 0 ≤ w S := prod_nonneg fun p _ => (hg p).1
  have hz (S) (zero : w S = 0) : E S = 0 := by
    have empty : (A.filter fun n ↦ ∀ p ∈ S, p ∣ n * (2 * n + 1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨ha', hdiv⟩ := hn
      have pos : 0 < (A.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (show A.Nonempty from ⟨n, ha'⟩)
      apply (show 0 < w S from ?_).ne' zero
      apply prod_pos
      intro p hp
      apply div_pos _ pos
      exact_mod_cast Finset.card_pos.mpr (show (A.filter fun m ↦ p ∣ m * (2 * m + 1)).Nonempty
        from ⟨n, mem_filter.mpr ⟨ha', hdiv p hp⟩⟩)
    simp [E, empty, zero]
  exact moment _ w E A.card V (Nat.cast_nonneg _) hv hw hz (mass P g k hg) h'

end OMA.R_mo_429059_R1_H2_R1
