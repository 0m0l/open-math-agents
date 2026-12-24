import OMAReductions.R_CramerConjecture_cramer_conjecture_R1_H1_R1
import Mathlib

/-!
# Two tests on blocks of aligned cells

Credit: @TheBeems

Group L consecutive length-L cells into a block, where L is a quarter
of the tent radius rounded down. Cap each cell mass at L before summing.
The first test asks for spread on the block, allowing some empty cells.
The second compares that capped total with every individual cell mass,
allowing uniformly sparse blocks. Both estimates remain open.

Only the block containing the first aligned cell strictly after x + L
is tested. Many adjacent x share exactly the same block and cell size.
That cell lies in the rising part of the tent and has weight at least L.
-/

open ArithmeticFunction Finset

namespace OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ C₀ : ℕ, ∃ C a X : ℕ, C₀ ≤ C ∧ 1 ≤ C ∧ 1 ≤ a ∧ ∀ x : ℕ, X ≤ x →
    let h := ⌈(C : ℝ) * (Real.log (x : ℝ)) ^ 2⌉₊
    let L := h / 4
    let q := (x + L) / L + 1
    let b := q / L * L * L
    let M := fun i : ℕ => ∑ j ∈ range L, (Λ (b + i * L + j) : ℝ)
    4 ≤ h ∧ (L : ℝ) ^ 2 ≤ (a : ℝ) * ∑ i ∈ range L, min (L : ℝ) (M i)

def H2 : Prop :=
  ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ d X : ℕ, 1 ≤ d ∧ ∀ x : ℕ, X ≤ x →
    let h := ⌈(C : ℝ) * (Real.log (x : ℝ)) ^ 2⌉₊
    let L := h / 4
    let q := (x + L) / L + 1
    let b := q / L * L * L
    let M := fun i : ℕ => ∑ j ∈ range L, (Λ (b + i * L + j) : ℝ)
    ∀ k : ℕ, k < L →
      (∑ i ∈ range L, min (L : ℝ) (M i)) ≤ (d : ℝ) * L * M k

lemma cell_bound {x y L h : ℕ} (hxy : x + L ≤ y) (hyh : y + L ≤ x + h) :
    (L : ℝ) * (∑ j ∈ range L, (Λ (y + j) : ℝ)) ≤
      ∑ k ∈ range h, (Λ (x + k) : ℝ) * (k : ℝ) := by
  let shift (j : ℕ) := y - x + j
  let f (k : ℕ) := (Λ (x + k) : ℝ) * (k : ℝ)
  have hsub : (range L).image shift ⊆ range h := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    have hj' := mem_range.mp hj
    apply mem_range.mpr
    dsimp only [shift]
    omega
  have hinj : Set.InjOn shift (↑(range L) : Set ℕ) := by
    intro i _ j _ hij
    dsimp only [shift] at hij
    omega
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range L, f (shift j) := by
      apply Finset.sum_le_sum
      intro j _
      have e : x + shift j = y + j := by dsimp only [shift]; omega
      have hidx : L ≤ shift j := by dsimp only [shift]; omega
      dsimp only [f]
      rw [e, mul_comm (L : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hidx) vonMangoldt_nonneg
    _ = ∑ k ∈ (range L).image shift, f k := (Finset.sum_image (f := f) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
      mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1.H2 := by
  intro spread compareCells
  obtain ⟨C₀, h₀⟩ := compareCells
  obtain ⟨C, a, X, hC, hC', _, ha⟩ := spread C₀
  obtain ⟨d, Y, _, hd⟩ := h₀ C hC
  refine ⟨C, 49 * a * d, max X Y, hC', ?_⟩
  intro x hx
  let h := ⌈(C : ℝ) * (Real.log (x : ℝ)) ^ 2⌉₊
  let L := h / 4
  let q := (x + L) / L + 1
  let b := q / L * L * L
  let M := fun i : ℕ => ∑ j ∈ range L, (Λ (b + i * L + j) : ℝ)
  let S := ∑ i ∈ range L, min (L : ℝ) (M i)
  have hs : 4 ≤ h ∧ (L : ℝ) ^ 2 ≤ (a : ℝ) * S :=
    ha x (le_trans (le_max_left _ _) hx)
  have hh := hs.1
  have hL : 0 < L := by dsimp only [L]; omega
  have hsmall : h ≤ 7 * L := by dsimp only [L]; omega
  let k := q % L
  have hc : S ≤ (d : ℝ) * L * M k :=
    hd x (le_trans (le_max_right _ _) hx) k (Nat.mod_lt _ hL)
  have heq : b + k * L = q * L := by
    dsimp only [b, k]
    rw [← Nat.add_mul, Nat.mul_comm (q / L) L, Nat.add_comm, Nat.mod_add_div]
  have hpos : x + L ≤ q * L ∧ q * L + L ≤ x + h := by
    have he := Nat.mod_add_div (x + L) L
    have hl := Nat.mod_lt (x + L) hL
    have hfour : 4 * L ≤ h := by dsimp only [L]; omega
    rw [Nat.mul_comm q L]
    dsimp only [q]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let W := (∑ j ∈ range h, (Λ (x + j) : ℝ) * (j : ℝ)) +
    ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * ((h - j : ℕ) : ℝ)
  have hw : (L : ℝ) * M k ≤ W := by
    dsimp only [M, W]
    rw [heq]
    exact (cell_bound hpos.1 hpos.2).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)))
  have hw₀ : 0 ≤ W := by
    apply le_trans _ hw
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
  have ht : (h : ℝ) ≤ 7 * (L : ℝ) := by exact_mod_cast hsmall
  change (h : ℝ) ^ 2 ≤ (((49 * a * d : ℕ) : ℝ) + 1) * W
  calc
    _ ≤ (7 * (L : ℝ)) ^ 2 := by gcongr
    _ = 49 * (L : ℝ) ^ 2 := by ring
    _ ≤ 49 * ((a : ℝ) * S) := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
    _ ≤ 49 * ((a : ℝ) * ((d : ℝ) * L * M k)) := by gcongr
    _ = ((49 * a * d : ℕ) : ℝ) * ((L : ℝ) * M k) := by push_cast; ring
    _ ≤ ((49 * a * d : ℕ) : ℝ) * W := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw₀

end OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1_H2_R1
