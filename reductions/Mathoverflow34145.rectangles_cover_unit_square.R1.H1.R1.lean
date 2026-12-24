import OMAReductions.R_Mathoverflow34145_rectangles_cover_unit_square_R1

/-!
# Area-preserving even/odd block decomposition (`16/45 + 4/45 = 4/9`) for Mathoverflow 34145 (`H1`)

Refines `OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1.H1` by partitioning the block
family `⋃_{j : ℕ} [3 · 4^j, 6 · 4^j)` into its disjoint even-index (`j = 2m`) and odd-index
(`j = 2m + 1`) subfamilies:
1. Unconditionally proves disjointness of all even-index and odd-index blocks.
2. Uses `first_blocks_hasSum` to evaluate the exact target width `4/9 = 16/45 + 4/45` matching the
   exact areas `8/45` and `2/45` of the even and odd subfamilies.
3. Translates the odd-block covering horizontally by `16/45` via `translate_mem` to assemble a
   single `Configuration` covering `[0, 4/9] × [0, 1/2]`.
-/

namespace OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1_H1_R1

open Real Mathoverflow34145 OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1

private lemma even_odd_first_blocks_disjoint {k a b : ℕ}
    (he : 3 * 4 ^ (2 * a) ≤ k) (he' : k < 6 * 4 ^ (2 * a))
    (ho : 3 * 4 ^ (2 * b + 1) ≤ k) (ho' : k < 6 * 4 ^ (2 * b + 1)) : False := by
  by_cases hab : a ≤ b
  · have hpow : (4 : ℕ) ^ (2 * a + 1) ≤ 4 ^ (2 * b + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    omega
  · have hpow : (4 : ℕ) ^ (2 * b + 2) ≤ 4 ^ (2 * a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2 * b + 2 = (2 * b + 1) + 1 by omega, pow_succ] at hpow
    omega

/-- Cover `[0, 16/45] × [0, 1/2]` using the even-index blocks `[3 · 4^(2m), 6 · 4^(2m))`. -/
def H1 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ, 0 ≤ x → x ≤ 16 / 45 → 0 ≤ y → y ≤ 1 / 2 →
    ∃ n m : ℕ, 3 * 4 ^ (2 * m) ≤ n + 1 ∧ n + 1 < 6 * 4 ^ (2 * m) ∧
      (x, y) ∈ (c.rect n).toSet

/-- Cover `[0, 4/45] × [0, 1/2]` using the odd-index blocks `[3 · 4^(2m+1), 6 · 4^(2m+1))`. -/
def H2 : Prop :=
  ∃ c : Configuration, ∀ x y : ℝ, 0 ≤ x → x ≤ 4 / 45 → 0 ≤ y → y ≤ 1 / 2 →
    ∃ n m : ℕ, 3 * 4 ^ (2 * m + 1) ≤ n + 1 ∧ n + 1 < 6 * 4 ^ (2 * m + 1) ∧
      (x, y) ∈ (c.rect n).toSet

theorem main : H1 → H2 → OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1.H1 := by
  intro h1 h2
  classical
  obtain ⟨cEven, hEven⟩ := h1
  obtain ⟨cOdd, hOdd⟩ := h2
  have hw : (2 : ℝ) * (∑' j : ℕ, ∑ k ∈ Finset.Ico ((3 : ℕ) * 4 ^ j) (6 * 4 ^ j),
      (1 / (k : ℝ)) * (1 / (k + 1))) = 4 / 9 := by
    rw [first_blocks_hasSum.tsum_eq]
    norm_num
  let place (n : ℕ) : Rectangle :=
    if ∃ m : ℕ, 3 * 4 ^ (2 * m) ≤ n + 1 ∧ n + 1 < 6 * 4 ^ (2 * m) then
      cEven.rect n
    else
      {cOdd.rect n with start := (16 / 45 + (cOdd.rect n).start.1, 0 + (cOdd.rect n).start.2)}
  let c : Configuration := {
    rect := place
    rect_width := fun n => by
      dsimp only [place]
      split
      · exact cEven.rect_width n
      · exact cOdd.rect_width n
    rect_height := fun n => by
      dsimp only [place]
      split
      · exact cEven.rect_height n
      · exact cOdd.rect_height n }
  refine ⟨c, fun x y hx0 hxW hy0 hyH => ?_⟩
  rw [hw] at hxW
  by_cases hleft : x ≤ 16 / 45
  · obtain ⟨n, m, hlo, hhi, hmem⟩ := hEven x y hx0 hleft hy0 hyH
    have hex : ∃ m : ℕ, 3 * 4 ^ (2 * m) ≤ n + 1 ∧ n + 1 < 6 * 4 ^ (2 * m) := ⟨m, hlo, hhi⟩
    refine ⟨n, 2 * m, hlo, hhi, ?_⟩
    simpa [c, place, hex] using hmem
  · obtain ⟨n, m, hlo, hhi, hmem⟩ := hOdd (x - 16 / 45) y (by linarith) (by linarith) hy0 hyH
    have hnex : ¬ ∃ a : ℕ, 3 * 4 ^ (2 * a) ≤ n + 1 ∧ n + 1 < 6 * 4 ^ (2 * a) := by
      rintro ⟨a, ha1, ha2⟩
      exact even_odd_first_blocks_disjoint ha1 ha2 hlo hhi
    refine ⟨n, 2 * m + 1, hlo, hhi, ?_⟩
    have htr := translate_mem hmem (16 / 45) 0
    simpa [c, place, hnex] using htr

end OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R1_H1_R1
