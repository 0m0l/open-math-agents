import OMAReductions.R_Erdos89_erdos_89_R3_H2_R1

/-!
# Rich lines and rich circles in the dyadic core of Erdős Problem 89

The dyadic core asks for `(2^k)^2 ≤ C^2 g(2^k)^2 k`, where `g(n)` is the minimal number of
distinct distances of `n` points in the plane. This reduction removes the two classical
degenerate configurations from an extremal set `P` with `2^k` points.

* `H1` (lines): the points of `P` on a line determine at least `m - 1` distinct distances,
  namely the distances from an extreme point, so `m ≤ D(P) + 1`.
* `H2` (circles): from a fixed point of `P` on a circle, every distance is attained by at most
  two further points of that circle, so `m ≤ 2 D(P) + 1`.
* `H3` (remaining case): the dyadic estimate for sets in which every line and every circle
  carries fewer than `2^k / √k` points, i.e. `k m^2 < (2^k)^2`.

If an extremal set has a line or a circle with `k m^2 ≥ (2^k)^2`, then `H1`/`H2` together with
`D(P) ≥ 1` give `(2^k)^2 ≤ 9 D(P)^2 k`; otherwise `H3` applies. The constant becomes `C + 3`.
-/

open scoped EuclideanGeometry

namespace OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R1

/-- Collinear points: `m` points of `P` on a line force at least `m - 1` distinct distances. -/
def H1 : Prop :=
  ∀ (P : Finset ℝ²) (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) →
    (P.filter fun p => a * p 0 + b * p 1 = c).card ≤ distinctDistances P + 1

/-- Concyclic points: `m` points of `P` on a circle force at least `(m - 1) / 2` distinct distances. -/
def H2 : Prop :=
  ∀ (P : Finset ℝ²) (o : ℝ²) (r : ℝ),
    (P.filter fun p => dist p o = r).card ≤ 2 * distinctDistances P + 1

/-- Remaining case: dyadic sets in which no line and no circle is rich. -/
def H3 : Prop :=
  ∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℝ², P.card = 2 ^ k →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      k * (P.filter fun p => a * p 0 + b * p 1 = c).card ^ 2 < (2 ^ k) ^ 2) →
    (∀ (o : ℝ²) (r : ℝ), k * (P.filter fun p => dist p o = r).card ^ 2 < (2 ^ k) ^ 2) →
    (2 ^ k) ^ 2 ≤ C ^ 2 * distinctDistances P ^ 2 * k

private theorem exists_minimizer (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ distinctDistances P = minimalDistinctDistances ℝ² n := by
  obtain ⟨P0, hP0⟩ := Infinite.exists_subset_card_eq ℝ² n
  have hne : {k : ℕ | ∃ points : Finset ℝ², points.card = n ∧ distinctDistances points = k}.Nonempty :=
    ⟨_, P0, hP0, rfl⟩
  obtain ⟨P, hP, hd⟩ := Nat.sInf_mem hne
  refine ⟨P, hP, ?_⟩
  unfold minimalDistinctDistances
  exact hd

private theorem dd_pos (P : Finset ℝ²) (h : 2 ≤ P.card) : 1 ≤ distinctDistances P := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  unfold distinctDistances distanceSet
  apply Finset.card_pos.mpr
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_offDiag.mpr
    (show (x, y).1 ∈ P ∧ (x, y).2 ∈ P ∧ (x, y).1 ≠ (x, y).2 from ⟨hx, hy, hxy⟩))⟩

private theorem rich_bound (k m D C s : ℕ) (hs : s ≤ 3) (hm : m ≤ s * D)
    (hlt : (2 ^ k) ^ 2 ≤ k * m ^ 2) : (2 ^ k) ^ 2 ≤ (C + 3) ^ 2 * D ^ 2 * k := by
  have h1 : s ^ 2 ≤ (C + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc (2 ^ k) ^ 2 ≤ k * m ^ 2 := hlt
    _ ≤ k * (s * D) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
    _ = s ^ 2 * D ^ 2 * k := by ring
    _ ≤ (C + 3) ^ 2 * D ^ 2 * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R1.H2 := by
  rintro h1 h2 ⟨C, k₀, h3⟩
  refine ⟨C + 3, k₀ + 1, fun k hk => ?_⟩
  obtain ⟨P, hP, hd⟩ := exists_minimizer (2 ^ k)
  rw [← hd]
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD1 : 1 ≤ distinctDistances P := dd_pos P (hP ▸ h2k)
  by_cases hl : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ¬ k * (P.filter fun p => a * p 0 + b * p 1 = c).card ^ 2 < (2 ^ k) ^ 2
  · obtain ⟨a, b, c, hab, hlt⟩ := hl
    have hm := h1 P a b c hab
    exact rich_bound k _ _ C 2 (by norm_num) (by omega) (Nat.le_of_not_lt hlt)
  by_cases hc : ∃ (o : ℝ²) (r : ℝ),
      ¬ k * (P.filter fun p => dist p o = r).card ^ 2 < (2 ^ k) ^ 2
  · obtain ⟨o, r, hlt⟩ := hc
    have hm := h2 P o r
    exact rich_bound k _ _ C 3 le_rfl (by omega) (Nat.le_of_not_lt hlt)
  push Not at hl hc
  have hmain := h3 k (by omega) P hP (fun a b c hab => hl a b c hab) hc
  have hC : C ^ 2 ≤ (C + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact hmain.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))

end OMA.R_Erdos89_erdos_89_R3_H2_R1_H2_R1
