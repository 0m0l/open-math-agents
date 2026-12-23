import OMAStatements.S_oeis_a219303

-- Reduction oeis-a219303.R2 of oeis-a219303.
-- Unconditionally proves the core structural properties of `g(x) = Nat.sqrt x * (x - Nat.sqrt x ^ 2)`:
--   1. Linear growth bound: `g x < 2 * x` for all `1 ≤ x`.
--   2. Exact contraction zone: for `2 ≤ Nat.sqrt x`, `g x < x ↔ x - Nat.sqrt x ^ 2 ≤ Nat.sqrt x + 1`.
--   3. Fixed-point classification: `g x = x ↔ x = 0 ∨ x = 8`.
--   4. Safe strong-induction descent-or-bounded principle (avoiding non-descending cycles like `n = 355`).
-- Reduces `OMA.S_oeis_a219303.main` to:
--   H1: boundedness of orbits for the finite base range `n ≤ 1000`;
--   H2: descent-or-boundedness outside the contraction zone for `1000 < n`.

namespace OMA.R_oeis_a219303_R2

open OMA.S_oeis_a219303

private theorem sqrt_sq_le (x : ℕ) : Nat.sqrt x ^ 2 ≤ x := by
  rw [sq]
  exact Nat.sqrt_le x

private theorem lt_succ_sqrt_sq (x : ℕ) : x < (Nat.sqrt x + 1) ^ 2 := by
  rw [sq]
  exact Nat.lt_succ_sqrt x

private theorem g_zero : g 0 = 0 := by simp [g]

private theorem g_eight : g 8 = 8 := by
  have hs : Nat.sqrt 8 = 2 := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.sqrt_lt']
      norm_num
    · rw [Nat.le_sqrt]
      norm_num
  simp [g, hs]

private theorem g_sq (s : ℕ) : g (s ^ 2) = 0 := by
  simp [g, Nat.sqrt_eq']

private theorem g_lt_two_mul {x : ℕ} (hx : 1 ≤ x) : g x < 2 * x := by
  dsimp [g]
  set s := Nat.sqrt x
  have hs_pos : 1 ≤ s := Nat.sqrt_pos.mpr hx
  have hs_le : s ^ 2 ≤ x := sqrt_sq_le x
  have hx_lt : x < (s + 1) ^ 2 := lt_succ_sqrt_sq x
  set r := x - s ^ 2
  have hrx : x = s ^ 2 + r := (Nat.add_sub_of_le hs_le).symm
  have hr_le : r ≤ 2 * s := by
    have : s ^ 2 + r < s ^ 2 + 2 * s + 1 := by
      calc s ^ 2 + r = x := hrx.symm
        _ < (s + 1) ^ 2 := hx_lt
        _ = s ^ 2 + 2 * s + 1 := by ring
    omega
  have h1 : s * r ≤ 2 * s ^ 2 := by
    calc s * r ≤ s * (2 * s) := Nat.mul_le_mul_left s hr_le
      _ = 2 * s ^ 2 := by ring
  have hs_cases : s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
  rcases hs_cases with hs1 | hs2 | hs3
  · have hsr1 : s * r = r := by rw [hs1, one_mul]
    rw [hs1] at hr_le hrx
    rw [hsr1, hrx]
    omega
  · have hsr2 : s * r = 2 * r := by rw [hs2]
    rw [hs2] at hr_le hrx
    rw [hsr2, hrx]
    omega
  · have hr_lt : s * r < 2 * (s ^ 2 + r) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · rw [hr0, mul_zero, add_zero]
        nlinarith
      · nlinarith
    rw [← hrx] at hr_lt
    exact hr_lt

private theorem g_contraction_iff {x : ℕ} (hs : 2 ≤ Nat.sqrt x) :
    g x < x ↔ x - Nat.sqrt x ^ 2 ≤ Nat.sqrt x + 1 := by
  dsimp [g]
  set s := Nat.sqrt x
  have hs_le : s ^ 2 ≤ x := sqrt_sq_le x
  set r := x - s ^ 2
  have hrx : x = s ^ 2 + r := (Nat.add_sub_of_le hs_le).symm
  have hsr : s * r = r * (s - 1) + r := by
    zify [show 1 ≤ s by omega]
    ring
  have hdiff : (s + 1) * (s - 1) + 1 = s ^ 2 := by
    zify [show 1 ≤ s by omega]
    ring
  have hdiff2 : (s + 2) * (s - 1) + 2 = s ^ 2 + s := by
    zify [show 1 ≤ s by omega]
    ring
  constructor
  · intro hlt
    by_contra hgt
    have hr_ge : s + 2 ≤ r := by omega
    have hmul : (s + 2) * (s - 1) ≤ r * (s - 1) := Nat.mul_le_mul_right (s - 1) hr_ge
    omega
  · intro hle
    have hmul : r * (s - 1) ≤ (s + 1) * (s - 1) := Nat.mul_le_mul_right (s - 1) hle
    omega

private theorem g_fixed_points (x : ℕ) : g x = x ↔ x = 0 ∨ x = 8 := by
  constructor
  · intro hfix
    dsimp [g] at hfix
    set s := Nat.sqrt x
    have hs_le : s ^ 2 ≤ x := sqrt_sq_le x
    have hx_lt : x < (s + 1) ^ 2 := lt_succ_sqrt_sq x
    set r := x - s ^ 2
    have hrx : x = s ^ 2 + r := (Nat.add_sub_of_le hs_le).symm
    rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
    · have hs_eq : s = 0 := by omega
      rw [hs_eq] at hx_lt hrx
      omega
    · have hsr' : s * r = r := by rw [hs1, one_mul]
      have hx' : x = 1 + r := by rw [hrx, hs1]; norm_num
      omega
    · have hsr : s * r = s ^ 2 + r := by rw [← hrx]; exact hfix
      have hsr2 : s * r = r * (s - 1) + r := by
        zify [show 1 ≤ s by omega]
        ring
      have hr_ge : s + 1 ≤ r := by
        by_contra hlt
        have hle : r ≤ s := by omega
        have hmul : r * (s - 1) ≤ s * (s - 1) := Nat.mul_le_mul_right (s - 1) hle
        have hlt_sq : s * (s - 1) < s ^ 2 := by
          zify [show 1 ≤ s by omega]
          nlinarith
        omega
      have hsub : (s - 1) * (r - (s + 1)) = 1 := by
        zify [show 1 ≤ s by omega, hr_ge]
        linarith
      have hs1_le : s - 1 ≤ 1 := Nat.le_of_dvd (by norm_num) ⟨r - (s + 1), hsub.symm⟩
      have hr1_le : r - (s + 1) ≤ 1 := by
        have hcomm : (r - (s + 1)) * (s - 1) = 1 := by rw [mul_comm]; exact hsub
        exact Nat.le_of_dvd (by norm_num) ⟨s - 1, hcomm.symm⟩
      have hs1_nz : s - 1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hsub
        omega
      have hr1_nz : r - (s + 1) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hsub
        omega
      have hs_eq : s = 2 := by omega
      have hr_eq : r = 4 := by omega
      rw [hs_eq, hr_eq] at hrx
      omega
  · rintro (rfl | rfl)
    · exact g_zero
    · exact g_eight

private theorem bounded_of_descent {n k B₀ : ℕ} (hB₀ : ∀ j : ℕ, g^[j] (g^[k] n) ≤ B₀) :
    ∃ B : ℕ, ∀ j : ℕ, g^[j] n ≤ B := by
  refine ⟨max B₀ ((Finset.range k).sup (fun i => g^[i] n)), ?_⟩
  intro j
  by_cases hjk : j < k
  · exact le_trans (Finset.le_sup (f := fun i => g^[i] n) (Finset.mem_range.mpr hjk))
      (le_max_right _ _)
  · have hge : k ≤ j := by omega
    have hj_eq : j = (j - k) + k := by omega
    rw [hj_eq, Function.iterate_add_apply]
    exact le_trans (hB₀ (j - k)) (le_max_left _ _)

/-- Finite base range `n ≤ 1000`: every orbit is bounded. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

/-- Outside the contraction zone for `1000 < n`, every orbit either eventually drops strictly
below `n` or is bounded. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2 →
    (∃ k : ℕ, 1 ≤ k ∧ g^[k] n < n) ∨ (∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219303.main := by
  intro h1 h2 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 1000
    · exact h1 n hn
    · have hn_gt : 1000 < n := by omega
      have hs_ge : 2 ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt]
        omega
      by_cases hcon : n - Nat.sqrt n ^ 2 ≤ Nat.sqrt n + 1
      · have hstep : g^[1] n < n := by
          simpa only [Function.iterate_one] using (g_contraction_iff hs_ge).mpr hcon
        obtain ⟨B₀, hB₀⟩ := ih (g^[1] n) hstep
        exact bounded_of_descent hB₀
      · have hgt_con : Nat.sqrt n + 1 < n - Nat.sqrt n ^ 2 := by omega
        rcases h2 n hn_gt hgt_con with ⟨k, _, hdrop⟩ | hbdd
        · obtain ⟨B₀, hB₀⟩ := ih (g^[k] n) hdrop
          exact bounded_of_descent hB₀
        · exact hbdd

end OMA.R_oeis_a219303_R2
