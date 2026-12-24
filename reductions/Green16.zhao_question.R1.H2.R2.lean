import OMAReductions.R_Green16_zhao_question_R1
import Mathlib.Data.ZMod.Basic

/-! Split the integer accuracy bounds into eleven indices and a construction in dyadic cubes. -/

-- Reduction Green16.zhao_question.R1.H2.R2 of step Green16.zhao_question.R1.H2
-- Credit: @para1lel

namespace OMA.R_Green16_zhao_question_R1_H2_R2

open Filter

private theorem g_mono_cube_scale : Monotone Green16.g := by
  intro n m hnm
  let sizes (k : ℕ) := {a : ℕ | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 k ∧ Green16.ZhaoSolutionFree A ∧ A.card = a}
  change sSup (sizes n) ≤ sSup (sizes m)
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, by simp [Green16.ZhaoSolutionFree], rfl⟩
  · rintro _ ⟨A, hAn, hA, rfl⟩
    apply le_csSup
    · refine ⟨(Finset.Icc 1 m).card, ?_⟩
      rintro _ ⟨B, hB, _, rfl⟩
      exact Finset.card_le_card hB
    · exact ⟨A, hAn.trans (Finset.Icc_subset_Icc_right hnm), hA, rfl⟩

private theorem dyadic_cube_scale (N L : ℕ) (hN : (6 * 2 ^ L) ^ 3 ≤ N) :
    ∃ m : ℕ, L ≤ m ∧ (6 * 2 ^ m) ^ 3 ≤ N ∧ N < (12 * 2 ^ m) ^ 3 := by
  let scale (n : ℕ) : ℕ := (6 * 2 ^ n) ^ 3
  have hmono : Monotone scale := fun _ _ h =>
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (pow_le_pow_right' (by decide) h)) 3
  have hex : ∃ n, N < scale n := by
    refine ⟨N, N.lt_two_pow_self.trans_le ?_⟩
    exact (show 2 ^ N ≤ 6 * 2 ^ N by omega).trans (Nat.le_self_pow (by decide) _)
  let u := Nat.find hex
  have hu : N < scale u := Nat.find_spec hex
  have hLu : L < u := by
    by_contra! h
    exact hu.not_ge ((hmono h).trans hN)
  let m := u - 1
  have hm : m + 1 = u := by dsimp [m]; omega
  refine ⟨m, by omega, le_of_not_gt (Nat.find_min hex (show m < u by omega)), ?_⟩
  have hhigh : N < scale (m + 1) := by rw [hm]; exact hu
  simpa only [scale, pow_succ (2 : ℕ) m, show 6 * (2 ^ m * 2) = 12 * 2 ^ m by omega] using hhigh

/-- A dyadic cube scale bound for every `k ≥ 11` implies the official integer bounds
for `j ≥ 11`. The input at `k = 2 * j + 1` absorbs the gap between scales. -/
private theorem official_accuracy_of_dyadic_cube_growth
    (h : ∀ k : ℕ, 11 ≤ k → ∀ᶠ m : ℕ in atTop,
      (2 ^ m) ^ (k - 2) ≤ Green16.g ((6 * 2 ^ m) ^ 3) ^ (k + 1)) :
    ∀ j : ℕ, 11 ≤ j → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      1 ≤ Green16.g N ∧ N ^ (j + 1) ≤ Green16.g N ^ (3 * (j + 1)) * N ^ 3 := by
  intro j hj
  let a := j - 2
  let b := j + 1
  let k := 2 * j + 1
  have hk : 11 ≤ k := by dsimp [k]; omega
  have hkb : k + 1 = 2 * b := by dsimp [k, b]; omega
  have hka : (k - 2) * 3 = 6 * a + 9 := by dsimp [k, a]; omega
  have hab : a + 3 = b := by dsimp [a, b]; omega
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (h k hk)
  let L := max m₀ (24 * a)
  refine ⟨(6 * 2 ^ L) ^ 3, fun N hN => ?_⟩
  obtain ⟨m, hm, hlow, hhigh⟩ := dyadic_cube_scale N L hN
  let q : ℕ := 2 ^ m
  have hq : 0 < q := pow_pos (by decide) _
  have hgrowth : q ^ (k - 2) ≤ Green16.g N ^ (k + 1) :=
    (hm₀ m ((le_max_left m₀ (24 * a)).trans hm)).trans
      (Nat.pow_le_pow_left (g_mono_cube_scale hlow) _)
  have hg1 : 1 ≤ Green16.g N := by
    by_contra! hg
    have hz : Green16.g N = 0 := by omega
    rw [hz, zero_pow (by omega)] at hgrowth
    exact (pow_pos hq _).not_ge hgrowth
  have hlarge : 12 ^ (6 * a) ≤ q ^ 9 := calc
    _ ≤ (2 ^ 4 : ℕ) ^ (6 * a) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (24 * a) := by rw [← pow_mul]; congr 1; omega
    _ ≤ q := pow_le_pow_right' (by decide) ((le_max_right m₀ (24 * a)).trans hm)
    _ ≤ q ^ 9 := Nat.le_self_pow (by decide) _
  have hgpow : q ^ (6 * a + 9) ≤ (Green16.g N ^ (3 * b)) ^ 2 := calc
    _ = (q ^ (k - 2)) ^ 3 := by rw [← pow_mul q (k - 2) 3, hka]
    _ ≤ (Green16.g N ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left hgrowth 3
    _ = (Green16.g N ^ (3 * b)) ^ 2 := by
      rw [← pow_mul (Green16.g N) (k + 1) 3, ← pow_mul (Green16.g N) (3 * b) 2, hkb]
      congr 1
      omega
  have hsquare : (N ^ a) ^ 2 ≤ (Green16.g N ^ (3 * b)) ^ 2 := calc
    _ ≤ (((12 * q) ^ 3) ^ a) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hhigh.le _) _
    _ = (12 * q) ^ (6 * a) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ = 12 ^ (6 * a) * q ^ (6 * a) := mul_pow _ _ _
    _ ≤ q ^ 9 * q ^ (6 * a) := Nat.mul_le_mul_right _ hlarge
    _ = q ^ (6 * a + 9) := by rw [← pow_add, Nat.add_comm 9]
    _ ≤ (Green16.g N ^ (3 * b)) ^ 2 := hgpow
  have hpow : N ^ a ≤ Green16.g N ^ (3 * b) :=
    (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2 : ℕ) ≠ 0)).mp hsquare
  refine ⟨hg1, ?_⟩
  change N ^ b ≤ Green16.g N ^ (3 * b) * N ^ 3
  calc
    N ^ b = N ^ a * N ^ 3 := by rw [← hab, pow_add]
    _ ≤ Green16.g N ^ (3 * b) * N ^ 3 := Nat.mul_le_mul_right _ hpow

/-- A quarter exponent with a vanishing loss implies the integer accuracy bound for `j ≤ 10`. -/
private theorem official_accuracy_of_quarter
    (hquarter : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 4 - ε) ≤ (Green16.g N : ℝ)) (j : ℕ) (hj : j ≤ 10) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      1 ≤ Green16.g N ∧ N ^ (j + 1) ≤ Green16.g N ^ (3 * (j + 1)) * N ^ 3 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hquarter (1 / 132) (by norm_num))
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : 0 < (N : ℝ) := by linarith
  have hg : (N : ℝ) ^ (8 / 33 : ℝ) ≤ (Green16.g N : ℝ) := by
    simpa only [show (1 / 4 : ℝ) - 1 / 132 = 8 / 33 by norm_num] using hN₀ N (by omega)
  have hg1 : (1 : ℝ) ≤ (Green16.g N : ℝ) := (Real.one_le_rpow hN1 (by norm_num)).trans hg
  refine ⟨by exact_mod_cast hg1, ?_⟩
  let k := 3 * (j + 1)
  have hjR : (j : ℝ) ≤ 10 := by exact_mod_cast hj
  have hexp : ((j + 1 : ℕ) : ℝ) ≤ (8 / 33 : ℝ) * (k : ℝ) + ((3 : ℕ) : ℝ) := by
    dsimp [k]
    push_cast
    linarith
  have hleft := Real.rpow_le_rpow_of_exponent_le hN1 hexp
  simp only [Real.rpow_add hNpos, Real.rpow_mul hNpos.le, Real.rpow_natCast] at hleft
  have hright := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le (8 / 33 : ℝ)) hg k
  have hreal := hleft.trans (mul_le_mul_of_nonneg_right hright (pow_nonneg hNpos.le 3))
  exact_mod_cast hreal

/-- For every positive exponent loss, the near-quarter lower bound holds eventually. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ^ (1 / 4 - ε) ≤ (Green16.g N : ℝ)

/-- Weighted rigidity for a three-coordinate alphabet gives an integer set of the same size. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ A : Finset (Fin 3 → ZMod q),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A,
      (∀ i, x i + 2 * y i + 3 * z i = X i + 2 * Y i + 3 * Z i) →
      (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)) →
    A.card ≤ Green16.g ((6 * q) ^ 3)

/-- At dyadic moduli, construct weighted-rigid alphabets of the required size. -/
def H3 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Fin 3 → ZMod (2 ^ m)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A,
        (∀ i, x i + 2 * y i + 3 * z i = X i + 2 * Y i + 3 * Z i) →
        (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)) ∧
      (2 ^ m) ^ (k - 2) ≤ A.card ^ (k + 1)

theorem main : H1 → H2 → H3 → OMA.R_Green16_zhao_question_R1.H2 := by
  intro h1 h2 h3 j
  by_cases hj : j ≤ 10
  · exact official_accuracy_of_quarter h1 j hj
  suffices hgrowth : ∀ k : ℕ, 11 ≤ k → ∀ᶠ m : ℕ in atTop,
      (2 ^ m) ^ (k - 2) ≤ Green16.g ((6 * 2 ^ m) ^ 3) ^ (k + 1) by
    exact official_accuracy_of_dyadic_cube_growth hgrowth j (by omega)
  intro k hk
  filter_upwards [h3 k hk] with m hm
  obtain ⟨A, hA, hsize⟩ := hm
  have hq : 0 < (2 : ℕ) ^ m := pow_pos (by decide) _
  exact hsize.trans (Nat.pow_le_pow_left (h2 _ hq A hA) _)

end OMA.R_Green16_zhao_question_R1_H2_R2
