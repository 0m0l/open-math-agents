import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1

namespace OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1

open Filter

/-- Coarse constructive upper bound, with any fixed integer constant. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), ((1 : ℕ) : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (C : ℝ) * n)

/-- A weak lower bound on every representation. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
    ∏ i < k, a i = Nat.factorial n}), 2 * n ≤ b

/-- A recurrent feasible budget suffices for eventual construction with one
extra grid unit. Only existence of representations enters this transfer. -/
def H3 : Prop :=
  ∀ d r : ℕ, 1 ≤ d → (∃ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (r : ℝ) * n)) →
    ∀ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ ((r + 1 : ℕ) : ℝ) * n)

theorem main : H1 → H2 → H3 → OMA.R_Erdos390_erdos_390_R1_H2_R1.H2 := by
  classical
  let ends := fun n : ℕ => {b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
    ∏ i < k, a i = Nat.factorial n}
  let fits := fun d r n : ℕ => ∃ b ∈ ends n, (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (r : ℝ) * n
  rintro ⟨C, hC⟩ hlow transfer m hm
  change ∀ᶠ n : ℕ in atTop, fits 1 C n at hC
  change ∀ d r : ℕ, 1 ≤ d → (∃ᶠ n : ℕ in atTop, fits d r n) →
    ∀ᶠ n : ℕ in atTop, fits d (r + 1) n at transfer
  let d := 2 * m
  have hd : 1 ≤ d := by omega
  let P := fun r : ℕ => ∃ᶠ n : ℕ in atTop, fits d r n
  have hex : ∃ r : ℕ, P r := by
    refine ⟨d * C, Eventually.frequently ?_⟩
    filter_upwards [hC] with n hn
    obtain ⟨b, hb, h⟩ := hn
    refine ⟨b, hb, ?_⟩
    rw [Nat.cast_one, one_mul] at h
    rw [Nat.cast_mul d C, mul_assoc (d : ℝ) (C : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- The first recurrent grid point brackets all large minima to within two units.
  let r := Nat.find hex
  have upper := transfer d r hd (Nat.find_spec hex)
  have lower : ∀ᶠ n : ℕ in atTop, r = 0 ∨ ¬ fits d (r - 1) n := by
    by_cases hr : r = 0
    · exact Eventually.of_forall fun _ => Or.inl hr
    have h : ¬ P (r - 1) := Nat.find_min hex (show r - 1 < r by omega)
    have hn : ∀ᶠ n : ℕ in atTop, ¬ fits d (r - 1) n := not_frequently.mp h
    exact hn.mono fun _ h' => Or.inr h'
  let u := fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) * Real.log n
  have band : ∀ᶠ n : ℕ in atTop,
      ((r : ℝ) - 1) * n ≤ (d : ℝ) * u n ∧ (d : ℝ) * u n ≤ ((r : ℝ) + 1) * n := by
    filter_upwards [upper, lower, hlow, eventually_ge_atTop 2] with n hu hl hb hn
    obtain ⟨b, hmem, hfit⟩ := hu
    have hf : Erdos390.f n ∈ ends n := Nat.sInf_mem (show (ends n).Nonempty from ⟨b, hmem⟩)
    have hmin : Erdos390.f n ≤ b := Nat.sInf_le hmem
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    constructor
    · by_cases hr : r = 0
      · have hpos : 0 ≤ (Erdos390.f n : ℝ) - 2 * n := sub_nonneg.mpr (by exact_mod_cast hb _ hf)
        rw [hr, Nat.cast_zero]
        exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
          (mul_nonneg (by positivity) (mul_nonneg hpos hlog))
      · have h : ¬ (d : ℝ) * u n ≤ ((r - 1 : ℕ) : ℝ) * n :=
          fun h => hl.resolve_left hr ⟨_, hf, h⟩
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h
        exact (lt_of_not_ge h).le
    · rw [Nat.cast_add, Nat.cast_one] at hfit
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr hmin) le_rfl) hlog)
        (by positivity)) hfit
  obtain ⟨N, hN⟩ := eventually_atTop.1 band
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro j k hj hjk
  have hj' := (le_max_left N 2).trans hj
  obtain ⟨lj, uj⟩ := hN j hj'
  obtain ⟨lk, uk⟩ := hN k (hj'.trans hjk)
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  change (m : ℝ) * |u j * k - u k * j| ≤ (j : ℝ) * k
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← abs_mul, abs_le]
  dsimp [d] at lj uj lk uk
  push_cast at lj uj lk uk
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lj hk0, mul_le_mul_of_nonneg_right uk hj0]
  · linarith only [mul_le_mul_of_nonneg_right uj hk0, mul_le_mul_of_nonneg_right lk hj0]

end OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1
