import OMAReductions.R_oeis_a365367_R1_H1_R1_H2_R1

-- Step oeis-a365367.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365367.R1.H1.R1.H2.R1
-- Credit: @markgoho

open OMA.S_oeis_a365367

namespace OMA.A365367

def g (c : ℕ) : ℕ := (5 * c + 1) / 3

theorem f_nat (c : ℕ) : f (c : ℚ) = 5 / 3 * (c : ℚ) := by
  simp [f]

theorem f_step (c : ℕ) : f (5 / 3 * (c : ℚ)) = 5 / 3 * ((g c : ℕ) : ℚ) := by
  have hr : round (5 / 3 * (c : ℚ)) = ((g c : ℕ) : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    obtain ⟨k, hk⟩ : ∃ k, k = g c := ⟨_, rfl⟩
    rw [← hk]
    have h1 : 3 * k ≤ 5 * c + 1 := by rw [hk, g]; omega
    have h2 : 5 * c + 2 ≤ 3 * k + 3 := by rw [hk, g]; omega
    have h1' : (3 : ℚ) * k ≤ 5 * c + 1 := by exact_mod_cast h1
    have h2' : (5 : ℚ) * c + 2 ≤ 3 * k + 3 := by exact_mod_cast h2
    push_cast
    constructor <;> linarith
  rw [f, hr]
  push_cast
  rfl

theorem iter (n : ℕ) : ∀ j : ℕ, f^[j + 1] (n : ℚ) = 5 / 3 * ((g^[j] n : ℕ) : ℚ) := by
  intro j
  induction j with
  | zero => simpa using f_nat n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, f_step, Function.iterate_succ_apply']

theorem g_le (c : ℕ) : c ≤ g c := by
  rw [g]; omega

theorem iter_le (n : ℕ) : ∀ j : ℕ, n ≤ g^[j] n := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (g_le _)

theorem g_add (y w : ℕ) : g (y + 3 * w) = g y + 5 * w := by
  simp only [g]; omega

theorem lift : ∀ j r w : ℕ, g^[j] (r + 3 ^ j * w) = g^[j] r + 5 ^ j * w := by
  intro j
  induction j with
  | zero => intro r w; simp
  | succ j ih =>
    intro r w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show r + 3 ^ (j + 1) * w = r + 3 * (3 ^ j * w) by ring, g_add,
      show g r + 5 * (3 ^ j * w) = g r + 3 ^ j * (5 * w) by ring, ih]
    ring

theorem key (n j : ℕ) (hj : j < 8) : g^[j] n % 3 = g^[j] (n % 6561) % 3 := by
  have h6561 : 6561 = 3 ^ j * (3 * 3 ^ (7 - j)) := by interval_cases j <;> norm_num
  have hn : n = n % 6561 + 3 ^ j * ((3 * 3 ^ (7 - j)) * (n / 6561)) := by
    rw [← mul_assoc, ← h6561]; exact (Nat.mod_add_div n 6561).symm
  have h := congrArg (fun x => g^[j] x) hn
  rw [h, lift,
    show 5 ^ j * (3 * 3 ^ (7 - j) * (n / 6561)) = 3 * (5 ^ j * 3 ^ (7 - j) * (n / 6561)) by ring,
    Nat.add_mul_mod_self_left]

theorem table : ∀ r ∈ ({89, 170, 251, 332, 413, 575, 737, 818, 899, 980, 1061, 1142, 1304, 1466, 1547, 1628, 1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438, 2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167, 3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058, 4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706, 4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678, 5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407, 6488} : Finset ℕ), ∃ j < 8, g^[j] r % 3 = 0 := by
  decide +kernel

end OMA.A365367

theorem OMA.solution : OMA.R_oeis_a365367_R1_H1_R1_H2_R1.H1 := by
  intro n hn _ hmem
  obtain ⟨j, hj, h3⟩ := OMA.A365367.table _ hmem
  rw [← OMA.A365367.key n j hj] at h3
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h3
  have hle := OMA.A365367.iter_le n j
  refine ⟨j + 1, ?_, ?_⟩
  · rw [OMA.A365367.iter, ht]
    have : (5 / 3 * ((3 * t : ℕ) : ℚ)) = ((5 * t : ℕ) : ℚ) := by push_cast; ring
    rw [this]
    exact Rat.den_natCast _
  · rw [OMA.A365367.iter]
    have h1 : (n : ℚ) ≤ ((OMA.A365367.g^[j] n : ℕ) : ℚ) := by exact_mod_cast hle
    have h0 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
