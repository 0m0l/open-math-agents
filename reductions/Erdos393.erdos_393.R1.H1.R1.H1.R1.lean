import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1

/-!
# A four-point radical estimate

The hard input is the asymptotic radical lower bound for the split binary
quartic XY(X-Y)(X+Y), corresponding to the points 0, ∞, 1 and -1.
At (c,a) the fourth factor costs at most 2c. Raising the estimate to
1+ε makes the exponent on c exactly 2+ε, leaving one power after cancellation.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1

/-- Uniform lower bound for the radical of a fixed binary quartic at primitive points. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ x y : ℕ, N ≤ x → 0 < y → y < x → Nat.Coprime x y →
    (x : ℝ) ^ (2 - δ) < (ABC.radical (x * y * (x - y) * (x + y)) : ℝ)

/-- Elementary prime support estimates from the union of the prime factor sets. -/
def H2 : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v →
    1 ≤ ABC.radical u ∧ ABC.radical (u * v) ≤ ABC.radical u * v

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H1_R1.H1 := by
  intro hq hr ε he
  have hp : 0 < 1 + ε := by linarith
  obtain ⟨N, hN⟩ := hq (ε / (1 + ε)) (div_pos he hp)
  refine ⟨max (N : ℝ) (2 ^ (1 + ε)), ?_⟩
  intro a b c ha hb hc hcop hsum
  have hac : a < c := by omega
  have hca : Nat.Coprime c a :=
    hcop (by simp : c ∈ ({a, b, c} : Set ℕ)) (by simp : a ∈ ({a, b, c} : Set ℕ)) hac.ne'
  obtain ⟨hl, hu⟩ := hr (a * b * c) (c + a) (by positivity) (by positivity)
  let r : ℝ := ABC.radical (a * b * c)
  have hr1 : 1 ≤ r := by unfold r; exact_mod_cast hl
  have hr0 : 0 < r := by linarith
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast hc
  by_cases hn : N ≤ c
  · have h := hN c a hn ha hac hca
    rw [show c - a = b by omega, show c * a * b = a * b * c by ring] at h
    have hbound : (c : ℝ) ^ (2 - ε / (1 + ε)) < 2 * r * c := by
      calc
        _ < _ := h
        _ ≤ r * ((c : ℝ) + a) := by unfold r; exact_mod_cast hu
        _ ≤ r * ((c : ℝ) + c) := by gcongr
        _ = _ := by ring
    have hpow := Real.rpow_lt_rpow (by positivity) hbound hp
    rw [← Real.rpow_mul hc0.le,
      show (2 - ε / (1 + ε)) * (1 + ε) = 1 + (1 + ε) by field_simp; ring,
      Real.rpow_add hc0, Real.rpow_one, Real.mul_rpow (by positivity) hc0.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le] at hpow
    exact (lt_of_mul_lt_mul_right hpow (by positivity)).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hsmall : (c : ℝ) < N := by exact_mod_cast lt_of_not_ge hn
    exact hsmall.trans_le ((le_max_left _ _).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr1 hp.le)))

end OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1
