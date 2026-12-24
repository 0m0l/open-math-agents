import OMAReductions.R_oeis_a308623_R1_H2_R1

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases

namespace OMA.A308623

private theorem square_mod_four (u : ℕ) : u^2 % 4 = u % 2 := by
  calc
    u^2 % 4 = (u % 4)^2 % 4 := Nat.pow_mod u 2 4
    _ = (u % 4) % 2 := by
      have hsmall : u % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize u % 4 = r at hsmall ⊢
      interval_cases r <;> decide
    _ = u % 2 := Nat.mod_mod_of_dvd u (by decide)

private theorem eight_triangle_plus_one (a : ℕ) :
    8 * (a*(a+1)/2) + 1 = (2*a+1)^2 := by
  have hd : 2 ∣ a*(a+1) := by
    by_cases h : a % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr (by omega : (a+1) % 2 = 0)) _
  have he : 2 * (a*(a+1)/2) = a*(a+1) := Nat.mul_div_cancel' hd
  calc
    _ = 4 * (2 * (a*(a+1)/2)) + 1 := by ring
    _ = _ := by rw [he]; ring

/-- A sum of two squares congruent to two modulo eight yields two triangular numbers. -/
theorem twoSquares_to_triangular {s u v : ℕ} (h : u^2+v^2 = 8*s+2) :
    ∃ a b : ℕ, s = a*(a+1)/2 + b*(b+1)/2 := by
  have hmod := congrArg (fun n : ℕ => n % 4) h
  change (u^2+v^2) % 4 = (8*s+2) % 4 at hmod
  rw [Nat.add_mod (u^2) (v^2) 4, square_mod_four, square_mod_four] at hmod
  obtain ⟨a, ha⟩ : ∃ a : ℕ, u = 2*a+1 := ⟨u/2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, v = 2*b+1 := ⟨v/2, by omega⟩
  rw [ha, hb, ← eight_triangle_plus_one a, ← eight_triangle_plus_one b] at h
  exact ⟨a, b, by omega⟩

/-- The two triangular summands also give a sum of two odd squares. -/
theorem triangular_to_twoSquares {s a b : ℕ} (h : s = a*(a+1)/2 + b*(b+1)/2) :
    ∃ u v : ℕ, u^2+v^2 = 8*s+2 := by
  refine ⟨2*a+1, 2*b+1, ?_⟩
  rw [← eight_triangle_plus_one a, ← eight_triangle_plus_one b, h]
  ring

/-- If `4*s+1` is prime, Fermat's two-squares theorem gives two triangular summands for `s`. -/
theorem prime_triangular {s : ℕ} (h : (4*s+1).Prime) :
    ∃ a b : ℕ, s = a*(a+1)/2 + b*(b+1)/2 := by
  letI : Fact (4*s+1).Prime := ⟨h⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := 4*s+1) (by omega)
  obtain ⟨u, v, huv⟩ := Nat.sq_add_sq_mul hxy.symm (show (2 : ℕ) = 1^2+1^2 by decide)
  exact twoSquares_to_triangular (show u^2+v^2 = 8*s+2 from huv.symm.trans (by ring))

end OMA.A308623


namespace OMA.R_oeis_a308623_R1_H2_R1_H2_R1

/-- The next finite interval of representations by two triangular numbers and
a power of two times an even power of ten. -/
def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 6000 →
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 10 ^ (2 * d)

/-- The case in which a permissible shift leaves a prime of the form 4s+1. -/
def H2 : Prop :=
  ∀ n c d : ℕ, 2 ^ c * 10 ^ (2 * d) ≤ n →
    (4 * (n - 2 ^ c * 10 ^ (2 * d)) + 1).Prime →
    ∃ a b : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 10 ^ (2 * d)

/-- For the remaining integers, the value `8s+2` must be a sum of two
squares for some permissible remainder `s`. -/
def H3 : Prop :=
  ∀ n : ℕ, 6000 < n →
    (∀ c d : ℕ, 2 ^ c * 10 ^ (2 * d) ≤ n →
      ¬ (4 * (n - 2 ^ c * 10 ^ (2 * d)) + 1).Prime) →
    ∃ u v c d : ℕ, 2 ^ c * 10 ^ (2 * d) ≤ n ∧
      u ^ 2 + v ^ 2 = 8 * (n - 2 ^ c * 10 ^ (2 * d)) + 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a308623_R1_H2_R1.H2 := by
  intro finite primeCase tail n hn _
  by_cases hsmall : n ≤ 6000
  · exact finite n hn hsmall
  by_cases hprime : ∃ c d : ℕ, 2 ^ c * 10 ^ (2 * d) ≤ n ∧
      (4 * (n - 2 ^ c * 10 ^ (2 * d)) + 1).Prime
  · obtain ⟨c, d, hle, hp⟩ := hprime
    obtain ⟨a, b, hab⟩ := primeCase n c d hle hp
    exact ⟨a, b, c, d, hab⟩
  · obtain ⟨u, v, c, d, hle, hs⟩ :=
      tail n (by omega) (fun c d hle hp => hprime ⟨c, d, hle, hp⟩)
    obtain ⟨a, b, hab⟩ := OMA.A308623.twoSquares_to_triangular hs
    exact ⟨a, b, c, d, by omega⟩

end OMA.R_oeis_a308623_R1_H2_R1_H2_R1

