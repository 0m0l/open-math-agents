import OMAReductions.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1

/-!
For the even target, the four transformed coordinates can be paired with
equal parities within each pair. Write them as s ± x and t ± y. Their
centers in the original cubes are 1 + 3s and 1 + 3t. The two offsets now
occur only through the diagonal binary quadratic form
(1 + 3s) x² + (1 + 3t) y². The center sum s + t is q modulo 3.

The hypotheses cover the exact cube-free target classes 4, 22 and 40
modulo 54. The last class is written as -14 modulo 54. The equivalence
below ensures no representations are lost by choosing equal-parity pairs.
-/

namespace OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1_H1_R1

private theorem from_paired {q s t x y : ℤ}
    (h : q = s + t + 3 * (s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 +
      (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2)) :
    3 * ((s + x) ^ 3 + (s - x) ^ 3 + (t + y) ^ 3 + (t - y) ^ 3) +
      3 * ((s + x) ^ 2 + (s - x) ^ 2 + (t + y) ^ 2 + (t - y) ^ 2) +
      ((s + x) + (s - x) + (t + y) + (t - y)) = 2 * q := by
  rw [h]
  ring

private theorem parity_term (x : ℤ) : 2 ∣ x ^ 3 + x ^ 2 := by
  rw [show x ^ 3 + x ^ 2 = x * x * (x + 1) by ring]
  have h : 2 ∣ x ∨ 2 ∣ x + 1 := by omega
  rcases h with h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_right h _

private theorem paired_centers {a b c d q : ℤ}
    (hab : a % 2 = b % 2) (hcd : c % 2 = d % 2)
    (h : 3 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) +
      3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + (a + b + c + d) = 2 * q) :
    ∃ s t x y : ℤ, q = s + t + 3 * (s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 +
      (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2) := by
  let s := (a + b) / 2
  let x := (a - b) / 2
  let t := (c + d) / 2
  let y := (c - d) / 2
  have ha : a = s + x := by dsimp [s, x]; omega
  have hb : b = s - x := by dsimp [s, x]; omega
  have hc : c = t + y := by dsimp [t, y]; omega
  have hd : d = t - y := by dsimp [t, y]; omega
  have h' := h
  rw [ha, hb, hc, hd] at h'
  refine ⟨s, t, x, y, ?_⟩
  have he : 2 * (s + t + 3 * (s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 +
      (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2)) = 2 * q := by
    linear_combination h'
  omega

private theorem exact_pair_form (q : ℤ) :
    (∃ a b c d : ℤ, 3 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) +
      3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + (a + b + c + d) = 2 * q) ↔
    (∃ s t x y : ℤ, q = s + t + 3 * (s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 +
      (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2)) := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    have hh : 2 ∣ 3 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) +
        3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      rw [show 3 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) +
        3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
        3 * ((a ^ 3 + a ^ 2) + (b ^ 3 + b ^ 2) + (c ^ 3 + c ^ 2) + (d ^ 3 + d ^ 2)) by ring]
      exact dvd_mul_of_dvd_right
        (dvd_add (dvd_add (dvd_add (parity_term a) (parity_term b)) (parity_term c)) (parity_term d)) _
    obtain ⟨k, hk⟩ := hh
    have ht : 2 ∣ a + b + c + d := ⟨q - k, by omega⟩
    by_cases hab : a % 2 = b % 2
    · exact paired_centers hab (by omega) h
    by_cases hac : a % 2 = c % 2
    · exact paired_centers (a := a) (b := c) (c := b) (d := d)
        hac (by omega) (by linear_combination h)
    · exact paired_centers (a := a) (b := d) (c := b) (d := c)
        (by omega) (by omega) (by linear_combination h)
  · rintro ⟨s, t, x, y, h⟩
    exact ⟨s + x, s - x, t + y, t - y, from_paired h⟩

/-- Target 4 modulo 54, with center sum 0 modulo 3. -/
def H1 : Prop :=
  ∀ d : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 54 * d + 4) →
    ∃ s z x y : ℤ,
      let t := 3 * z - s
      d = z + s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 + (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2

/-- Target 22 modulo 54, with center sum 1 modulo 3. -/
def H2 : Prop :=
  ∀ d : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 54 * d + 22) →
    ∃ s z x y : ℤ,
      let t := 3 * z + 1 - s
      d = z + s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 + (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2

/-- Target 40 modulo 54, with center sum -1 modulo 3. -/
def H3 : Prop :=
  ∀ d : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ 54 * d - 14) →
    ∃ s z x y : ℤ,
      let t := 3 * z - 1 - s
      d = z + s ^ 3 + s ^ 2 + t ^ 3 + t ^ 2 + (1 + 3 * s) * x ^ 2 + (1 + 3 * t) * y ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1.H1 := by
  intro h0 h1 hm q hq
  apply (exact_pair_form q).mpr
  have hnon := Int.emod_nonneg q (by decide : (3 : ℤ) ≠ 0)
  have hlt : q % 3 < 3 := Int.emod_lt_of_pos q (by decide)
  have he : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases he with he | he | he
  · let d := q / 3
    have hd : q = 3 * d := by dsimp [d]; omega
    obtain ⟨s, z, x, y, h⟩ := h0 d (by simpa only [show 54 * d + 4 = 18 * q + 4 by omega] using hq)
    dsimp only at h
    exact ⟨s, 3 * z - s, x, y, by linear_combination hd + 3 * h⟩
  · let d := q / 3
    have hd : q = 3 * d + 1 := by dsimp [d]; omega
    obtain ⟨s, z, x, y, h⟩ := h1 d (by simpa only [show 54 * d + 22 = 18 * q + 4 by omega] using hq)
    dsimp only at h
    exact ⟨s, 3 * z + 1 - s, x, y, by linear_combination hd + 3 * h⟩
  · let d := (q + 1) / 3
    have hd : q = 3 * d - 1 := by dsimp [d]; omega
    obtain ⟨s, z, x, y, h⟩ := hm d (by simpa only [show 54 * d - 14 = 18 * q + 4 by omega] using hq)
    dsimp only at h
    exact ⟨s, 3 * z - 1 - s, x, y, by linear_combination hd + 3 * h⟩

end OMA.R_wp_can_every_integer_be_written_as_a_sum_of_four_perfect_cubes_R1_H2_R1_H1_R1
