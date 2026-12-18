import OMAReductions.R_oeis_a275300_R2

/-!
# Proof of `H1` of `reductions/oeis-a275300.R2.lean`

`H1`: if `3 n = 2 (u^2 + u v + v^2) + s^4 + 3 w^3` then `n = x^2 + y^2 + z^2 + w^3` with
`|y| ≤ x`, `|y| ≤ |z|` and `x + y + z = s^2`. (Reduction PR 303244 by @ddanila.)
Own proof (YevhenDiachenko0): `(s^2 - u + v)(s^2 + u - v) = s^4 - (u - v)^2` is divisible by 3,
so for `(a, b) = (u, v)` or `(-u, -v)` we have `s^2 - a + b = 3 y₀`. The triple
`(y₀ + a, y₀, y₀ - b)` has sum `s^2` and, since `3 (x^2 + y^2 + z^2) = (x + y + z)^2 +
2 (a^2 + a b + b^2)`, square sum `n - w^3`. Reordering it (the entry of least absolute value in
the middle, the larger of the other two first) gives `|y| ≤ x` and `|y| ≤ |z|`: the sum is
nonnegative.
-/

namespace OMA.W56_oeis_a275300_R2_H1

theorem key (y α β : ℤ) (h1 : |y| ≤ |α|) (h2 : |y| ≤ |β|) (h3 : β ≤ α)
    (h4 : 0 ≤ α + β + y) : |y| ≤ α := by
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases α with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases β with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [hy, ha] at h1 <;> rw [hy, hb] at h2 <;> rw [hy] <;> linarith

theorem pick (y α β : ℤ) (h1 : |y| ≤ |α|) (h2 : |y| ≤ |β|) (h4 : 0 ≤ α + β + y) :
    ∃ x z : ℤ, x + z = α + β ∧ x ^ 2 + z ^ 2 = α ^ 2 + β ^ 2 ∧ |y| ≤ x ∧ |y| ≤ |z| := by
  rcases le_total β α with h3 | h3
  · exact ⟨α, β, rfl, rfl, key y α β h1 h2 h3 h4, h2⟩
  · exact ⟨β, α, by ring, by ring, key y β α h2 h1 h3 (by linarith), h1⟩

theorem reorder (p q r : ℤ) (h : 0 ≤ p + q + r) :
    ∃ x y z : ℤ, x + y + z = p + q + r ∧ x ^ 2 + y ^ 2 + z ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 ∧
      |y| ≤ x ∧ |y| ≤ |z| := by
  by_cases hp : |p| ≤ |q| ∧ |p| ≤ |r|
  · obtain ⟨x, z, e1, e2, h3, h4⟩ := pick p q r hp.1 hp.2 (by linarith)
    exact ⟨x, p, z, by linarith, by linarith, h3, h4⟩
  by_cases hq : |q| ≤ |p| ∧ |q| ≤ |r|
  · obtain ⟨x, z, e1, e2, h3, h4⟩ := pick q p r hq.1 hq.2 (by linarith)
    exact ⟨x, q, z, by linarith, by linarith, h3, h4⟩
  have hr : |r| ≤ |p| ∧ |r| ≤ |q| := by
    rw [not_and_or, not_le, not_le] at hp hq
    constructor <;> rcases hp with h' | h' <;> rcases hq with h'' | h'' <;> linarith
  obtain ⟨x, z, e1, e2, h3, h4⟩ := pick r p q hr.1 hr.2 (by linarith)
  exact ⟨x, r, z, by linarith, by linarith, h3, h4⟩

theorem main : OMA.R_oeis_a275300_R2.H1 := by
  intro n w s u v h
  have hdiv : (3 : ℤ) ∣ ((s : ℤ) ^ 2 - u + v) * ((s : ℤ) ^ 2 + u - v) :=
    ⟨(n : ℤ) - (w : ℤ) ^ 3 - (u ^ 2 + v ^ 2), by linear_combination (-1 : ℤ) * h⟩
  obtain ⟨a, b, hab, h3⟩ : ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = u ^ 2 + u * v + v ^ 2 ∧
      (3 : ℤ) ∣ (s : ℤ) ^ 2 - a + b := by
    rcases Int.prime_three.dvd_or_dvd hdiv with h1 | h1
    · exact ⟨u, v, rfl, h1⟩
    · exact ⟨-u, -v, by ring, by rw [show (s : ℤ) ^ 2 - -u + -v = (s : ℤ) ^ 2 + u - v by ring]; exact h1⟩
  obtain ⟨y0, hy0⟩ := h3
  have hsum : (y0 + a) + y0 + (y0 - b) = (s : ℤ) ^ 2 := by linear_combination (-1 : ℤ) * hy0
  have h3G : 3 * ((y0 + a) ^ 2 + y0 ^ 2 + (y0 - b) ^ 2 + (w : ℤ) ^ 3) = 3 * (n : ℤ) := by
    linear_combination (-1 : ℤ) * h + 2 * hab - (3 * y0 + a - b + (s : ℤ) ^ 2) * hy0
  have hG : (y0 + a) ^ 2 + y0 ^ 2 + (y0 - b) ^ 2 + (w : ℤ) ^ 3 = (n : ℤ) := by linarith
  obtain ⟨x, y, z, e1, e2, hy, hz⟩ :=
    reorder (y0 + a) y0 (y0 - b) (by rw [hsum]; positivity)
  refine ⟨x, y, z, ⟨by linarith, hy, hz, ⟨(s : ℤ), by rw [e1, hsum]; ring⟩⟩, by rw [e1, hsum]⟩

end OMA.W56_oeis_a275300_R2_H1

theorem OMA.solution : OMA.R_oeis_a275300_R2.H1 := OMA.W56_oeis_a275300_R2_H1.main
