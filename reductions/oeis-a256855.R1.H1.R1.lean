import OMAReductions.R_oeis_a256855_R1
import Mathlib

-- Credit: @pankajarm
/-!
# A256855, the first representation of Sun

https://oeis.org/A256855. Statement by @divmxnd0x, parent reduction by @kernl (#38013).

Completing the squares and combining the first two coordinates gives
  12 n + 2 = (3(x+y))² + (3(y-x)+1)² + (6z+1)².
The key is to arrange that the first coordinate is large enough to recover
both x and y as nonnegative integers. Legendre's theorem gives the unrestricted
order. When a suitable square divides 12 n + 2 a binary rotation fixes the order.
For example d = 13 works with a = 5 and b = 12. Only H4 remains in the absence
of such a square divisor.
-/
namespace OMA.R_oeis_a256855_R1_H1_R1

/-- Three squares with the required divisibility and parity, without an order constraint. -/
def H1 : Prop := ∀ n : ℕ, ∃ u v w : ℕ, 12*n + 2 = u^2 + v^2 + w^2 ∧
  3 ∣ u ∧ w % 2 = 1

/-- Lift an ordered solution back to Sun's signed pentagonal representation. -/
def H2 : Prop := ∀ n u v w : ℕ, 12*n + 2 = u^2 + v^2 + w^2 → 3 ∣ u →
  w % 2 = 1 → v ≤ u + 1 → ∃ x y : ℕ, ∃ z : ℤ,
    (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

/-- Scale and rotate to enforce the order when the multiplier is a suitable norm. -/
def H3 : Prop := ∀ d a b : ℕ, d % 2 = 1 → d^2 = a^2 + b^2 → 3 ∣ b → a ≤ b →
  ∀ u v w : ℕ, 3 ∣ u → w % 2 = 1 → ∃ U V W : ℕ,
    d^2 * (u^2 + v^2 + w^2) = U^2 + V^2 + W^2 ∧ 3 ∣ U ∧ W % 2 = 1 ∧ V ≤ U + 1

/-- Residual ordered three-square problem after excluding all those square multiples. -/
def H4 : Prop := ∀ n : ℕ,
  (¬ ∃ d a b : ℕ, d % 2 = 1 ∧ d^2 % 12 = 1 ∧ d^2 ∣ 12*n + 2 ∧
    d^2 = a^2 + b^2 ∧ 3 ∣ b ∧ a ≤ b) →
  ∃ u v w : ℕ, 12*n + 2 = u^2 + v^2 + w^2 ∧ 3 ∣ u ∧ w % 2 = 1 ∧ v ≤ u + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a256855_R1.H1 := by
  intro rep lift rotate rest n
  by_cases h : ∃ d a b : ℕ, d % 2 = 1 ∧ d^2 % 12 = 1 ∧ d^2 ∣ 12*n + 2 ∧
      d^2 = a^2 + b^2 ∧ 3 ∣ b ∧ a ≤ b
  · obtain ⟨d,a,b,hd,h12,⟨m,hm⟩,hab,hb,hle⟩ := h
    have rem : m % 12 = 2 := by
      have he := congrArg (fun t : ℕ => t % 12) hm
      rw [Nat.mul_add_mod, Nat.mul_mod, h12, one_mul, Nat.mod_mod] at he
      exact he.symm
    obtain ⟨u,v,w,he,hu,hw⟩ := rep (m / 12)
    have hval : m = u^2 + v^2 + w^2 := by omega
    obtain ⟨U,V,W,hf,hU,hW,hV⟩ := rotate d a b hd hab hb hle u v w hu hw
    exact lift n U V W (by rw [hm, hval, hf]) hU hW hV
  · obtain ⟨u,v,w,he,hu,hw,hv⟩ := rest n h
    exact lift n u v w he hu hw hv

end OMA.R_oeis_a256855_R1_H1_R1
