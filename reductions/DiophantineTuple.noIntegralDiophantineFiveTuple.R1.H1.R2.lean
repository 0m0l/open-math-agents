import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1

-- Reduction R2 of step DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H1:
--   H1 (elementary stage): a hypothetical quintuple yields explicit square roots,
--      the regular-extension identities, the simultaneous Pell system and Euler gaps.
--   H2 (Baker stage): that Pell system with gaps has no solution.
-- Credit: @pdosmeng-droid

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2

def H1 : Prop :=
  ∀ a b c d e : ℕ, 0 < a → a < b → b < c → c < d → d < e →
    d = DiophantineTuple.regularExtension a b c → DiophantineTuple.IsIntegralDiophantineTuple {a, b, c, d, e} →
    ∃ r s t x y z w : ℕ,
      a * b + 1 = r ^ 2 ∧ a * c + 1 = s ^ 2 ∧ b * c + 1 = t ^ 2 ∧
      a * d + 1 = (a * t + r * s) ^ 2 ∧ b * d + 1 = (b * s + r * t) ^ 2 ∧
      c * d + 1 = (c * r + s * t) ^ 2 ∧
      a * e + 1 = x ^ 2 ∧ b * e + 1 = y ^ 2 ∧ c * e + 1 = z ^ 2 ∧ d * e + 1 = w ^ 2 ∧
      a * z ^ 2 + c = c * x ^ 2 + a ∧ b * z ^ 2 + c = c * y ^ 2 + b ∧
      d * z ^ 2 + c = c * w ^ 2 + d ∧
      s * t < c * r ∧ c + d + 2 * (c * r + s * t) ≤ e ∧ z * w < e * (c * r + s * t)

def H2 : Prop :=
  ∀ a b c d e r s t x y z w : ℕ, 0 < a → a < b → b < c → c < d → d < e →
    (a * b + 1 = r ^ 2 ∧ a * c + 1 = s ^ 2 ∧ b * c + 1 = t ^ 2 ∧
      a * d + 1 = (a * t + r * s) ^ 2 ∧ b * d + 1 = (b * s + r * t) ^ 2 ∧
      c * d + 1 = (c * r + s * t) ^ 2 ∧
      a * e + 1 = x ^ 2 ∧ b * e + 1 = y ^ 2 ∧ c * e + 1 = z ^ 2 ∧ d * e + 1 = w ^ 2 ∧
      a * z ^ 2 + c = c * x ^ 2 + a ∧ b * z ^ 2 + c = c * y ^ 2 + b ∧
      d * z ^ 2 + c = c * w ^ 2 + d ∧
      s * t < c * r ∧ c + d + 2 * (c * r + s * t) ≤ e ∧ z * w < e * (c * r + s * t)) →
    False

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1.H1 := by
  intro hH1 hH2
  intro a b c d e ha hab hbc hcd hde hd hT
  obtain ⟨r, s, t, x, y, z, w, h⟩ := hH1 a b c d e ha hab hbc hcd hde hd hT
  exact hH2 a b c d e r s t x y z w ha hab hbc hcd hde h

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2
