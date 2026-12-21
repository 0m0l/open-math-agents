import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/- # Elimination of the three continuously variable Vega interaction densities

For the merged small-core eleven-cell problem of @sbeurms (#191470), separate the
near-pentagon contact. Away from contact six fixed rational triangles cover all
ordered edge triples with middle density at most 7/8. Above 7/8 both large
coordinates can approach one only when the cheap coordinate is at most 15/64.
The latter case admits a single parameter-free upper envelope: the total
deficit against (235/1000,1,1) is at least 235/1000, so deduct that amount
times the least of the three selected pair-products. No triangle-free hypothesis
is imposed on the eleven-cell array. This reduces one leaf, not the prize.
Credit: @damred.
-/
namespace VegaEnvelope

/-- Compared with the coordinatewise upper template (S,1,1), at least S units of density
must be missing. Every unit costs at least the minimum selected pair-product. The bound
also allows a negative algebraic lower approximation `m`. -/
theorem envelope (p q z S a b c m : ℝ)
    (hS : 0 ≤ S) (hp : p ≤ S) (hq : q ≤ 1) (hz : z ≤ 1)
    (hs : p+q+z ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm1 : m ≤ a*b) (hm2 : m ≤ b*c) (hm3 : m ≤ c*a) :
    p*a*b+q*b*c+z*c*a ≤ S*a*b+b*c+c*a-S*m := by
  by_cases hm : 0 ≤ m
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm1),
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hm2),
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hm3),
      mul_nonneg (sub_nonneg.mpr hs) hm]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg ha hb),
      mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hb hc),
      mul_nonneg (sub_nonneg.mpr hz) (mul_nonneg hc ha),mul_nonpos_of_nonneg_of_nonpos hS (le_of_not_ge hm)]


/-- Ordered Trybula triples lie below one of six rational triangles, or have a very cheap coordinate. -/
theorem ordered (s b a : ℝ) (hs : 0 ≤ s) (h1 : s ≤ b) (h2 : b ≤ a) (ha : a ≤ 1)
    (ht : s+a*b ≤ 1) :
    (s ≤ 619/1000 ∧ b ≤ 625/1000 ∧ a ≤ 1000/1000) ∨
    (s ≤ 610/1000 ∧ b ≤ 750/1000 ∧ a ≤ 750/1000) ∨
    (s ≤ 532/1000 ∧ b ≤ 750/1000 ∧ a ≤ 875/1000) ∨
    (s ≤ 454/1000 ∧ b ≤ 750/1000 ∧ a ≤ 1000/1000) ∨
    (s ≤ 438/1000 ∧ b ≤ 875/1000 ∧ a ≤ 875/1000) ∨
    (s ≤ 344/1000 ∧ b ≤ 875/1000 ∧ a ≤ 1000/1000) ∨ s ≤ 235/1000 := by
  have hb : 0 ≤ b := le_trans hs h1
  have hsa : s ≤ a := h1.trans h2
  have sq : s*s ≤ a*b := mul_le_mul hsa h1 hs (le_trans hs hsa)
  have golden : s ≤ 619/1000 := by
    by_contra! h
    nlinarith only [sq,ht,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h.le),h]
  have sub (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) : s ≤ 1-x*y := by
    have := mul_le_mul hxa hyb hy (le_trans hx hxa)
    linarith
  by_cases b1 : b ≤ 625/1000
  · exact Or.inl ⟨golden,b1,by linarith⟩
  have bg : 625/1000 ≤ b := le_of_lt (lt_of_not_ge b1)
  by_cases a1 : a ≤ 750/1000
  · have := sub (625/1000) (625/1000) (by norm_num) (by norm_num) (le_trans bg h2) bg
    exact Or.inr (Or.inl ⟨by linarith, h2.trans a1, a1⟩)
  have ag : 750/1000 ≤ a := le_of_lt (lt_of_not_ge a1)
  by_cases b2 : b ≤ 750/1000
  · by_cases a2 : a ≤ 875/1000
    · have := sub (750/1000) (625/1000) (by norm_num) (by norm_num) ag bg
      exact Or.inr (Or.inr (Or.inl ⟨by linarith,b2,a2⟩))
    · have := sub (875/1000) (625/1000) (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge a2)) bg
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,b2,by linarith⟩)))
  have bh : 750/1000 ≤ b := le_of_lt (lt_of_not_ge b2)
  by_cases b3 : b ≤ 875/1000
  · by_cases a3 : a ≤ 875/1000
    · have := sub (750/1000) (750/1000) (by norm_num) (by norm_num) ag bh
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,b3,a3⟩))))
    · have := sub (875/1000) (750/1000) (by norm_num) (by norm_num) (le_of_lt (lt_of_not_ge a3)) bh
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith,b3,by linarith⟩)))))
  have bh' : 875/1000 ≤ b := le_of_lt (lt_of_not_ge b3)
  have := sub (875/1000) (875/1000) (by norm_num) (by norm_num) (le_trans bh' h2) bh'
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

/-- Restore the labels, including ties, without presupposing which Trybula inequality is cheapest. -/
theorem classify (p q z : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (ht : p+q*z ≤ 1) :
    (∃ (A B C : ℕ), (A,B,C) ∈ ([(344,875,1000), (344,1000,875), (438,875,875), (454,750,1000), (454,1000,750), (532,750,875), (532,875,750), (610,750,750), (619,625,1000), (619,1000,625), (625,619,1000), (625,1000,619), (750,454,1000), (750,532,875), (750,610,750), (750,750,610), (750,875,532), (750,1000,454), (875,344,1000), (875,438,875), (875,532,750), (875,750,532), (875,875,438), (875,1000,344), (1000,344,875), (1000,454,750), (1000,619,625), (1000,625,619), (1000,750,454), (1000,875,344)] : List (ℕ × ℕ × ℕ)) ∧ p ≤ (A:ℝ)/1000 ∧ q ≤ (B:ℝ)/1000 ∧ z ≤ (C:ℝ)/1000) ∨
    (p ≤ 235/1000 ∨ q ≤ 235/1000 ∨ z ≤ 235/1000) := by
  by_cases e0 : p ≤ q <;> by_cases e1 : p ≤ z <;> by_cases e2 : q ≤ z
  · rcases ordered p q z hp (by linarith) (by linarith) hz1 (by simpa [mul_comm] using ht) with h|h|h|h|h|h|h
    · exact Or.inl ⟨619,625,1000,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨610,750,750,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨532,750,875,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨454,750,1000,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨438,875,875,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inl ⟨344,875,1000,by decide,h.1,h.2.1,h.2.2⟩
    · exact Or.inr (Or.inl h)
  · rcases ordered p z q hp (by linarith) (by linarith) hq1 (by simpa [mul_comm] using ht) with h|h|h|h|h|h|h
    · exact Or.inl ⟨619,1000,625,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨610,750,750,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨532,875,750,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨454,1000,750,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨438,875,875,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inl ⟨344,1000,875,by decide,h.1,h.2.2,h.2.1⟩
    · exact Or.inr (Or.inl h)
  · exfalso; linarith
  · rcases ordered z p q hz (by linarith) (by linarith) hq1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show z ≤ p by linarith)) (sub_nonneg.mpr hq1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨625,1000,619,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨750,750,610,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨750,875,532,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨750,1000,454,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨875,875,438,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inl ⟨875,1000,344,by decide,h.2.1,h.2.2,h.1⟩
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases ordered q p z hq (by linarith) (by linarith) hz1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show q ≤ p by linarith)) (sub_nonneg.mpr hz1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨625,619,1000,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨750,610,750,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨750,532,875,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨750,454,1000,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨875,438,875,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨875,344,1000,by decide,h.2.1,h.1,h.2.2⟩
    · exact Or.inr (Or.inr (Or.inl h))
  · exfalso; linarith
  · rcases ordered q z p hq (by linarith) (by linarith) hp1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show q ≤ p by linarith)) (sub_nonneg.mpr hz1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨1000,619,625,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨750,610,750,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨875,532,750,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨1000,454,750,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨875,438,875,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inl ⟨1000,344,875,by decide,h.2.2,h.1,h.2.1⟩
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases ordered z q p hz (by linarith) (by linarith) hp1 (by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (show z ≤ p by linarith)) (sub_nonneg.mpr hq1)]) with h|h|h|h|h|h|h
    · exact Or.inl ⟨1000,625,619,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨750,750,610,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨875,750,532,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨1000,750,454,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨875,875,438,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inl ⟨1000,875,344,by decide,h.2.2,h.2.1,h.1⟩
    · exact Or.inr (Or.inr (Or.inr h))

end VegaEnvelope

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
/-- The pentagonal-contact sector, using just the weaker total-core density inequality. -/
def H1 : Prop :=
  ∀ (w : Fin 11 → ℝ) (d01 d12 d20 : ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (w 0+w 1 ≤ 1/52 ∨ w 1+w 2 ≤ 1/52 ∨ w 2+w 0 ≤ 1/52) →
    0 ≤ d01 → d01 ≤ 1 → 0 ≤ d12 → d12 ≤ 1 → 0 ≤ d20 → d20 ≤ 1 →
    d01+d12+d20 ≤ 2 →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * (d01 * s 0 * s 1 + d12 * s 1 * s 2 + d20 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

/-- Six fixed rational upper triangles (and their relabelings), independent of any unknown edge density. -/
def H2 : Prop :=
  ∀ (w : Fin 11 → ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) →
    ∀ (A B C : ℕ), (A,B,C) ∈ ([(344,875,1000), (344,1000,875), (438,875,875), (454,750,1000), (454,1000,750), (532,750,875), (532,875,750), (610,750,750), (619,625,1000), (619,1000,625), (625,619,1000), (625,1000,619), (750,454,1000), (750,532,875), (750,610,750), (750,750,610), (750,875,532), (750,1000,454), (875,344,1000), (875,438,875), (875,532,750), (875,750,532), (875,875,438), (875,1000,344), (1000,344,875), (1000,454,750), (1000,619,625), (1000,625,619), (1000,750,454), (1000,875,344)] : List (ℕ × ℕ × ℕ)) →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

/-- The rank-sensitive, parameter-free upper template for the remaining high-high wedge. -/
def H3 : Prop :=
  ∀ (w : Fin 11 → ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) →
    ∀ (A B C : ℕ), (A,B,C) ∈ ([(235,1000,1000), (1000,235,1000), (1000,1000,235)] : List (ℕ × ℕ × ℕ)) →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 - (235/1000)*min (s 0*s 1) (min (s 1*s 2) (s 2*s 0)) +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro hc hf hr w p q z hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hp hp1 hq hq1 hz hz1 ht
  have hsumD : p+q+z ≤ 2 := by nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hz1)]
  by_cases hn : (w 0+w 1 ≤ 1/52 ∨ w 1+w 2 ≤ 1/52 ∨ w 2+w 0 ≤ 1/52)
  · exact hc w p q z hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hn hp hp1 hq hq1 hz hz1 hsumD
  push Not at hn
  have hb : (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) := ⟨hn.1.le,hn.2.1.le,hn.2.2.le⟩
  rcases VegaEnvelope.classify p q z hp hp1 hq hq1 hz hz1 ht with ⟨A,B,C,hin,h0,h1,h2⟩|hl
  · obtain ⟨s,hs,hm,he⟩ := hf w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb A B C hin
    refine ⟨s,hs,hm,?_⟩
    nlinarith only [he,mul_le_mul_of_nonneg_right h0 (mul_nonneg (hs 0).1 (hs 1).1),
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (hs 1).1 (hs 2).1),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (hs 2).1 (hs 0).1)]
  rcases hl with h|h|h
  · obtain ⟨s,hs,hm,he⟩ := hr w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb 235 1000 1000 (by decide)
    refine ⟨s,hs,hm,?_⟩
    let m : ℝ := min (s 0*s 1) (min (s 1*s 2) (s 2*s 0))
    have m0 : m ≤ s 0*s 1 := min_le_left ..
    have m1 : m ≤ s 1*s 2 := (min_le_right ..).trans (min_le_left ..)
    have m2 : m ≤ s 2*s 0 := (min_le_right ..).trans (min_le_right ..)
    have key := VegaEnvelope.envelope p q z (235/1000) (s 0) (s 1) (s 2) m (by norm_num) h hq1 hz1 (by linarith : p+q+z ≤ 2) (hs 0).1 (hs 1).1 (hs 2).1 m0 m1 m2
    dsimp [m] at key
    norm_num at he
    nlinarith only [he,key]
  · obtain ⟨s,hs,hm,he⟩ := hr w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb 1000 235 1000 (by decide)
    refine ⟨s,hs,hm,?_⟩
    let m : ℝ := min (s 0*s 1) (min (s 1*s 2) (s 2*s 0))
    have m0 : m ≤ s 0*s 1 := min_le_left ..
    have m1 : m ≤ s 1*s 2 := (min_le_right ..).trans (min_le_left ..)
    have m2 : m ≤ s 2*s 0 := (min_le_right ..).trans (min_le_right ..)
    have key := VegaEnvelope.envelope q z p (235/1000) (s 1) (s 2) (s 0) m (by norm_num) h hz1 hp1 (by linarith : q+z+p ≤ 2) (hs 1).1 (hs 2).1 (hs 0).1 m1 m2 m0
    dsimp [m] at key
    norm_num at he
    nlinarith only [he,key]
  · obtain ⟨s,hs,hm,he⟩ := hr w hw hsum hcore horder hA hB hA0 hA1 hA2 hB0 hB1 hB2 hC0 hC1 hC2 hC3 hC4 hC5 hb 1000 1000 235 (by decide)
    refine ⟨s,hs,hm,?_⟩
    let m : ℝ := min (s 0*s 1) (min (s 1*s 2) (s 2*s 0))
    have m0 : m ≤ s 0*s 1 := min_le_left ..
    have m1 : m ≤ s 1*s 2 := (min_le_right ..).trans (min_le_left ..)
    have m2 : m ≤ s 2*s 0 := (min_le_right ..).trans (min_le_right ..)
    have key := VegaEnvelope.envelope z p q (235/1000) (s 2) (s 0) (s 1) m (by norm_num) h hp1 hq1 (by linarith : z+p+q ≤ 2) (hs 2).1 (hs 0).1 (hs 1).1 m2 m0 m1
    dsimp [m] at key
    norm_num at he
    nlinarith only [he,key]

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
