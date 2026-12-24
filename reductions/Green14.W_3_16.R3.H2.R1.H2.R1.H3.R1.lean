import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1
import Mathlib

/-! Split of the position of the first unequal reflection pair into 4 ranges. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [99, 115]. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 99 ≤ x → x ≤ 115 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [95, 98]. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 95 ≤ x → x ≤ 98 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [93, 94]. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 93 ≤ x → x ≤ 94 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- No avoiding colouring of {1,...,238} has at least two unequal reflection pairs, the first one
red at x and blue at 239 - x with x in [1, 92]. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ x y : ℕ, 1 ≤ x → x ≤ 92 → x < y → y ≤ 119 →
    c x = 0 → c (239 - x) = 1 → c (239 - y) ≠ c y →
    (∀ z : ℕ, 1 ≤ z → z < x → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1.H3 := by
  intro k1 k2 k3 k4 c hxy _ hav
  obtain ⟨x, y, hcut, ⟨hr, hb, hF⟩, hlt, hy, hne⟩ := hxy
  obtain ⟨h3, h16⟩ := hav
  have hhi : x.val ≤ 115 := hcut
  have hlo : 1 ≤ x.val := x.property.1
  let f : ℕ → Fin 2 := fun n => if h : 1 ≤ n ∧ n ≤ 238 then c ⟨n, h⟩ else 0
  have hf (z : Set.Icc (1 : ℕ) 238) : f z.val = c z := dif_pos z.property
  have hm (z : ℕ) (h1 : 1 ≤ z) (h2 : z ≤ 238) :
      f (239 - z) = c ⟨239 - z, ⟨by omega, by omega⟩⟩ := dif_pos ⟨by omega, by omega⟩
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have q1 : f x.val = 0 := (hf x).trans hr
  have q2 : f (239 - x.val) = 1 := (hm x.val hlo (by omega)).trans hb
  have q3 : f (239 - y.val) ≠ f y.val := by
    rw [hm y.val y.property.1 y.property.2, hf y]
    exact hne
  have q4 : ∀ z : ℕ, 1 ≤ z → z < x.val → f (239 - z) = f z := by
    intro z hz1 hz2
    have hz : z ≤ 238 := by omega
    rw [hm z hz1 hz, show f z = c ⟨z, ⟨hz1, hz⟩⟩ from dif_pos ⟨hz1, hz⟩]
    exact hF ⟨z, ⟨hz1, hz⟩⟩ hz2
  have q5 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, f (a + i * d) = 1 := by
    intro a d ha hd hend
    by_contra! hno
    apply h3
    refine ⟨a, d, ha, hd, hend, ?_⟩
    rintro z ⟨i, hi, hz⟩
    have h := hno i hi
    rw [← hz, hf z] at h
    exact (two (c z)).resolve_right h
  have q6 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, f (a + i * d) = 0 := by
    intro a d ha hd hend
    by_contra! hno
    apply h16
    refine ⟨a, d, ha, hd, hend, ?_⟩
    rintro z ⟨i, hi, hz⟩
    have h := hno i hi
    rw [← hz, hf z] at h
    exact (two (c z)).resolve_left h
  have hs : (99 ≤ x.val ∧ x.val ≤ 115) ∨ (95 ≤ x.val ∧ x.val ≤ 98) ∨ (93 ≤ x.val ∧ x.val ≤ 94) ∨ (1 ≤ x.val ∧ x.val ≤ 92) := by omega
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 f x.val y.val ha hb hlt hy q1 q2 q3 q4 q5 q6
  · exact k2 f x.val y.val ha hb hlt hy q1 q2 q3 q4 q5 q6
  · exact k3 f x.val y.val ha hb hlt hy q1 q2 q3 q4 q5 q6
  · exact k4 f x.val y.val ha hb hlt hy q1 q2 q3 q4 q5 q6

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1
