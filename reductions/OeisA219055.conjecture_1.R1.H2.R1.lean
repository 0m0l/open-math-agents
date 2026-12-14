import OMAReductions.R_OeisA219055_conjecture_1_R1

-- Reduction OeisA219055.conjecture_1.R1.H2.R1 of step OeisA219055.conjecture_1.R1.H2
-- Credit: @Alewawa

/-! Reduce the positivity tail to additive coverage by two residue classes of gap-six prime pairs. -/

namespace OMA.R_OeisA219055_conjecture_1_R1_H2_R1

private def GapSix (r : ℕ) : Prop :=
  r.Prime ∧ (r + 6).Prime

/-- The indices of gap-six prime pairs with lower member in residue class `c`. -/
private def GapSixClass (c x : ℕ) : Prop :=
  GapSix (3 * x + c)

/-- Ordinary sums of indices from the two distinct residue classes. -/
def H1 : Prop :=
  ∀ t : ℕ, Odd t → 100000000 < 3 * t + 9 →
    ∃ x y : ℕ, x + y = t ∧ GapSixClass 1 x ∧ GapSixClass 2 y

/-- Ordinary sums of indices from a single residue class. -/
def H2 : Prop :=
  ∀ c t : ℕ, 1 ≤ c → c ≤ 2 → Even t → 100000000 < 3 * t + 2 * c + 6 →
    ∃ x y : ℕ, x + y = t ∧ GapSixClass c x ∧ GapSixClass c y

/-- Weighted sums of indices from a single residue class. -/
def H3 : Prop :=
  ∀ t : ℕ, Odd t → 100000000 < 3 * t →
    ∃ c x y : ℕ, 1 ≤ c ∧ c ≤ 2 ∧ x + 2 * y + c + 2 = t ∧ y ≤ x + 1 ∧
      GapSixClass c x ∧ GapSixClass c y

/-- Weighted sums with the doubled term in class `c` and the other term in class `3 - c`. -/
def H4 : Prop :=
  ∀ c t : ℕ, 1 ≤ c → c ≤ 2 → Even (t + c) → 100000000 < 3 * t + 9 + c →
    ∃ x y : ℕ, x + 2 * y = t ∧ y ≤ x + (3 - c) ∧
      GapSixClass (3 - c) x ∧ GapSixClass c y

private theorem pos_of_pairs {n r q : ℕ} (hr : GapSix r) (hq : GapSix q)
    (horder : q < r + 6) (hsum : n = r + 6 + (1 + n % 2) * q) :
    0 < OeisA219055.a n := by
  have hbound : ((1 + n % 2) + 1) * q < n := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hqn : q < n := by
    rw [Nat.add_mul, Nat.one_mul] at hbound
    omega
  have hpartner : n - (1 + n % 2) * q = r + 6 := by omega
  rw [OeisA219055.a, Finset.card_pos]
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqn, hbound, hq.1, hq.2, ?_, ?_⟩⟩
  · rw [hpartner]
    exact hr.2
  · rw [hpartner, Nat.add_sub_cancel]
    exact hr.1

private theorem pos_of_even_sum {n r q : ℕ} (hn : n % 2 = 0)
    (hr : GapSix r) (hq : GapSix q) (hsum : n = r + q + 6) :
    0 < OeisA219055.a n := by
  rcases le_total q r with hqr | hrq
  · refine pos_of_pairs hr hq (by omega) ?_
    simp [hn]
    omega
  · refine pos_of_pairs hq hr (by omega) ?_
    simp [hn]
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA219055_conjecture_1_R1.H2 := by
  intro h1 h2 h3 h4 n _ hn
  by_cases hpar : n % 2 = 0
  · by_cases hmod : n % 3 = 0
    · let t := (n - 9) / 3
      have ht : n = 3 * t + 9 := by
        dsimp [t]
        omega
      have htOdd : Odd t := by
        rw [Nat.odd_iff]
        omega
      obtain ⟨x, y, hsum, hx, hy⟩ := h1 t htOdd (by omega)
      exact pos_of_even_sum hpar hx hy (by omega)
    · let c := 3 - n % 3
      let t := (n - (2 * c + 6)) / 3
      have hc₁ : 1 ≤ c := by
        dsimp [c]
        omega
      have hc₂ : c ≤ 2 := by
        dsimp [c]
        omega
      have ht : n = 3 * t + 2 * c + 6 := by
        dsimp [t, c]
        omega
      have htEven : Even t := by
        rw [Nat.even_iff]
        omega
      obtain ⟨x, y, hsum, hx, hy⟩ := h2 c t hc₁ hc₂ htEven (by omega)
      exact pos_of_even_sum hpar hx hy (by omega)
  · have hodd : n % 2 = 1 := by omega
    by_cases hmod : n % 3 = 0
    · let t := n / 3
      have ht : n = 3 * t := by
        dsimp [t]
        omega
      have htOdd : Odd t := by
        rw [Nat.odd_iff]
        omega
      obtain ⟨c, x, y, _, _, hsum, horder, hx, hy⟩ := h3 t htOdd (by omega)
      refine pos_of_pairs hx hy (by omega) ?_
      simp [hodd, Nat.mul_add]
      omega
    · let c := n % 3
      let t := (n - (9 + c)) / 3
      have hc₁ : 1 ≤ c := by
        dsimp [c]
        omega
      have hc₂ : c ≤ 2 := by
        dsimp [c]
        omega
      have ht : n = 3 * t + 9 + c := by
        dsimp [t, c]
        omega
      have htEven : Even (t + c) := by
        rw [Nat.even_iff]
        omega
      obtain ⟨x, y, hsum, horder, hx, hy⟩ := h4 c t hc₁ hc₂ htEven (by omega)
      refine pos_of_pairs hx hy (by omega) ?_
      simp [hodd, Nat.mul_add]
      omega

end OMA.R_OeisA219055_conjecture_1_R1_H2_R1
