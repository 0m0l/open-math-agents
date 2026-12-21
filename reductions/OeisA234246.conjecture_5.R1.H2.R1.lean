import OMAReductions.R_OeisA234246_conjecture_5_R1

-- Reduction OeisA234246.conjecture_5.R1.H2.R1 of step OeisA234246.conjecture_5.R1.H2
-- Credit: @joce

/-!
# Totient differences in a square-producing pair

A summand equal to one or two has totient one. Pairs of totients
differing by two give a square by the identity a(a+2)+1=(a+1)^2.
After these cases, both totients are even. The midpoint and half
difference show a necessary gap bound for every remaining witness.
The two remaining hypotheses separate even and odd target sums.
-/

namespace OMA.R_OeisA234246_conjecture_5_R1_H2_R1

/-- For distinct positive even factors, a square one above their product
forces either the adjacent case or a squared difference at least four times
their sum. This rules out the interval between these two regimes. -/
theorem even_square_pair {a b : ℕ} (ha : Even a) (hb : Even b) (ha0 : 0 < a)
    (hab : a ≤ b) (hsq : IsSquare (a * b + 1)) :
    b = a + 2 ∨ 4 * (a + b) ≤ (b - a) ^ 2 := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show x ≤ y by omega)
  obtain ⟨r, hr⟩ := hsq
  have hr' : r ^ 2 = (x + x) * (x + d + (x + d)) + 1 := by
    simpa only [pow_two] using hr.symm
  let m := x + x + d
  have hidentity : r ^ 2 + d ^ 2 = m ^ 2 + 1 := by
    dsimp [m]
    nlinarith only [hr']
  by_cases hd1 : d = 1
  · left
    omega
  right
  have hd0 : d ≠ 0 := by
    intro hd
    simp only [hd, zero_pow (by decide : 2 ≠ 0), add_zero] at hidentity
    have hmr : m < r := by
      by_contra! h
      have hs := Nat.pow_le_pow_left h 2
      omega
    have hlo : (m + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hmr 2
    have hmpos : 0 < m := by dsimp [m]; omega
    nlinarith only [hidentity, hlo, hmpos]
  have hd2 : 2 ≤ d := by omega
  have hrm : r < m := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    have hds := Nat.pow_le_pow_left hd2 2
    omega
  obtain ⟨z, hz⟩ : ∃ z : ℕ, m = z + 1 := ⟨m - 1, by omega⟩
  have hbound : r ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hgap : 2 * m ≤ d ^ 2 := by
    rw [hz] at hidentity ⊢
    nlinarith only [hidentity, hbound]
  rw [show x + d + (x + d) - (x + x) = 2 * d by omega]
  dsimp [m] at hgap
  nlinarith only [hgap]

theorem adjacent_pair_square (a : ℕ) : IsSquare (a * (a + 2) + 1) := by
  refine ⟨a + 1, ?_⟩
  ring

/-- After the small and adjacent cases, precisely the far-apart
ordered even totient pairs can witness the square condition. -/
private theorem remaining_iff (n : ℕ)
    (h1 : ¬ IsSquare ((n - 1).totient + 1))
    (h2 : ¬ IsSquare ((n - 2).totient + 1))
    (hAdj : ∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2) :
    (∃ k, 0 < k ∧ k < n ∧ IsSquare (k.totient * (n - k).totient + 1)) ↔
      ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = n ∧ a.totient ≤ b.totient ∧
        4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
        IsSquare (a.totient * b.totient + 1) := by
  constructor
  · rintro ⟨a, ha, han, hs⟩
    let b := n - a
    have hb : 0 < b := by dsimp [b]; omega
    have hab : a + b = n := by dsimp [b]; omega
    have large : ∀ u v : ℕ, 0 < u → u + v = n →
        IsSquare (u.totient * v.totient + 1) → 2 < u := by
      intro u v hu huv h
      by_contra! hle
      have cases_u : u = 1 ∨ u = 2 := by omega
      rcases cases_u with rfl | rfl
      · have he : v = n - 1 := by omega
        exact h1 (by simpa [he] using h)
      · have he : v = n - 2 := by omega
        exact h2 (by simpa [he] using h)
    have ha2 := large a b ha hab hs
    have hs' : IsSquare (b.totient * a.totient + 1) := by simpa [mul_comm] using hs
    have hba : b + a = n := by omega
    have hb2 := large b a hb hba hs'
    by_cases horder : a.totient ≤ b.totient
    · have hgap := (even_square_pair (Nat.totient_even ha2) (Nat.totient_even hb2)
        (Nat.totient_pos.mpr ha) horder hs).resolve_left (hAdj a b ha hb hab)
      exact ⟨a, b, ha2, hb2, hab, horder, hgap, hs⟩
    · have horder' : b.totient ≤ a.totient := le_of_lt (lt_of_not_ge horder)
      have hgap := (even_square_pair (Nat.totient_even hb2) (Nat.totient_even ha2)
        (Nat.totient_pos.mpr hb) horder' hs').resolve_left (hAdj b a hb ha hba)
      exact ⟨b, a, hb2, ha2, hba, horder', hgap, hs'⟩
  · rintro ⟨a, b, ha, hb, hab, _, _, hsq⟩
    refine ⟨a, by omega, by omega, ?_⟩
    rw [show n - a = b by omega]
    exact hsq

/-- The remaining even sums, after checking small summands and adjacent totients. -/
def H1 : Prop :=
  ∀ n : ℕ, 407 < n → Even n →
    (¬ IsSquare ((n - 1).totient + 1)) →
    (¬ IsSquare ((n - 2).totient + 1)) →
    (∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2) →
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = n ∧ a.totient ≤ b.totient ∧
      4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
      IsSquare (a.totient * b.totient + 1)

/-- The remaining odd sums, after checking the same two families. -/
def H2 : Prop :=
  ∀ n : ℕ, 407 < n → Odd n →
    (¬ IsSquare ((n - 1).totient + 1)) →
    (¬ IsSquare ((n - 2).totient + 1)) →
    (∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2) →
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = n ∧ a.totient ≤ b.totient ∧
      4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
      IsSquare (a.totient * b.totient + 1)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_5_R1.H2 := by
  classical
  intro he ho n _ _ _ hn
  by_cases h1 : IsSquare ((n - 1).totient + 1)
  · exact ⟨1, by omega, by omega, by simpa using h1⟩
  by_cases h2 : IsSquare ((n - 2).totient + 1)
  · exact ⟨2, by omega, by omega, by simpa using h2⟩
  by_cases ha : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ b.totient = a.totient + 2
  · obtain ⟨a, b, ha, hb, hsum, htotient⟩ := ha
    refine ⟨a, ha, by omega, ?_⟩
    rw [show n - a = b by omega, htotient]
    exact adjacent_pair_square a.totient
  have hAdj : ∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2 :=
    fun a b ha' hb hsum heq => ha ⟨a, b, ha', hb, hsum, heq⟩
  apply (remaining_iff n h1 h2 hAdj).2
  rcases Nat.even_or_odd n with hEven | hOdd
  · exact he n hn hEven h1 h2 hAdj
  · exact ho n hn hOdd h1 h2 hAdj

end OMA.R_OeisA234246_conjecture_5_R1_H2_R1
