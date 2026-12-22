import OMAStatements.S_oeis_a282863

namespace OMA.R_oeis_a282863_R2

/-- Positive fourth-power-free indices outside the multiples of four. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ n) → ¬ 4 ∣ n →
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2

/-- Lower-index equations for the remaining fourth-power-free inputs.
The second possibility comes from halving the four odd coordinates after subtracting one. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 4 ∣ 4*n) →
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧
      ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧
      ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2)

lemma square_mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  calc
    a^2 % 4 = (a%4)^2 % 4 := Nat.pow_mod _ _ _
    _ = (a%4)%2 := by
      have h := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases a % 4 <;> decide
    _ = a % 2 := Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)

lemma common_parity {n x y z w : ℕ} (h : 4*n = x^2 + y^2 + z^2 + w^2) :
    ∃ a b c d : ℕ,
      (x = 2*a ∧ y = 2*b ∧ z = 2*c ∧ w = 2*d) ∨
      (x = 2*a+1 ∧ y = 2*b+1 ∧ z = 2*c+1 ∧ w = 2*d+1) := by
  have hx := square_mod_four x
  have hy := square_mod_four y
  have hz := square_mod_four z
  have hw := square_mod_four w
  refine ⟨x/2, y/2, z/2, w/2, ?_⟩
  by_cases e : x % 2 = 0
  · left
    omega
  · right
    omega

lemma halve_square {A m : ℤ} (h : 8*A = (2*m)^2) : ∃ t : ℤ, A = 2*t^2 := by
  have hs : Even (m^2) := ⟨A, by nlinarith⟩
  obtain ⟨t, ht⟩ := (Int.even_pow.mp hs).1
  exact ⟨t, by rw [ht] at h; nlinarith⟩

/-- The descent at four is reversible, including at indices where the twice-square
equation alone has no solution. -/
lemma descend_four (n : ℕ) :
    (∃ x y z w : ℕ, 4*n = x^2 + y^2 + z^2 + w^2 ∧
      ∃ m : ℤ, (72*x^3 + (y-z)^3 : ℤ) = (2*m)^2) ↔
    (∃ a b c d : ℕ, n = a^2 + b^2 + c^2 + d^2 ∧
      ∃ t : ℤ, (72*a^3 + (b-c)^3 : ℤ) = 2*t^2) ∨
    (∃ a b c d : ℕ, n = 1 + a*(a+1) + b*(b+1) + c*(c+1) + d*(d+1) ∧
      ∃ t : ℤ, (9*(2*a+1)^3 + (b-c)^3 : ℤ) = 2*t^2) := by
  constructor
  · rintro ⟨x, y, z, w, hn, m, hm⟩
    obtain ⟨a, b, c, d, he | ho⟩ := common_parity hn
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      push_cast at hm
      left
      refine ⟨a, b, c, d, by nlinarith only [hn], halve_square (m := m) ?_⟩
      linear_combination hm
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
      push_cast at hm
      right
      refine ⟨a, b, c, d, by nlinarith only [hn], halve_square (m := m) ?_⟩
      linear_combination hm
  · rintro (⟨a,b,c,d,hn,t,ht⟩ | ⟨a,b,c,d,hn,t,ht⟩)
    · refine ⟨2*a, 2*b, 2*c, 2*d, by rw [hn]; ring, 2*t, ?_⟩
      push_cast
      linear_combination 8*ht
    · refine ⟨2*a+1, 2*b+1, 2*c+1, 2*d+1, by rw [hn]; ring, 2*t, ?_⟩
      push_cast
      linear_combination 8*ht

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282863.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨0, 0, 0, 0, by decide, 0, by decide⟩
    have pos : 0 < n := Nat.pos_of_ne_zero zero
    by_cases free : ∀ k : ℕ, 2 ≤ k → ¬ k^4 ∣ n
    · by_cases four : 4 ∣ n
      · obtain ⟨b, rfl⟩ := four
        exact (descend_four b).mpr (h2 b (by omega) free)
      · exact h1 n pos free four
    · push_neg at free
      obtain ⟨k, hk, b, hn⟩ := free
      have hpow : 1 < k^4 := one_lt_pow₀ (by omega) (by decide)
      have hb : 0 < b := by by_contra! h; simp_all
      have lt : b < n := by rw [hn]; nlinarith only [hpow, hb]
      obtain ⟨x,y,z,w,hs,m,hm⟩ := ih b lt
      refine ⟨k^2*x, k^2*y, k^2*z, k^2*w, by rw [hn, hs]; ring, (k:ℤ)^3*m, ?_⟩
      push_cast
      linear_combination (k:ℤ)^6 * hm

end OMA.R_oeis_a282863_R2
