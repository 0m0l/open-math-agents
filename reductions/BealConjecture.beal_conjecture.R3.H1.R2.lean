import OMAReductions.R_BealConjecture_beal_conjecture_R3

/-! # Extracting powers from the right base in mixed Beal signatures -/

-- Credit: @papr1ka2
-- Apache-2.0

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2

private theorem extract_power (k : ℕ) (hk : 0 < k) (c : ℕ) :
    0 < c → ∃ u t : ℕ, 0 < u ∧ 0 < t ∧ c = u*t^k ∧
      ∀ v : ℕ, 1 < v → ¬ v^k ∣ u := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc
    by_cases free : ∀ v : ℕ, 1 < v → ¬ v^k ∣ c
    · exact ⟨c, 1, hc, by decide, by simp, free⟩
    push Not at free
    obtain ⟨v, hv, w, hw⟩ := free
    have hwpos : 0 < w := by
      by_contra! hz
      have : w = 0 := by omega
      simp [this] at hw
      omega
    have lower : 1 < v^k := Nat.one_lt_pow hk.ne' hv
    have small : w < c := by rw [hw]; nlinarith
    obtain ⟨u, t, hu, ht, hfactor, hfree⟩ := ih w small hwpos
    exact ⟨u, t*v, hu, Nat.mul_pos ht (by omega), by rw [hw, hfactor, mul_pow]; ring, hfree⟩

/-- The cubic field sieve forces three prime divisors of the denominator
parameter for the curve X⁵ + Y³ = 2¹¹. -/
def H1 : Prop := ∀ a b s : ℕ, 0 < a → 0 < b → a.Coprime b →
  a^5 + b^3 = (2*s^15)^11 → 1705 ∣ s

/-- After extraction, only right bases u free of (ij)-th powers are needed.
For the (3,5,11) curve with u = 2 the denominator parameter t must be a
multiple of 1705. The outstanding task is to exclude the indicated points. -/
def H2 : Prop := ∀ a b u t i j r : ℕ, 0 < a → 0 < b → 0 < u → 0 < t → a.Coprime b →
  (i = 4 ∨ (i.Prime ∧ Odd i)) → (j = 4 ∨ (j.Prime ∧ Odd j)) →
  (r = 4 ∨ (r.Prime ∧ Odd r)) → i < j →
  (∀ v : ℕ, 1 < v → ¬ v^(i*j) ∣ u) →
  (i = 3 → j = 5 → r = 11 → u = 2 → 1705 ∣ t) →
  ((a : ℚ)/(t : ℚ)^(j*r))^i + ((b : ℚ)/(t : ℚ)^(i*r))^j ≠ (u : ℚ)^r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3.H1 := by
  intro sieve curves a b c i j r ha hb hc hab hi hj hr hij eqn
  have ipos : 0 < i := hi.elim (by omega) (fun h => h.1.pos)
  have jpos : 0 < j := by omega
  obtain ⟨u, t, hu, ht, hct, hfree⟩ := extract_power (i*j) (Nat.mul_pos ipos jpos) c hc
  apply curves a b u t i j r ha hb hu ht hab hi hj hr hij hfree
  · rintro rfl rfl rfl rfl
    apply sieve b a t hb ha hab.symm
    simpa only [Nat.add_comm, hct] using eqn
  · have natEq : a^i + b^j = (u*t^(i*j))^r := hct ▸ eqn
    have ratEq : (a : ℚ)^i + (b : ℚ)^j = ((u : ℚ)*(t : ℚ)^(i*j))^r := by
      exact_mod_cast natEq
    have nonzero : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, show j*r*i = i*j*r by ring,
      show i*r*j = i*j*r by ring, ← add_div, ratEq, mul_pow, ← pow_mul,
      mul_div_cancel_right₀ _ (pow_ne_zero _ nonzero)]

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2
