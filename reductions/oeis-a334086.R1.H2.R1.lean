import OMAReductions.R_oeis_a334086_R1

/-!
# The first 39 fourth-power shifts
Credit: @kimihiro64
See OEIS A334086 for the triangular-number identity. Mathlib's
`Nat.eq_sq_add_sq_iff` supplies the prime-valuation criterion.
-/

namespace OMA.R_oeis_a334086_R1_H2_R1

open OMA.S_oeis_a334086 (Rep)

private theorem square_mod_two (a : ℕ) : a ^ 2 % 2 = a % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  all_goals rw [pow_two, Nat.mul_mod, h] <;> decide

private theorem triangular_doubled (a : ℕ) :
    2 * (a * (a + 1) / 2) = a * (a + 1) := by
  have hz : (a * (a + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [h]
    · have h' : (a + 1) % 2 = 0 := by omega
      simp [h']
  omega

private theorem two_triangular_ordered (m a b : ℕ) (hle : b ≤ a)
    (hs : 4 * m + 1 = a ^ 2 + b ^ 2) :
    ∃ y z : ℕ, m = y * (y + 1) / 2 + z * (z + 1) / 2 := by
  have hp : (a % 2 + b % 2) % 2 = 1 := by
    have h := congrArg (fun t : ℕ => t % 2) hs
    rw [Nat.add_mod (a ^ 2) (b ^ 2), square_mod_two, square_mod_two] at h
    omega
  let d := a - b
  have hda : a = d + b := by dsimp [d]; omega
  have hys : (a + b) % 2 = 1 := by rw [Nat.add_mod]; exact hp
  have hzs : d % 2 = 1 := by omega
  let y := (a + b) / 2
  let z := d / 2
  have hy : 2 * y + 1 = a + b := by dsimp [y]; omega
  have hz : 2 * z + 1 = d := by dsimp [z]; omega
  have hf : (2 * y + 1) ^ 2 + (2 * z + 1) ^ 2 = 2 * (4 * m + 1) := by
    rw [hy, hz, hs, hda]
    ring
  exact ⟨y, z, by nlinarith [triangular_doubled y, triangular_doubled z]⟩

/-- For an admissible fourth-power shift, the classical parity test suffices. -/
theorem rep_of_shift (n x : ℕ) (hx : 2 * x ^ 4 ≤ n)
    (h : ∀ q ∈ (4 * (n - 2 * x ^ 4) + 1).primeFactors, q % 4 = 3 →
      Even (padicValNat q (4 * (n - 2 * x ^ 4) + 1))) : Rep n := by
  let m := n - 2 * x ^ 4
  obtain ⟨a, b, hs⟩ := Nat.eq_sq_add_sq_iff.mpr h
  have ht : ∃ y z : ℕ, m = y * (y + 1) / 2 + z * (z + 1) / 2 := by
    rcases le_total b a with hab | hab
    · exact two_triangular_ordered m a b hab hs
    · exact two_triangular_ordered m b a hab (by simpa only [add_comm (a ^ 2) (b ^ 2)] using hs)
  obtain ⟨y, z, hyz⟩ := ht
  have hn : n = 2 * x ^ 4 + m := by dsimp [m]; omega
  exact ⟨x, y, z, by rw [hn, hyz]; ac_rfl⟩

/-- Every nonrepresentation in the tail passes all 39 obstruction tests. -/
theorem obstructed_of_not_rep {n : ℕ} (hn : 4592329 < n) (hr : ¬ Rep n) :
    (∀ x : ℕ, x ≤ 38 →
    ∃ q ∈ (4 * (n - 2 * x ^ 4) + 1).primeFactors, q % 4 = 3 ∧
      ¬ Even (padicValNat q (4 * (n - 2 * x ^ 4) + 1))) := by
  classical
  intro x hx
  have hp : x ^ 4 ≤ (38 : ℕ) ^ 4 := Nat.pow_le_pow_left hx 4
  have hnum : 2 * (38 : ℕ) ^ 4 < 4592329 := by decide
  have hle : 2 * x ^ 4 ≤ n := by omega
  by_contra hb
  apply hr
  apply rep_of_shift n x hle
  intro q hq hm
  by_contra hodd
  exact hb ⟨q, hq, hm, hodd⟩

/-- The remaining even integers have an obstruction at every tested shift. -/
def H1 : Prop := ∀ n : ℕ, 4592329 < n → (∀ x : ℕ, x ≤ 38 →
    ∃ q ∈ (4 * (n - 2 * x ^ 4) + 1).primeFactors, q % 4 = 3 ∧
      ¬ Even (padicValNat q (4 * (n - 2 * x ^ 4) + 1))) → n % 2 = 0 → Rep n

/-- The remaining odd integers have an obstruction at every tested shift. -/
def H2 : Prop := ∀ n : ℕ, 4592329 < n → (∀ x : ℕ, x ≤ 38 →
    ∃ q ∈ (4 * (n - 2 * x ^ 4) + 1).primeFactors, q % 4 = 3 ∧
      ¬ Even (padicValNat q (4 * (n - 2 * x ^ 4) + 1))) → n % 2 = 1 → Rep n

theorem main : H1 → H2 → OMA.R_oeis_a334086_R1.H2 := by
  classical
  intro he ho n hn
  by_contra hr
  have hb := obstructed_of_not_rep hn hr
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact hr (he n hn hb h)
  · exact hr (ho n hn hb h)

end OMA.R_oeis_a334086_R1_H2_R1
