import FormalConjectures.OEIS.«78729»

/-!
The bounded prime witnesses are separated from the two unbounded problems.
Symmetric pairing gives a polynomial in a pronic number for even length and
a centered odd product for odd length.
-/

-- Credit: @pRizz
namespace OMA.R_OeisA78729_conjecture_R2

theorem outer_pair (k n : ℕ) :
    (∏ i ∈ Finset.range (n + 2), (k + i + 1)) =
      (∏ i ∈ Finset.range n, (k + 1 + i + 1)) * ((k + 1) * (k + n + 2)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ']
  have middle : (∏ i ∈ Finset.range n, (k + (i + 1) + 1)) =
      ∏ i ∈ Finset.range n, (k + 1 + i + 1) := by
    apply Finset.prod_congr rfl
    intro i _
    omega
  rw [middle]
  simp only [Nat.add_zero]
  ring

theorem centered_even (k m : ℕ) :
    (∏ i ∈ Finset.range (2 * m), (k + i + 1)) =
      ∏ j ∈ Finset.range m, ((k + m) * (k + m + 1) - j * (j + 1)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, outer_pair, ih, Finset.prod_range_succ]
    have center : k + 1 + m = k + (m + 1) := by omega
    rw [center]
    have factor : (k + (m + 1)) * (k + (m + 1) + 1) - m * (m + 1) =
        (k + 1) * (k + 2 * m + 2) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [factor]

theorem centered_odd (k m : ℕ) :
    (∏ i ∈ Finset.range (2 * m + 1), (k + i + 1)) =
      (k + m + 1) * ∏ j ∈ Finset.range m, ((k + m + 1)^2 - (j + 1)^2) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, outer_pair, ih,
      Finset.prod_range_succ]
    have center : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    rw [center]
    have factor : (k + (m + 1) + 1)^2 - (m + 1)^2 =
        (k + 1) * (k + (2 * m + 1) + 2) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [factor, mul_assoc]

private theorem vanishes_at_four : OeisA78729.a 4 = 0 := by
  classical
  unfold OeisA78729.a
  rw [dif_neg]
  rintro ⟨k, _, hp⟩
  have square : (∏ i ∈ Finset.range 4, (k + i + 1)) + 1 =
      (k^2 + 5 * k + 5) * (k^2 + 5 * k + 5) := by
    simp [Finset.prod_range_succ]
    ring
  rw [square] at hp
  have h : k^2 + 5 * k + 5 ≠ 1 := by omega
  exact Nat.not_prime_mul h h hp

/-- Supply explicit prime witnesses for the bounded cases other than four. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 → n ≠ 4 →
    ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range n, (k + i + 1)).Prime

/-- For even lengths above 100, use symmetric pairs around a half-integer. -/
def H2 : Prop :=
  ∀ m : ℕ, 50 < m → ∃ x : ℕ, m < x ∧
    (1 + ∏ j ∈ Finset.range m, (x * (x + 1) - j * (j + 1))).Prime

/-- For odd lengths above 100, pair around an integer and keep the center. -/
def H3 : Prop :=
  ∀ m : ℕ, 50 ≤ m → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

theorem main : H1 → H2 → H3 → type_of% @OeisA78729.conjecture := by
  intro finite evenCase oddCase n hn
  constructor
  · intro hz
    by_contra hne
    have witness : ∃ k : ℕ, 0 < k ∧ (1 + ∏ i ∈ Finset.range n, (k + i + 1)).Prime := by
      by_cases hsmall : n ≤ 100
      · exact finite n hn hsmall hne
      let m := n / 2
      have range : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
      rcases range with heven | hodd
      · obtain ⟨x, hx, hp⟩ := evenCase m (by omega)
        refine ⟨x - m, by omega, ?_⟩
        rw [heven, centered_even]
        simpa only [show x - m + m = x by omega] using hp
      · obtain ⟨x, hx, hp⟩ := oddCase m (by omega)
        refine ⟨x - (m + 1), by omega, ?_⟩
        rw [hodd, centered_odd]
        simpa only [show x - (m + 1) + m + 1 = x by omega] using hp
    have sourceWitness : ∃ k : ℕ, 0 < k ∧ ((∏ i ∈ Finset.range n, (k + i + 1)) + 1).Prime := by
      simpa only [Nat.add_comm 1] using witness
    unfold OeisA78729.a at hz
    rw [dif_pos sourceWitness] at hz
    exact (Nat.ne_of_gt (Nat.find_spec sourceWitness).1) hz
  · rintro rfl
    exact vanishes_at_four

end OMA.R_OeisA78729_conjecture_R2
