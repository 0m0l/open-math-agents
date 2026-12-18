import OMAReductions.R_OeisA7468_conjecture_R1

-- Reduction OeisA7468.conjecture.R1.H2.R1 of step OeisA7468.conjecture.R1.H2
-- Credit: @Alewawa

/-! A parity split with a common quadratic-residue test for the tail. -/

namespace OMA.R_OeisA7468_conjecture_R1_H2_R1

open OeisA7468

/-- For even rows that pass the residue tests, bound the square of the floor
square root of the quarter-sum strictly below the quarter-sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 0 → a n % 4 = 0 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    (a n / 4).sqrt ^ 2 < a n / 4

/-- For odd rows that pass the residue tests, the quotient by eight is
never triangular. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 1 → a n % 8 = 1 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    ∀ t : ℕ, t * (t + 1) ≠ 2 * (a n / 8)

private lemma row_parity {n : ℕ} (hn : 100 < n) : a n % 2 = n % 2 := by
  have hstart : 0 < n * (n - 1) / 2 := by
    have hmul : 2 * 1 ≤ n * (n - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold a
  rw [Finset.sum_nat_mod]
  have hsum :
      (∑ i ∈ Finset.range n, Nat.nth Nat.Prime (n * (n - 1) / 2 + i) % 2) =
        ∑ _i ∈ Finset.range n, (1 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i _
    let j := n * (n - 1) / 2 + i
    have hj : 0 < j := by
      dsimp [j]
      omega
    have hp : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
    have hlt : 2 < Nat.nth Nat.Prime j :=
      lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime j)
    exact hp.eq_two_or_odd.resolve_left (ne_of_gt hlt)
  rw [hsum]
  simp

theorem main : H1 → H2 → OMA.R_OeisA7468_conjecture_R1.H2 := by
  intro hEven hOdd n hn hs
  obtain ⟨r, hr⟩ := hs
  have hres : ∃ s : Fin 3465, a n % 3465 = (s.val * s.val) % 3465 := by
    refine ⟨⟨r % 3465, Nat.mod_lt _ (by decide)⟩, ?_⟩
    change a n % 3465 = (r % 3465 * (r % 3465)) % 3465
    rw [hr, Nat.mul_mod r r 3465]
  have hroot : r % 2 = n % 2 := by
    rw [← row_parity hn, hr, Nat.mul_mod r r 2]
    have hbound := Nat.mod_lt r (by decide : 0 < 2)
    interval_cases (r % 2) <;> decide
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hrEven : r = 2 * (r / 2) := by omega
    have hfactor : a n = 4 * (r / 2) ^ 2 := calc
      a n = r * r := hr
      _ = (2 * (r / 2)) * (2 * (r / 2)) :=
        congrArg (fun x : ℕ => x * x) hrEven
      _ = 4 * (r / 2) ^ 2 := by ring
    have h4 : a n % 4 = 0 := by omega
    have hquarter : a n / 4 = (r / 2) ^ 2 := by omega
    have hlt := hEven n hn he h4 hres
    rw [hquarter, Nat.sqrt_eq'] at hlt
    exact lt_irrefl _ hlt
  · have hrOdd : r = 2 * (r / 2) + 1 := by omega
    have hfactor : a n = 4 * ((r / 2) * (r / 2 + 1)) + 1 := calc
      a n = r * r := hr
      _ = (2 * (r / 2) + 1) * (2 * (r / 2) + 1) :=
        congrArg (fun x : ℕ => x * x) hrOdd
      _ = 4 * ((r / 2) * (r / 2 + 1)) + 1 := by ring
    have h8 : a n % 8 = 1 := by
      rw [hr, Nat.mul_mod r r 8]
      have hbound := Nat.mod_lt r (by decide : 0 < 8)
      have hodd8 : (r % 8) % 2 = 1 := by omega
      interval_cases (r % 8) <;> first | contradiction | decide
    exact hOdd n hn ho h8 hres (r / 2) (by omega)

end OMA.R_OeisA7468_conjecture_R1_H2_R1
