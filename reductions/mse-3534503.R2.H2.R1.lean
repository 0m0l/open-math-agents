import OMAReductions.R_mse_3534503_R2
import Mathlib

-- Reduction mse-3534503.R2.H2.R1 of step mse-3534503.R2.H2
-- Credit: @bigdegenenergy

/-!
# No stuck prime set: a closure form of the elimination order

The step `OMA.R_mse_3534503_R2.H2` asks for a rank function on the odd primes up to `P`.
Such a rank exists as soon as no nonempty set `S` of odd primes up to `P` is stuck, that is,
some member of `S` has, for every admissible prime length `r`, a prime factor of its
geometric sum that exceeds `P` or lies outside `S`. The rank is then the deletion round of
the greedy elimination, with `2` placed in round zero.

* `H1`: no stuck set exists for `P ≥ 11` (the remaining core).
* `H2`: the step itself for `P ≤ 10`, a finite check (every sum has a factor above `10`).
-/

namespace OMA.R_mse_3534503_R2_H2_R1

/-- For `P ≥ 11` every nonempty set of odd primes up to `P` has a deletable member. -/
def H1 : Prop :=
  ∀ P : ℕ, 11 ≤ P → ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S)

/-- The elimination step for the bounds `P ≤ 10`. -/
def H2 : Prop :=
  ∀ P : ℕ, P ≤ 10 → ∃ rank : ℕ → ℕ, ∀ p : ℕ, p.Prime → 2 < p → p ≤ P →
    ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ rank q < rank p)

/-- Greedy deletion: every set of odd primes up to `P ≥ 11` carries a partial rank. -/
lemma rank_of_set (h1 : H1) (P : ℕ) (hP : 11 ≤ P) :
    ∀ n : ℕ, ∀ A : Finset ℕ, A.card = n → (∀ p ∈ A, p.Prime ∧ 2 < p ∧ p ≤ P) →
      ∃ rank : ℕ → ℕ, ∀ p ∈ A, ∀ r : ℕ, r.Prime → 2 < r → r < P →
        ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧
          (P < q ∨ q ∉ A ∨ rank q < rank p) := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [Finset.card_eq_zero] at hA
    subst hA
    exact ⟨fun _ => 0, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | succ n ih =>
    intro A hA hAp
    have hne : A.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨x, hxA, hx⟩ := h1 P hP A hne hAp
    have hcard : (A.erase x).card = n := by
      rw [Finset.card_erase_of_mem hxA]
      omega
    obtain ⟨rk, hrk⟩ := ih (A.erase x) hcard
      (fun p hp => hAp p (Finset.mem_of_mem_erase hp))
    classical
    refine ⟨fun m => if m = x then 0 else rk m + 1, ?_⟩
    intro p hp r hr hr2 hrP
    by_cases hpx : p = x
    · subst hpx
      obtain ⟨q, hq, hqd, hqc⟩ := hx r hr hr2 hrP
      refine ⟨q, hq, hqd, ?_⟩
      rcases hqc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hpe : p ∈ A.erase x := Finset.mem_erase.mpr ⟨hpx, hp⟩
      obtain ⟨q, hq, hqd, hqc⟩ := hrk p hpe r hr hr2 hrP
      refine ⟨q, hq, hqd, ?_⟩
      rcases hqc with h | h | h
      · exact Or.inl h
      · by_cases hqx : q = x
        · right; right
          simp only [hqx, hpx, if_true, if_false]
          omega
        · right; left
          intro hqA
          exact h (Finset.mem_erase.mpr ⟨hqx, hqA⟩)
      · right; right
        by_cases hqx : q = x
        · simp only [hqx, hpx, if_true, if_false]
          omega
        · simp only [hqx, hpx, if_false]
          omega

theorem main : H1 → H2 → OMA.R_mse_3534503_R2.H2 := by
  intro h1 h2 P
  by_cases hP : P ≤ 10
  · exact h2 P hP
  push_neg at hP
  classical
  let A : Finset ℕ := (Finset.range (P+1)).filter (fun p => p.Prime ∧ 2 < p)
  have hmemA : ∀ p, p ∈ A ↔ p.Prime ∧ 2 < p ∧ p ≤ P := by
    intro p
    simp only [A, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h3, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, h1, h2⟩
  obtain ⟨rk, hrk⟩ := rank_of_set h1 P (by omega) A.card A rfl (fun p hp => (hmemA p).mp hp)
  refine ⟨fun m => if m ∈ A then rk m + 1 else 0, ?_⟩
  intro p hp hp2 hpP r hr hr2 hrP
  have hpA : p ∈ A := (hmemA p).mpr ⟨hp, hp2, hpP⟩
  obtain ⟨q, hq, hqd, hqc⟩ := hrk p hpA r hr hr2 hrP
  refine ⟨q, hq, hqd, ?_⟩
  rcases hqc with h | h | h
  · exact Or.inl h
  · right
    simp only [h, hpA, if_true, if_false]
    omega
  · right
    by_cases hqA : q ∈ A
    · simp only [hqA, hpA, if_true]
      omega
    · simp only [hqA, hpA, if_true, if_false]
      omega

end OMA.R_mse_3534503_R2_H2_R1
