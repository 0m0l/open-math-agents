import OMAStatements.S_mo_456471

/-!
# Reduction mo-456471.R1: even multipliers have no cycle; existence vs. uniqueness

For an even multiplier `x > 0`, an odd entry `n` goes to `x n + 1`, which is again odd and larger than `n`.
So the orbit of an odd number is strictly increasing and never returns: even multipliers have no
nontrivial cycle. This is proved in `main`. What is left:

* `H1` (existence, a finite computation): the multipliers `5` and `181` have nontrivial cycles
  (for `5`: `3 → 16 → 8 → 4 → 2 → 1 → 6 → 3`);
* `H2` (the open core): no odd multiplier other than `5` and `181` has one. This contains the
  cycle part of the Collatz conjecture (`x = 3`).
-/

namespace OMA.R_mo_456471_R1

open OMA.S_mo_456471

/-- The multipliers `5` and `181` have nontrivial cycles. -/
def H1 : Prop := hasNontrivialCycle 5 ∧ hasNontrivialCycle 181

/-- No odd multiplier other than `5` and `181` has a nontrivial cycle. -/
def H2 : Prop := ∀ x : ℕ, Odd x → x ≠ 5 → x ≠ 181 → ¬ hasNontrivialCycle x

/-- For an even multiplier the orbit of an odd number stays odd and increases by at least 1 per step. -/
theorem even_orbit {x : ℕ} (hx : Even x) (hx0 : 0 < x) (n : ℕ) (hn : Odd n) :
    ∀ t : ℕ, Odd ((step x)^[t] n) ∧ n + t ≤ (step x)^[t] n := by
  intro t
  induction t with
  | zero => simpa using hn
  | succ t ih =>
    obtain ⟨ho, hle⟩ := ih
    rw [Function.iterate_succ_apply']
    have hmod : (step x)^[t] n % 2 = 1 := Nat.odd_iff.mp ho
    have hs : step x ((step x)^[t] n) = x * (step x)^[t] n + 1 := by
      simp [step, hmod]
    rw [hs]
    obtain ⟨y, rfl⟩ := hx
    refine ⟨⟨y * (step (y + y))^[t] n, by ring⟩, ?_⟩
    nlinarith

theorem no_cycle_of_even {x : ℕ} (hx : Even x) (hx0 : 0 < x) : ¬ hasNontrivialCycle x := by
  rintro ⟨n, -, hn, t, ht, he⟩
  have := (even_orbit hx hx0 n hn t).2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_456471.main := by
  intro h1 h2 x hx0
  constructor
  · intro hc
    by_contra hne
    push Not at hne
    rcases Nat.even_or_odd x with he | ho
    · exact no_cycle_of_even he hx0 hc
    · exact h2 x ho hne.1 hne.2 hc
  · rintro (rfl | rfl)
    · exact h1.1
    · exact h1.2

end OMA.R_mo_456471_R1
