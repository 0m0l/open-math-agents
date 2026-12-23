import OMAStatements.S_oeis_a385613
import Mathlib

/-!
OEIS A385613 (Ya-Ping Lu). Read the next prime directly from the ternary
prefixes of the half-state. At an even state 2y we inspect 2y / 3.
If it is not an odd prime, one or two steps bring us to 2 * (y / 3).
Only the first successful test matters. Separate chains over a finite
alphabet of prefix lengths from chains requiring arbitrarily long scans.
-/

namespace OMA.R_oeis_a385613_R2

open OMA.S_oeis_a385613 Function

/-- Bounded scans: an infinite first-hit chain must repeat a prime. -/
def H1 : Prop :=
  ∀ p d : ℕ → ℕ, (∀ i, (p i).Prime ∧ Odd (p i)) →
    (∀ i, p (i+1) = 2 * (((p i ^ 2 - 1) / 2) / 3 ^ d i) / 3) →
    (∀ i j, j < d i →
      let z := 2 * (((p i ^ 2 - 1) / 2) / 3 ^ j) / 3
      ¬ (z.Prime ∧ Odd z)) →
    (∃ B, ∀ i, d i ≤ B) → ¬ Injective p

/-- Unbounded scans: a chain of distinct primes must have skipped a hit. -/
def H2 : Prop :=
  ∀ p d : ℕ → ℕ, (∀ i, (p i).Prime ∧ Odd (p i)) →
    (∀ i, p (i+1) = 2 * (((p i ^ 2 - 1) / 2) / 3 ^ d i) / 3) →
    Injective p → (∀ B, ∃ i, B < d i) →
    ∃ i j, j < d i ∧
      let z := 2 * (((p i ^ 2 - 1) / 2) / 3 ^ j) / 3
      z.Prime ∧ Odd z

lemma scan (x : ℕ → ℕ) (step : ∀ t, x (t+1) = f (x t))
    (nz : ∀ t, x t ≠ 0) (y t : ℕ) (ht : x t = 2*y) :
    ∃ s k : ℕ, t < s ∧ (x s).Prime ∧ Odd (x s) ∧
      x s = 2 * (y / 3 ^ k) / 3 ∧
      ∀ j < k, ¬ ((2 * (y / 3 ^ j) / 3).Prime ∧ Odd (2 * (y / 3 ^ j) / 3)) := by
  induction y using Nat.strong_induction_on generalizing t with
  | h y ih =>
    have he : Even (2*y) := ⟨y, by omega⟩
    have hnext : x (t+1) = 2*y/3 := by
      rw [step, ht]
      simp [f, he, Nat.not_odd_iff_even.mpr he]
    by_cases hit : (x (t+1)).Prime ∧ Odd (x (t+1))
    · exact ⟨t+1, 0, by omega, hit.1, hit.2, by simpa using hnext, by simp⟩
    have move : ∃ u, t < u ∧ x u = 2 * (y / 3) := by
      by_cases ev : Even (x (t+1))
      · obtain ⟨a, ha⟩ := ev
        exact ⟨t+1, by omega, by omega⟩
      · refine ⟨t+1+1, by omega, ?_⟩
        rw [step, f, if_neg hit, if_neg ev]
        obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp ev
        omega
    obtain ⟨u, hu, hxu⟩ := move
    have hpos := nz t
    obtain ⟨s, k, hs, hp, ho, hval, hfirst⟩ := ih (y / 3) (by omega) u hxu
    have shift (j : ℕ) : y / 3 ^ (j+1) = y / 3 / 3 ^ j := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    refine ⟨s, k+1, by omega, hp, ho, by rw [shift]; exact hval, ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [hnext, pow_zero, Nat.div_one] using hit
    | succ j =>
      rw [show j.succ = j+1 from rfl, shift]
      exact hfirst j (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385613.main := by
  intro h₁ h₂ n nz
  let x : ℕ → ℕ := fun t => f^[t] n
  have step (t : ℕ) : x (t+1) = f (x t) := Function.iterate_succ_apply' f t n
  have ne : ∀ t, x t ≠ 0 := nz
  have start : ∃ t, (x t).Prime ∧ Odd (x t) := by
    by_cases h : (x 0).Prime ∧ Odd (x 0)
    · exact ⟨0, h⟩
    have evenState : ∃ t y, x t = 2*y := by
      by_cases ev : Even (x 0)
      · obtain ⟨a, ha⟩ := ev
        exact ⟨0, a, by omega⟩
      · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp ev
        refine ⟨0+1, a, ?_⟩
        rw [step, f, if_neg h, if_neg ev]
        omega
    obtain ⟨t, y, hy⟩ := evenState
    obtain ⟨s, _, _, hp, ho, _⟩ := scan x step ne y t hy
    exact ⟨s, hp, ho⟩
  obtain ⟨t₀, h₀⟩ := start
  let T := {t : ℕ // (x t).Prime ∧ Odd (x t)}
  have nextHit (t : T) : ∃ s : T, ∃ k : ℕ, t.val < s.val ∧
      x s.val = 2 * (((x t.val ^ 2 - 1) / 2) / 3 ^ k) / 3 ∧
      ∀ j < k, let z := 2 * (((x t.val ^ 2 - 1) / 2) / 3 ^ j) / 3
               ¬ (z.Prime ∧ Odd z) := by
    have jump : x (t.val+1) = 2 * ((x t.val ^ 2 - 1) / 2) := by
      rw [step, f, if_pos t.property]
      obtain ⟨a, ha⟩ := t.property.2
      rw [ha, show (2*a+1)^2 = 2*(2*a^2+2*a)+1 by ring]
      omega
    obtain ⟨s, k, hs, hp, ho, hv, hf⟩ := scan x step ne _ _ jump
    exact ⟨⟨s, hp, ho⟩, k, lt_trans (Nat.lt_succ_self _) hs, hv, hf⟩
  choose g D hg using nextHit
  let times : ℕ → T := fun i => g^[i] ⟨t₀, h₀⟩
  let p : ℕ → ℕ := fun i => x (times i).val
  let d : ℕ → ℕ := fun i => D (times i)
  have st (i : ℕ) : times (i+1) = g (times i) := Function.iterate_succ_apply' g i _
  have mono : StrictMono (fun i => (times i).val) := by
    apply strictMono_nat_of_lt_succ
    intro i
    change (times i).val < (times (i+1)).val
    rw [st]
    exact (hg (times i)).1
  have hp (i : ℕ) : (p i).Prime ∧ Odd (p i) := (times i).property
  have eqn (i : ℕ) : p (i+1) = 2 * (((p i ^ 2 - 1) / 2) / 3 ^ d i) / 3 := by
    change x (times (i+1)).val = _
    rw [st]
    exact (hg (times i)).2.1
  have first (i j : ℕ) (hj : j < d i) :
      let z := 2 * (((p i ^ 2 - 1) / 2) / 3 ^ j) / 3
      ¬ (z.Prime ∧ Odd z) := (hg (times i)).2.2 j hj
  have rep : ¬ Injective p := by
    by_cases bd : ∃ B, ∀ i, d i ≤ B
    · exact h₁ p d hp eqn first bd
    push Not at bd
    intro inj
    obtain ⟨i, j, hj, hit⟩ := h₂ p d hp eqn inj bd
    exact first i j hj hit
  have period (i j : ℕ) (h : i < j) (e : p i = p j) :
      ∃ k r : ℕ, 0 < r ∧ f^[k+r] n = f^[k] n := by
    have l : (times i).val < (times j).val := mono h
    refine ⟨(times i).val, (times j).val - (times i).val, by omega, ?_⟩
    rw [Nat.add_sub_of_le l.le]
    exact e.symm
  by_contra hn
  apply rep
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (hn (period i j h e)).elim
  · exact h
  · exact (hn (period j i h e.symm)).elim

end OMA.R_oeis_a385613_R2
