import OMAStatements.S_oeis_a362527
import Mathlib

/-!
# Repetitions in A362527 and record prime gaps

A gap of width g cannot be crossed by time g. Its left endpoint repeats
exactly when it has been reached by time g-1, in which case the sequence
leaves at step g. Thus a repetition is possible only at a strict record
gap. Parity further bounds where such a record can occur.
-/

namespace OMA.R_oeis_a362527_R2

open Nat OMA.S_oeis_a362527

private theorem cutoff (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = sSup {p : ℕ | p.Prime ∧ p ≤ a n + n} := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 t]
  rfl

private theorem bounded (b : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p ≤ b} := ⟨b, fun _ hp => hp.2⟩

theorem candidate_le {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hb : p ≤ a n + n) :
    p ≤ a (n + 1) := by
  rw [cutoff n hn]
  exact le_csSup (bounded _) ⟨hp, hb⟩

private theorem prime_step {n : ℕ} (hn : 0 < n) (hp : (a n).Prime) :
    (a (n+1)).Prime ∧ a (n+1) ≤ a n + n := by
  rw [cutoff n hn]
  exact Nat.sSup_mem (s := {p : ℕ | p.Prime ∧ p ≤ a n + n})
    ⟨a n, hp, Nat.le_add_right _ _⟩ (bounded _)

theorem prime_at {n : ℕ} (hn : 0 < n) : (a n).Prime := by
  induction n, hn using Nat.le_induction with
  | base => exact Nat.prime_two
  | succ n hn ih => exact (prime_step hn ih).1

theorem step_bound {n : ℕ} (hn : 0 < n) : a (n+1) ≤ a n + n :=
  (prime_step hn (prime_at hn)).2

theorem mono_a : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => decide +revert
  | succ n => exact candidate_le (by omega) (prime_at (by omega)) (Nat.le_add_right _ _)

theorem quadratic_bound {n : ℕ} (hn : 0 < n) : 2 * a n + n ≤ n ^ 2 + 4 := by
  induction n, hn using Nat.le_induction with
  | base => change 2 * 2 + 1 ≤ 1 ^ 2 + 4; decide
  | succ n hn ih => nlinarith [step_bound hn]

private theorem second : a 2 = 3 := by
  have h1 : a 1 = 2 := rfl
  have hu := step_bound (n := 1) (by decide)
  have hl := candidate_le (n := 1) (p := 3) (by decide) (by decide) (by rw [h1])
  change a 2 ≤ a 1 + 1 at hu
  change 3 ≤ a 2 at hl
  rw [h1] at hu
  omega

private theorem a_odd {n : ℕ} (hn : 2 ≤ n) : a n % 2 = 1 := by
  have lo : 3 ≤ a n := second ▸ mono_a hn
  exact (prime_at (by omega : 0 < n)).eq_two_or_odd.resolve_left (by omega)

theorem odd_index_bound (s : ℕ) : a (2*s+1) ≤ 3 + 2 * s^2 := by
  induction s with
  | zero => change 2 ≤ 3; decide
  | succ s ih =>
    by_cases h : s = 0
    · subst s
      have hu := step_bound (n := 2) (by decide)
      rw [second] at hu
      exact hu
    · have h1 := step_bound (n := 2*s+1) (by omega)
      have h2 := step_bound (n := 2*s+2) (by omega)
      change a (2*s+2) ≤ a (2*s+1) + (2*s+1) at h1
      change a (2*s+3) ≤ a (2*s+2) + (2*s+2) at h2
      have hp := a_odd (n := 2*s+1) (by omega)
      have hq := a_odd (n := 2*s+2) (by omega)
      have h3 : a (2*s+2) ≤ a (2*s+1) + 2*s := by omega
      change a (2*s+3) ≤ _
      nlinarith

theorem gap_barrier (k : ℕ) {i : ℕ}
    (hi : i ≤ nth Nat.Prime (k+1) - nth Nat.Prime k) : a i ≤ nth Nat.Prime k := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases hz : i = 0
    · subst i
      exact (prime_nth_prime k).two_le
    have prev := ih (by omega)
    have hq := nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self k)
    have hb := step_bound (n := i) (by omega)
    apply le_nth_of_lt_nth_succ _ (prime_at (by omega : 0 < i + 1))
    omega

/-- Exact deadline for a prime to occur in two consecutive terms. -/
theorem repetition_iff (k : ℕ) :
    (∃ n : ℕ, 0 < n ∧ a n = nth Nat.Prime k ∧ a (n+1) = nth Nat.Prime k) ↔
      2 ≤ nth Nat.Prime (k+1) - nth Nat.Prime k ∧
        a (nth Nat.Prime (k+1) - nth Nat.Prime k - 1) = nth Nat.Prime k := by
  let p := nth Nat.Prime k
  let q := nth Nat.Prime (k+1)
  have hpq : p < q := nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self k)
  change (∃ n : ℕ, 0 < n ∧ a n = p ∧ a (n+1) = p) ↔ 2 ≤ q-p ∧ a (q-p-1) = p
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    have ng : n < q-p := by
      by_contra! hh
      have hq := candidate_le hn (prime_nth_prime (k+1)) (show q ≤ a n + n by omega)
      change q ≤ a (n+1) at hq
      omega
    have reached : p ≤ a (q-p-1) := calc
      p = a n := h1.symm
      _ ≤ a (q-p-1) := mono_a (by omega)
    exact ⟨by omega, le_antisymm (gap_barrier k (by omega)) reached⟩
  · rintro ⟨hg, h⟩
    let i := q-p-1
    refine ⟨i, by dsimp [i]; omega, h, le_antisymm ?_ ?_⟩
    · exact gap_barrier k (by change q-p-1+1 ≤ q-p; omega)
    · calc
        p = a i := h.symm
        _ ≤ a (i+1) := mono_a (Nat.le_succ i)

/-- Once the deadline has been reached at p, the very next step of width g lands at p+g. -/
theorem leaves_after_gap (k : ℕ) (g : ℕ) (hg : g = nth Nat.Prime (k+1) - nth Nat.Prime k)
    (he : a g = nth Nat.Prime k) : a (g+1) = nth Nat.Prime (k+1) := by
  have hlt : nth Nat.Prime k < nth Nat.Prime (k+1) :=
    nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hpos : 0 < g := by omega
  have hu := step_bound hpos
  have hl : nth Nat.Prime (k+1) ≤ a (g+1) := candidate_le hpos (prime_nth_prime (k+1)) (by omega)
  omega

theorem record_of_deadline (k g : ℕ)
    (he : a (g-1) = nth Nat.Prime k) {j : ℕ} (hj : j < k) :
    nth Nat.Prime (j+1) - nth Nat.Prime j < g - 1 := by
  by_contra! hh
  have hb := gap_barrier j hh
  rw [he] at hb
  exact (nth_strictMono infinite_setOfPred_prime hj).not_ge hb

/-- Fixed-width gaps can be checked regardless of how far out their endpoints occur. -/
def H1 : Prop :=
  ∀ k g : ℕ, g = nth Nat.Prime (k+1) - nth Nat.Prime k → 2 ≤ g → g ≤ 2048 →
    a (g-1) < nth Nat.Prime k

/-- Remaining record gaps, restricted to the parity-corrected quadratic search region. -/
def H2 : Prop :=
  ∀ k s : ℕ, nth Nat.Prime (k+1) - nth Nat.Prime k = 2*(s+1) → 2048 < 2*(s+1) →
    (∀ j < k, nth Nat.Prime (j+1) - nth Nat.Prime j < 2*s+1) →
    nth Nat.Prime k ≤ 3 + 2*s^2 → a (2*s+1) < nth Nat.Prime k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362527.main := by
  intro small large n hn
  by_contra! fails
  have eq : a (n+1) = a n := le_antisymm fails (mono_a (Nat.le_succ n))
  let k := count Nat.Prime (a n)
  have hk : nth Nat.Prime k = a n := nth_count (prime_at hn)
  obtain ⟨hg, atLimit⟩ := (repetition_iff k).mp ⟨n, hn, hk.symm, eq.trans hk.symm⟩
  let g := nth Nat.Prime (k+1) - nth Nat.Prime k
  change 2 ≤ g at hg
  change a (g-1) = nth Nat.Prime k at atLimit
  by_cases bound : g ≤ 2048
  · exact (small k g rfl hg bound).ne atLimit
  · have hlt := nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self k)
    have hp := prime_nth_prime k
    have hq := prime_nth_prime (k+1)
    have qodd := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
    have podd : nth Nat.Prime k % 2 = 1 := by
      apply hp.eq_two_or_odd.resolve_left
      intro isTwo
      have qbig : 3 < nth Nat.Prime (k+1) := by dsimp [g] at hg; omega
      have bad := le_nth_of_lt_nth_succ qbig Nat.prime_three
      omega
    let s := g/2-1
    have hs : g = 2*(s+1) := by dsimp [g,s] at *; omega
    have pred : g-1 = 2*s+1 := by omega
    have hrecord : ∀ j < k, nth Nat.Prime (j+1) - nth Nat.Prime j < 2*s+1 := by
      intro j hj
      rw [← pred]
      exact record_of_deadline k g atLimit hj
    rw [pred] at atLimit
    have region := odd_index_bound s
    rw [atLimit] at region
    exact (large k s hs (by omega) hrecord region).ne atLimit

/-- Both record tests follow from strict increase, so the reduction is also necessary. -/
theorem necessary (strict : ∀ n : ℕ, 1 ≤ n → a n < a (n+1)) : H1 ∧ H2 := by
  have before (k g : ℕ) (hg : g = nth Nat.Prime (k+1) - nth Nat.Prime k) (h2 : 2 ≤ g) :
      a (g-1) < nth Nat.Prime k := by
    have hpred : g-1 ≤ nth Nat.Prime (k+1) - nth Nat.Prime k := by omega
    apply lt_of_le_of_ne (gap_barrier k hpred)
    intro h
    obtain ⟨n, hn, hl, hr⟩ := (repetition_iff k).mpr (by simpa only [← hg] using And.intro h2 h)
    exact (strict n hn).ne (hl.trans hr.symm)
  refine ⟨fun k g hg h2 _ => before k g hg h2, ?_⟩
  intro k s hg _ _ _
  have h := before k (2*(s+1)) hg.symm (by omega)
  rwa [show 2*(s+1)-1 = 2*s+1 by omega] at h

end OMA.R_oeis_a362527_R2
