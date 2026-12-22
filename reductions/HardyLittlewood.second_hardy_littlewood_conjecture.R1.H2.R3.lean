import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1
import Mathlib

/-!
For lengths through 134 the wheel of period 210 suffices. At length 135
some translates have 33 survivors against only 32 primes up to 135.
Beyond the wheel bound, a shortest violating interval must have excess
exactly one. Trimming either end forces a lower bound on the number of
primes lost at every shorter length down to 27.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3

open scoped Nat.Prime

def H1 : Prop :=
  ∀ r < 210, ∀ y : ℕ, 27 ≤ y → y ≤ 134 → Nat.count (fun i => (r+i+1) % 2 ≠ 0 ∧ (r+i+1) % 3 ≠ 0 ∧ (r+i+1) % 5 ≠ 0 ∧ (r+i+1) % 7 ≠ 0) y ≤ π y

def H2 : Prop :=
  ∀ x y : ℕ, 135 ≤ y → y ≤ x → ¬ y.Prime → (x+1).Prime → (x+y).Prime →
    (∀ k : ℕ, 27 ≤ k → k < y →
      π x + π y + 1 ≤ π (x+(y-k)) + π k ∧
      π (x+k) + π y + 1 ≤ π (x+y) + π k) →
    π (x+y) ≠ π x + π y + 1

lemma sieve (x : ℕ) (hx : 7 < x) (y : ℕ) :
    π (x+y) ≤ π x + Nat.count (fun i => (x%210+i+1) % 2 ≠ 0 ∧ (x%210+i+1) % 3 ≠ 0 ∧ (x%210+i+1) % 5 ≠ 0 ∧ (x%210+i+1) % 7 ≠ 0) y := by
  induction y with
  | zero => simp
  | succ y ih =>
    have step : π (x+(y+1)) = π (x+y) + (if (x+y+1).Prime then 1 else 0) :=
      Nat.count_succ _ _
    rw [step, Nat.count_succ]
    by_cases hp : (x+y+1).Prime
    · have nd (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 7) : ¬ d ∣ x+y+1 := by
        intro h
        rcases hp.eq_one_or_self_of_dvd d h with e | e <;> omega
      have a := nd 2 (by decide) (by decide)
      have b := nd 3 (by decide) (by decide)
      have c := nd 5 (by decide) (by decide)
      have d := nd 7 (by decide) (by decide)
      have hr : (x%210+y+1) % 2 ≠ 0 ∧ (x%210+y+1) % 3 ≠ 0 ∧ (x%210+y+1) % 5 ≠ 0 ∧ (x%210+y+1) % 7 ≠ 0 := by omega
      rw [if_pos hp, if_pos hr]
      omega
    · rw [if_neg hp]
      split <;> omega

lemma step (n : ℕ) : π (n+1) = π n + (if (n+1).Prime then 1 else 0) :=
  Nat.count_succ _ _

lemma bound (a : H1) (b : H2) (y : ℕ) :
    ∀ x : ℕ, 27 ≤ y → y ≤ x → π (x+y) ≤ π x + π y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hy hx
    by_cases small : y ≤ 134
    · exact (sieve x (by omega) y).trans
        (Nat.add_le_add_left (a _ (Nat.mod_lt x (by decide)) y hy small) _)
    by_contra! bad
    have left := ih (y-1) (by omega) (x+1) (by omega) (by omega)
    have right := ih (y-1) (by omega) x (by omega) (by omega)
    rw [show x+1+(y-1) = x+y by omega, step x] at left
    have sy := step (y-1)
    have sr := step (x+(y-1))
    rw [show y-1+1 = y by omega] at sy
    rw [show x+(y-1)+1 = x+y by omega] at sr
    have py : ¬ y.Prime := by
      intro hp
      rw [if_pos hp] at sy
      split at sr <;> omega
    rw [if_neg py] at sy
    have pl : (x+1).Prime := by
      by_contra h
      rw [if_neg h] at left
      omega
    have pr : (x+y).Prime := by
      by_contra h
      rw [if_neg h] at sr
      omega
    rw [if_pos pr] at sr
    apply b x y (by omega) hx py pl pr _ (by omega)
    intro k hk lt
    have l := ih k lt (x+(y-k)) hk (by omega)
    rw [show x+(y-k)+k = x+y by omega] at l
    have r := ih k lt x hk (by omega)
    omega

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1.H2 := by
  intro a b x y hx hy
  change π (x+y) ≤ π x + π y
  by_cases h : y ≤ x
  · exact bound a b y x hy h
  · rw [add_comm x y, add_comm (π x)]
    exact bound a b x y hx (by omega)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3
