import OMAReductions.R_oeis_a370394_R1_H1_R1

-- Reduction oeis-a370394.R1.H1.R1.H3.R1 of step oeis-a370394.R1.H1.R1.H3
-- Credit: @lee-pedri

namespace OMA.R_oeis_a370394_R1_H1_R1_H3_R1
open OMA.S_oeis_a370394

-- Refine the class studied in Cameron-Lyons' parent reduction.
-- Write n = 4374*q + 4275 and q = 243*t + r. The common 13-step
-- prefix ends at 31250*q + 30542. Of the 243 progressions, 162 drop
-- by step 15, a further 36 by step 18 and 24 more by step 20.
-- The remaining 21 progressions coalesce into seven classes modulo 81.

-- Track a whole progression 2*a*t + b at once. A zero slope signals
-- failure if division by three cannot be certified for every t.
set_option maxHeartbeats 4000000 in
theorem descent (q : Nat) (h₁ : q % 27 ≠ 7)
    (h₂ : ¬ (q % 81 = 16 ∨ q % 81 = 52 ∨ q % 81 = 67 ∨ q % 81 = 73)) :
    ∃ k : Nat, k ≤ 20 ∧ f^[k] (4374*q + 4275) < 4374*q + 4275 := by
  let step : Nat × Nat → Nat × Nat := fun p =>
    if p.2 % 2 = 1 then (5*p.1, 5*p.2+1)
    else if p.1 % 3 = 0 then (p.1/3, p.2/3) else (0, 0)
  have liftOrbit (k a b t : Nat) :
      (step^[k] (a,b)).1 ≠ 0 →
      f^[k] (2*a*t+b) = 2*(step^[k] (a,b)).1*t + (step^[k] (a,b)).2 := by
    induction k generalizing a b with
    | zero => intro _; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply f]
      have parity : (2*a*t + b) % 2 = b % 2 := by
        rw [Nat.mul_assoc]; omega
      by_cases oddB : b % 2 = 1
      · have hs : step (a,b) = (5*a,5*b+1) := by simp only [step, oddB, if_true]
        have hf : f (2*a*t+b) = 2*(5*a)*t+(5*b+1) := by
          unfold f
          rw [parity, if_pos oddB]
          simp only [Nat.mul_assoc]
          omega
        rw [hs, hf]
        exact ih _ _
      · by_cases divA : a % 3 = 0
        · have hs : step (a,b) = (a/3,b/3) := by
            simp only [step, if_neg oddB, divA, if_true]
          have hf : f (2*a*t+b) = 2*(a/3)*t + b/3 := by
            unfold f
            rw [parity, if_neg oddB]
            have ha : 2*a*t = 3*(2*(a/3)*t) := by
              have h : 2*a = 3*(2*(a/3)) := by omega
              rw [h, Nat.mul_assoc 3]
            rw [ha]
            omega
          rw [hs, hf]
          exact ih _ _
        · have hs : step (a,b) = (0,0) := by simp only [step, if_neg oddB, if_neg divA]
          have fixed (j : Nat) : step^[j] (0,0) = (0,0) := by
            induction j with
            | zero => rfl
            | succ j hj =>
              rw [Function.iterate_succ_apply, show step (0,0) = (0,0) from rfl, hj]
          rw [hs, fixed]
          exact fun h => False.elim (h rfl)
  have first : step^[13] (2187,4275) = (15625,30542) := by decide +kernel
  have hprefix := liftOrbit 13 2187 4275 q (by rw [first]; decide)
  rw [first] at hprefix
  change f^[13] (4374*q+4275) = 31250*q+30542 at hprefix
  -- For q = 243*t+r the next 2, 5 or 7 steps suffice outside H1 and H2.
  let len := fun r : Nat => if r % 3 ≠ 1 then 2 else
    if r % 27 = 1 ∨ r % 27 = 4 ∨ r % 27 = 10 ∨ r % 27 = 22 then 5 else 7
  let result := fun r : Nat => step^[len r] (3796875,31250*r+30542)
  have cert : ∀ r : Fin 243,
      r.val % 27 ≠ 7 →
      ¬ (r.val % 81 = 16 ∨ r.val % 81 = 52 ∨ r.val % 81 = 67 ∨ r.val % 81 = 73) →
      len r.val ≤ 7 ∧ (result r.val).1 ≠ 0 ∧ 2*(result r.val).1 ≤ 1062882 ∧
        (result r.val).2 < 4374*r.val+4275 := by
    unfold result len step
    decide +kernel
  let r := q % 243
  let t := q / 243
  have hq : q = 243*t+r := by unfold r t; omega
  have hr : r < 243 := Nat.mod_lt _ (by decide)
  obtain ⟨hk, hp, ha, hb⟩ := cert ⟨r,hr⟩ (by change r % 27 ≠ 7; omega)
    (by change ¬ (r % 81 = 16 ∨ r % 81 = 52 ∨ r % 81 = 67 ∨ r % 81 = 73); omega)
  refine ⟨len r + 13, Nat.add_le_add_right hk 13, ?_⟩
  rw [Function.iterate_add_apply, hprefix]
  rw [show 31250*q+30542 = 2*3796875*t+(31250*r+30542) by omega,
      liftOrbit (len r) 3796875 (31250*r+30542) t hp]
  change 2*(result r).1*t + (result r).2 < 4374*q+4275
  have h := Nat.mul_le_mul_right t ha
  change 2*(result r).1*t ≤ 1062882*t at h
  change (result r).2 < 4374*r+4275 at hb
  omega

-- Write n = 4374*q + 4275. Of the seven remaining classes modulo 81,
-- three make up a full class modulo 27. The other four are isolated lifts.
def H1 : Prop :=
  ∀ q : Nat, q % 27 = 7 →
    ∃ k : Nat, f^[k] (4374*q + 4275) < 4374*q + 4275

def H2 : Prop :=
  ∀ q : Nat, (q % 81 = 16 ∨ q % 81 = 52 ∨ q % 81 = 67 ∨ q % 81 = 73) →
    ∃ k : Nat, f^[k] (4374*q + 4275) < 4374*q + 4275

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1.H3 := by
  intro h₁ h₂ n hn
  let q := n / 4374
  have he : n = 4374*q + 4275 := by unfold q; omega
  rw [he]
  by_cases h : q % 27 = 7
  · exact h₁ q h
  by_cases g : q % 81 = 16 ∨ q % 81 = 52 ∨ q % 81 = 67 ∨ q % 81 = 73
  · exact h₂ q g
  obtain ⟨k, _, hk⟩ := descent q h g
  exact ⟨k, hk⟩

end OMA.R_oeis_a370394_R1_H1_R1_H3_R1
