import OMAReductions.R_oeis_a087677_R1_H2_R1

-- Reduction oeis-a087677.R1.H2.R1.H2.R2 of step oeis-a087677.R1.H2.R1.H2
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a087677_R1_H2_R1_H2_R2
open Finset

/- Split the ten pairs in each disjoint five-term block of the integer orbit
by odd or even distance. The two estimates ask for eventual agreement rate
at most 3/8 separately in each family. Independence would predict 1/3.
If both hold, at least one eighth of the blocks contain a zero residue.
No distributional assumption is used in the five-letter lemma. -/

def H1 : Prop :=
  ∀ n : ℕ, n % 9 = 8 →
    let w := fun t i : ℕ =>
      (⟨((fun x : ℕ => n*x/3)^[5*t+i] 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let C := fun t i j => if w t i = w t j then 1 else 0
    ∃ N : ℕ, ∀ T ≥ N, 4 * (∑ t ∈ range T,
      (C t 0 1 + C t 1 2 + C t 2 3 + C t 3 4 + C t 0 3 + C t 1 4)) ≤ 9*T

def H2 : Prop :=
  ∀ n : ℕ, n % 9 = 8 →
    let w := fun t i : ℕ =>
      (⟨((fun x : ℕ => n*x/3)^[5*t+i] 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
    let C := fun t i j => if w t i = w t j then 1 else 0
    ∃ N : ℕ, ∀ T ≥ N, 2 * (∑ t ∈ range T,
      (C t 0 2 + C t 1 3 + C t 2 4 + C t 0 4)) ≤ 3*T

set_option maxHeartbeats 600000 in
theorem five_letters :
    ∀ a b c d e : Fin 3,
    let same := fun x y : Fin 3 => if x = y then 1 else 0
    4 ≤ (same a b + same b c + same c d + same d e + same a d + same b e) +
        (same a c + same b d + same c e + same a e) +
        2 * (if a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 then 1 else 0) := by
  decide +kernel

theorem zero_blocks (w : ℕ → ℕ → Fin 3) (T : ℕ) :
    let C := fun t i j => if w t i = w t j then 1 else 0
    let O := fun t => C t 0 1 + C t 1 2 + C t 2 3 + C t 3 4 + C t 0 3 + C t 1 4
    let E := fun t => C t 0 2 + C t 1 3 + C t 2 4 + C t 0 4
    let Z := fun t => if w t 0 = 0 ∨ w t 1 = 0 ∨ w t 2 = 0 ∨ w t 3 = 0 ∨ w t 4 = 0
      then 1 else 0
    4 * (∑ t ∈ range T, O t) ≤ 9*T →
    2 * (∑ t ∈ range T, E t) ≤ 3*T →
    T ≤ 8 * ∑ t ∈ range T, Z t := by
  intro C O E Z hO hE
  have h : (∑ _ ∈ range T, 4) ≤ ∑ t ∈ range T, (O t + E t + 2*Z t) :=
    sum_le_sum fun t _ => five_letters (w t 0) (w t 1) (w t 2) (w t 3) (w t 4)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, show T • (4 : ℕ) = T*4 from rfl] at h
  omega

theorem zero_exists (w : ℕ → ℕ → Fin 3) (T : ℕ) (hT : 0 < T)
    (h : T ≤ 8 * ∑ t ∈ range T, if w t 0 = 0 ∨ w t 1 = 0 ∨ w t 2 = 0 ∨
      w t 3 = 0 ∨ w t 4 = 0 then 1 else 0) :
    ∃ t < T, ∃ i < 5, w t i = 0 := by
  by_contra! hbad
  have hz : (∑ t ∈ range T, if w t 0 = 0 ∨ w t 1 = 0 ∨ w t 2 = 0 ∨
      w t 3 = 0 ∨ w t 4 = 0 then 1 else 0) = 0 := by
    refine sum_eq_zero fun t ht => if_neg ?_
    have hh := hbad t (mem_range.mp ht)
    exact not_or.mpr ⟨hh 0 (by decide), not_or.mpr ⟨hh 1 (by decide),
      not_or.mpr ⟨hh 2 (by decide), not_or.mpr ⟨hh 3 (by decide),hh 4 (by decide)⟩⟩⟩⟩
  rw [hz] at h
  omega

-- Use the imported orbit_eq and den_one lemmas by PieLord757.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a087677.R1.lean#L28-L43 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a087677.R1.lean#L45-L48 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_oeis_a087677_R1_H2_R1.H2 := by
  intro oddBound evenBound n _ _ hn _
  let w := fun t i : ℕ =>
    (⟨((fun x : ℕ => n*x/3)^[5*t+i] 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  obtain ⟨A,hA⟩ := oddBound n hn
  obtain ⟨B,hB⟩ := evenBound n hn
  let T := A+B+1
  have h := zero_blocks w T (hA T (by dsimp [T]; omega)) (hB T (by dsimp [T]; omega))
  obtain ⟨t,_,i,_,hi⟩ := zero_exists w T (Nat.succ_pos _) h
  refine ⟨5*t+i,?_⟩
  rw [OMA.R_oeis_a087677_R1.orbit_eq]
  apply OMA.R_oeis_a087677_R1.den_one
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (congrArg Fin.val hi)) n

end OMA.R_oeis_a087677_R1_H2_R1_H2_R2
