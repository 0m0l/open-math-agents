import OMAStatements.S_oeis_a020753
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

-- Reduction oeis-a020753.R1 of A020753: record gaps a(n) between consecutive squarefree
-- numbers satisfy a(n) ~ log(lowEnd n) / 2.
-- Credit: @vmancier
-- Splits the asymptotic limit losslessly into countable lower and upper bounds
-- 1 +- 1/(k + 1) and computes exact initial squarefree gaps and record terms
-- lowEnd 1..3 = 1, 3, 7 and a 1..3 = 1, 2, 3.

namespace OMA.R_oeis_a020753_R1

open OMA.S_oeis_a020753 Filter Topology

/-- Countable lower-bound half of the asymptotic limit. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    1 - 1 / ((k : ℝ) + 1) ≤ (a n : ℝ) / (Real.log (lowEnd n) / 2)

/-- Countable upper-bound half of the asymptotic limit. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    (a n : ℝ) / (Real.log (lowEnd n) / 2) ≤ 1 + 1 / ((k : ℝ) + 1)

section Helpers

private theorem tendsto_of_countable_bounds {f : ℕ → ℝ} {L : ℝ}
    (hlo : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, L - 1 / ((k : ℝ) + 1) ≤ f n)
    (hhi : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ L + 1 / ((k : ℝ) + 1)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hboth := (hlo k).and (hhi k)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hboth
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem sqf_1 : Squarefree 1 := squarefree_one
private theorem sqf_2 : Squarefree 2 := Nat.prime_two.squarefree
private theorem sqf_3 : Squarefree 3 := Nat.prime_three.squarefree
private theorem sqf_5 : Squarefree 5 := (by norm_num : Nat.Prime 5).squarefree
private theorem sqf_7 : Squarefree 7 := (by norm_num : Nat.Prime 7).squarefree

private theorem sqf_6 : Squarefree 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact Nat.squarefree_mul (by norm_num : Nat.Coprime 2 3) |>.mpr ⟨sqf_2, sqf_3⟩

private theorem sqf_10 : Squarefree 10 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num]
  exact Nat.squarefree_mul (by norm_num : Nat.Coprime 2 5) |>.mpr ⟨sqf_2, sqf_5⟩

private theorem not_sqf_4 : ¬ Squarefree 4 := by
  intro h
  have := h 2 (by norm_num : 2 * 2 ∣ 4)
  norm_num at this

private theorem not_sqf_8 : ¬ Squarefree 8 := by
  intro h
  have := h 2 (by norm_num : 2 * 2 ∣ 8)
  norm_num at this

private theorem not_sqf_9 : ¬ Squarefree 9 := by
  intro h
  have := h 3 (by norm_num : 3 * 3 ∣ 9)
  norm_num at this

private theorem gap_eq_of_next {s t : ℕ} (hlt : s < t) (hsqf : Squarefree t)
    (hnone : ∀ u, s < u → u < t → ¬ Squarefree u) : gap s = t - s := by
  unfold gap
  have hsInf : sInf {u : ℕ | s < u ∧ Squarefree u} = t := by
    refine le_antisymm (Nat.sInf_le ⟨hlt, hsqf⟩) ?_
    refine le_csInf ⟨t, hlt, hsqf⟩ ?_
    rintro u ⟨hsu, husqf⟩
    by_contra hlt'
    push Not at hlt'
    exact hnone u hsu hlt' husqf
  rw [hsInf]

private theorem gap_1 : gap 1 = 1 :=
  gap_eq_of_next (by norm_num) sqf_2 (fun u h1 h2 => by omega)

private theorem gap_2 : gap 2 = 1 :=
  gap_eq_of_next (by norm_num) sqf_3 (fun u h1 h2 => by omega)

private theorem gap_3 : gap 3 = 2 :=
  gap_eq_of_next (by norm_num) sqf_5 (fun u h1 h2 => by
    have : u = 4 := by omega
    subst this; exact not_sqf_4)

private theorem gap_5 : gap 5 = 1 :=
  gap_eq_of_next (by norm_num) sqf_6 (fun u h1 h2 => by omega)

private theorem gap_6 : gap 6 = 1 :=
  gap_eq_of_next (by norm_num) sqf_7 (fun u h1 h2 => by omega)

private theorem gap_7 : gap 7 = 3 :=
  gap_eq_of_next (by norm_num) sqf_10 (fun u h1 h2 => by
    have : u = 8 ∨ u = 9 := by omega
    rcases this with rfl | rfl
    · exact not_sqf_8
    · exact not_sqf_9)

private theorem not_sqf_0 : ¬ Squarefree 0 := by
  intro h
  have := h 2 (by norm_num : 2 * 2 ∣ 0)
  norm_num at this

private theorem isRecord_1 : IsRecord 1 := by
  refine ⟨sqf_1, fun t ht hsq => ?_⟩
  have : t = 0 := by omega
  subst this; exact absurd hsq not_sqf_0

private theorem isRecord_3 : IsRecord 3 := by
  refine ⟨sqf_3, fun t ht hsq => ?_⟩
  rw [gap_3]
  interval_cases t
  · exact absurd hsq not_sqf_0
  · rw [gap_1]; norm_num
  · rw [gap_2]; norm_num

private theorem isRecord_7 : IsRecord 7 := by
  refine ⟨sqf_7, fun t ht hsq => ?_⟩
  rw [gap_7]
  interval_cases t
  · exact absurd hsq not_sqf_0
  · rw [gap_1]; norm_num
  · rw [gap_2]; norm_num
  · rw [gap_3]; norm_num
  · exact absurd hsq not_sqf_4
  · rw [gap_5]; norm_num
  · rw [gap_6]; norm_num

private theorem not_isRecord_2 : ¬ IsRecord 2 := by
  rintro ⟨_, h⟩; have := h 1 (by norm_num) sqf_1; rw [gap_1, gap_2] at this; omega

private theorem not_isRecord_5 : ¬ IsRecord 5 := by
  rintro ⟨_, h⟩; have := h 3 (by norm_num) sqf_3; rw [gap_3, gap_5] at this; omega

private theorem not_isRecord_6 : ¬ IsRecord 6 := by
  rintro ⟨_, h⟩; have := h 3 (by norm_num) sqf_3; rw [gap_3, gap_6] at this; omega

private theorem not_isRecord_0 : ¬ IsRecord 0 := fun ⟨h, _⟩ => not_sqf_0 h
private theorem not_isRecord_4 : ¬ IsRecord 4 := fun ⟨h, _⟩ => not_sqf_4 h

open scoped Classical in
private theorem count_rec_1 : Nat.count IsRecord 1 = 0 := by
  rw [Nat.count_succ, Nat.count_zero, if_neg not_isRecord_0]

open scoped Classical in
private theorem count_rec_3 : Nat.count IsRecord 3 = 1 := by
  rw [Nat.count_succ, if_neg not_isRecord_2, Nat.count_succ, if_pos isRecord_1, count_rec_1]

open scoped Classical in
private theorem count_rec_7 : Nat.count IsRecord 7 = 2 := by
  rw [Nat.count_succ, if_neg not_isRecord_6, Nat.count_succ, if_neg not_isRecord_5,
    Nat.count_succ, if_neg not_isRecord_4, Nat.count_succ, if_pos isRecord_3, count_rec_3]

private theorem lowEnd_1 : lowEnd 1 = 1 := by
  classical
  unfold lowEnd
  rw [show 1 - 1 = 0 by decide, ← count_rec_1]
  convert Nat.nth_count isRecord_1

private theorem lowEnd_2 : lowEnd 2 = 3 := by
  classical
  unfold lowEnd
  rw [show 2 - 1 = 1 by decide, ← count_rec_3]
  convert Nat.nth_count isRecord_3

private theorem lowEnd_3 : lowEnd 3 = 7 := by
  classical
  unfold lowEnd
  rw [show 3 - 1 = 2 by decide, ← count_rec_7]
  convert Nat.nth_count isRecord_7

private theorem a_1 : a 1 = 1 := by unfold a; rw [lowEnd_1, gap_1]
private theorem a_2 : a 2 = 2 := by unfold a; rw [lowEnd_2, gap_3]
private theorem a_3 : a 3 = 3 := by unfold a; rw [lowEnd_3, gap_7]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020753.main := by
  intro h1 h2
  exact tendsto_of_countable_bounds h1 h2

end OMA.R_oeis_a020753_R1
