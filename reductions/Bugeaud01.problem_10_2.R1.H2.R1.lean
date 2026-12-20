import OMAReductions.R_Bugeaud01_problem_10_2_R1
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Factorial Taylor blocks and integer residues

The two subgoals are a uniform Taylor approximation on dyadic windows
and a dichotomy for the integer residues of the rational approximants.
The reduction transfers the residue bounds to the block maximum of
the distances of the exponential sequence to the nearest integer.
The residue dichotomy H2 is the remaining open step.
The parent reduction is due to @Cameron-Lyons.
-/

-- Credit: @William7743

open Filter Finset

namespace OMA.R_Bugeaud01_problem_10_2_R1_H2_R1

theorem rational_distance (P Q : ℕ) (_hQ : 0 < Q) :
    |(P : ℝ) / (Q : ℝ) - (round ((P : ℝ) / (Q : ℝ)) : ℤ)| =
      ((min (P % Q) (Q - P % Q) : ℕ) : ℝ) / (Q : ℝ) :=
  abs_sub_round_div_natCast_eq

theorem power_distance (P Q k : ℕ) (hQ : 0 < Q) :
    |((P : ℝ) / (Q : ℝ)) ^ k - (round (((P : ℝ) / (Q : ℝ)) ^ k) : ℤ)| =
      ((min (P ^ k % Q ^ k) (Q ^ k - P ^ k % Q ^ k) : ℕ) : ℝ) /
        ((Q ^ k : ℕ) : ℝ) := by
  simpa only [Nat.cast_pow, div_pow] using rational_distance (P ^ k) (Q ^ k) (pow_pos hQ k)

/-- A positive sequence approximated by windows that are either bounded below or
geometrically small has a positive eventual lower bound after adding the normalized
negative logarithm. -/
theorem eventually_lower_of_window (B R : ℕ → ℝ) (C d : ℕ)
    (hC : 0 < C) (hd : 0 < d)
    (hBpos : ∀ n, 1 ≤ n → 0 < B n) (hBle : ∀ n, B n ≤ 1)
    (happrox : ∃ N : ℕ, ∀ n ≥ N, |B n - R n| ≤ Real.exp (-(n : ℝ)))
    (hwindow : ∃ N : ℕ, ∀ n ≥ N, 1 / (C : ℝ) ≤ R n ∨
      R n ≤ (1 / 2 : ℝ) ^ (n / d)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, δ ≤ B n + (-Real.log (B n)) / (n : ℝ) := by
  have hCr : 0 < (C : ℝ) := by exact_mod_cast hC
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := min (Real.log 2 / (2 * (d : ℝ))) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have ha_le : a ≤ 1 := min_le_right _ _
  have ha_mul : a * (2 * (d : ℝ)) ≤ Real.log 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  let b : ℝ := 1 / (2 * (C : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb_twice : b + b = 1 / (C : ℝ) := by dsimp [b]; ring
  obtain ⟨N₁, h₁⟩ := happrox
  obtain ⟨N₂, h₂⟩ := hwindow
  obtain ⟨N₃, h₃⟩ := exists_nat_gt (-Real.log b)
  obtain ⟨N₄, h₄⟩ := exists_nat_gt (2 * Real.log 2 / a)
  refine ⟨min b (a / 2), lt_min hb (by positivity), N₁ + N₂ + N₃ + N₄ + 2 * d, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₃ : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N₃ ≤ n by omega)
  have hn₄ : (N₄ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N₄ ≤ n by omega)
  have hdist := abs_le.mp (h₁ n (by omega))
  have hBp := hBpos n hn1
  rcases h₂ n (by omega) with hlarge | hsmall
  · have he : Real.exp (-(n : ℝ)) ≤ b := by
      rw [← Real.exp_log hb, Real.exp_le_exp]
      linarith
    have hB : b ≤ B n := by linarith [hdist.1]
    have hterm : 0 ≤ (-Real.log (B n)) / (n : ℝ) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hBp.le (hBle n))) hnpos.le
    exact (min_le_left _ _).trans (le_add_of_le_of_nonneg hB hterm)
  · have hfloorNat : n ≤ 2 * (d * (n / d)) := by
      have hmod := Nat.mod_lt n hd
      have hsplit := Nat.div_add_mod n d
      omega
    have hfloor : (n : ℝ) ≤ 2 * (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * d * (n / d) by simpa [Nat.mul_assoc] using hfloorNat)
    have hrate : a * (n : ℝ) ≤ Real.log 2 * ((n / d : ℕ) : ℝ) := calc
      _ ≤ a * (2 * (d : ℝ) * ((n / d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfloor ha.le
      _ = (a * (2 * (d : ℝ))) * ((n / d : ℕ) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha_mul (by positivity)
    have hhalf : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    have hpow : (1 / 2 : ℝ) ^ (n / d) ≤ Real.exp (-(a * (n : ℝ))) := by
      rw [← hhalf, ← Real.exp_nat_mul, Real.exp_le_exp]
      linarith [mul_comm (Real.log 2) ((n / d : ℕ) : ℝ)]
    have herr : Real.exp (-(n : ℝ)) ≤ Real.exp (-(a * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right ha_le hnpos.le
      linarith
    have hcut : 2 * Real.log 2 ≤ (n : ℝ) * a :=
      (div_le_iff₀ ha).mp ((le_of_lt h₄).trans hn₄)
    have hBound : B n ≤ Real.exp (-(a / 2 * (n : ℝ))) := calc
      B n ≤ Real.exp (-(a * (n : ℝ))) + Real.exp (-(a * (n : ℝ))) := by
        linarith [hdist.2, hsmall.trans hpow, herr]
      _ = Real.exp (Real.log 2 - a * (n : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        linarith [mul_comm a (n : ℝ)]
    have hTerm : a / 2 ≤ (-Real.log (B n)) / (n : ℝ) := by
      apply (le_div_iff₀ hnpos).mpr
      have hlogB := (Real.log_le_iff_le_exp hBp).mpr hBound
      linarith
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le hBp.le hTerm)

private theorem nearest_le_add (x y : ℝ) :
    distToNearestInt x ≤ distToNearestInt y + |x - y| := by
  unfold distToNearestInt
  calc
    |x - round x| ≤ |x - round y| := round_le x (round y)
    _ = |(x - y) + (y - round y)| := by
      congr 1
      ring
    _ ≤ |y - round y| + |x - y| := by simpa only [add_comm] using abs_add_le (x - y) (y - round y)

private theorem block_nonempty (n : ℕ) : (Finset.Icc n (2 * n)).Nonempty :=
  ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- The factorial Taylor approximants have exponentially small error uniformly up to `2 * n`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let q : ℕ := n.factorial
    let p : ℕ := ∑ i ∈ Finset.range (n + 1), q / i.factorial
    ∀ k : ℕ, k ≤ 2 * n →
      |Real.exp (k : ℝ) - ((p : ℝ) / (q : ℝ)) ^ k| ≤ Real.exp (-(n : ℝ))

/-- On each sufficiently late dyadic window, the integer residues provide either
a uniformly large normalized residue or a geometric upper bound on every normalized residue. -/
def H2 : Prop :=
  ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    let q : ℕ := n.factorial
    let p : ℕ := ∑ i ∈ Finset.range (n + 1), q / i.factorial
    let r := fun k : ℕ => min (p ^ k % q ^ k) (q ^ k - p ^ k % q ^ k)
    (∃ k ∈ Finset.Icc n (2 * n), q ^ k ≤ C * r k) ∨
      (∀ k ∈ Finset.Icc n (2 * n), 2 ^ (n / d) * r k ≤ q ^ k)

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_2_R1.H2 := by
  intro hApprox hWindow
  let q (n : ℕ) : ℕ := n.factorial
  let p (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), q n / i.factorial
  let r (n k : ℕ) := min (p n ^ k % q n ^ k) (q n ^ k - p n ^ k % q n ^ k)
  let F (k : ℕ) := distToNearestInt (Real.exp (k : ℝ))
  let G (n k : ℕ) := distToNearestInt (((p n : ℝ) / (q n : ℝ)) ^ k)
  let B (n : ℕ) := (Finset.Icc n (2 * n)).sup' (block_nonempty n) F
  let R (n : ℕ) := (Finset.Icc n (2 * n)).sup' (block_nonempty n) (G n)
  have hn_mem (n : ℕ) : n ∈ Finset.Icc n (2 * n) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hBpos (n : ℕ) (hn : 1 ≤ n) : 0 < B n :=
    (OMA.R_Bugeaud01_problem_10_2_R1.distToNearestInt_exp_pos hn).trans_le
      (Finset.le_sup' F (hn_mem n))
  have hBle (n : ℕ) : B n ≤ 1 := by
    apply Finset.sup'_le
    intro k _
    exact (abs_sub_round (Real.exp (k : ℝ))).trans (by norm_num)
  have hRcalc (n k : ℕ) : G n k = (r n k : ℝ) / ((q n ^ k : ℕ) : ℝ) :=
    power_distance (p n) (q n) k (Nat.factorial_pos n)
  have hqpos (n k : ℕ) : 0 < ((q n ^ k : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (Nat.factorial_pos n) k)
  have hBR : ∃ N : ℕ, ∀ n ≥ N, |B n - R n| ≤ Real.exp (-(n : ℝ)) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hApprox
    refine ⟨N, fun n hn => abs_le.mpr ⟨?_, ?_⟩⟩
    · have h : R n ≤ B n + Real.exp (-(n : ℝ)) := by
        apply Finset.sup'_le
        intro k hk
        have hErr := hN n hn k (Finset.mem_Icc.mp hk).2
        refine (nearest_le_add _ _).trans (add_le_add (Finset.le_sup' F hk) ?_)
        rw [abs_sub_comm]
        exact hErr
      linarith
    · have h : B n ≤ R n + Real.exp (-(n : ℝ)) := by
        apply Finset.sup'_le
        intro k hk
        exact (nearest_le_add _ _).trans
          (add_le_add (Finset.le_sup' (G n) hk) (hN n hn k (Finset.mem_Icc.mp hk).2))
      linarith
  obtain ⟨C, d, hC, hd, hEvent⟩ := hWindow
  have hCr : 0 < (C : ℝ) := by exact_mod_cast hC
  have hR : ∃ N : ℕ, ∀ n ≥ N, 1 / (C : ℝ) ≤ R n ∨ R n ≤ (1 / 2 : ℝ) ^ (n / d) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEvent
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨k, hk, hlarge⟩ | hsmall
    · left
      refine le_trans ?_ (Finset.le_sup' (G n) hk)
      rw [hRcalc]
      apply (div_le_div_iff₀ hCr (hqpos n k)).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast hlarge
    · right
      apply Finset.sup'_le
      intro k hk
      rw [hRcalc, div_pow, one_pow]
      apply (div_le_div_iff₀ (hqpos n k) (by positivity)).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast hsmall k hk
  obtain ⟨δ, hδ, N, hN⟩ := eventually_lower_of_window B R C d hC hd hBpos hBle hBR hR
  exact ⟨δ, hδ, Filter.eventually_atTop.mpr ⟨N, hN⟩⟩

end OMA.R_Bugeaud01_problem_10_2_R1_H2_R1
