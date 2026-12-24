import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H1_R1
import Mathlib
/-!
A finite Eneström–Kakeya estimate for the reciprocal central binomial square sum.
For the radius use @minimumnz's lemma. The strict Horner invariant avoids having
to analyze equality in the triangle inequality. Splitting the monic quadratic
over the complex numbers counts roots with multiplicity.
-/

open Polynomial
lemma quadratic_bounds_of_norm_roots (A : ℤ[X]) (ha : A.Monic)
    (hd : A.natDegree = 2)
    (hb : ∀ z : ℂ, aeval z A = 0 → ‖z‖ < 16) :
    |A.coeff 1| < 32 ∧ |A.coeff 0| < 256 := by
  let P := A.map (algebraMap ℤ ℂ)
  have hs := IsAlgClosed.splits P
  have hc : P.roots.card = 2 := hs.natDegree_eq_card_roots.symm.trans
    ((ha.natDegree_map _).trans hd)
  obtain ⟨u,v,huv⟩ := Multiset.card_eq_two.mp hc
  have hp : P = (X - C u) * (X - C v) := by
    simpa [huv] using hs.eq_prod_roots_of_monic (ha.map (algebraMap ℤ ℂ))
  have hz (z : ℂ) (h : z = u ∨ z = v) : ‖z‖ < 16 := by
    apply hb
    rw [← eval_map_algebraMap]
    change P.eval z = 0
    rw [hp]
    rcases h with rfl | rfl <;> simp
  have hu := hz u (.inl rfl)
  have hv := hz v (.inr rfl)
  have h1 : (A.coeff 1 : ℂ) = -(u + v) := by
    have e := congrArg (fun p : ℂ[X] => p.coeff 1) hp
    simp [P, sub_mul, mul_sub] at e
    linear_combination e
  have h0 : (A.coeff 0 : ℂ) = u * v := by
    simpa [P] using congrArg (fun p : ℂ[X] => p.coeff 0) hp
  have hi : |(A.coeff 1 : ℝ)| < 32 := by
    rw [← Complex.norm_intCast, h1, norm_neg]
    linarith [norm_add_le u v]
  have hj : |(A.coeff 0 : ℝ)| < 256 := by
    rw [← Complex.norm_intCast, h0, norm_mul]
    nlinarith [mul_pos (sub_pos.mpr hu) (show (0:ℝ) < 16 by norm_num),
      mul_nonneg (norm_nonneg u) (sub_nonneg.mpr hv.le)]
  exact ⟨by exact_mod_cast hi, by exact_mod_cast hj⟩

-- uses note #2437926
-- Finite prefix radius by @minimumnz.
lemma binom_radius (n : ℕ) : ∃ R : ℝ, 0 < R ∧ R < 16 ∧
    ∀ i < n, ((i+1 : ℕ).centralBinom : ℝ)^2 ≤ R*(i.centralBinom : ℝ)^2 := by
  induction n with
  | zero => exact ⟨1,by norm_num,by norm_num,by simp⟩
  | succ n ih =>
    obtain ⟨R,hr,hu,h⟩ := ih
    have hn := Nat.centralBinom_pos n
    have hx : (n+1).centralBinom < 4*n.centralBinom := by
      apply lt_of_mul_lt_mul_left (a:=n+1) _ (Nat.zero_le _)
      rw [Nat.succ_mul_centralBinom_succ]
      nlinarith
    have hp : (0:ℝ) < n.centralBinom := by exact_mod_cast hn
    have ht : ((n+1).centralBinom : ℝ) < 4*n.centralBinom := by exact_mod_cast hx
    have hl : ((n+1).centralBinom : ℝ)^2 < 16*(n.centralBinom : ℝ)^2 := by
      nlinarith [show (0:ℝ) ≤ (n+1).centralBinom by positivity]
    have hh : 0 < (n.centralBinom : ℝ)^2 := by positivity
    refine ⟨max R (((n+1).centralBinom : ℝ)^2 / (n.centralBinom : ℝ)^2),
      hr.trans_le (le_max_left _ _),max_lt hu ((div_lt_iff₀ hh).mpr hl),?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact (div_le_iff₀ hh).mp (le_max_right _ _)
    exact (h i h').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

lemma horner_ne_zero (a : ℕ → ℝ) (P : ℕ → ℂ)
    (z : ℂ) (R : ℝ) (hr : 0 < R) (hz : R < ‖z‖)
    (ha : ∀ i, 0 < a i) (hp : P 0 = a 0) (hs : ∀ i, P (i+1) = z * P i + a (i+1))
    (n : ℕ) (h : ∀ i < n, a (i+1) ≤ R * a i) : P n ≠ 0 := by
  let Q (i : ℕ) := (z - R) * P i + ((R * a i : ℝ) : ℂ)
  have bound (k : ℕ) (hk : k ≤ n) : R * a k < ‖Q k‖ := by
    induction k with
    | zero =>
      have e : Q 0 = z * a 0 := by unfold Q; rw [hp, Complex.ofReal_mul]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha 0)]
      exact mul_lt_mul_of_pos_right hz (ha 0)
    | succ i ih =>
      let d := R * a i - a (i+1)
      have hd : 0 ≤ d := sub_nonneg.mpr (h i hk)
      have e : Q (i+1) = z * (Q i - (d : ℂ)) := by
        unfold Q d
        rw [hs, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
      have lower : a (i+1) < ‖Q i - (d : ℂ)‖ := by
        have e' := norm_sub_norm_le (Q i) (d : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd] at e'
        change ‖Q i‖ - (R * a i - a (i+1)) ≤ _ at e'
        linarith [ih (by omega)]
      rw [e, norm_mul]
      exact mul_lt_mul hz lower.le (ha _) (norm_nonneg _)
  intro hn
  have ht := bound n le_rfl
  unfold Q at ht
  rw [hn, mul_zero, zero_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hr (ha n))] at ht
  exact lt_irrefl _ ht

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1_H1_R1.H1 := by
  let F (j : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (j+1), C ((Nat.centralBinom (j-i) : ℤ)^2) * X^i
  intro n _ A ha hd hdiv
  change A ∣ F n at hdiv
  obtain ⟨R, hr, hr', hh⟩ := binom_radius n
  have step (i : ℕ) : F (i+1) = X * F i + C (((i+1).centralBinom : ℤ)^2) := by
    unfold F
    rw [Finset.sum_range_succ', Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    · simp
  apply quadratic_bounds_of_norm_roots A ha hd
  intro z hz
  by_contra! he
  let a (i : ℕ) : ℝ := (i.centralBinom : ℝ)^2
  let P (i : ℕ) : ℂ := aeval z (F i)
  have hp : P 0 = a 0 := by simp [P, F, a]
  have hs (i : ℕ) : P (i+1) = z * P i + a (i+1) := by
    simp [P, step, a]
  have hpos (i : ℕ) : 0 < a i := by
    have h := Nat.centralBinom_pos i
    unfold a
    positivity
  apply horner_ne_zero a P z R hr (hr'.trans_le he) hpos hp hs n hh
  have hv := aeval_dvd z hdiv
  rw [hz, zero_dvd_iff] at hv
  exact hv
