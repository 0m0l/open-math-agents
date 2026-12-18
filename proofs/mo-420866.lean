import OMAStatements.S_mo_420866

open PowerSeries OMA.S_mo_420866
open scoped PowerSeries

namespace Mo420866

private theorem quintic_subst (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) :
    (g X).subst f = g f := by
  have hs := HasSubst.of_constantCoeff_zero' hf
  simp only [g, subst_add hs, subst_sub hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C]
  rfl

private theorem inverse_exists : ∃ f : ℚ⟦X⟧, constantCoeff f = 0 ∧ g f = X := by
  let p : ℚ⟦X⟧ := g X
  have hp : constantCoeff p = 0 := by simp [p, g]
  have hu : IsUnit (coeff 1 p) := by
    have h : coeff 1 p = 1 := by
      simp [p, g, coeff_X_pow]
    rw [h]
    exact isUnit_one
  let f := p.substInvOfIsUnit hu
  have hf : constantCoeff f = 0 := constantCoeff_substInvOfIsUnit p hu
  refine ⟨f, hf, ?_⟩
  rw [← quintic_subst f hf]
  exact subst_substInvOfIsUnit_right p hp hu

theorem inverse_unique : ∃! f : ℚ⟦X⟧, constantCoeff f = 0 ∧ g f = X := by
  obtain ⟨f, hf, hfg⟩ := inverse_exists
  refine ⟨f, ⟨hf, hfg⟩, ?_⟩
  rintro q ⟨hq, hqg⟩
  let u := 1 - (q + f) + C (1 / 120 : ℚ) *
    (q ^ 4 + q ^ 3 * f + q ^ 2 * f ^ 2 + q * f ^ 3 + f ^ 4)
  have hu : constantCoeff u = 1 := by simp [u, hq, hf]
  have hu' : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have hm : (q - f) * u = 0 := by
    calc
      _ = g q - g f := by dsimp [u, g]; ring
      _ = 0 := by rw [hqg, hfg, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hu')

private theorem coeff_mul_le_terms {a b c d : ℚ⟦X⟧} {n : ℕ}
    (h : ∀ i j : ℕ, i + j = n →
      coeff i a * coeff j b ≤ coeff i c * coeff j d) :
    coeff n (a * b) ≤ coeff n (c * d) := by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun p hp => h p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)

private theorem coeff_mul_nonneg_at {a b : ℚ⟦X⟧} {n : ℕ}
    (ha : ∀ i ≤ n, 0 ≤ coeff i a) (hb : ∀ i ≤ n, 0 ≤ coeff i b) :
    0 ≤ coeff n (a * b) := by
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact mul_nonneg (ha _ (by omega)) (hb _ (by omega))

private theorem coeff_pow_nonneg_at {a : ℚ⟦X⟧} {n : ℕ}
    (ha : ∀ i ≤ n, 0 ≤ coeff i a) (k : ℕ) : 0 ≤ coeff n (a ^ k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, coeff_one]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg_at (fun i hi => ih (fun j hj => ha j (hj.trans hi))) ha

private theorem coeff_mul_le_of_lt {a b c : ℚ⟦X⟧} {n : ℕ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (hc : constantCoeff c = 0)
    (hab : ∀ i < n, coeff i a ≤ coeff i b) (hc' : ∀ i < n, 0 ≤ coeff i c) :
    coeff n (a * c) ≤ coeff n (b * c) := by
  -- A summand involving degree n also involves a zero constant coefficient.
  apply coeff_mul_le_terms
  intro i j hij
  by_cases hi : i = 0
  · simp [hi, coeff_zero_eq_constantCoeff, ha, hb]
  by_cases hj : j = 0
  · simp [hj, coeff_zero_eq_constantCoeff, hc]
  exact mul_le_mul_of_nonneg_right (hab i (by omega)) (hc' j (by omega))

private theorem coeff_X_nonneg (n : ℕ) : 0 ≤ coeff n (X : ℚ⟦X⟧) := by
  rw [coeff_X]
  split <;> norm_num

private theorem square_bound {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (hg : g f = X) (n : ℕ) :
    0 ≤ coeff n (f - X) ∧ coeff n (f ^ 2) ≤ 2 * coeff n (f - X) ∧
      coeff n (f ^ 4) ≤ 8 * coeff n (f - X) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have f_nonneg : ∀ i < n, 0 ≤ coeff i f := by
      intro i hi
      have h := (ih i hi).1
      rw [map_sub] at h
      linarith [coeff_X_nonneg i]
    have f_sq_nonneg : 0 ≤ coeff n (f ^ 2) := by
      rw [pow_two]
      simpa only [zero_mul, map_zero] using
        (coeff_mul_le_of_lt (a := 0) (b := f) (c := f) (n := n) (map_zero _) hf hf
          (fun i hi => by simpa only [map_zero] using f_nonneg i hi) f_nonneg)
    have f_sq_le : ∀ i < n, coeff i (f ^ 2) ≤ coeff i (C 2 * f) := by
      intro i hi
      have h := (ih i hi).2.1
      rw [map_sub] at h
      rw [coeff_C_mul]
      linarith [coeff_X_nonneg i]
    have step (k : ℕ) : coeff n (f ^ (k + 3)) ≤ 2 * coeff n (f ^ (k + 2)) := by
      have h := coeff_mul_le_of_lt (a := f ^ 2) (b := C 2 * f) (c := f ^ (k + 1))
        (n := n) (by simp [hf]) (by simp [hf]) (by simp [hf, pow_succ])
        f_sq_le (fun i hi => coeff_pow_nonneg_at (fun j hj => f_nonneg j (hj.trans_lt hi)) _)
      rw [← pow_add, mul_assoc, ← pow_succ', coeff_C_mul] at h
      rw [show 2 + (k + 1) = k + 3 by omega] at h
      exact h
    have h5 := step 2
    have h4 := step 1
    have h3 := step 0
    norm_num at h5 h4 h3
    have he : f - X = f ^ 2 - C (1 / 120 : ℚ) * f ^ 5 := by
      rw [← hg, g]
      ring
    rw [he, map_sub, coeff_C_mul]
    exact ⟨by linarith, by linarith, by linarith⟩

theorem quintic_nonnegative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (hg : g f = X)
    (n : ℕ) : 0 ≤ coeff n (g (f - X)) := by
  let h := f - X
  have hh (i : ℕ) : 0 ≤ coeff i h := (square_bound hf hg i).1
  have hb (i : ℕ) : coeff i h ≤ coeff i f := by
    change coeff i (f - X) ≤ coeff i f
    rw [map_sub]
    exact sub_le_self _ (coeff_X_nonneg i)
  have hf' (i : ℕ) : 0 ≤ coeff i f := (hh i).trans (hb i)
  have mixed (a b i : ℕ) :
      coeff i (f ^ a * h ^ b) ≤ coeff i (f ^ (a + b)) := by
    induction b generalizing i with
    | zero => simp
    | succ b ih =>
      rw [pow_succ h b, ← mul_assoc, Nat.add_succ, pow_succ]
      apply coeff_mul_le_terms
      intro j k _
      exact mul_le_mul (ih j) (hb k) (hh k) (coeff_pow_nonneg_at (fun l _ => hf' l) _)
  -- Subtract the two evaluations of g and factor both differences of powers.
  have he : g h = (X : ℚ⟦X⟧) *
      (f + h - C (1 / 120 : ℚ) * (f ^ 4 + f ^ 3 * h + f ^ 2 * h ^ 2 + f * h ^ 3 + h ^ 4)) := by
    have hd : f - h = X := by dsimp [h]; ring
    calc
      g h = (X : ℚ⟦X⟧) + (g h - g f) := by rw [hg]; ring
      _ = (f - h) *
          (f + h - C (1 / 120 : ℚ) * (f ^ 4 + f ^ 3 * h + f ^ 2 * h ^ 2 + f * h ^ 3 + h ^ 4)) := by
        rw [← hd, g, g]
        ring
      _ = _ := by rw [hd]
  rw [show f - X = h from rfl, he, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul']
  split
  · let i := n - 1
    change 0 ≤ coeff i
      (f + h - C (1 / 120 : ℚ) * (f ^ 4 + f ^ 3 * h + f ^ 2 * h ^ 2 + f * h ^ 3 + h ^ 4))
    have m31 : coeff i (f ^ 3 * h) ≤ coeff i (f ^ 4) := by
      simpa only [pow_one, Nat.reduceAdd] using mixed 3 1 i
    have m22 : coeff i (f ^ 2 * h ^ 2) ≤ coeff i (f ^ 4) := mixed 2 2 i
    have m13 : coeff i (f * h ^ 3) ≤ coeff i (f ^ 4) := by
      simpa only [pow_one, Nat.reduceAdd] using mixed 1 3 i
    have m04 : coeff i (h ^ 4) ≤ coeff i (f ^ 4) := by
      simpa only [pow_zero, one_mul, zero_add] using mixed 0 4 i
    have h4 : coeff i (f ^ 4) ≤ 8 * coeff i h := (square_bound hf hg i).2.2
    simp only [map_sub, map_add, coeff_C_mul]
    linarith [hh i, hf' i]
  · exact le_rfl

end Mo420866

theorem OMA.solution : type_of% @OMA.S_mo_420866.main := by
  exact ⟨Mo420866.inverse_unique, fun _ hf hg n => Mo420866.quintic_nonnegative hf hg n⟩
