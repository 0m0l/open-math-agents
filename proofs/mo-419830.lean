import OMAStatements.S_mo_419830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419830.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Formal logarithmic derivative identities from the Leibniz rule
    intro K _ d hmul
    have hd1 : d 1 = 0 := by
      have h := hmul 1 1; simp only [mul_one, one_mul] at h
      exact left_eq_add.mp h
    have hprod : ∀ a b : K, a ≠ 0 → b ≠ 0 → d (a * b) / (a * b) = d a / a + d b / b := by
      intro a b ha hb
      rw [hmul a b]; field_simp [ha, hb]; ring
    have hpow : ∀ a : K, a ≠ 0 → ∀ n : ℕ, d (a ^ n) / a ^ n = (n : K) * (d a / a) := by
      intro a ha n
      induction n with
      | zero => simp [hd1]
      | succ k ih =>
        rw [pow_succ, hprod (a ^ k) a (pow_ne_zero k ha) ha, ih, Nat.cast_succ]
        ring
    have hdiv : ∀ a b : K, a ≠ 0 → b ≠ 0 → d (a / b) / (a / b) = d a / a - d b / b := by
      intro a b ha hb
      have h := hprod (a / b) b (div_ne_zero ha hb) hb
      rw [div_mul_cancel₀ a hb] at h
      exact eq_sub_of_add_eq h.symm
    exact ⟨hd1, hprod, hpow, hdiv⟩
  · -- 2. Real logarithmic derivative deriv (log ∘ f) x = deriv f x / f x
    intro f x hf hfx
    exact (hf.hasDerivAt.log hfx).deriv
  · -- 3. Polynomial logarithmic derivative equals sum of simple poles 1 / (x - r_i)
    intro K _ m r x hne
    induction m with
    | zero =>
      simp
    | succ k ih =>
      have hprev := ih (fun i : Fin k ↦ r i.castSucc) (fun i ↦ hne i.castSucc)
      set Q : Polynomial K := ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i.castSucc))
      set L : Polynomial K := Polynomial.X - Polynomial.C (r (Fin.last k))
      have hP : ∏ i : Fin (k + 1), (Polynomial.X - Polynomial.C (r i)) = Q * L :=
        Fin.prod_univ_castSucc _
      have hLne : L.eval x ≠ 0 := by
        simp only [L, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (hne (Fin.last k))
      have hQne : Q.eval x ≠ 0 := hprev.1
      have hPne : (Q * L).eval x ≠ 0 := by
        rw [Polynomial.eval_mul]; exact mul_ne_zero hQne hLne
      refine ⟨hP ▸ hPne, ?_⟩
      rw [hP, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul]
      have hLd : L.derivative.eval x = 1 := by
        simp [L, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      rw [hLd, mul_one, Fin.sum_univ_castSucc, ← hprev.2]
      have hLeval : L.eval x = x - r (Fin.last k) := by simp [L]
      rw [hLeval]
      have hsub_ne : x - r (Fin.last k) ≠ 0 := sub_ne_zero.mpr (hne (Fin.last k))
      field_simp [hQne, hsub_ne]
  · -- 4. Constant scalar invariance of df / f
    intro K _ d hmul c a hc ha hdc
    rw [hmul c a, hdc, zero_mul, add_zero]
    field_simp [hc, ha]
