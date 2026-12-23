import OMAStatements.S_mo_396911
import Mathlib

open OMA.S_mo_396911
private def sg (b : Bool) : ℝ := if b then 1 else -1
private lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> norm_num [sg]
private lemma sg_sum {m : ℕ} (i : Fin m) : (∑ s : Fin m → Bool, sg (s i)) = 0 := by
  have h := Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin m => Equiv.boolNot)) (fun s => sg (s i)) (fun s => -sg (s i)) (by intro s; change sg (s i) = -sg (!(s i)); cases s i <;> norm_num [sg])
  simp only [Finset.sum_neg_distrib] at h
  linarith
private lemma mg {m : ℕ} (a : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ i, a i * sg (s i))) ≤ 2^m * Real.exp (∑ i, (a i)^2/2) := by
  simp only [Real.exp_sum]
  rw [← Fintype.prod_sum (fun i b => Real.exp (a i * sg b))]
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (f := fun i => ∑ b, Real.exp (a i * sg b)) (g := fun i => 2 * Real.exp (a i ^ 2 / 2)) (by intro i hi; positivity) (by intro i hi; have hh := Real.cosh_le_exp_half_sq (a i); rw [Real.cosh_eq] at hh; simp [sg]; linarith)
  simpa [Finset.prod_mul_distrib] using h
private def yy {m : ℕ} (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) := if i.1 = b then sg (s i.2) else 0
private lemma msq {m : ℕ} (i : Bool × Fin m) : mean (fun b s => yy b s i ^ 2) = 1/2 := by
  rcases i with ⟨b,i⟩; cases b <;> simp [mean, yy, sg_sq] <;> field_simp

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (2*K)
  have hn' : (0:ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hn'
  let m := n*n
  let w : Bool × Fin m → ℝ := fun i => if i.1 then 0 else (n:ℝ)⁻¹
  refine ⟨m, Nat.mul_pos hn0 hn0, yy, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b,i⟩; cases b <;> simp [w] <;> positivity
  · simp [Fintype.sum_prod_type, Fintype.sum_bool, w, m] <;> field_simp
  · rintro ⟨b,i⟩; cases b <;> simp [mean, yy, sg_sum]
  · intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [yy, sg_sq]
  · intro v t
    let E := Real.exp (t^2 * (∑ i, v i ^ 2) / 2)
    have hb (b : Bool) : (∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yy b s i)) ≤ 2^m * E := by
      have hh := mg (fun i => t * v (b,i))
      have he : (∑ i : Fin m, (t*v (b,i))^2/2) ≤ t^2 * (∑ i, v i ^ 2) / 2 := by
        simp only [mul_pow, ← Finset.sum_div, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_bool]
        cases b <;> apply div_le_div_of_nonneg_right _ (by norm_num) <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg t) <;> simp [Finset.sum_nonneg, sq_nonneg]
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
      cases b <;> simpa [Fintype.sum_prod_type, Fintype.sum_bool, yy, Finset.mul_sum, mul_assoc] using hh
    unfold mean
    apply (div_le_iff₀ (by positivity)).2
    change _ ≤ E * _
    linarith [hb true, hb false]
  · have hc (b : Bool) (s : Fin m → Bool) : |∑ i, w i * (yy b s i ^ 2 - mean (fun b' s' => yy b' s' i ^ 2))| = (n:ℝ)/2 := by
      simp only [msq, Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> norm_num [w, yy, sg_sq, m, abs_mul, abs_of_pos hn'] <;> field_simp <;> ring
    simp only [hc]
    simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hh := Real.add_one_le_exp ((n:ℝ)/2/K)
    have hh' : 1 < (n:ℝ)/2/K := (lt_div_iff₀ hK).2 (by linarith)
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith [mul_pos (show 0 < (2:ℝ)^m by positivity) (show 0 < Real.exp ((n:ℝ)/2/K)-2 by linarith)]
