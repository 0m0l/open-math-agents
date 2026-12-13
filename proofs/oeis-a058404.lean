import OMAStatements.S_oeis_a058404

open Polynomial OMA.S_oeis_a058404 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058404.main := by
  have sdl (p : ℤ[X]) (c : ℤ) : (p.comp (X + C c)).natDegree ≤ p.natDegree := by
    have h := natDegree_comp_le (p := p) (q := X + C c); rwa [natDegree_X_add_C c, mul_one] at h
  have st (p : ℤ[X]) (c : ℤ) {n : ℕ} (hp : p.natDegree ≤ n) : (p.comp (X + C c)).coeff n = p.coeff n := by
    rcases lt_or_eq_of_le hp with h | rfl
    · rw [coeff_eq_zero_of_natDegree_lt ((sdl p c).trans_lt h), coeff_eq_zero_of_natDegree_lt h]
    · have h := coeff_comp_degree_mul_degree (p := p) (q := X + C c) (by rw [natDegree_X_add_C c]; decide)
      rwa [natDegree_X_add_C c, mul_one, leadingCoeff_X_add_C c, one_pow, mul_one, ← coeff_natDegree] at h
  have ad (p : ℤ[X]) (c : ℤ) {n : ℕ} (hp : p.natDegree ≤ n) : ((X + C c) * p).natDegree ≤ n + 1 := by
    simpa only [Nat.add_comm 1 n] using natDegree_mul_le_of_le (p := X + C c) (q := p) (natDegree_X_add_C c).le hp
  have atp (p : ℤ[X]) (c : ℤ) {n : ℕ} (hp : p.natDegree ≤ n) : ((X + C c) * p).coeff (n + 1) = p.coeff n := by
    rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_succ_self n)), mul_zero, add_zero]
  have deg (n : ℕ) : (pq n).1.natDegree ≤ n ∧ (pq n).2.natDegree ≤ n := by
    induction n with
    | zero => simp [pq]
    | succ n ih =>
      simp only [pq]
      have hp := (sdl (pq n).1 1).trans ih.1; have hq := (sdl (pq n).2 1).trans ih.2
      exact ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans (ad _ _ hp)) ((natDegree_C_mul_le _ _).trans (ad _ _ ih.1))) (ad _ _ hq),
        natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (ad _ _ hp)) ((natDegree_C_mul_le _ _).trans (ad _ _ ih.2))⟩
  let pT (n : ℕ) : ℤ := (pq n).1.coeff n
  let qT (n : ℕ) : ℤ := (pq n).2.coeff n
  have step (n : ℕ) : pT (n + 1) = 6 * pT n + qT n ∧ qT (n + 1) = 4 * pT n + 2 * qT n := by
    have hp := (deg n).1; have hq := (deg n).2
    have hsp := (sdl (pq n).1 1).trans hp; have hsq := (sdl (pq n).2 1).trans hq
    constructor <;> simp only [pT, qT, pq, coeff_add, coeff_C_mul, atp _ _ hsp, atp _ _ hsq, atp _ _ hp, atp _ _ hq, st _ _ hp, st _ _ hq]
    ring
  have coeffs (n : ℕ) : pT n = A057084 n ∧ pT (n + 1) = A057084 (n + 1) := by
    induction n with
    | zero =>
      have hp : pT 0 = 1 := by simp [pT, pq]
      have hq : qT 0 = 2 := by norm_num [qT, pq]
      refine ⟨hp, ?_⟩; have h := (step 0).1; norm_num [hp, hq] at h; exact h
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hr : pT (n + 2) = 8 * pT (n + 1) - 8 * pT n := by
        linear_combination (step (n + 1)).1 + (step n).2 - 2 * (step n).1
      change pT (n + 2) = A057084 (n + 2); rw [hr, ih.1, ih.2, A057084]
  intro k; simpa only [T, Nat.sub_zero, pT] using (coeffs k).1
