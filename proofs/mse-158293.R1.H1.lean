import OMAReductions.R_mse_158293_R1

namespace OMA.Aux_mse_158293_R1_H1

open OMA.S_mse_158293 OMA.R_mse_158293_R1 Finset

/-- The parity indicator of the `i`-th iterate, as a real number. -/
noncomputable def X (i r : ℕ) : ℝ := if Odd (f^[i] r) then 1 else 0

/-- Martingale differences: `D 0 = h 0` and `D (k+1) = h (k+1) + h k / 2`, where `h = X - 2/3`. -/
noncomputable def D : ℕ → ℕ → ℝ
  | 0, r => X 0 r - 2/3
  | k+1, r => X (k+1) r + X k r / 2 - 1

lemma X_eq (i r : ℕ) : X i r = if f^[i] r % 2 = 1 then 1 else 0 := by
  unfold X; simp [Nat.odd_iff]

lemma X_periodic {i k : ℕ} (hi : i ≤ k) (x : ℕ) : X i (x + 2^(k+1)) = X i x := by
  rw [X_eq, X_eq, parity_lift hi x]

lemma D_periodic {i m : ℕ} (hi : i ≤ m) (x : ℕ) : D i (x + 2^(m+1)) = D i x := by
  cases i with
  | zero => simp only [D, X_periodic hi]
  | succ k => simp only [D, X_periodic hi, X_periodic (show k ≤ m by omega)]

lemma D_flip (m x : ℕ) : D (m+1) (x + 2^(m+1)) = - D (m+1) x := by
  have hs := iterate_dyadic_shift m x 1
  rw [mul_one, mul_one] at hs
  have h3 : 3^m % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  simp only [D, X, Function.iterate_succ_apply', hs, next_odd_iff]
  simp only [Nat.odd_iff]
  generalize f^[m] x = y
  generalize 3^m = s at h3 ⊢
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

lemma sum_antiperiodic (G : ℕ → ℝ) (M : ℕ) (hG : ∀ r, G (r + M) = - G r) (N : ℕ) :
    ∑ r ∈ range (2*M*N), G r = 0 := by
  have hper : ∀ r, G (r + 2*M) = G r := by
    intro r; rw [show r + 2*M = (r + M) + M by ring, hG, hG, neg_neg]
  have hperN : ∀ N r, G (2*M*N + r) = G r := by
    intro N; induction N with
    | zero => intro r; simp
    | succ N ih => intro r; rw [show 2*M*(N+1) + r = (2*M*N + r) + 2*M by ring, hper, ih]
  have hblock : ∑ r ∈ range (2*M), G r = 0 := by
    rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro r _; rw [add_comm M r, hG]; ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*M*(N+1) = 2*M*N + 2*M by ring, Finset.sum_range_add, ih, zero_add]
    simp_rw [hperN N]; exact hblock

lemma orth {i n L : ℕ} (hin : i < n) (hnL : n ≤ L) :
    ∑ r ∈ range (2^(L+1)), D i r * D n r = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hQ : 2^(L+1) = 2 * 2^(m+1) * 2^(L-m-1) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
  rw [hQ]
  apply sum_antiperiodic
  intro r
  rw [D_periodic (by omega) r, D_flip]; ring

lemma X_sq_le (i r : ℕ) : (X i r - 2/3)^2 ≤ 4/9 := by
  unfold X; split_ifs <;> norm_num

lemma D_sq_le (k r : ℕ) : (D k r)^2 ≤ 1 := by
  cases k with
  | zero => simp only [D]; unfold X; split_ifs <;> norm_num
  | succ k => simp only [D]; unfold X; split_ifs <;> norm_num

/-- Partial sums of the centred parities. -/
noncomputable def S (n r : ℕ) : ℝ := ∑ i ∈ range n, (X i r - 2/3)

/-- The martingale part. -/
noncomputable def T (n r : ℕ) : ℝ := ∑ i ∈ range n, (2/3) * D i r

lemma S_eq (n r : ℕ) : S (n+1) r = T (n+1) r + (X n r - 2/3)/3 := by
  induction n with
  | zero => simp [S, T, D]; ring
  | succ n ih =>
    have h1 : S (n+1+1) r = S (n+1) r + (X (n+1) r - 2/3) := by
      simp only [S]; rw [Finset.sum_range_succ]
    have h2 : T (n+1+1) r = T (n+1) r + (2/3) * D (n+1) r := by
      simp only [T]; rw [Finset.sum_range_succ]
    rw [h1, h2, ih]; simp only [D]; ring

lemma T_energy (L : ℕ) : ∀ n, n ≤ L →
    ∑ r ∈ range (2^(L+1)), (T n r)^2 ≤ (4/9) * n * (2^(L+1) : ℕ) := by
  intro n
  induction n with
  | zero => intro _; simp [T]
  | succ n ih =>
    intro hn
    have hcross : ∑ r ∈ range (2^(L+1)), T n r * D n r = 0 := by
      simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, orth hi' (by omega : n ≤ L), mul_zero]
    have hstep : ∀ r, (T (n+1) r)^2 = (T n r)^2 + (4/3) * (T n r * D n r) + (4/9) * (D n r)^2 := by
      intro r
      have : T (n+1) r = T n r + (2/3) * D n r := by
        simp only [T]; rw [Finset.sum_range_succ]
      rw [this]; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcross]
    have hD : ∑ r ∈ range (2^(L+1)), (D n r)^2 ≤ ∑ r ∈ range (2^(L+1)), (1:ℝ) :=
      Finset.sum_le_sum (fun r _ => D_sq_le n r)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hD
    have := ih (by omega)
    push_cast at this hD ⊢
    nlinarith

end OMA.Aux_mse_158293_R1_H1

open OMA.Aux_mse_158293_R1_H1

theorem OMA.solution : OMA.R_mse_158293_R1.H1 := by
  intro L hL
  dsimp only
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hg : ∀ r, (∑ i ∈ Finset.range (n+1),
      ((if Odd (OMA.S_mse_158293.f^[i] r) then (1:ℝ) else 0) - 2/3)) = S (n+1) r := fun r => rfl
  simp_rw [hg, S_eq]
  have hpt : ∀ r, (T (n+1) r + (X n r - 2/3)/3)^2 ≤ 2 * (T (n+1) r)^2 + 8/81 := by
    intro r
    have := X_sq_le n r
    nlinarith [sq_nonneg (T (n+1) r - (X n r - 2/3)/3)]
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.range (2^(n+1+1))) => hpt r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hT := T_energy (n+1) (n+1) le_rfl
  push_cast at hsum hT ⊢
  have hQ : (0:ℝ) < 2^(n+1+1) := by positivity
  nlinarith
