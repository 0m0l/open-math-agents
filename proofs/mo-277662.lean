import OMAStatements.S_mo_277662
open OMA.S_mo_277662
namespace OMAAux_S_mo_277662

theorem main_aux : ∀ p : ℝ, 0 < p → p < 1 →
    entropy2 p = (2 - 2 * p) / (2 - p) * Real.log 2 + 2 * Real.log p +
      (2 - 2 * p) / p * Real.log (1 - p)  := by
  intro p hp hp1
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - p := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  set r : ℝ := q^2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]
    exact pow_lt_one₀ hq0.le hq1 two_ne_zero
  have nr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have nq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have g1 : HasSum (fun i : ℕ => r^i) (1-r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have g2 : HasSum (fun i : ℕ => (i:ℝ) * r^i) (r / (1-r)^2) := hasSum_coe_mul_geometric_of_norm_lt_one nr
  have k1 : HasSum (fun i : ℕ => q^i) (1-q)⁻¹ := hasSum_geometric_of_lt_one hq0.le hq1
  have k2 : HasSum (fun i : ℕ => (i:ℝ) * q^i) (q / (1-q)^2) := hasSum_coe_mul_geometric_of_norm_lt_one nq
  have pos1 : ∀ x : ℝ, 0 ≤ x → ∀ i : ℕ, 0 ≤ x^i := fun x hx i => pow_nonneg hx i
  have prod : ∀ (u v : ℕ → ℝ) (a b : ℝ), HasSum u a → HasSum v b → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      HasSum (fun x : ℕ × ℕ => u x.1 * v x.2) (a * b) := by
    intro u v a b hu hv u0 v0
    exact hu.mul hv (hu.summable.mul_of_nonneg hv.summable u0 v0)
  have P1 := prod _ _ _ _ g1 k1 (pos1 r hr0) (pos1 q hq0.le)
  have P2 := prod _ _ _ _ g2 k1 (fun i => mul_nonneg (Nat.cast_nonneg _) (pos1 r hr0 i)) (pos1 q hq0.le)
  have P3 := prod _ _ _ _ g1 k2 (pos1 r hr0) (fun i => mul_nonneg (Nat.cast_nonneg _) (pos1 q hq0.le i))
  set L : ℝ := Real.log 2 + 2 * Real.log p + Real.log q with hL
  have S1 : HasSum (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i))
      (p^2 * (2 * Real.log p) * (1-r)⁻¹ + p^2 * (2 * Real.log q) * (r / (1-r)^2)) := by
    have e : (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i)) =
        fun i : ℕ => p^2 * (2 * Real.log p) * r^i + p^2 * (2 * Real.log q) * ((i:ℝ) * r^i) := by
      funext i
      unfold Pdiag
      rw [← hq, Real.log_pow, Real.log_mul (pow_ne_zero _ hq0.ne') hp.ne', Real.log_pow, hr, ← pow_mul]
      push_cast
      ring
    rw [e]
    exact (g1.mul_left _).add (g2.mul_left _)
  have S2 : HasSum (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
      (2 * p^2 * q * L * ((1-r)⁻¹ * (1-q)⁻¹) + 2 * p^2 * q * (2 * Real.log q) * (r / (1-r)^2 * (1-q)⁻¹)
        + 2 * p^2 * q * Real.log q * ((1-r)⁻¹ * (q / (1-q)^2))) := by
    have e : (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x)) =
        fun x : ℕ × ℕ => 2 * p^2 * q * L * (r^x.1 * q^x.2) + 2 * p^2 * q * (2 * Real.log q) * (((x.1:ℝ) * r^x.1) * q^x.2)
          + 2 * p^2 * q * Real.log q * (r^x.1 * ((x.2:ℝ) * q^x.2)) := by
      funext x
      obtain ⟨i, j⟩ := x
      have v : Poff p (i, j) = 2 * p^2 * q * (r^i * q^j) := by
        unfold Poff
        rw [← hq, hr, ← pow_mul]
        ring
      have l : Real.log (Poff p (i, j)) = L + (i:ℝ) * (2 * Real.log q) + (j:ℝ) * Real.log q := by
        rw [v, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hq0.ne',
          Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) (by positivity),
          hr, ← pow_mul, Real.log_pow, Real.log_pow, Real.log_pow, hL]
        push_cast
        ring
      rw [l, v]
      ring
    rw [e]
    exact ((P1.mul_left _).add (P2.mul_left _)).add (P3.mul_left _)
  unfold entropy2
  rw [S1.tsum_eq, S2.tsum_eq, ← hq, hL]
  have h1q : 1 - q = p := by rw [hq]; ring
  have h1r : 1 - r = p * (1 + q) := by rw [hr, ← h1q]; ring
  have h2p : 2 - p = 1 + q := by rw [hq]; ring
  have h22 : 2 - 2 * p = 2 * q := by rw [hq]; ring
  have hpq : p = 1 - q := h1q.symm
  rw [h1q, h1r, h2p, h22, hr]
  have a : (1:ℝ) + q ≠ 0 := by positivity
  have b : p ≠ 0 := hp.ne'
  field_simp
  rw [hpq]
  ring
end OMAAux_S_mo_277662

theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by exact @OMAAux_S_mo_277662.main_aux
