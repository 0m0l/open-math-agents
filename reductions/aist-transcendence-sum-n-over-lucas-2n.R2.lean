import OMAStatements.S_aist_transcendence_sum_n_over_lucas_2n

-- Reduction aist-transcendence-sum-n-over-lucas-2n.R2
-- Credit: @Qwert-ly

/-!
# A congruence obstruction using finite Lucas sums

Write T_N for the first N terms and x for the sum. Approximate the positive
powers of T_N simultaneously by multiples of b after multiplication by a
common m congruent to 1 modulo b. The bound m ≤ N makes the truncation
error negligible. For any integral polynomial p annihilating x, the
resulting integer combination then tends to zero, while its residue
modulo b is fixed by the constant coefficient. Choosing b larger than
the absolute value of a nonzero constant coefficient gives a contradiction.
-/

namespace OMA.R_aist_transcendence_sum_n_over_lucas_2n_R2

open Filter Polynomial OMA.S_aist_transcendence_sum_n_over_lucas_2n
open scoped Topology

private lemma weighted_pow {x : ℝ} {T m : ℕ → ℝ}
    (ht : Tendsto T atTop (𝓝 x))
    (he : Tendsto (fun k => m k * (x - T k)) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun k => m k * (x ^ i - T k ^ i)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := (ih.mul_const x).add (he.mul (ht.pow i))
    rw [zero_mul, zero_mul, add_zero] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    dsimp
    ring

/-- A near return of the first d powers forces the constant term of every
annihilating polynomial of degree at most d to vanish modulo b. -/
private lemma divides_constant {x : ℝ} (p : ℤ[X]) (hp : aeval x p = 0)
    (b : ℕ) (t : ℕ → ℕ) (z : ℕ → ℕ → ℤ)
    (h : ∀ i < p.natDegree, Tendsto (fun k =>
      ((b * t k + 1 : ℕ) : ℝ) * x ^ (i+1) - (b : ℝ) * (z i k : ℝ)) atTop (𝓝 0)) :
    (b : ℤ) ∣ p.coeff 0 := by
  let s := Finset.range p.natDegree
  let c := p.coeff 0
  let a := fun i => p.coeff (i+1)
  let w : ℕ → ℤ := fun k => t k * c + ∑ i ∈ s, a i * z i k
  have hp' : (c : ℝ) + ∑ i ∈ s, (a i : ℝ) * x ^ (i+1) = 0 := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hp
    simpa only [s, c, a, zsmul_eq_mul, pow_zero, mul_one, add_comm] using hp
  have lim : Tendsto (fun k => ∑ i ∈ s, (a i : ℝ) *
      (((b * t k + 1 : ℕ) : ℝ) * x ^ (i+1) - (b : ℝ) * (z i k : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum s (fun i hi =>
      (h i (Finset.mem_range.mp hi)).const_mul (a i : ℝ)))
  have hz : Tendsto (fun k => ((-(c + (b : ℤ) * w k) : ℤ) : ℝ)) atTop (𝓝 0) := by
    refine lim.congr' (Eventually.of_forall fun k => ?_)
    dsimp [w]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp_rw [show ∀ i, (a i : ℝ) * (((b : ℝ) * t k + 1) * x ^ (i+1)) =
      ((b : ℝ) * t k + 1) * ((a i : ℝ) * x ^ (i+1)) from fun i => by ring,
      show ∀ i, (a i : ℝ) * ((b : ℝ) * z i k) =
        (b : ℝ) * ((a i : ℝ) * z i k) from fun i => by ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum, eq_neg_of_add_eq_zero_right hp']
    ring
  obtain ⟨k, hk⟩ := (hz.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).exists
  rw [Real.dist_eq, sub_zero, abs_lt] at hk
  have hlt : (-1 : ℤ) < -(c + (b : ℤ) * w k) ∧ -(c + (b : ℤ) * w k) < (1 : ℤ) := by
    exact_mod_cast hk
  refine ⟨- w k, ?_⟩
  rw [mul_neg]
  change c = _
  omega

/-- A weighted tail estimate for the original series. -/
def H1 : Prop :=
  let u := fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (lucas (2 * (n + 1)) : ℝ)
  Summable u ∧ Tendsto (fun N : ℕ => (N : ℝ) * ((∑' n, u n) - ∑ n ∈ Finset.range N, u n))
    atTop (𝓝 0)

/-- Simultaneous approximation with a prescribed residue for the multiplier.
All entries use finite sums of rationals. For each fixed dimension and modulus,
the multiplier is bounded by the number of terms in the truncation. -/
def H2 : Prop :=
  let T := fun N : ℕ => ∑ n ∈ Finset.range N,
    ((n + 1 : ℕ) : ℝ) / (lucas (2 * (n + 1)) : ℝ)
  ∀ d b : ℕ, 2 ≤ b →
    ∃ (N t : ℕ → ℕ) (z : ℕ → ℕ → ℤ), Tendsto N atTop atTop ∧
      (∀ k, b * t k + 1 ≤ N k) ∧
      ∀ i < d, Tendsto (fun k => ((b * t k + 1 : ℕ) : ℝ) * T (N k) ^ (i+1) -
        (b : ℝ) * (z i k : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_aist_transcendence_sum_n_over_lucas_2n.main := by
  let u := fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (lucas (2 * (n + 1)) : ℝ)
  let x := ∑' n, u n
  let T := fun N => ∑ n ∈ Finset.range N, u n
  rintro ⟨hu, he⟩ h2
  change Transcendental ℚ x
  intro ha
  have hx : 0 < x := by
    exact hu.tsum_pos (fun n => by positivity) 0 (by norm_num [u, lucas])
  have hz := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ha
  obtain ⟨p, hc, hp⟩ := hz.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hx.ne')
  let b := (p.coeff 0).natAbs + 2
  obtain ⟨N, t, z, hN, hm, hr⟩ := h2 p.natDegree b (by unfold b; omega)
  let m := fun k => ((b * t k + 1 : ℕ) : ℝ)
  have ht : Tendsto (fun k => T (N k)) atTop (𝓝 x) :=
    hu.hasSum.tendsto_sum_nat.comp hN
  have hw : Tendsto (fun k => m k * (x - T (N k))) atTop (𝓝 0) := by
    have hpos (k : ℕ) : 0 ≤ x - T (N k) :=
      sub_nonneg.mpr (hu.sum_le_tsum _ (fun n _ => by positivity))
    exact squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _) (hpos k))
      (fun k => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm k)) (hpos k)) (he.comp hN)
  have hd : (b : ℤ) ∣ p.coeff 0 := by
    apply divides_constant p hp b t z
    intro i hi
    have h := (weighted_pow ht hw (i+1)).add (hr i hi)
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    dsimp [m, T, u]
    ring
  have := Int.natAbs_le_of_dvd_ne_zero hd hc
  unfold b at this
  omega

end OMA.R_aist_transcendence_sum_n_over_lucas_2n_R2
