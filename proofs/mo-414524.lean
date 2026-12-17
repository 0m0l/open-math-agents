import OMAStatements.S_mo_414524

/-!
Disproof of `OMA.S_mo_414524.main`:
For `n = 2`, `x = 0`, and `α = 1`, we have `α > n / 2 - 1 / 2 = 1 / 2`, yet every
exponential phase equals `1`, so along radii `R = 2 ^ M` (`M : ℕ`) the real part
of `S 2 0 1 (2 ^ M)` dominates the partial harmonic sum
`∑ j ∈ Finset.Icc 1 (2 ^ M), (1 : ℝ) / j ≥ 1 + (M : ℝ) / 2`,
contradicting the claimed convergence as `R → ∞`.
-/

namespace OMA.P_mo_414524

open OMA.S_mo_414524
open Filter

/-- For any `R : ℝ`, the set of nonzero integer lattice points in `ℤ^2` of
Euclidean norm at most `R` is finite. -/
lemma latticeSet_finite (R : ℝ) :
    {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R}.Finite := by
  let B : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-⌈R⌉) ⌈R⌉)
  refine (B.finite_toSet).subset ?_
  intro m hm
  rcases hm with ⟨-, hmR⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) := Real.sqrt_nonneg _
  have hR_nonneg : 0 ≤ R := hsqrt_nonneg.trans hmR
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hsum_nonneg : 0 ≤ ∑ j : Fin 2, (m j : ℝ) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq_le : (m i : ℝ) ^ 2 ≤ R ^ 2 := by
    calc
      (m i : ℝ) ^ 2 ≤ ∑ j : Fin 2, (m j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 2 => (m j : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ = (Real.sqrt (∑ j : Fin 2, (m j : ℝ) ^ 2)) ^ 2 := (Real.sq_sqrt hsum_nonneg).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ hsqrt_nonneg hmR 2
  obtain ⟨hneg, hpos⟩ := abs_le_of_sq_le_sq' hsq_le hR_nonneg
  have hle_ceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  have hupper : m i ≤ ⌈R⌉ := by
    exact_mod_cast hpos.trans hle_ceil
  have hlower : -⌈R⌉ ≤ m i := by
    have hneg' : -(⌈R⌉ : ℝ) ≤ (m i : ℝ) := by linarith
    exact_mod_cast hneg'
  exact Finset.mem_Icc.mpr ⟨hlower, hupper⟩

/-- Standard grouping lower bound for dyadic harmonic partial sums:
`1 + (M : ℝ) / 2 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 : ℝ) / (j : ℝ)`. -/
lemma harmonic_two_pow_ge (M : ℕ) :
    1 + (M : ℝ) / 2 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 : ℝ) / (j : ℝ) := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k))
        (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      refine Finset.disjoint_left.mpr ?_
      intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (j : ℝ) := by
      have hterm : ∀ j ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ),
          (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hle : (j : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hj.2
        exact one_div_le_one_div_of_le hj_pos hle
      have hsum_ge : ∑ _j ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ),
            ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (j : ℝ) :=
        Finset.sum_le_sum hterm
      have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ)).card = 2 ^ k := by
        rw [Nat.card_Icc]
        have hpow_eq : 2 ^ (k + 1) + 1 = (2 ^ k + 1) + 2 ^ k := by ring
        rw [hpow_eq, Nat.add_sub_cancel_left]
      have hpow_pos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        (1 / 2 : ℝ)
          = ((Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ)).card : ℝ) *
              ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            rw [hcard]
            push_cast [pow_succ]
            field_simp [hpow_pos]
        _ = ∑ _j ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ),
              ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (j : ℝ) := hsum_ge
    push_cast
    linarith

/-- Lower bound on `(S 2 0 1 (2 ^ M)).re` by embedding `{1, ..., 2 ^ M}` along
the first coordinate axis. -/
lemma re_S_ge_harmonic (M : ℕ) :
    1 + (M : ℝ) / 2 ≤ (S 2 0 1 ((2 ^ M : ℕ) : ℝ)).re := by
  let R : ℝ := ((2 ^ M : ℕ) : ℝ)
  let s : Set (Fin 2 → ℤ) := {m : Fin 2 → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R}
  have hs : s.Finite := latticeSet_finite R
  have hS_eq : S 2 0 1 R =
      ∑ m ∈ hs.toFinset, ((1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold S
    change ∑ᶠ m ∈ s,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin 2, (m i : ℝ) * (0 : Fin 2 → ℝ) i : ℝ) : ℂ)) /
          ((Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) ^ (1 : ℝ) : ℝ) : ℂ) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Real.rpow_one]
  have hre_eq : (S 2 0 1 R).re =
      ∑ m ∈ hs.toFinset, (1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2)) := by
    rw [hS_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp
  let e : ℕ → Fin 2 → ℤ := fun j => ![(j : ℤ), 0]
  have he_inj : Function.Injective e := by
    intro a b hab
    have h0 : e a 0 = e b 0 := congrFun hab 0
    simp only [e, Matrix.cons_val_zero] at h0
    exact_mod_cast h0
  have he_norm : ∀ j : ℕ, Real.sqrt (∑ i : Fin 2, (e j i : ℝ) ^ 2) = (j : ℝ) := by
    intro j
    simp [e, Fin.sum_univ_two, Real.sqrt_sq (Nat.cast_nonneg j)]
  have he_mem : ∀ j ∈ Finset.Icc (1 : ℕ) (2 ^ M), e j ∈ hs.toFinset := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · intro h0
      have hz := congrFun h0 0
      simp only [e, Matrix.cons_val_zero, Pi.zero_apply] at hz
      omega
    · rw [he_norm j]
      dsimp [R]
      exact_mod_cast hj.2
  have himage_sub : (Finset.Icc (1 : ℕ) (2 ^ M)).image e ⊆ hs.toFinset := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact he_mem j hj
  have hnonneg : ∀ m ∈ hs.toFinset,
      0 ≤ 1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2) := fun m _ =>
    div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hsum_le : ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 : ℝ) / (j : ℝ) ≤ (S 2 0 1 R).re := by
    rw [hre_eq]
    calc
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 : ℝ) / (j : ℝ)
        = ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 / Real.sqrt (∑ i : Fin 2, (e j i : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [he_norm j]
      _ = ∑ m ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).image e,
            (1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2)) := by
          rw [Finset.sum_image (fun a _ b _ hab => he_inj hab)]
      _ ≤ ∑ m ∈ hs.toFinset, (1 / Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himage_sub (fun m hm _ => hnonneg m hm)
  exact (harmonic_two_pow_ge M).trans hsum_le

end OMA.P_mo_414524

/-- Disproof of `OMA.S_mo_414524.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro hmain
  obtain ⟨L, hL⟩ := (hmain 2 (by norm_num) 0 1 (by norm_num)).1 (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
  let M : ℕ := Nat.ceil (max N 0) + Nat.ceil (max (2 * L.re) 0) + 2
  have hM_ge_N : N ≤ ((2 ^ M : ℕ) : ℝ) := by
    have h1 : N ≤ (Nat.ceil (max N 0) : ℝ) :=
      (le_max_left N 0).trans (Nat.le_ceil _)
    have h2 : (Nat.ceil (max N 0) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max N 0) ≤ M)
    have h3 : (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans (h2.trans h3)
  have hdist : dist (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)) L < 1 :=
    hN ((2 ^ M : ℕ) : ℝ) hM_ge_N
  have hre_lt : (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)).re < L.re + 1 := by
    have h1 : (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)).re - L.re ≤
        dist (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)) L := by
      calc
        (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)).re - L.re
          = (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ) - L).re := by simp
        _ ≤ |(OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ) - L).re| := le_abs_self _
        _ ≤ ‖OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ) - L‖ := Complex.abs_re_le_norm _
        _ = dist (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)) L := (Complex.dist_eq _ _).symm
    linarith
  have hre_ge : 1 + (M : ℝ) / 2 ≤ (OMA.S_mo_414524.S 2 0 1 ((2 ^ M : ℕ) : ℝ)).re :=
    OMA.P_mo_414524.re_S_ge_harmonic M
  have hM_re : 2 * L.re ≤ (Nat.ceil (max (2 * L.re) 0) : ℝ) :=
    (le_max_left (2 * L.re) 0).trans (Nat.le_ceil _)
  have hM_big : (Nat.ceil (max (2 * L.re) 0) : ℝ) + 2 ≤ (M : ℝ) := by
    exact_mod_cast (by omega : Nat.ceil (max (2 * L.re) 0) + 2 ≤ M)
  linarith
