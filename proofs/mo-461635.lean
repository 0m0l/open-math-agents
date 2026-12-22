import OMAStatements.S_mo_461635

/-!
# Proof for mo-461635

Proves that no RKHS `H` on `[0, 1]` contains the sample paths of a Brownian motion `B` with
probability `1`.

Proof outline:
1. By Riesz representation, each continuous evaluation `f ↦ ι f t` is represented by `k t : H`.
2. By Baire category on `[0, 1]`, there exists `N` and `(a, b) ⊆ [0, 1]` (`0 < a < b ≤ 1`)
   such that `{t | ‖k t‖ ≤ N}` is dense in `(a, b)`.
3. Choosing a countable dense family of such points in `(a, b)` and projecting `B` onto the
   finite-dimensional span of each finite prefix gives a global `M ≥ 1` (`P`-outer measure `≥ 1/2`)
   such that every finite-dimensional projection `Z_m` satisfies `P(‖Z_m‖ ≤ M) ≥ 1/2`.
4. Diagonalizing the covariance operator of `Z_m` gives independent Gaussian coordinates, yielding
   `∫ ‖Z_m‖^2 ∂P ≤ 4 * exp 1 * M^2` uniformly in `m`.
5. Testing the standardized Brownian increments `Ξ_i = Δ_i / √d_i` against `T^*(Z_m)` via the
   truncated discrete Hilbert kernel `M_{ji} = 1 / (j - i + 1/2)` (which has `O(1)` operator norm
   on `ℓ^2` by Abel summation by parts on `[-π, π]`) yields `Ω(√m * log m) ≤ O(√m * M * N)`,
   contradiction for large `m`.
-/

universe u

namespace OMA.P_mo_461635

open MeasureTheory ProbabilityTheory Real Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

section HilbertKernel

private lemma sin_half_mul_sum_sin (a b : ℕ) (hab : a ≤ b) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Ico a b, Real.sin (((j : ℝ) + 1 / 2) * θ) =
      Real.cos ((a : ℝ) * θ) - Real.cos ((b : ℝ) * θ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
    have h_id : 2 * Real.sin (θ / 2) * Real.sin (((k : ℝ) + 1 / 2) * θ) =
        Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
      have h1 := Real.cos_sub ((k : ℝ) * θ + θ / 2) (θ / 2)
      have h2 := Real.cos_add ((k : ℝ) * θ + θ / 2) (θ / 2)
      have h_eq1 : (k : ℝ) * θ + θ / 2 - θ / 2 = (k : ℝ) * θ := by ring
      have h_eq2 : (k : ℝ) * θ + θ / 2 + θ / 2 = ((k + 1 : ℕ) : ℝ) * θ := by
        push_cast; ring
      have h_eq3 : ((k : ℝ) + 1 / 2) * θ = (k : ℝ) * θ + θ / 2 := by ring
      rw [h_eq1] at h1
      rw [h_eq2] at h2
      rw [h_eq3]
      linarith
    rw [h_id]
    ring

private lemma sum_sin_abs_le (a b : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    |∑ j ∈ Finset.Ico a b, Real.sin (((j : ℝ) + 1 / 2) * θ)| ≤ π / θ := by
  by_cases hab : a ≤ b
  · have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin_lb : θ / π ≤ Real.sin (θ / 2) := by
      have h := Real.mul_le_sin (by positivity) (by linarith : θ / 2 ≤ π / 2)
      have h_eq : 2 / π * (θ / 2) = θ / π := by field_simp
      linarith
    have t1 : |2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Ico a b, Real.sin (((j : ℝ) + 1 / 2) * θ)| ≤
        2 := by
      rw [sin_half_mul_sum_sin a b hab θ]
      calc
        |Real.cos ((a : ℝ) * θ) - Real.cos ((b : ℝ) * θ)|
          ≤ |Real.cos ((a : ℝ) * θ)| + |Real.cos ((b : ℝ) * θ)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    rw [abs_mul, abs_of_pos (by positivity)] at t1
    have h1 : |∑ j ∈ Finset.Ico a b, Real.sin (((j : ℝ) + 1 / 2) * θ)| ≤
        2 / (2 * Real.sin (θ / 2)) :=
      (le_div_iff₀' (by positivity)).mpr t1
    have h2 : 2 / (2 * Real.sin (θ / 2)) = 1 / Real.sin (θ / 2) := by field_simp
    calc
      |∑ j ∈ Finset.Ico a b, Real.sin (((j : ℝ) + 1 / 2) * θ)|
        ≤ 1 / Real.sin (θ / 2) := h1.trans_eq h2
      _ ≤ 1 / (θ / π) := one_div_le_one_div_of_le (by positivity) hsin_lb
      _ = π / θ := one_div_div θ π
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty, abs_zero]
    positivity

private lemma abel_sum_sin_div (a b : ℕ) (hab : a ≤ b) (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ π) :
    |∑ k ∈ Finset.Ico a b, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)| ≤
      (π / θ) / ((a : ℝ) + 1 / 2) := by
  let A : ℕ → ℝ := fun k => ∑ j ∈ Finset.Ico a k, Real.sin (((j : ℝ) + 1 / 2) * θ)
  have r6 : ∀ k, |A k| ≤ π / θ := fun k => sum_sin_abs_le a k θ hθ0 hθpi
  have h_eq : ∀ b ≥ a,
      ∑ k ∈ Finset.Ico a b, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2) =
        A b / ((b : ℝ) + 1 / 2) +
          ∑ k ∈ Finset.Ico a b,
            A (k + 1) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k + 1 : ℕ) + 1 / 2)) := by
    intro b' hb'
    induction b', hb' using Nat.le_induction with
    | base => simp [A]
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, ih]
      have t3 : Real.sin (((m : ℝ) + 1 / 2) * θ) = A (m + 1) - A m := by
        simp [A, Finset.sum_Ico_succ_top hm]
      rw [t3]
      ring
  rw [h_eq b hab]
  have h_sum_diff :
      ∑ k ∈ Finset.Ico a b, (1 / ((k : ℝ) + 1 / 2) - 1 / ((k + 1 : ℕ) + 1 / 2)) =
        1 / ((a : ℝ) + 1 / 2) - 1 / ((b : ℝ) + 1 / 2) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      ring
  have w8 : ∀ k ∈ Finset.Ico a b,
      0 ≤ 1 / ((k : ℝ) + 1 / 2) - 1 / ((k + 1 : ℕ) + 1 / 2) := by
    intro k _
    have h1 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have h2 : (k : ℝ) + 1 / 2 ≤ ((k + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  calc
    |A b / ((b : ℝ) + 1 / 2) +
        ∑ k ∈ Finset.Ico a b,
          A (k + 1) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k + 1 : ℕ) + 1 / 2))|
      ≤ |A b / ((b : ℝ) + 1 / 2)| +
          ∑ k ∈ Finset.Ico a b,
            |A (k + 1) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k + 1 : ℕ) + 1 / 2))| :=
        (abs_add_le _ _).trans (add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (π / θ) / ((b : ℝ) + 1 / 2) +
          ∑ k ∈ Finset.Ico a b,
            (π / θ) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k + 1 : ℕ) + 1 / 2)) := by
        gcongr with k hk
        · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) + 1 / 2)]
          exact div_le_div_of_nonneg_right (r6 b) (by positivity)
        · rw [abs_mul, abs_of_nonneg (w8 k hk)]
          exact mul_le_mul_of_nonneg_right (r6 _) (w8 k hk)
    _ = (π / θ) / ((b : ℝ) + 1 / 2) +
          (π / θ) * (1 / ((a : ℝ) + 1 / 2) - 1 / ((b : ℝ) + 1 / 2)) := by
        rw [← Finset.mul_sum, h_sum_diff]
    _ = (π / θ) / ((a : ℝ) + 1 / 2) := by ring

private lemma dirichlet_sin_sum_bound (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (-π) π) :
    |∑ k ∈ Finset.range m, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)| ≤ 17 := by
  wlog hθ0 : 0 ≤ θ generalizing θ
  · have u0 : -θ ∈ Set.Icc (-π) π := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have u6 := this (-θ) u0 (by linarith)
    have h_eq : ∑ k ∈ Finset.range m, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2) =
        - ∑ k ∈ Finset.range m, Real.sin (((k : ℝ) + 1 / 2) * (-θ)) / ((k : ℝ) + 1 / 2) := by
      rw [← Finset.sum_neg_distrib]
      congr 1 with k
      rw [mul_neg, Real.sin_neg, neg_div]
      ring
    rwa [h_eq, abs_neg]
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  let K := Nat.floor (1 / θ)
  let a := min m K
  have u7 : a ≤ m := min_le_left m K
  have r2 : ∑ k ∈ Finset.range m, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2) =
      (∑ k ∈ Finset.range a, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)) +
        ∑ k ∈ Finset.Ico a m, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2) := by
    simp_rw [← Nat.Ico_zero_eq_range]
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le a) u7]
  rw [r2]
  have h_head : |∑ k ∈ Finset.range a, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)| ≤ 1 := by
    calc
      |∑ k ∈ Finset.range a, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)|
        ≤ ∑ k ∈ Finset.range a, |Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range a, θ := by
          gcongr with k _
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)]
          have hsin : |Real.sin (((k : ℝ) + 1 / 2) * θ)| ≤ (((k : ℝ) + 1 / 2) * θ) :=
            Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
          calc
            |Real.sin (((k : ℝ) + 1 / 2) * θ)| / ((k : ℝ) + 1 / 2)
              ≤ (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2) :=
                div_le_div_of_nonneg_right hsin (by positivity)
            _ = θ := mul_div_cancel_left₀ θ (by positivity)
      _ = (a : ℝ) * θ := by simp
      _ ≤ (K : ℝ) * θ := by gcongr; exact min_le_right m K
      _ ≤ (1 / θ) * θ := by gcongr; exact Nat.floor_le (by positivity)
      _ = 1 := one_div_mul_cancel hθ_pos.ne'
  have h_tail : |∑ k ∈ Finset.Ico a m, Real.sin (((k : ℝ) + 1 / 2) * θ) / ((k : ℝ) + 1 / 2)| ≤ 16 := by
    by_cases h_emp : m ≤ K
    · have : a = m := min_eq_left h_emp
      simp [this]
    · have ha_eq : a = K := min_eq_right (Nat.le_of_not_ge h_emp)
      have h1 := abel_sum_sin_div a m u7 θ hθ_pos hθ.2
      rw [ha_eq] at h1 ⊢
      have h_denom : 1 / (4 * π) ≤ ((K : ℝ) + 1 / 2) * (θ / π) := by
        by_cases hK : K = 0
        · have h_lt : 1 / θ < 1 := Nat.floor_eq_zero.mp hK
          have hθ1 : 1 < θ := by
            have h1 := (one_div_lt hθ_pos zero_lt_one).mp h_lt
            simpa using h1
          rw [hK]
          have h_pi_pos := Real.pi_pos
          have t3 : 1 / (4 * π) ≤ ((0 : ℝ) + 1 / 2) * (1 / π) := by
            have t2 : ((0 : ℝ) + 1 / 2) * (1 / π) = 1 / (2 * π) := by ring
            rw [t2]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          nlinarith [div_lt_div_of_pos_right hθ1 Real.pi_pos]
        · have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hK)
          have h_lt : 1 / θ < (K : ℝ) + 1 := Nat.lt_floor_add_one (1 / θ)
          have h_half : 1 / (2 * θ) ≤ (K : ℝ) + 1 / 2 := by
            have t2 : 1 / (2 * θ) = (1 / θ) / 2 := by ring
            linarith
          calc
            1 / (4 * π) ≤ 1 / (2 * π) :=
              one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_pos])
            _ = (1 / (2 * θ)) * (θ / π) := by field_simp
            _ ≤ ((K : ℝ) + 1 / 2) * (θ / π) :=
              mul_le_mul_of_nonneg_right h_half (by positivity)
      have h_div : (π / θ) / ((K : ℝ) + 1 / 2) ≤ 4 * π := by
        have t2 : (π / θ) / ((K : ℝ) + 1 / 2) = 1 / (((K : ℝ) + 1 / 2) * (θ / π)) := by
          field_simp
        rw [t2]
        calc
          1 / (((K : ℝ) + 1 / 2) * (θ / π)) ≤ 1 / (1 / (4 * π)) :=
            one_div_le_one_div_of_le (by positivity) h_denom
          _ = 4 * π := by field_simp
      exact h1.trans (h_div.trans (by linarith [Real.pi_lt_four] : 4 * π ≤ 16))
  exact (abs_add_le _ _).trans (by linarith)

private noncomputable def dirichletKernel (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ),
    exp (I * (((k : ℝ) + 1 / 2) * θ)) / ((k : ℝ) + 1 / 2)

private lemma dirichletKernel_eq (m : ℕ) (θ : ℝ) :
    dirichletKernel m θ = (2 * I) *
      ∑ j ∈ Finset.range m, ((Real.sin (((j : ℝ) + 1 / 2) * θ) / ((j : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  unfold dirichletKernel
  have r2 : Finset.Ico (-(m : ℤ)) (m : ℤ) =
      Finset.Ico (-(m : ℤ)) 0 ∪ Finset.Ico 0 (m : ℤ) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [r2, Finset.sum_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
    rw [Finset.mem_Ico] at hx₁ hx₂; omega)]
  have r3 : ∑ k ∈ Finset.Ico (0 : ℤ) (m : ℤ),
      exp (I * (((k : ℝ) + 1 / 2) * θ)) / ((k : ℝ) + 1 / 2) =
      ∑ j ∈ Finset.range m,
        exp (I * (((j : ℝ) + 1 / 2) * θ)) / ((j : ℝ) + 1 / 2) := by
    refine Finset.sum_bij (fun (k : ℤ) _ => k.toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk.1
      rw [this]
  have u0 : ∑ k ∈ Finset.Ico (-(m : ℤ)) 0,
      exp (I * (((k : ℝ) + 1 / 2) * θ)) / ((k : ℝ) + 1 / 2) =
      - ∑ j ∈ Finset.range m,
        exp (-I * (((j : ℝ) + 1 / 2) * θ)) / ((j : ℝ) + 1 / 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (k : ℤ) _ => (-k - 1).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨-(j : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have u1 : ((-k - 1).toNat : ℝ) = -(k : ℝ) - 1 := by
        have h1 : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have u8 : ((-(k : ℝ) - 1 : ℝ) : ℂ) + 1 / 2 = -((k : ℂ) + 1 / 2) := by push_cast; ring
      have h_arg : -I * ((((-(k : ℝ) - 1 : ℝ) : ℂ) + 1 / 2) * (θ : ℂ)) =
          I * (((k : ℂ) + 1 / 2) * (θ : ℂ)) := by rw [u8]; ring
      rw [u1, h_arg, u8]
      push_cast
      rw [div_neg, neg_neg]
  rw [r3, u0]
  have e1 : (- ∑ j ∈ Finset.range m,
        exp (-I * (((j : ℝ) + 1 / 2) * θ)) / ((j : ℝ) + 1 / 2)) +
      ∑ j ∈ Finset.range m,
        exp (I * (((j : ℝ) + 1 / 2) * θ)) / ((j : ℝ) + 1 / 2) =
      ∑ j ∈ Finset.range m,
        (exp (I * (((j : ℝ) + 1 / 2) * θ)) -
          exp (-I * (((j : ℝ) + 1 / 2) * θ))) / ((j : ℝ) + 1 / 2) := by
    rw [add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1 with j
    ring
  rw [e1, Finset.mul_sum]
  congr 1 with j
  have h_sin : (Real.sin (((j : ℝ) + 1 / 2) * θ) : ℂ) =
      (exp (I * (((j : ℝ) + 1 / 2) * θ)) -
        exp (-I * (((j : ℝ) + 1 / 2) * θ))) / (2 * I) := by
    rw [ofReal_sin, Complex.sin]
    have h2I : (2 * I : ℂ) ≠ 0 := by simp
    rw [div_eq_div_iff (by norm_num) h2I]
    have h_e1 : exp (-↑(((j : ℝ) + 1 / 2) * θ) * I) =
        exp (-I * (((j : ℝ) + 1 / 2) * θ)) := by
      congr 1; push_cast; ring
    have h_e2 : exp (↑(((j : ℝ) + 1 / 2) * θ) * I) =
        exp (I * (((j : ℝ) + 1 / 2) * θ)) := by
      congr 1; push_cast; ring
    rw [h_e1, h_e2]
    linear_combination (exp (-I * (((j : ℝ) + 1 / 2) * θ)) -
      exp (I * (((j : ℝ) + 1 / 2) * θ))) * 2 * I_mul_I
  rw [show ((Real.sin (((j : ℝ) + 1 / 2) * θ) / ((j : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (Real.sin (((j : ℝ) + 1 / 2) * θ) : ℂ) / ((j : ℝ) + 1 / 2 : ℂ) by push_cast; rfl]
  rw [h_sin]
  have hj_ne : (j : ℂ) + 1 / 2 ≠ 0 := by
    intro h
    have : (((j : ℝ) + 1 / 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
    exact (by positivity : (0 : ℝ) < (j : ℝ) + 1 / 2).ne' (ofReal_eq_zero.mp this)
  field_simp [hj_ne]

private lemma dirichletKernel_norm_le (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Icc (-π) π) :
    ‖dirichletKernel m θ‖ ≤ 34 := by
  rw [dirichletKernel_eq]
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_I, mul_one]
  have h_sum_norm :
      ‖∑ j ∈ Finset.range m, ((Real.sin (((j : ℝ) + 1 / 2) * θ) / ((j : ℝ) + 1 / 2) : ℝ) : ℂ)‖ ≤
        17 := by
    rw [← ofReal_sum, norm_real]
    exact dirichlet_sin_sum_bound m θ hθ
  linarith

private lemma intervalIntegral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (-π)..π, exp (I * (n : ℝ) * θ) = if n = 0 then (2 * π : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
    simp [real_smul]
  · simp only [hn, ↓reduceIte]
    have h_ne : I * (n : ℂ) ≠ 0 := by
      refine mul_ne_zero I_ne_zero ?_
      exact_mod_cast hn
    have h_deriv : ∀ θ ∈ Set.uIcc (-π) π,
        HasDerivAt (fun x : ℝ => exp (I * (n : ℝ) * x) / (I * (n : ℂ)))
          (exp (I * (n : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => I * (n : ℂ) * (x : ℂ)) (I * (n : ℂ)) θ := by
        simpa using (ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (n : ℂ))
      have h2 := (Complex.hasDerivAt_exp _).comp θ h1
      simpa [mul_assoc, h_ne] using h2.div_const (I * (n : ℂ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      ((Continuous.intervalIntegrable (by fun_prop) _ _))]
    have h_eq : exp (I * (n : ℝ) * π) = exp (I * (n : ℝ) * (-π)) := by
      calc
        exp (I * (n : ℝ) * π)
          = exp (I * (n : ℝ) * (-π)) * exp ((n : ℂ) * (2 * π * I)) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
        _ = exp (I * (n : ℝ) * (-π)) * 1 := by
            rw [exp_int_mul_two_pi_mul_I]
        _ = exp (I * (n : ℝ) * (-π)) := mul_one _
    rw [h_eq, ofReal_neg, sub_self]

private lemma intervalIntegral_trig_norm_sq (m : ℕ) (a : Fin m → ℝ) (c : ℝ) :
    ∫ θ in (-π)..π, ‖∑ j : Fin m, (a j : ℂ) * exp (I * (((j : ℝ) + c) * θ))‖ ^ 2 =
      2 * π * ∑ j : Fin m, a j ^ 2 := by
  let f : ℝ → ℂ := fun θ => ∑ j : Fin m, (a j : ℂ) * exp (I * (((j : ℝ) + c) * θ))
  have hf_sq : ∀ θ : ℝ, ((‖f θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin m, ∑ k : Fin m, (a j * a k : ℂ) * exp (I * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    rw [ofReal_pow, ← mul_conj']
    simp only [f, map_sum, map_mul, conj_ofReal]
    rw [Finset.sum_mul]
    congr 1 with j
    rw [Finset.mul_sum]
    congr 1 with k
    have t4 : starRingEnd ℂ (exp (I * (((k : ℝ) + c) * θ))) =
        exp (-I * (((k : ℝ) + c) * θ)) := by
      rw [← exp_conj]
      congr 1
      simp [conj_I]
    rw [t4]
    calc
      (a j : ℂ) * exp (I * (((j : ℝ) + c) * θ)) *
          ((a k : ℂ) * exp (-I * (((k : ℝ) + c) * θ)))
        = (a j * a k : ℂ) *
            (exp (I * (((j : ℝ) + c) * θ)) *
              exp (-I * (((k : ℝ) + c) * θ))) := by ring
      _ = (a j * a k : ℂ) * exp (I * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  have r4 : ((∫ θ in (-π)..π, ‖f θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin m, ∑ k : Fin m, (a j * a k : ℂ) *
        ∫ θ in (-π)..π, exp (I * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hf_sq]
    rw [intervalIntegral.integral_finsetSum]
    · congr 1 with j
      rw [intervalIntegral.integral_finsetSum]
      · congr 1 with k
        exact intervalIntegral.integral_const_mul _ _
      · intro k _; exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · intro j _; exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp_rw [intervalIntegral_exp_int_mul_I] at r4
  have h_re : ∫ θ in (-π)..π, ‖f θ‖ ^ 2 = (2 * π) * ∑ j : Fin m, a j ^ 2 := by
    have h_eq : (∑ j : Fin m, ∑ k : Fin m, (a j * a k : ℂ) *
        (if (j : ℤ) - (k : ℤ) = 0 then (2 * π : ℂ) else 0)) =
        ((2 * π * ∑ j : Fin m, a j ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      congr 1 with j
      rw [Finset.sum_eq_single j]
      · simp [sq, mul_comm, mul_assoc]
      · intro k _ hkj
        have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by
          intro h
          apply hkj
          exact Fin.ext (by omega)
        simp [hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [h_eq] at r4
    exact ofReal_injective r4
  exact h_re

private lemma hilbert_kernel_integral (m : ℕ) (u v : Fin m → ℝ) :
    ∫ θ in (-π)..π, dirichletKernel m θ *
        (∑ j : Fin m, (u j : ℂ) * exp (I * (((-(j : ℝ) + 0) : ℝ) * θ))) *
        (∑ i : Fin m, (v i : ℂ) * exp (I * (((i : ℝ) - 1 / 2) * θ))) =
      (2 * π : ℂ) *
        ((∑ j : Fin m, ∑ i : Fin m, u j * v i / ((j : ℝ) - (i : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  let U : ℝ → ℂ := fun θ => ∑ j : Fin m, (u j : ℂ) * exp (I * (((-(j : ℝ) + 0) : ℝ) * θ))
  let V : ℝ → ℂ := fun θ => ∑ i : Fin m, (v i : ℂ) * exp (I * (((i : ℝ) - 1 / 2) * θ))
  change ∫ θ in (-π)..π, dirichletKernel m θ * U θ * V θ = _
  have e5 : ∀ θ : ℝ, dirichletKernel m θ * U θ * V θ =
      ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ∑ j : Fin m, ∑ i : Fin m,
        ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          exp (I * (((k - (j : ℤ) + (i : ℤ) : ℤ) : ℝ) * θ)) := by
    intro θ
    dsimp only [dirichletKernel, U, V]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_e : exp (I * (((k : ℝ) + 1 / 2) * θ)) *
          exp (I * ((-(j : ℝ) + 0) * θ)) *
          exp (I * (((i : ℝ) - 1 / 2) * θ)) =
        exp (I * (((k - (j : ℤ) + (i : ℤ) : ℤ) : ℝ) * θ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      _ = ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
            (exp (I * (((k : ℝ) + 1 / 2) * θ)) *
              exp (I * ((-(j : ℝ) + 0) * θ)) *
              exp (I * (((i : ℝ) - 1 / 2) * θ))) := by
          push_cast; ring
      _ = _ := by rw [h_e]
  simp_rw [e5]
  have w6 : ∀ (k : ℤ) (j i : Fin m), Continuous (fun θ : ℝ =>
      ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
        exp (I * (((k - (j : ℤ) + (i : ℤ) : ℤ) : ℝ) * θ))) :=
    fun k j i => by fun_prop
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun i _ => w6 k j i).intervalIntegrable _ _)]
  have h_inner_k : ∀ k : ℤ,
      (∫ θ in (-π)..π, ∑ j : Fin m, ∑ i : Fin m,
        ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          exp (I * (((k - (j : ℤ) + (i : ℤ) : ℤ) : ℝ) * θ))) =
      ∑ j : Fin m, ∑ i : Fin m,
        ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (if k - (j : ℤ) + (i : ℤ) = 0 then (2 * π : ℂ) else 0) := by
    intro k
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ fun i _ => w6 k j i).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (w6 k j i).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_assoc : ∀ θ : ℝ,
        exp (I * (((k - (j : ℤ) + (i : ℤ) : ℤ) : ℝ) * θ)) =
        exp (I * ((k - (j : ℤ) + (i : ℤ) : ℤ) : ℝ) * θ) := fun θ => by
      rw [mul_assoc]
    simp_rw [h_assoc, intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
  simp_rw [h_inner_k]
  have h_swap : ∀ j : Fin m,
      ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ∑ i : Fin m,
        ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (if k - (j : ℤ) + (i : ℤ) = 0 then (2 * π : ℂ) else 0) =
      ∑ i : Fin m, (2 * π : ℂ) * ((u j * v i / ((j : ℝ) - (i : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    intro j
    rw [Finset.sum_comm]
    congr 1 with i
    have h_mem : (j : ℤ) - (i : ℤ) ∈ Finset.Ico (-(m : ℤ)) (m : ℤ) := by
      rw [Finset.mem_Ico]
      omega
    rw [Finset.sum_eq_single ((j : ℤ) - (i : ℤ))]
    · simp [mul_comm]
    · intro k _ hkne
      have : k - (j : ℤ) + (i : ℤ) ≠ 0 := by omega
      simp [this]
    · intro hnot; exact False.elim (hnot h_mem)
  have h_sum_j :
      ∑ j : Fin m, ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ∑ i : Fin m,
        ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (if k - (j : ℤ) + (i : ℤ) = 0 then (2 * π : ℂ) else 0) =
      ∑ j : Fin m, ∑ i : Fin m,
        (2 * π : ℂ) * ((u j * v i / ((j : ℝ) - (i : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    congr 1 with j
    exact h_swap j
  have h_reord :
      (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ∑ j : Fin m, ∑ i : Fin m,
        ((u j * v i / ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
          (if k - (j : ℤ) + (i : ℤ) = 0 then (2 * π : ℂ) else 0)) =
      ∑ j : Fin m, ∑ i : Fin m,
        (2 * π : ℂ) * ((u j * v i / ((j : ℝ) - (i : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    exact h_sum_j
  rw [h_reord]
  push_cast
  rw [Finset.mul_sum]
  congr 1 with j
  rw [Finset.mul_sum]

private lemma hilbert_cs (U V : ℝ → ℂ) (hU : Continuous U) (hV : Continuous V) :
    ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ ≤
      Real.sqrt (∫ θ in (-π)..π, ‖U θ‖ ^ 2) * Real.sqrt (∫ θ in (-π)..π, ‖V θ‖ ^ 2) := by
  let A := Real.sqrt (∫ θ in (-π)..π, ‖U θ‖ ^ 2)
  let B := Real.sqrt (∫ θ in (-π)..π, ‖V θ‖ ^ 2)
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have w0 : -π ≤ π := by linarith [Real.pi_pos]
  have hU2_int : IntervalIntegrable (fun θ => ‖U θ‖ ^ 2) MeasureTheory.volume (-π) π :=
    (hU.norm.pow 2).intervalIntegrable _ _
  have hV2_int : IntervalIntegrable (fun θ => ‖V θ‖ ^ 2) MeasureTheory.volume (-π) π :=
    (hV.norm.pow 2).intervalIntegrable _ _
  have hUV_int : IntervalIntegrable (fun θ => ‖U θ‖ * ‖V θ‖) MeasureTheory.volume (-π) π :=
    (hU.norm.mul hV.norm).intervalIntegrable _ _
  have e0 : 0 ≤ ∫ θ in (-π)..π, (B * ‖U θ‖ - A * ‖V θ‖) ^ 2 :=
    intervalIntegral.integral_nonneg w0 (fun θ _ => sq_nonneg _)
  have h_expand : ∫ θ in (-π)..π, (B * ‖U θ‖ - A * ‖V θ‖) ^ 2 =
      B ^ 2 * (∫ θ in (-π)..π, ‖U θ‖ ^ 2) -
        2 * A * B * (∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖) +
        A ^ 2 * (∫ θ in (-π)..π, ‖V θ‖ ^ 2) := by
    have h_id : ∀ θ : ℝ, (B * ‖U θ‖ - A * ‖V θ‖) ^ 2 =
        B ^ 2 * ‖U θ‖ ^ 2 - 2 * A * B * (‖U θ‖ * ‖V θ‖) + A ^ 2 * ‖V θ‖ ^ 2 := fun θ => by ring
    simp_rw [h_id]
    rw [intervalIntegral.integral_add ((hU2_int.const_mul _).sub (hUV_int.const_mul _))
        (hV2_int.const_mul _),
      intervalIntegral.integral_sub (hU2_int.const_mul _) (hUV_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hIU_nonneg : 0 ≤ ∫ θ in (-π)..π, ‖U θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg w0 (fun _ _ => sq_nonneg _)
  have hIV_nonneg : 0 ≤ ∫ θ in (-π)..π, ‖V θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg w0 (fun _ _ => sq_nonneg _)
  have hA2 : ∫ θ in (-π)..π, ‖U θ‖ ^ 2 = A ^ 2 := (Real.sq_sqrt hIU_nonneg).symm
  have hB2 : ∫ θ in (-π)..π, ‖V θ‖ ^ 2 = B ^ 2 := (Real.sq_sqrt hIV_nonneg).symm
  rw [h_expand, hA2, hB2] at e0
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hU0 : ∫ θ in (-π)..π, ‖U θ‖ ^ 2 = 0 := by rw [hA2, ← hA0]; norm_num
    rw [intervalIntegral.integral_of_le w0] at hU0
    have hU_ae : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc (-π) π)), ‖U θ‖ = 0 := by
      have e6 : IntegrableOn (fun θ => ‖U θ‖ ^ 2) (Set.Ioc (-π) π) MeasureTheory.volume := by
        simpa [Set.uIoc_of_le w0] using hU2_int.1
      have := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun θ => sq_nonneg ‖U θ‖)
        e6).mp hU0
      filter_upwards [this] with θ hθ
      exact sq_eq_zero_iff.mp hθ
    have hUV0 : ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ = 0 := by
      rw [intervalIntegral.integral_of_le w0]
      exact MeasureTheory.integral_eq_zero_of_ae (hU_ae.mono fun θ hθ => by simp [hθ])
    rw [hUV0]
    positivity
  · rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
    · have hV0 : ∫ θ in (-π)..π, ‖V θ‖ ^ 2 = 0 := by rw [hB2, ← hB0]; norm_num
      rw [intervalIntegral.integral_of_le w0] at hV0
      have hV_ae : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc (-π) π)), ‖V θ‖ = 0 := by
        have e6 : IntegrableOn (fun θ => ‖V θ‖ ^ 2) (Set.Ioc (-π) π) MeasureTheory.volume := by
          simpa [Set.uIoc_of_le w0] using hV2_int.1
        have := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun θ => sq_nonneg ‖V θ‖)
          e6).mp hV0
        filter_upwards [this] with θ hθ
        exact sq_eq_zero_iff.mp hθ
      have hUV0 : ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ = 0 := by
        rw [intervalIntegral.integral_of_le w0]
        exact MeasureTheory.integral_eq_zero_of_ae (hV_ae.mono fun θ hθ => by simp [hθ])
      rw [hUV0]
      positivity
    · have r3 : 0 < 2 * A * B := by positivity
      have t1 : 0 ≤ (2 * A * B) * (A * B - ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖) := by linarith
      linarith [nonneg_of_mul_nonneg_right t1 r3]

private lemma hilbert_norm_int (m : ℕ) (U V : ℝ → ℂ) (hU : Continuous U) (hV : Continuous V) :
    ‖∫ θ in (-π)..π, dirichletKernel m θ * U θ * V θ‖ ≤ 34 * ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ := by
  have h_le : -π ≤ π := by linarith [Real.pi_pos]
  calc
    ‖∫ θ in (-π)..π, dirichletKernel m θ * U θ * V θ‖
      ≤ ∫ θ in (-π)..π, ‖dirichletKernel m θ * U θ * V θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm h_le
    _ ≤ ∫ θ in (-π)..π, 34 * (‖U θ‖ * ‖V θ‖) := by
        have h_cont_D : Continuous (dirichletKernel m) := by
          unfold dirichletKernel
          exact continuous_finsetSum _ fun k _ =>
            (Complex.continuous_exp.comp
              (continuous_const.mul (continuous_const.mul continuous_ofReal))).div_const _
        have h_cont_UV : Continuous (fun θ => dirichletKernel m θ * U θ * V θ) :=
          (h_cont_D.mul hU).mul hV
        refine intervalIntegral.integral_mono_on h_le ?_ ?_ ?_
        · exact h_cont_UV.norm.intervalIntegrable _ _
        · exact (hU.norm.mul hV.norm).intervalIntegrable _ _ |>.const_mul 34
        · intro θ hθ
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (dirichletKernel_norm_le m θ hθ) (by positivity)
    _ = 34 * ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ := intervalIntegral.integral_const_mul _ _

private lemma hilbert_U_sq (m : ℕ) (u : Fin m → ℝ) :
    ∫ θ in (-π)..π,
        ‖∑ j : Fin m, (u j : ℂ) * exp (I * (((-(j : ℝ) + 0) : ℝ) * θ))‖ ^ 2 =
      2 * π * ∑ j : Fin m, u j ^ 2 := by
  have h_eq : ∀ θ : ℝ,
      ‖∑ j : Fin m, (u j : ℂ) * exp (I * (((-(j : ℝ) + 0) : ℝ) * θ))‖ ^ 2 =
      ‖∑ j : Fin m, (u j : ℂ) * exp (I * (((j : ℝ) + 0) * θ))‖ ^ 2 := by
    intro θ
    have t4 : starRingEnd ℂ (∑ j : Fin m,
        (u j : ℂ) * exp (I * (((-(j : ℝ) + 0) : ℝ) * θ))) =
        ∑ j : Fin m, (u j : ℂ) * exp (I * (((j : ℝ) + 0) * θ)) := by
      simp only [map_sum, map_mul, conj_ofReal]
      congr 1 with j
      rw [← exp_conj]
      congr 2
      simp [conj_I]
    rw [← norm_conj, t4]
  simp_rw [h_eq]
  exact intervalIntegral_trig_norm_sq m u 0

private lemma hilbert_V_sq (m : ℕ) (v : Fin m → ℝ) :
    ∫ θ in (-π)..π,
        ‖∑ i : Fin m, (v i : ℂ) * exp (I * (((i : ℝ) - 1 / 2) * θ))‖ ^ 2 =
      2 * π * ∑ i : Fin m, v i ^ 2 := by
  have h_eq :
      (fun θ : ℝ =>
        ‖∑ i : Fin m, (v i : ℂ) * exp (I * (((i : ℝ) - 1 / 2) * θ))‖ ^ 2) =
      (fun θ : ℝ =>
        ‖∑ j : Fin m, (v j : ℂ) * exp (I * (((j : ℝ) + (-1 / 2 : ℝ)) * θ))‖ ^ 2) := by
    ext θ
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    push_cast
    ring
  rw [h_eq]
  exact intervalIntegral_trig_norm_sq m v (-1 / 2)

private lemma hilbert_kernel_bound (m : ℕ) (u v : Fin m → ℝ) :
    |∑ j : Fin m, ∑ i : Fin m, u j * v i / ((j : ℝ) - (i : ℝ) + 1 / 2)| ≤
      34 * Real.sqrt (∑ j : Fin m, u j ^ 2) * Real.sqrt (∑ i : Fin m, v i ^ 2) := by
  let U : ℝ → ℂ := fun θ => ∑ j : Fin m, (u j : ℂ) * exp (I * (((-(j : ℝ) + 0) : ℝ) * θ))
  let V : ℝ → ℂ := fun θ => ∑ i : Fin m, (v i : ℂ) * exp (I * (((i : ℝ) - 1 / 2) * θ))
  have t5 : Continuous U := by
    dsimp [U]
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul continuous_ofReal)))
  have t6 : Continuous V := by
    dsimp [V]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul continuous_ofReal)))
  have e7 :
      ∫ θ in (-π)..π, dirichletKernel m θ * U θ * V θ =
        (2 * π : ℂ) *
          ((∑ j : Fin m, ∑ i : Fin m, u j * v i / ((j : ℝ) - (i : ℝ) + 1 / 2) : ℝ) : ℂ) :=
    hilbert_kernel_integral m u v
  have h_norm_int := hilbert_norm_int m U V t5 t6
  have hU_sq : ∫ θ in (-π)..π, ‖U θ‖ ^ 2 = 2 * π * ∑ j : Fin m, u j ^ 2 := hilbert_U_sq m u
  have hV_sq : ∫ θ in (-π)..π, ‖V θ‖ ^ 2 = 2 * π * ∑ i : Fin m, v i ^ 2 := hilbert_V_sq m v
  have hUV_cs : ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ ≤
      Real.sqrt (∫ θ in (-π)..π, ‖U θ‖ ^ 2) * Real.sqrt (∫ θ in (-π)..π, ‖V θ‖ ^ 2) :=
    hilbert_cs U V t5 t6
  have h2pi : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
  rw [e7, h2pi, norm_mul, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)] at h_norm_int
  have h_rhs : 34 * ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖ ≤
      (2 * π) * (34 * Real.sqrt (∑ j : Fin m, u j ^ 2) * Real.sqrt (∑ i : Fin m, v i ^ 2)) := by
    calc
      34 * ∫ θ in (-π)..π, ‖U θ‖ * ‖V θ‖
        ≤ 34 * (Real.sqrt (2 * π * ∑ j : Fin m, u j ^ 2) *
            Real.sqrt (2 * π * ∑ i : Fin m, v i ^ 2)) := by
          gcongr
          have u9 := hUV_cs
          rw [hU_sq, hV_sq] at u9
          exact u9
      _ = 34 * ((Real.sqrt (2 * π) * Real.sqrt (∑ j : Fin m, u j ^ 2)) *
            (Real.sqrt (2 * π) * Real.sqrt (∑ i : Fin m, v i ^ 2))) := by
          have hs1 : Real.sqrt (2 * π * ∑ j : Fin m, u j ^ 2) =
              Real.sqrt (2 * π) * Real.sqrt (∑ j : Fin m, u j ^ 2) :=
            Real.sqrt_mul (by positivity) _
          have hs2 : Real.sqrt (2 * π * ∑ i : Fin m, v i ^ 2) =
              Real.sqrt (2 * π) * Real.sqrt (∑ i : Fin m, v i ^ 2) :=
            Real.sqrt_mul (by positivity) _
          rw [hs1, hs2]
      _ = (Real.sqrt (2 * π) * Real.sqrt (2 * π)) *
            (34 * Real.sqrt (∑ j : Fin m, u j ^ 2) * Real.sqrt (∑ i : Fin m, v i ^ 2)) := by ring
      _ = (2 * π) * (34 * Real.sqrt (∑ j : Fin m, u j ^ 2) * Real.sqrt (∑ i : Fin m, v i ^ 2)) := by
          rw [Real.mul_self_sqrt (by positivity)]
  exact le_of_mul_le_mul_left (h_norm_int.trans h_rhs) (by positivity)

end HilbertKernel

section GaussianBound

private lemma gaussianReal_exp_neg_sq (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ∫ x, Real.exp (-t * x ^ 2) ∂(gaussianReal 0 v) = (Real.sqrt (1 + 2 * t * v))⁻¹ := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var]
  rw [integral_gaussianReal_eq_integral_smul hv]
  have h_id : ∀ x : ℝ, gaussianPDFReal 0 v x * Real.exp (-t * x ^ 2) =
      (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(t + (2 * (v : ℝ))⁻¹) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [smul_eq_mul, h_id, integral_const_mul, integral_gaussian]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have e1 : (Real.sqrt (2 * π * v))⁻¹ * Real.sqrt (π / (t + (2 * (v : ℝ))⁻¹)) =
      (Real.sqrt (1 + 2 * t * v))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have h_eq : (2 * π * (v : ℝ))⁻¹ * (π / (t + (2 * (v : ℝ))⁻¹)) = (1 + 2 * t * (v : ℝ))⁻¹ := by
      have h_ne1 : (1 + 2 * t * (v : ℝ)) ≠ 0 := by positivity
      have h_ne2 : t + (2 * (v : ℝ))⁻¹ ≠ 0 := by positivity
      have h_pi : π ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [h_eq, Real.sqrt_inv]
  exact e1

private lemma prod_one_add_ge_one_add_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hx_nonneg : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have h_sum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha_s
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    nlinarith [ih ha_s]

private lemma gaussian_norm_sq_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : Ω → E} (hZ : HasGaussianLaw Z P)
    (e9 : ∀ u : E, P[fun ω => ⟪u, Z ω⟫] = 0)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : (1 / 2 : ℝ≥0∞) ≤ P {ω | ‖Z ω‖ ≤ M}) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ 4 * Real.exp 1 * M ^ 2 := by
  have hZ_meas : AEMeasurable Z P := hZ.aemeasurable
  have q9 : ∀ u : E, MemLp (fun ω => ⟪u, Z ω⟫) 2 P := fun u => by
    have hL : HasGaussianLaw ((InnerProductSpace.toDual ℝ E u) ∘ Z) P :=
      hZ.map_of_measurable (InnerProductSpace.toDual ℝ E u) (by fun_prop)
    exact hL.memLp_two
  let q1 : E → E → ℝ := fun u v => cov[fun ω => ⟪u, Z ω⟫, fun ω => ⟪v, Z ω⟫; P]
  have h_bilin_add_right : ∀ u v₁ v₂ : E, q1 u (v₁ + v₂) = q1 u v₁ + q1 u v₂ := by
    intro u v₁ v₂
    simp only [q1]
    have h_eq : (fun ω => ⟪u, Z ω⟫) = (fun ω => ⟪u, Z ω⟫) := rfl
    have u2 : (fun ω => ⟪v₁ + v₂, Z ω⟫) = (fun ω => ⟪v₁, Z ω⟫) + (fun ω => ⟪v₂, Z ω⟫) := by
      ext ω; simp [inner_add_left]
    rw [u2, covariance_add_right (q9 u) (q9 v₁) (q9 v₂)]
  have h_bilin_smul_right : ∀ (u : E) (c : ℝ) (v : E), q1 u (c • v) = c * q1 u v := by
    intro u c v
    simp only [q1]
    have t7 : (fun ω => ⟪c • v, Z ω⟫) = fun ω => c * ⟪v, Z ω⟫ := by
      ext ω; simp [inner_smul_left]
    rw [t7, covariance_const_mul_right]
  let t8 : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun u =>
        LinearMap.toContinuousLinearMap
          { toFun := fun v => q1 u v
            map_add' := fun v₁ v₂ => h_bilin_add_right u v₁ v₂
            map_smul' := fun c v => h_bilin_smul_right u c v }
      map_add' := fun u₁ u₂ => by
        ext v
        change q1 (u₁ + u₂) v = q1 u₁ v + q1 u₂ v
        dsimp only [q1]
        have u2 : (fun ω => ⟪u₁ + u₂, Z ω⟫) = (fun ω => ⟪u₁, Z ω⟫) + (fun ω => ⟪u₂, Z ω⟫) := by
          ext ω; simp [inner_add_left]
        rw [u2, covariance_add_left (q9 u₁) (q9 u₂) (q9 v)]
      map_smul' := fun c u => by
        ext v
        change q1 (c • u) v = c * q1 u v
        dsimp only [q1]
        have t7 : (fun ω => ⟪c • u, Z ω⟫) = fun ω => c * ⟪u, Z ω⟫ := by
          ext ω; simp [inner_smul_left]
        rw [t7, covariance_const_mul_left] }
  let CovZ : E →ₗ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toLinearMap.comp t8
  have w7 : ∀ u v : E, ⟪CovZ u, v⟫ = q1 u v := by
    intro u v
    simp [CovZ, InnerProductSpace.toDual_symm_apply, t8]
  have hCovZ_symm : CovZ.IsSymmetric := by
    intro u v
    rw [w7, real_inner_comm, w7]
    exact covariance_comm _ _
  let r := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin r) ℝ E := hCovZ_symm.eigenvectorBasis rfl
  let X : Fin r → Ω → ℝ := fun a ω => ⟪b a, Z ω⟫
  have hX_gauss : HasGaussianLaw (fun ω a => X a ω) P := by
    let L : E →L[ℝ] (Fin r → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x a => ⟪b a, x⟫
          map_add' := fun x y => by ext a; simp [inner_add_right]
          map_smul' := fun c x => by ext a; simp [inner_smul_right] }
    simpa [Function.comp_def, L, X] using hZ.map_of_measurable L (by fun_prop)
  have hX_indep : iIndepFun X P := by
    refine hX_gauss.iIndepFun_of_covariance_eq_zero (fun a a' haa' => ?_)
    have heig := hCovZ_symm.hasEigenvector_eigenvectorBasis rfl a
    change q1 (b a) (b a') = 0
    rw [← w7, heig.apply_eq_smul, real_inner_smul_left,
      b.orthonormal.2 haa', mul_zero]
  have t9 : ∀ a : Fin r, HasLaw (X a) (gaussianReal 0 Var[X a; P].toNNReal) P := by
    intro a
    have hXa_gauss : HasGaussianLaw (X a) P :=
      hZ.map_of_measurable (InnerProductSpace.toDual ℝ E (b a)) (by fun_prop)
    refine ⟨hXa_gauss.aemeasurable, ?_⟩
    rw [hXa_gauss.map_eq_gaussianReal, e9 (b a)]
  have e2 : ∀ ω, ‖Z ω‖ ^ 2 = ∑ a : Fin r, X a ω ^ 2 := by
    intro ω
    rw [← b.sum_sq_norm_inner_right (Z ω)]
    simp [X]
  let t : ℝ := 1 / (2 * M ^ 2)
  have ht_pos : 0 < t := by positivity
  let Z' : Ω → E := hZ_meas.mk Z
  have hZZ' : Z =ᵐ[P] Z' := hZ_meas.ae_eq_mk
  have hZ'_meas : Measurable Z' := hZ_meas.measurable_mk
  let S : Set Ω := {ω | ‖Z' ω‖ ≤ M}
  have y0 : MeasurableSet S := measurableSet_le (continuous_norm.measurable.comp hZ'_meas) measurable_const
  have hS_eq : P {ω | ‖Z ω‖ ≤ M} = P S := by
    refine measure_congr ?_
    filter_upwards [hZZ'] with ω hω
    change (ω ∈ {ω | ‖Z ω‖ ≤ M}) = (ω ∈ S)
    simp only [Set.mem_ofPred_eq, S, hω]
  have hS_real : (1 / 2 : ℝ) ≤ P.real S := by
    rw [measureReal_def, ← hS_eq]
    have h_lt : P {ω | ‖Z ω‖ ≤ M} ≠ ⊤ := measure_ne_top P _
    simpa using ENNReal.toReal_mono h_lt hM
  have h_ind_le : S.indicator (fun _ => (1 : ℝ)) ≤ᵐ[P]
      fun ω => Real.exp (t * M ^ 2) * ∏ a : Fin r, Real.exp (-t * X a ω ^ 2) := by
    filter_upwards [hZZ'] with ω hω
    by_cases hωS : ω ∈ S
    · rw [Set.indicator_of_mem hωS]
      have h_le : ∑ a : Fin r, X a ω ^ 2 ≤ M ^ 2 := by
        rw [← e2 ω, hω]
        have hω' : ‖Z' ω‖ ≤ M := hωS
        nlinarith [norm_nonneg (Z' ω)]
      rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff, ← Finset.mul_sum]
      nlinarith
    · rw [Set.indicator_of_notMem hωS]
      positivity
  have h_prod_int :
      ∫ ω, ∏ a : Fin r, Real.exp (-t * X a ω ^ 2) ∂P =
        ∏ a : Fin r, (Real.sqrt (1 + 2 * t * Var[X a; P]))⁻¹ := by
    have r7 : ∀ a : Fin r, AEMeasurable (X a) P := fun a => (t9 a).aemeasurable
    have r8 : ∀ a : Fin r,
        AEStronglyMeasurable (fun x : ℝ => Real.exp (-t * x ^ 2)) (P.map (X a)) :=
      fun _ => (by fun_prop : Measurable (fun x : ℝ => Real.exp (-t * x ^ 2))).aestronglyMeasurable
    rw [hX_indep.integral_fun_prod_comp r7 r8]
    congr 1 with a
    rw [← integral_map (r7 a) (r8 a), (t9 a).map_eq]
    rw [gaussianReal_exp_neg_sq _ ht_pos]
    congr 2
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  have h_int_ind : ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real S := by
    change ∫ ω, S.indicator 1 ω ∂P = P.real S
    rw [integral_indicator_one y0, measureReal_def]
  have h_prod_integrable : Integrable (fun ω => ∏ a : Fin r, Real.exp (-t * X a ω ^ 2)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
    · exact Finset.aestronglyMeasurable_fun_prod _ fun a _ =>
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-t * x ^ 2)).measurable.comp_aemeasurable
          (t9 a).aemeasurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]
      exact Finset.prod_le_one (fun _ _ => Real.exp_nonneg _) fun a _ =>
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (X a ω)])
  have h_ind_integrable : Integrable (S.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator y0
  have w1 : (1 / 2 : ℝ) ≤
      Real.exp (t * M ^ 2) * ∏ a : Fin r, (Real.sqrt (1 + 2 * t * Var[X a; P]))⁻¹ := by
    calc
      (1 / 2 : ℝ) ≤ P.real S := hS_real
      _ = ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂P := h_int_ind.symm
      _ ≤ ∫ ω, Real.exp (t * M ^ 2) * ∏ a : Fin r, Real.exp (-t * X a ω ^ 2) ∂P :=
          integral_mono_ae h_ind_integrable (h_prod_integrable.const_mul _) h_ind_le
      _ = Real.exp (t * M ^ 2) * ∏ a : Fin r, (Real.sqrt (1 + 2 * t * Var[X a; P]))⁻¹ := by
          rw [integral_const_mul, h_prod_int]
  have h_t_eq : t * M ^ 2 = 1 / 2 := by
    simp only [t]
    field_simp
  have h_t2 : ∀ a : Fin r, 2 * t * Var[X a; P] = Var[X a; P] / M ^ 2 := by
    intro a
    simp only [t]
    field_simp
  rw [h_t_eq] at w1
  simp_rw [h_t2] at w1
  have h_prod_pos : 0 < ∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2) :=
    Finset.prod_pos fun a _ => Real.sqrt_pos.mpr (by have := variance_nonneg (X a) P; positivity)
  have h_prod_inv : (∏ a : Fin r, (Real.sqrt (1 + Var[X a; P] / M ^ 2))⁻¹) =
      (∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2))⁻¹ :=
    Finset.prod_inv_distrib _
  rw [h_prod_inv] at w1
  have h_sqrt_prod : ∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2) ≤ 2 * Real.exp (1 / 2) := by
    have h2 := mul_le_mul_of_nonneg_left w1
      (by positivity : 0 ≤ 2 * ∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2))
    have h_rhs_eq : (2 * ∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2)) *
        (Real.exp (1 / 2) * (∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2))⁻¹) =
        2 * Real.exp (1 / 2) := by
      let e3 := ∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2)
      change (2 * e3) * (Real.exp (1 / 2) * e3⁻¹) = 2 * Real.exp (1 / 2)
      calc (2 * e3) * (Real.exp (1 / 2) * e3⁻¹)
          = (2 * Real.exp (1 / 2)) * (e3 * e3⁻¹) := by ring
        _ = 2 * Real.exp (1 / 2) := by rw [mul_inv_cancel₀ h_prod_pos.ne', mul_one]
    rw [h_rhs_eq] at h2
    linarith
  have h_sq_prod : ∏ a : Fin r, (1 + Var[X a; P] / M ^ 2) ≤ 4 * Real.exp 1 := by
    have h_sq := pow_le_pow_left₀ (by positivity) h_sqrt_prod 2
    have h_prod_sq : (∏ a : Fin r, Real.sqrt (1 + Var[X a; P] / M ^ 2)) ^ 2 =
        ∏ a : Fin r, (1 + Var[X a; P] / M ^ 2) := by
      rw [← Finset.prod_pow]
      congr 1 with a
      exact Real.sq_sqrt (by have := variance_nonneg (X a) P; positivity)
    rw [h_prod_sq, mul_pow, ← Real.exp_nat_mul] at h_sq
    norm_num at h_sq
    exact h_sq
  have h_sum_var : ∑ a : Fin r, Var[X a; P] ≤ 4 * Real.exp 1 * M ^ 2 := by
    have h_le_prod := prod_one_add_ge_one_add_sum (Finset.univ : Finset (Fin r))
      (fun a => Var[X a; P] / M ^ 2) (fun a _ => by have := variance_nonneg (X a) P; positivity)
    have r1 : ∑ a : Fin r, Var[X a; P] / M ^ 2 ≤ 4 * Real.exp 1 := by linarith
    rw [← Finset.sum_div] at r1
    exact (div_le_iff₀ (by positivity)).mp r1
  have h_var_eq : ∀ a : Fin r, Var[X a; P] = ∫ ω, X a ω ^ 2 ∂P := by
    intro a
    exact variance_of_integral_eq_zero (q9 (b a)).aemeasurable (e9 (b a))
  have h_int_Z : ∫ ω, ‖Z ω‖ ^ 2 ∂P = ∑ a : Fin r, ∫ ω, X a ω ^ 2 ∂P := by
    simp_rw [e2]
    exact integral_finsetSum _ fun a _ =>
      (q9 (b a)).integrable_sq
  rw [h_int_Z]
  simp_rw [← h_var_eq]
  exact h_sum_var

end GaussianBound

section BaireStep

private lemma baire_bounded_norm_interval {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k : Set.Icc (0 : ℝ≥0) 1 → H) :
    ∃ (N : ℕ) (a b : ℝ≥0), 0 < a ∧ a < b ∧ b ≤ 1 ∧
      ∀ (c d : ℝ≥0), a ≤ c → c < d → d ≤ b →
        ∃ t : Set.Icc (0 : ℝ≥0) 1, c < t.1 ∧ t.1 < d ∧ ‖k t‖ ≤ N := by
  let F : ℕ → Set (Set.Icc (0 : ℝ≥0) 1) := fun N => {t | ‖k t‖ ≤ N}
  have h_cov : (⋃ N : ℕ, closure (F N)) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge ‖k t‖
    exact ⟨N, subset_closure hN⟩
  have h_baire : ∃ N : ℕ, (interior (closure (F N))).Nonempty := by
    by_contra h_empty
    push Not at h_empty
    have e8 : ∀ N : ℕ, Dense (closure (F N))ᶜ := by
      intro N
      rw [dense_iff_closure_eq, closure_compl, h_empty N, Set.compl_empty]
    have h_inter := BaireSpace.baire_property (fun N => (closure (F N))ᶜ)
      (fun N => isClosed_closure.isOpen_compl) e8
    have h_eq_empty : (⋂ N : ℕ, (closure (F N))ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, h_cov, Set.compl_univ]
    rw [h_eq_empty] at h_inter
    have h_cl : (∅ : Set (Set.Icc (0 : ℝ≥0) 1)) = Set.univ := by
      simpa [closure_empty] using h_inter.closure_eq
    have h_nonempty : (Set.univ : Set (Set.Icc (0 : ℝ≥0) 1)).Nonempty :=
      ⟨⟨0, Set.left_mem_Icc.mpr zero_le⟩, Set.mem_univ _⟩
    exact h_nonempty.ne_empty h_cl.symm
  obtain ⟨N, ⟨t₀, ht₀⟩⟩ := h_baire
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ht₀
  obtain ⟨r, hr_pos, hr_ball⟩ := ht₀
  let r' : ℝ≥0 := ⟨min (r / 2) (1 / 4), by positivity⟩
  have y1 : 0 < r' := by
    change 0 < min (r / 2) (1 / 4)
    positivity
  let a₀ : ℝ≥0 := max 0 (t₀.1 - r')
  let b₀ : ℝ≥0 := min 1 (t₀.1 + r')
  have ha₀_lt_b₀ : a₀ < b₀ := by
    have ht0_le : t₀.1 ≤ 1 := t₀.2.2
    have h1 : t₀.1 - r' < t₀.1 + r' := by
      by_cases htr : t₀.1 ≤ r'
      · rw [tsub_eq_zero_of_le htr]
        exact lt_of_le_of_lt zero_le (by positivity)
      · have r5 : 0 < t₀.1 := lt_of_le_of_lt zero_le (lt_of_not_ge htr)
        exact lt_of_lt_of_le (tsub_lt_self r5 y1) (le_add_right le_rfl)
    simp only [a₀, max_eq_right (zero_le : 0 ≤ t₀.1 - r'), b₀, lt_min_iff]
    refine ⟨?_, h1⟩
    by_cases htr : t₀.1 ≤ r'
    · rw [tsub_eq_zero_of_le htr]; exact zero_lt_one
    · have r5 : 0 < t₀.1 := lt_of_le_of_lt zero_le (lt_of_not_ge htr)
      exact (tsub_lt_self r5 y1).trans_le ht0_le
  let a : ℝ≥0 := a₀ + (b₀ - a₀) / 4
  let b : ℝ≥0 := a₀ + 3 * (b₀ - a₀) / 4
  have ha_pos : 0 < a := by
    have : 0 < b₀ - a₀ := tsub_pos_of_lt ha₀_lt_b₀
    exact lt_of_le_of_lt zero_le (lt_add_of_pos_right a₀ (by positivity))
  have ha_lt_b : a < b := by
    have hdiff : 0 < b₀ - a₀ := tsub_pos_of_lt ha₀_lt_b₀
    have : (b₀ - a₀) / 4 < 3 * (b₀ - a₀) / 4 := by
      have : ((b₀ - a₀ : ℝ≥0) : ℝ) / 4 < 3 * ((b₀ - a₀ : ℝ≥0) : ℝ) / 4 := by
        have hpos : (0 : ℝ) < (b₀ - a₀ : ℝ≥0) := hdiff
        linarith
      exact_mod_cast this
    exact add_lt_add_right this a₀
  have y2 : b ≤ 1 := by
    have hb₀_le : b₀ ≤ 1 := min_le_left _ _
    have h1 : b ≤ b₀ := by
      have h_sub : ((b₀ - a₀ : ℝ≥0) : ℝ) = (b₀ : ℝ) - a₀ := NNReal.coe_sub ha₀_lt_b₀.le
      have : (a₀ : ℝ) + 3 * ((b₀ : ℝ) - (a₀ : ℝ)) / 4 ≤ (b₀ : ℝ) := by
        have : (a₀ : ℝ) ≤ b₀ := ha₀_lt_b₀.le
        linarith
      change (b : ℝ) ≤ (b₀ : ℝ)
      simpa [b, h_sub] using this
    exact h1.trans hb₀_le
  refine ⟨N, a, b, ha_pos, ha_lt_b, y2, fun c d hac hcd hdb => ?_⟩
  let mid : ℝ≥0 := (c + d) / 2
  have h_mid_mem : mid ∈ Set.Icc (0 : ℝ≥0) 1 :=
    ⟨zero_le, by
      have hc1 : c ≤ 1 := hcd.le.trans (hdb.trans y2)
      have hd1 : d ≤ 1 := hdb.trans y2
      change ((c + d) / 2 : ℝ) ≤ 1
      linarith [show (c : ℝ) ≤ 1 from hc1, show (d : ℝ) ≤ 1 from hd1]⟩
  let u3 : Set.Icc (0 : ℝ≥0) 1 := ⟨mid, h_mid_mem⟩
  have h_dist_mid : dist u3 t₀ < r := by
    change dist (mid : ℝ) t₀.1 < r
    rw [Real.dist_eq]
    have ha₀_lt_mid : (a₀ : ℝ) < mid := by
      have hc' : (a₀ : ℝ) < c := by
        have : (a₀ : ℝ) < a := by
          have : (0 : ℝ) < (b₀ - a₀ : ℝ≥0) := tsub_pos_of_lt ha₀_lt_b₀
          change (a₀ : ℝ) < (a₀ : ℝ) + ((b₀ - a₀ : ℝ≥0) : ℝ) / 4
          linarith
        exact this.trans_le hac
      have hd' : (a₀ : ℝ) < d := hc'.trans hcd
      change (a₀ : ℝ) < ((c : ℝ) + d) / 2
      linarith
    have hmid_lt_b₀ : (mid : ℝ) < b₀ := by
      have hd' : (d : ℝ) < b₀ := by
        have : (b : ℝ) < b₀ := by
          have : (0 : ℝ) < (b₀ - a₀ : ℝ≥0) := tsub_pos_of_lt ha₀_lt_b₀
          have h_sub : ((b₀ - a₀ : ℝ≥0) : ℝ) = (b₀ : ℝ) - a₀ := NNReal.coe_sub ha₀_lt_b₀.le
          change (a₀ : ℝ) + 3 * ((b₀ - a₀ : ℝ≥0) : ℝ) / 4 < b₀
          linarith
        exact hdb.trans_lt this
      have hc' : (c : ℝ) < b₀ := (show (c : ℝ) < d from hcd).trans hd'
      change ((c : ℝ) + d) / 2 < b₀
      linarith
    have h1 : (t₀.1 : ℝ) - r / 2 ≤ a₀ := by
      have h_r : (r' : ℝ) ≤ r / 2 := min_le_left _ _
      have : (t₀.1 : ℝ) - r' ≤ a₀ := by
        by_cases h : t₀.1 ≤ r'
        · have : (t₀.1 : ℝ) - r' ≤ 0 := sub_nonpos.mpr h
          exact this.trans (NNReal.coe_nonneg a₀)
        · have h' := NNReal.coe_sub (le_of_not_ge h)
          have h_le : t₀.1 - r' ≤ a₀ := le_max_right _ _
          have h_le' : ((t₀.1 - r' : ℝ≥0) : ℝ) ≤ a₀ := h_le
          linarith
      linarith
    have h2 : (b₀ : ℝ) ≤ t₀.1 + r / 2 := by
      have h_r : (r' : ℝ) ≤ r / 2 := min_le_left _ _
      have h_le : (b₀ : ℝ) ≤ t₀.1 + r' := min_le_right _ _
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have e4 : u3 ∈ closure (F N) := hr_ball h_dist_mid
  rw [Metric.mem_closure_iff] at e4
  let ε : ℝ := ((d : ℝ) - c) / 2
  have hε_pos : 0 < ε := by
    have : (c : ℝ) < d := hcd
    dsimp only [ε]
    linarith
  obtain ⟨t, ht_F, ht_dist⟩ := e4 ε hε_pos
  have h_ctd : c < t.1 ∧ t.1 < d := by
    have h_abs : |(mid : ℝ) - t.1| < ε := by
      simpa [Subtype.dist_eq, NNReal.dist_eq, Real.dist_eq, u3] using ht_dist
    rw [abs_lt] at h_abs
    have h_mid_coe : (mid : ℝ) = ((c : ℝ) + d) / 2 := by simp [mid]
    rw [h_mid_coe] at h_abs
    dsimp only [ε] at h_abs
    exact ⟨by change (c : ℝ) < t.1; linarith [h_abs.1], by change (t.1 : ℝ) < d; linarith [h_abs.2]⟩
  exact ⟨t, h_ctd.1, h_ctd.2, ht_F⟩

end BaireStep

section HarmonicLog

private lemma harmonic_sum_ge_log (n : ℕ) (hn : 1 ≤ n) :
    Real.log n ≤ ∑ l ∈ Finset.Ico 1 n, (1 : ℝ) / (l : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have t3 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have h_le := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / k)
      rw [Real.log_div (by positivity) hk_pos.ne'] at h_le
      have h_eq : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

end HarmonicLog

end OMA.P_mo_461635

section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_461635.main := by
  intro Ω _ P _ B hB
  rintro ⟨H, _, _, _, ι, hι_inj, hι_cont, h_ae⟩
  let evalLM : Set.Icc (0 : ℝ≥0) 1 → (H →ₗ[ℝ] ℝ) := fun t =>
    { toFun := fun f => ι f t
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  let evalCLM : Set.Icc (0 : ℝ≥0) 1 → (H →L[ℝ] ℝ) := fun t =>
    { toLinearMap := evalLM t
      cont := hι_cont t }
  let k : Set.Icc (0 : ℝ≥0) 1 → H := fun t =>
    (InnerProductSpace.toDual ℝ H).symm (evalCLM t)
  have hk_apply : ∀ (t : Set.Icc (0 : ℝ≥0) 1) (f : H), ⟪k t, f⟫ = ι f t := fun t f =>
    InnerProductSpace.toDual_symm_apply
  obtain ⟨N, a, b, ha_pos, ha_lt_b, y2, e8⟩ :=
    OMA.P_mo_461635.baire_bounded_norm_interval k
  let q6 : (m : ℕ) → Fin m → ℝ≥0 := fun m j =>
    a + ((3 * j.1 + 1 : ℕ) : ℝ≥0) * (b - a) / (3 * (m : ℝ≥0))
  let q7 : (m : ℕ) → Fin m → ℝ≥0 := fun m j =>
    a + ((3 * j.1 + 2 : ℕ) : ℝ≥0) * (b - a) / (3 * (m : ℝ≥0))
  have q8 : ∀ (m : ℕ) (hm : 1 ≤ m) (j : Fin m),
      a ≤ q6 m j ∧ q6 m j < q7 m j ∧ q7 m j ≤ b := by
    intro m hm j
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hba_pos : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr ha_lt_b
    have h_sub : ((b - a : ℝ≥0) : ℝ) = (b : ℝ) - a := NNReal.coe_sub ha_lt_b.le
    refine ⟨le_self_add, ?_, ?_⟩
    · change (q6 m j : ℝ) < q7 m j
      simp only [q6, q7, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_ofNat, h_sub]
      gcongr
      omega
    · change (q7 m j : ℝ) ≤ b
      simp only [q7, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_ofNat, h_sub]
      have y7 : ((3 * j.1 + 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
        have := j.isLt
        norm_cast
        omega
      have h_frac : ((3 * j.1 + 2 : ℕ) : ℝ) * ((b : ℝ) - a) / (3 * (m : ℝ)) ≤ (b : ℝ) - a := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  let q4 : (m : ℕ) → Fin m → Set.Icc (0 : ℝ≥0) 1 := fun m j =>
    if hm : 1 ≤ m then
      Classical.choose (e8 (q6 m j) (q7 m j)
        (q8 m hm j).1 (q8 m hm j).2.1 (q8 m hm j).2.2)
    else ⟨a, ha_pos.le, ha_lt_b.le.trans y2⟩
  have w9 : ∀ (m : ℕ) (hm : 1 ≤ m) (j : Fin m),
      q6 m j < (q4 m j).1 ∧ (q4 m j).1 < q7 m j ∧ ‖k (q4 m j)‖ ≤ N := by
    intro m hm j
    simp only [q4, dif_pos hm]
    exact Classical.choose_spec (e8 (q6 m j) (q7 m j)
      (q8 m hm j).1 (q8 m hm j).2.1 (q8 m hm j).2.2)
  let H_m : ℕ → Submodule ℝ H := fun m =>
    Submodule.span ℝ (Set.range fun j : Fin m => k (q4 m j))
  have : ∀ m, FiniteDimensional ℝ (H_m m) := fun m =>
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let : ∀ m, MeasurableSpace (H_m m) := fun m => borel (H_m m)
  have : ∀ m, BorelSpace (H_m m) := fun m => ⟨rfl⟩
  let Φ : (m : ℕ) → H_m m →ₗ[ℝ] (Fin m → ℝ) := fun m =>
    { toFun := fun h j => ⟪k (q4 m j), (h : H)⟫
      map_add' := fun h₁ h₂ => by ext j; simp [inner_add_right]
      map_smul' := fun c h => by ext j; simp [inner_smul_right] }
  have y8 : ∀ m, Function.Injective (Φ m) := by
    intro m
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh
    have hh_zero : ∀ j : Fin m, ⟪k (q4 m j), (h : H)⟫ = 0 := fun j => congr_fun hh j
    have h_self_all : ∀ x ∈ H_m m, ⟪x, (h : H)⟫ = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩
        exact hh_zero j
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have h_self : ⟪(h : H), (h : H)⟫ = 0 := h_self_all (h : H) h.2
    exact Subtype.ext (inner_self_eq_zero.mp h_self)
  let Ψ : (m : ℕ) → (Fin m → ℝ) →ₗ[ℝ] H_m m := fun m =>
    let Q := Classical.choose (LinearMap.range (Φ m)).exists_isCompl
    let hQ : IsCompl (LinearMap.range (Φ m)) Q :=
      Classical.choose_spec (LinearMap.range (Φ m)).exists_isCompl
    (LinearEquiv.ofInjective (Φ m) (y8 m)).symm.toLinearMap.comp
      (Submodule.projectionOnto (LinearMap.range (Φ m)) Q hQ)
  have hΨ_left : ∀ m (h : H_m m), Ψ m (Φ m h) = h := by
    intro m h
    simp only [Ψ, LinearMap.comp_apply]
    have y3 : Submodule.projectionOnto (LinearMap.range (Φ m))
        (Classical.choose (LinearMap.range (Φ m)).exists_isCompl)
        (Classical.choose_spec (LinearMap.range (Φ m)).exists_isCompl) (Φ m h) =
        ⟨Φ m h, LinearMap.mem_range_self (Φ m) h⟩ :=
      Submodule.projectionOnto_apply_left _ ⟨Φ m h, LinearMap.mem_range_self (Φ m) h⟩
    rw [y3]
    exact (LinearEquiv.ofInjective (Φ m) (y8 m)).symm_apply_apply h
  let Z : (m : ℕ) → Ω → H_m m := fun m ω => Ψ m (fun j => B (q4 m j).1 ω)
  have y4 : ∀ m ω (f : H), ι f = (fun t : Set.Icc (0 : ℝ≥0) 1 => B t.1 ω) →
      Z m ω = (H_m m).orthogonalProjectionOnto f ∧
      ‖Z m ω‖ ≤ ‖f‖ ∧
      ∀ j : Fin m, ⟪k (q4 m j), (Z m ω : H)⟫ = B (q4 m j).1 ω := by
    intro m ω f hf
    let h : H_m m := (H_m m).orthogonalProjectionOnto f
    have hΦh : Φ m h = fun j => B (q4 m j).1 ω := by
      ext j
      change ⟪k (q4 m j), (h : H)⟫ = B (q4 m j).1 ω
      have t2 : ⟪k (q4 m j), (h : H)⟫ = ⟪k (q4 m j), f⟫ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
          (⟨k (q4 m j), Submodule.subset_span ⟨j, rfl⟩⟩ : H_m m) f
      rw [t2, hk_apply, hf]
    have u4 : Z m ω = h := by
      dsimp [Z]
      rw [← hΦh, hΨ_left]
    refine ⟨u4, ?_, fun j => ?_⟩
    · rw [u4]
      exact (H_m m).norm_orthogonalProjectionOnto_apply_le f
    · rw [u4]
      exact congr_fun hΦh j
  let A : ℕ → Set Ω := fun M => ⋂ (m : ℕ), {ω | ‖Z m ω‖ ≤ M}
  have hA_mono : Monotone A := by
    intro M₁ M₂ hM ω hω
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    intro m
    exact (hω m).trans (Nat.cast_le.mpr hM)
  have h_ae_A : (⋃ M : ℕ, A M) ∈ ae P := by
    filter_upwards [h_ae] with ω ⟨f, hf⟩
    obtain ⟨M, hM⟩ := exists_nat_ge ‖f‖
    refine Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun m => ?_⟩
    exact (y4 m ω f hf).2.1.trans hM
  have h_union_one : P (⋃ M : ℕ, A M) = 1 := by
    have y7 : P (⋃ M : ℕ, A M) ≤ 1 := prob_le_one
    have h_ge1 : 1 ≤ P (⋃ M : ℕ, A M) := by
      have h0 : P (⋃ M : ℕ, A M)ᶜ = 0 := mem_ae_iff.mp h_ae_A
      calc
        (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P ((⋃ M : ℕ, A M) ∪ (⋃ M : ℕ, A M)ᶜ) := by rw [Set.union_compl_self]
        _ ≤ P (⋃ M : ℕ, A M) + P (⋃ M : ℕ, A M)ᶜ := measure_union_le _ _
        _ = P (⋃ M : ℕ, A M) := by rw [h0, add_zero]
    exact le_antisymm y7 h_ge1
  have h_sup : ⨆ M : ℕ, P (A M) = 1 := by
    rw [← hA_mono.measure_iUnion, h_union_one]
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, (1 / 2 : ℝ≥0∞) < P (A M₀) := by
    by_contra h_none
    push Not at h_none
    have : ⨆ M : ℕ, P (A M) ≤ 1 / 2 := iSup_le h_none
    rw [h_sup] at this
    norm_num at this
  let M : ℕ := max M₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right M₀ 1
  have hM_prob : (1 / 2 : ℝ≥0∞) ≤ P (A M) :=
    hM₀.le.trans (measure_mono (hA_mono (le_max_left M₀ 1)))
  have hZ_bound : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∫ ω, ‖Z m ω‖ ^ 2 ∂P ≤ 4 * Real.exp 1 * (M : ℝ) ^ 2 := by
    intro m hm
    have hZ_gauss : HasGaussianLaw (Z m) P := by
      have hv : HasGaussianLaw (fun ω (j : Fin m) => B (q4 m j).1 ω) P := by
        let I : Finset ℝ≥0 := Finset.univ.image (fun j : Fin m => (q4 m j).1)
        have hI := hB.isGaussianProcess.hasGaussianLaw I
        let L : (I → ℝ) →L[ℝ] (Fin m → ℝ) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun x j => x ⟨(q4 m j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
              map_add' := fun x y => rfl
              map_smul' := fun c x => rfl }
        simpa [Function.comp_def, L, Finset.restrict] using hI.map_of_measurable L (by fun_prop)
      let Ψ_cont : (Fin m → ℝ) →L[ℝ] H_m m := LinearMap.toContinuousLinearMap (Ψ m)
      simpa [Z, Function.comp_def, Ψ_cont] using hv.map_of_measurable Ψ_cont Ψ_cont.continuous.measurable
    have e9 : ∀ u : H_m m, P[fun ω => ⟪u, Z m ω⟫] = 0 := by
      intro u
      let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ⟪u, Ψ m v⟫
          map_add' := fun v₁ v₂ => by simp [inner_add_right]
          map_smul' := fun c v => by simp [inner_smul_right] }
      have h_eq : (fun ω => ⟪u, Z m ω⟫) =
          fun ω => ∑ j : Fin m, L (Pi.single j 1) * B (q4 m j).1 ω := by
        ext ω
        have hv_eq : (fun j => B (q4 m j).1 ω) = ∑ j : Fin m, B (q4 m j).1 ω • Pi.single j 1 := by
          ext j'; simp [Finset.sum_apply, Pi.single_apply]
        change L (fun j => B (q4 m j).1 ω) = _
        rw [hv_eq, map_sum]
        simp [map_smul, smul_eq_mul, mul_comm]
      rw [h_eq, integral_finsetSum]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [integral_const_mul, hB.integral_eval, mul_zero]
      · intro j _
        exact (hB.integrable_eval _).const_mul _
    have h_meas_le : (1 / 2 : ℝ≥0∞) ≤ P {ω | ‖Z m ω‖ ≤ (M : ℝ)} :=
      hM_prob.trans (measure_mono (fun ω hω => (Set.mem_iInter.mp hω) m))
    exact OMA.P_mo_461635.gaussian_norm_sq_bound hZ_gauss e9
      (by positivity : (0 : ℝ) < M) h_meas_le
  -- Now choose K large enough so that log K exceeds the constant
  let δ : ℝ := min (a : ℝ) (2 * ((b : ℝ) - a) / 3)
  have hδ_pos : 0 < δ := by
    have ha_r : (0 : ℝ) < a := ha_pos
    have i0 : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr ha_lt_b
    positivity
  let w2 : ℝ := 34 * Real.sqrt 2 * (N : ℝ) * (2 * Real.sqrt (Real.exp 1) * (M : ℝ))
  let K : ℕ := Nat.ceil (Real.exp (w2 / Real.sqrt (δ / 2) + 1)) + 1
  have y5 : 1 ≤ K := by omega
  let m : ℕ := 2 * K
  have w4 : 1 ≤ m := by omega
  let t := q4 m
  have ht_strict : StrictMono (fun j : Fin m => (t j).1) := by
    intro j₁ j₂ hj
    have h1 := (w9 m w4 j₁).2.1
    have h2 := (w9 m w4 j₂).1
    have h_cd : q7 m j₁ < q6 m j₂ := by
      have h_sub : ((b - a : ℝ≥0) : ℝ) = (b : ℝ) - a := NNReal.coe_sub ha_lt_b.le
      have i0 : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr ha_lt_b
      have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr w4
      change (q7 m j₁ : ℝ) < q6 m j₂
      simp only [q7, q6, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_ofNat, h_sub]
      have u1 : ((3 * j₁.1 + 2 : ℕ) : ℝ) < ((3 * j₂.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := Fin.lt_def.mp hj; omega : 3 * j₁.1 + 2 < 3 * j₂.1 + 1)
      have h_term := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right u1 i0)
        (by positivity : (0 : ℝ) < 3 * m)
      linarith
    exact h1.trans (h_cd.trans h2)
  let q2 : Fin m → ℝ := fun i =>
    if hi : i.1 = 0 then (t i).1 else (t i).1 - (t ⟨i.1 - 1, by omega⟩).1
  have i1 : ∀ i : Fin m, δ / (m : ℝ) ≤ q2 i := by
    intro i
    by_cases hi : i.1 = 0
    · simp only [q2, dif_pos hi]
      have h1 : (a : ℝ) < (t i).1 := by
        have h_le : (a : ℝ) ≤ q6 m i := (q8 m w4 i).1
        have h_lt : (q6 m i : ℝ) < (t i).1 := (w9 m w4 i).1
        linarith
      have h_δa : δ ≤ a := min_le_left _ _
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr w4
      have h_div : δ / m ≤ δ := div_le_self hδ_pos.le hm1
      linarith
    · simp only [q2, dif_neg hi]
      let j : Fin m := ⟨i.1 - 1, by omega⟩
      have h1 : (t j).1 < (q7 m j : ℝ) := (w9 m w4 j).2.1
      have h2 : (q6 m i : ℝ) < (t i).1 := (w9 m w4 i).1
      have h_sub : ((b - a : ℝ≥0) : ℝ) = (b : ℝ) - a := NNReal.coe_sub ha_lt_b.le
      have h_gap : 2 * ((b : ℝ) - a) / (3 * (m : ℝ)) ≤ (q6 m i : ℝ) - (q7 m j : ℝ) := by
        simp only [q6, q7, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_ofNat, h_sub, j]
        have hi_eq : (i.1 - 1 : ℕ) + 1 = i.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
        have h_diff_nat : ((3 * i.1 + 1 : ℕ) : ℝ) - ((3 * (i.1 - 1) + 2 : ℕ) : ℝ) = 2 := by
          have : 3 * i.1 + 1 = 3 * (i.1 - 1) + 2 + 2 := by omega
          rw [this]; push_cast; ring
        have h_ring : (((3 * i.1 + 1 : ℕ) : ℝ) * ((b : ℝ) - a) / (3 * (m : ℝ))) -
            (((3 * (i.1 - 1) + 2 : ℕ) : ℝ) * ((b : ℝ) - a) / (3 * (m : ℝ))) =
            2 * ((b : ℝ) - a) / (3 * (m : ℝ)) := by
          calc
            (((3 * i.1 + 1 : ℕ) : ℝ) * ((b : ℝ) - a) / (3 * (m : ℝ))) -
                (((3 * (i.1 - 1) + 2 : ℕ) : ℝ) * ((b : ℝ) - a) / (3 * (m : ℝ)))
              = ((((3 * i.1 + 1 : ℕ) : ℝ) - ((3 * (i.1 - 1) + 2 : ℕ) : ℝ)) * ((b : ℝ) - a)) /
                  (3 * (m : ℝ)) := by ring
            _ = 2 * ((b : ℝ) - a) / (3 * (m : ℝ)) := by rw [h_diff_nat]
        linarith
      have h_δb : δ ≤ 2 * ((b : ℝ) - a) / 3 := min_le_right _ _
      have h_div : δ / m ≤ 2 * ((b : ℝ) - a) / (3 * (m : ℝ)) := by
        have h1 := div_le_div_of_nonneg_right h_δb (Nat.cast_nonneg m)
        rwa [div_div] at h1
      linarith
  have y6 : ∀ i : Fin m, 0 < q2 i := fun i =>
    lt_of_lt_of_le (by positivity) (i1 i)
  let Δ : Fin m → Ω → ℝ := fun i ω =>
    if hi : i.1 = 0 then B (t i).1 ω else B (t i).1 ω - B (t ⟨i.1 - 1, by omega⟩).1 ω
  let Ξ : Fin m → Ω → ℝ := fun i ω => (Real.sqrt (q2 i))⁻¹ * Δ i ω
  have w5 : ∀ s u : ℝ≥0, ∫ ω, B s ω * B u ω ∂P = min (s : ℝ) (u : ℝ) := by
    intro s u
    have h1 := hB.covariance_eval s u
    rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two, hB.integral_eval, hB.integral_eval] at h1
    simpa using h1
  have hΔ_int : ∀ i : Fin m, MemLp (Δ i) 2 P := by
    intro i
    by_cases hi : i.1 = 0
    · simp only [Δ, dif_pos hi]
      exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    · simp only [Δ, dif_neg hi]
      exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.sub
        (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have w3 : ∀ i : Fin m, MemLp (Ξ i) 2 P := fun i => (hΔ_int i).const_mul _
  have hΔ_cov : ∀ i k : Fin m, ∫ ω, Δ i ω * Δ k ω ∂P = if i = k then q2 i else 0 := by
    have q0 : ∀ s u : ℝ≥0, Integrable (fun ω => B s ω * B u ω) P := fun s u =>
      (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.integrable_mul
        (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    intro i l
    wlog hil : i.1 ≤ l.1 generalizing i l
    · simp only [eq_comm (a := i) (b := l)]
      have u6 := this l i (by omega)
      rw [show (fun ω => Δ i ω * Δ l ω) = fun ω => Δ l ω * Δ i ω by ext ω; ring, u6]
      split_ifs with h
      · subst h; rfl
      · rfl
    by_cases hi0 : i.1 = 0 <;> by_cases hl0 : l.1 = 0
    · have hil_eq : i = l := Fin.ext (by omega)
      simp only [Δ, dif_pos hl0, q2, hil_eq, ↓reduceIte, w5, min_self]
    · have hne : i ≠ l := fun h => hl0 (congrArg Fin.val h ▸ hi0)
      simp only [Δ, dif_pos hi0, dif_neg hl0, hne, ↓reduceIte]
      have h_sub : (fun ω => B (t i).1 ω * (B (t l).1 ω - B (t ⟨l.1 - 1, by omega⟩).1 ω)) =
          fun ω => B (t i).1 ω * B (t l).1 ω -
            B (t i).1 ω * B (t ⟨l.1 - 1, by omega⟩).1 ω := by
        ext ω; ring
      rw [h_sub, integral_sub (q0 _ _) (q0 _ _), w5, w5]
      have y7 : (t i).1 ≤ (t l).1 := ht_strict.monotone (Fin.le_def.mpr (by omega))
      have h_le2 : (t i).1 ≤ (t ⟨l.1 - 1, by omega⟩).1 :=
        ht_strict.monotone (Fin.le_def.mpr (by dsimp only; omega))
      rw [min_eq_left (NNReal.coe_le_coe.mpr y7), min_eq_left (NNReal.coe_le_coe.mpr h_le2), sub_self]
    · omega
    · by_cases heq : i = l
      · subst heq
        simp only [Δ, dif_neg hi0, q2, ↓reduceIte]
        let p : Fin m := ⟨i.1 - 1, by omega⟩
        have e5 : (fun ω => (B (t i).1 ω - B (t p).1 ω) * (B (t i).1 ω - B (t p).1 ω)) =
            fun ω => (B (t i).1 ω * B (t i).1 ω - 2 * (B (t p).1 ω * B (t i).1 ω)) +
              B (t p).1 ω * B (t p).1 ω := by
          ext ω; ring
        rw [e5,
          integral_add (by exact (q0 _ _).sub ((q0 _ _).const_mul 2)) (q0 _ _),
          integral_sub (q0 _ _) (by exact (q0 _ _).const_mul 2), integral_const_mul,
          w5, w5, w5]
        have hp_lt : (t p).1 ≤ (t i).1 :=
          ht_strict.monotone (Fin.le_def.mpr (by dsimp only [p]; omega))
        rw [min_self, min_self, min_eq_left (NNReal.coe_le_coe.mpr hp_lt)]
        ring
      · simp only [Δ, dif_neg hi0, dif_neg hl0, heq, ↓reduceIte]
        have hil_strict : i.1 < l.1 := lt_of_le_of_ne hil (fun h => heq (Fin.ext h))
        let pi : Fin m := ⟨i.1 - 1, by omega⟩
        let pl : Fin m := ⟨l.1 - 1, by omega⟩
        have e5 : (fun ω => (B (t i).1 ω - B (t pi).1 ω) * (B (t l).1 ω - B (t pl).1 ω)) =
            fun ω => ((B (t i).1 ω * B (t l).1 ω - B (t i).1 ω * B (t pl).1 ω) -
              B (t pi).1 ω * B (t l).1 ω) + B (t pi).1 ω * B (t pl).1 ω := by
          ext ω; ring
        rw [e5,
          integral_add (by exact ((q0 _ _).sub (q0 _ _)).sub (q0 _ _))
            (q0 _ _),
          integral_sub (by exact (q0 _ _).sub (q0 _ _)) (q0 _ _),
          integral_sub (q0 _ _) (q0 _ _),
          w5, w5, w5, w5]
        have h_il : (t i).1 ≤ (t l).1 := ht_strict.monotone (Fin.le_def.mpr hil)
        have h_ipl : (t i).1 ≤ (t pl).1 :=
          ht_strict.monotone (Fin.le_def.mpr (by dsimp only [pl]; omega))
        have h_pil : (t pi).1 ≤ (t l).1 :=
          ht_strict.monotone (Fin.le_def.mpr (by dsimp only [pi]; omega))
        have h_pipl : (t pi).1 ≤ (t pl).1 :=
          ht_strict.monotone (Fin.le_def.mpr (by dsimp only [pi, pl]; omega))
        rw [min_eq_left (NNReal.coe_le_coe.mpr h_il), min_eq_left (NNReal.coe_le_coe.mpr h_ipl),
          min_eq_left (NNReal.coe_le_coe.mpr h_pil), min_eq_left (NNReal.coe_le_coe.mpr h_pipl)]
        ring
  have y9 : ∀ i l : Fin m, ∫ ω, Ξ i ω * Ξ l ω ∂P = if i = l then 1 else 0 := by
    intro i l
    have h_eq : (fun ω => Ξ i ω * Ξ l ω) =
        fun ω => ((Real.sqrt (q2 i))⁻¹ * (Real.sqrt (q2 l))⁻¹) * (Δ i ω * Δ l ω) := by
      ext ω; simp [Ξ]; ring
    rw [h_eq, integral_const_mul, hΔ_cov]
    split_ifs with h
    · subst h
      rw [← mul_inv, Real.mul_self_sqrt (y6 i).le, inv_mul_cancel₀ (y6 i).ne']
    · simp
  have hB_telescope : ∀ (j : Fin m) (ω : Ω),
      B (t j).1 ω = ∑ i ∈ Finset.univ.filter (· ≤ j), Real.sqrt (q2 i) * Ξ i ω := by
    intro j ω
    have h_eq : ∀ i : Fin m, Real.sqrt (q2 i) * Ξ i ω = Δ i ω := by
      intro i
      simp only [Ξ]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (y6 i)).ne', one_mul]
    simp_rw [h_eq]
    have u5 : ∀ (n : ℕ) (hn : n < m),
        B (t ⟨n, hn⟩).1 ω = ∑ l ∈ Finset.range (n + 1),
          if hl : l < m then Δ ⟨l, hl⟩ ω else 0 := by
      intro n
      induction n with
      | zero =>
        intro hn
        simp [Δ]
      | succ n' ih =>
        intro hn
        rw [Finset.sum_range_succ, ← ih (by omega), dif_pos hn]
        simp [Δ]
    rw [u5 j.1 j.isLt]
    refine Finset.sum_bij (fun l _ => ⟨l, by
      rw [Finset.mem_range] at *
      omega⟩) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp only; omega)⟩
    · intro l₁ _ l₂ _ h
      exact congrArg Fin.val h
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hi.2)), ?_⟩
      exact Fin.ext rfl
    · intro l hl
      rw [Finset.mem_range] at hl
      rw [dif_pos (by omega)]
  let Mat : Fin m → Fin m → ℝ := fun j i => 1 / ((j : ℝ) - (i : ℝ) + 1 / 2)
  let LHS : ℝ := ∫ ω, ∑ j : Fin m, (∑ i : Fin m, Mat j i * Ξ i ω) * B (t j).1 ω ∂P
  have hLHS_eq : LHS = ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· ≤ j),
      Mat j i * Real.sqrt (q2 i) := by
    have e5 : ∀ ω : Ω, (∑ j : Fin m, (∑ i : Fin m, Mat j i * Ξ i ω) * B (t j).1 ω) =
        ∑ j : Fin m, ∑ i : Fin m, ∑ l ∈ Finset.univ.filter (· ≤ j),
          (Mat j i * Real.sqrt (q2 l)) * (Ξ i ω * Ξ l ω) := by
      intro ω
      congr 1 with j
      rw [hB_telescope j ω, Finset.sum_mul]
      congr 1 with i
      rw [Finset.mul_sum]
      congr 1 with l
      ring
    simp_rw [LHS, e5]
    have q5 : ∀ i l : Fin m, Integrable (fun ω => Ξ i ω * Ξ l ω) P := fun i l =>
      (w3 i).integrable_mul (w3 l)
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun l _ => (q5 i l).const_mul _)]
    congr 1 with j
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ =>
      (q5 i l).const_mul _)]
    have h_inner : ∀ i : Fin m,
        (∫ ω, ∑ l ∈ Finset.univ.filter (· ≤ j),
          (Mat j i * Real.sqrt (q2 l)) * (Ξ i ω * Ξ l ω) ∂P) =
        ∑ l ∈ Finset.univ.filter (· ≤ j),
          (Mat j i * Real.sqrt (q2 l)) * (if i = l then 1 else 0) := by
      intro i
      rw [integral_finsetSum _ (fun l _ => (q5 i l).const_mul _)]
      congr 1 with l
      rw [integral_const_mul, y9]
    simp_rw [h_inner]
    rw [Finset.sum_comm]
    congr 1 with l
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hil
      simp [hil]
    · intro hl_not; exact False.elim (hl_not (Finset.mem_univ l))
  have hLHS_lb : (K : ℝ) * Real.log K * Real.sqrt (δ / (2 * K)) ≤ LHS := by
    rw [hLHS_eq]
    have h_sqrt_lb : ∀ i : Fin m, Real.sqrt (δ / (2 * K)) ≤ Real.sqrt (q2 i) := by
      intro i
      exact Real.sqrt_le_sqrt (by simpa [m, Nat.cast_mul, Nat.cast_ofNat] using i1 i)
    have h_term_nonneg : ∀ (j : Fin m) (i : Fin m), i ≤ j →
        0 ≤ Mat j i * Real.sqrt (q2 i) := by
      intro j i hij
      have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr (Fin.le_def.mp hij)
      have h_denom : 0 < (j : ℝ) - (i : ℝ) + 1 / 2 := by linarith
      have hMat : 0 ≤ Mat j i := div_nonneg zero_le_one h_denom.le
      exact mul_nonneg hMat (Real.sqrt_nonneg _)
    have h_swap_sum : (∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· ≤ j),
          Mat j i * Real.sqrt (q2 i)) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i ≤ ·),
          Mat j i * Real.sqrt (q2 i) := by
      have u5 : ∀ (j : Fin m), (∑ i ∈ Finset.univ.filter (· ≤ j),
            Mat j i * Real.sqrt (q2 i)) =
          ∑ i : Fin m, if i ≤ j then Mat j i * Real.sqrt (q2 i) else 0 :=
        fun j => Finset.sum_filter _ _
      simp_rw [u5]
      rw [Finset.sum_comm]
      congr 1 with i
      rw [← Finset.sum_filter]
    rw [h_swap_sum]
    have h_sub_i :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < K),
          ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i * Real.sqrt (q2 i) ≤
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i * Real.sqrt (q2 i) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro i _ _
      exact Finset.sum_nonneg fun j hj => h_term_nonneg j i (Finset.mem_filter.mp hj).2
    have h_each_i : ∀ i : Fin m, i.1 < K →
        Real.log K * Real.sqrt (δ / (2 * K)) ≤
          ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i * Real.sqrt (q2 i) := by
      intro i hiK
      have r9 : Real.log K ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i := by
        have h_bij : ∑ l ∈ Finset.Ico 1 (K + 1), (1 : ℝ) / (l : ℝ) ≤
            ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i := by
          have h_sub : (Finset.Ico 1 (K + 1)).sum (fun l => (1 : ℝ) / (l : ℝ)) ≤
              (Finset.Ico 1 (m - i.1 + 1)).sum (fun l => (1 : ℝ) / (l : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro l hl
            rw [Finset.mem_Ico] at hl ⊢
            omega
          have h_eq_sum : (Finset.Ico 1 (m - i.1 + 1)).sum (fun l => (1 : ℝ) / (l : ℝ)) ≤
              ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i := by
            have h_reindex : ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i =
                ∑ l ∈ Finset.Ico 1 (m - i.1 + 1), (1 : ℝ) / ((l : ℝ) - 1 + 1 / 2) := by
              refine Finset.sum_bij (fun j _ => j.1 - i.1 + 1) ?_ ?_ ?_ ?_
              · intro j hj
                rw [Finset.mem_filter] at hj
                rw [Finset.mem_Ico]
                have := Fin.le_def.mp hj.2
                have := j.isLt
                omega
              · intro j₁ hj₁ j₂ hj₂ h
                rw [Finset.mem_filter] at hj₁ hj₂
                have h1 := Fin.le_def.mp hj₁.2
                have h2 := Fin.le_def.mp hj₂.2
                exact Fin.ext (by omega)
              · intro l hl
                rw [Finset.mem_Ico] at hl
                have hi_lt : i.1 < m := i.isLt
                refine ⟨⟨i.1 + l - 1, by omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp only; omega)⟩, by dsimp only; omega⟩
              · intro j hj
                rw [Finset.mem_filter] at hj
                have hij := Fin.le_def.mp hj.2
                simp only [Mat]
                congr 1
                have : ((j.1 - i.1 + 1 : ℕ) : ℝ) - 1 = (j.1 : ℝ) - i.1 := by
                  rw [Nat.cast_add, Nat.cast_sub hij]; push_cast; ring
                linarith
            rw [h_reindex]
            refine Finset.sum_le_sum fun l hl => ?_
            rw [Finset.mem_Ico] at hl
            have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl.1
            have r3 : (0 : ℝ) < (l : ℝ) - 1 + 1 / 2 := by linarith
            exact one_div_le_one_div_of_le r3 (by linarith)
          exact h_sub.trans h_eq_sum
        have h_log : Real.log K ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
          apply Real.log_le_log (Nat.cast_pos.mpr y5)
          norm_cast; omega
        exact h_log.trans ((OMA.P_mo_461635.harmonic_sum_ge_log (K + 1) (by omega)).trans h_bij)
      rw [← Finset.sum_mul]
      have h_log_nonneg : 0 ≤ Real.log K := Real.log_nonneg (Nat.one_le_cast.mpr y5)
      exact mul_le_mul r9 (h_sqrt_lb i) (Real.sqrt_nonneg _)
        (le_trans h_log_nonneg r9)
    have h_card : (Finset.univ.filter (fun i : Fin m => i.1 < K)).card = K := by
      refine Finset.card_eq_of_bijective (fun n hn => ⟨n, by omega⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨i.1, hi.2, Fin.ext rfl⟩
      · intro n hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      · intro a₁ a₂ _ _ h; exact congrArg Fin.val h
    calc
      (K : ℝ) * Real.log K * Real.sqrt (δ / (2 * K))
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.1 < K),
            Real.log K * Real.sqrt (δ / (2 * K)) := by
          rw [Finset.sum_const, h_card, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < K),
            ∑ j ∈ Finset.univ.filter (i ≤ ·), Mat j i * Real.sqrt (q2 i) :=
          Finset.sum_le_sum fun i hi => h_each_i i (Finset.mem_filter.mp hi).2
      _ ≤ _ := h_sub_i
  -- Now upper bound LHS via Cauchy-Schwarz with Z m
  let kv : Fin m → H_m m := fun j => ⟨k (t j), Submodule.subset_span ⟨j, rfl⟩⟩
  let q3 : Ω → H_m m := fun ω =>
    ∑ j : Fin m, (∑ i : Fin m, Mat j i * Ξ i ω) • kv j
  have hLHS_ae_inner : (fun ω => ∑ j : Fin m, (∑ i : Fin m, Mat j i * Ξ i ω) * B (t j).1 ω) =ᵐ[P]
      fun ω => ⟪q3 ω, Z m ω⟫ := by
    filter_upwards [h_ae] with ω ⟨f, hf⟩
    have y3 := (y4 m ω f hf).2.2
    simp only [q3, sum_inner, real_inner_smul_left]
    congr 1 with j
    have h_proj_j : ⟪kv j, Z m ω⟫ = B (t j).1 ω := y3 j
    rw [h_proj_j]
  have h_u_memLp : MemLp q3 2 P := by
    refine memLp_finsetSum _ fun j _ => ?_
    let t0 : Ω → ℝ := fun ω => ∑ i : Fin m, Mat j i * Ξ i ω
    have hsj : MemLp t0 2 P :=
      memLp_finsetSum Finset.univ fun i _ => (w3 i).const_mul _
    refine (hsj.norm.const_mul ‖kv j‖).mono' (hsj.1.smul aestronglyMeasurable_const) ?_
    filter_upwards with ω
    exact le_of_eq ((norm_smul (t0 ω) (kv j)).trans (mul_comm _ _))
  have h_Z_memLp : MemLp (Z m) 2 P := by
    have hZ_gauss : HasGaussianLaw (Z m) P := by
      have hv : HasGaussianLaw (fun ω (j : Fin m) => B (t j).1 ω) P := by
        let I : Finset ℝ≥0 := Finset.univ.image (fun j : Fin m => (t j).1)
        have hI := hB.isGaussianProcess.hasGaussianLaw I
        let L : (I → ℝ) →L[ℝ] (Fin m → ℝ) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun x j => x ⟨(t j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
              map_add' := fun x y => rfl
              map_smul' := fun c x => rfl }
        simpa [Function.comp_def, L, Finset.restrict] using hI.map_of_measurable L (by fun_prop)
      let Ψ_cont : (Fin m → ℝ) →L[ℝ] H_m m := LinearMap.toContinuousLinearMap (Ψ m)
      simpa [Z, Function.comp_def, Ψ_cont] using hv.map_of_measurable Ψ_cont Ψ_cont.continuous.measurable
    exact hZ_gauss.memLp_two
  have h_u_norm_sq : ∫ ω, ‖q3 ω‖ ^ 2 ∂P ≤ 34 ^ 2 * (m : ℝ) * (N : ℝ) ^ 2 := by
    let r := Module.finrank ℝ (H_m m)
    let e : OrthonormalBasis (Fin r) ℝ (H_m m) := stdOrthonormalBasis ℝ (H_m m)
    have hu_sq : ∀ ω, ‖q3 ω‖ ^ 2 =
        ∑ a : Fin r, (∑ i : Fin m, (∑ j : Fin m, Mat j i * ⟪e a, kv j⟫) * Ξ i ω) ^ 2 := by
      intro ω
      rw [← e.sum_sq_norm_inner_right (q3 ω)]
      congr 1 with a
      simp only [q3, inner_sum, inner_smul_right, Real.norm_eq_abs, sq_abs]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1 with i
      congr 1 with j
      ring
    simp_rw [hu_sq]
    rw [integral_finsetSum _ (fun a _ => (memLp_finsetSum _ fun i _ => (w3 i).const_mul _).integrable_sq)]
    have h_each_a : ∀ a : Fin r,
        (∫ ω, (∑ i : Fin m, (∑ j : Fin m, Mat j i * ⟪e a, kv j⟫) * Ξ i ω) ^ 2 ∂P) ≤
          34 ^ 2 * ∑ j : Fin m, ⟪e a, kv j⟫ ^ 2 := by
      intro a
      let c : Fin m → ℝ := fun j => ⟪e a, kv j⟫
      let w : Fin m → ℝ := fun i => ∑ j : Fin m, Mat j i * c j
      have h_sq_exp : ∀ ω, (∑ i : Fin m, w i * Ξ i ω) ^ 2 =
          ∑ i : Fin m, ∑ l : Fin m, (w i * w l) * (Ξ i ω * Ξ l ω) := by
        intro ω
        rw [sq, Finset.sum_mul]
        congr 1 with i
        rw [Finset.mul_sum]
        congr 1 with l
        ring
      change (∫ ω, (∑ i : Fin m, w i * Ξ i ω) ^ 2 ∂P) ≤ 34 ^ 2 * ∑ j : Fin m, c j ^ 2
      simp_rw [h_sq_exp]
      have q5 : ∀ i l : Fin m, Integrable (fun ω => Ξ i ω * Ξ l ω) P := fun i l =>
        (w3 i).integrable_mul (w3 l)
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ =>
        (q5 i l).const_mul _)]
      have h_eval_w : (∑ i : Fin m, ∫ ω, ∑ l : Fin m, (w i * w l) * (Ξ i ω * Ξ l ω) ∂P) =
          ∑ i : Fin m, w i ^ 2 := by
        congr 1 with i
        rw [integral_finsetSum _ (fun l _ => (q5 i l).const_mul _)]
        have h_rw : ∀ l : Fin m, (∫ ω, (w i * w l) * (Ξ i ω * Ξ l ω) ∂P) =
            (w i * w l) * (if i = l then 1 else 0) := by
          intro l; rw [integral_const_mul, y9]
        simp_rw [h_rw]
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro l _ hil; simp [Ne.symm hil]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [h_eval_w]
      have h_mat_bd := OMA.P_mo_461635.hilbert_kernel_bound m c w
      have h_id_w : ∑ i : Fin m, w i ^ 2 =
          ∑ j : Fin m, ∑ i : Fin m, c j * w i / ((j : ℝ) - (i : ℝ) + 1 / 2) := by
        have h1 : ∑ i : Fin m, w i ^ 2 = ∑ i : Fin m, w i * ∑ j : Fin m, Mat j i * c j := by
          congr 1 with i; rw [sq]
        rw [h1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1 with j
        congr 1 with i
        simp only [Mat]
        ring
      have r0 := le_trans (le_abs_self _) h_mat_bd
      rw [← h_id_w] at r0
      have h_w_sqrt : Real.sqrt (∑ i : Fin m, w i ^ 2) ≤ 34 * Real.sqrt (∑ j : Fin m, c j ^ 2) := by
        by_cases hw0 : Real.sqrt (∑ i : Fin m, w i ^ 2) = 0
        · rw [hw0]; positivity
        · have hw_pos : 0 < Real.sqrt (∑ i : Fin m, w i ^ 2) :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
          have h_sq_w : ∑ i : Fin m, w i ^ 2 = (Real.sqrt (∑ i : Fin m, w i ^ 2)) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          conv_lhs at r0 => rw [h_sq_w, sq]
          exact le_of_mul_le_mul_right r0 hw_pos
      have h_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_w_sqrt 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h_sq
      exact h_sq
    calc
      ∑ a : Fin r, (∫ ω, (∑ i : Fin m, (∑ j : Fin m, Mat j i * ⟪e a, kv j⟫) * Ξ i ω) ^ 2 ∂P)
        ≤ ∑ a : Fin r, 34 ^ 2 * ∑ j : Fin m, ⟪e a, kv j⟫ ^ 2 :=
          Finset.sum_le_sum fun a _ => h_each_a a
      _ = 34 ^ 2 * ∑ j : Fin m, ∑ a : Fin r, ⟪e a, kv j⟫ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 34 ^ 2 * ∑ j : Fin m, ‖kv j‖ ^ 2 := by
          congr 2 with j
          simpa [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right (kv j)
      _ ≤ 34 ^ 2 * ∑ _j : Fin m, (N : ℝ) ^ 2 := by
          gcongr with j _
          exact (w9 m w4 j).2.2
      _ = 34 ^ 2 * (m : ℝ) * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hLHS_ub : LHS ≤ 34 * Real.sqrt m * (N : ℝ) * (2 * Real.sqrt (Real.exp 1) * (M : ℝ)) := by
    have e7 : LHS = ∫ ω, ⟪q3 ω, Z m ω⟫ ∂P := integral_congr_ae hLHS_ae_inner
    rw [e7]
    have h_inner_le : ∀ ω, ⟪q3 ω, Z m ω⟫ ≤ ‖q3 ω‖ * ‖Z m ω‖ := fun ω =>
      real_inner_le_norm _ _
    have h_int_le : ∫ ω, ⟪q3 ω, Z m ω⟫ ∂P ≤ ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P := by
      refine integral_mono ?_ (h_u_memLp.norm.integrable_mul h_Z_memLp.norm) h_inner_le
      refine (h_u_memLp.norm.integrable_mul h_Z_memLp.norm).mono'
        (h_u_memLp.1.inner h_Z_memLp.1) ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (q3 ω) (Z m ω)
    have h_cs : ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P ≤
        Real.sqrt (∫ ω, ‖q3 ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖Z m ω‖ ^ 2 ∂P) := by
      let A' := Real.sqrt (∫ ω, ‖q3 ω‖ ^ 2 ∂P)
      let B' := Real.sqrt (∫ ω, ‖Z m ω‖ ^ 2 ∂P)
      have e0 : 0 ≤ ∫ ω, (B' * ‖q3 ω‖ - A' * ‖Z m ω‖) ^ 2 ∂P :=
        integral_nonneg fun ω => sq_nonneg _
      have e5 : ∫ ω, (B' * ‖q3 ω‖ - A' * ‖Z m ω‖) ^ 2 ∂P =
          B' ^ 2 * ∫ ω, ‖q3 ω‖ ^ 2 ∂P -
            2 * A' * B' * ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P +
            A' ^ 2 * ∫ ω, ‖Z m ω‖ ^ 2 ∂P := by
        have h_id : ∀ ω, (B' * ‖q3 ω‖ - A' * ‖Z m ω‖) ^ 2 =
            B' ^ 2 * ‖q3 ω‖ ^ 2 - 2 * A' * B' * (‖q3 ω‖ * ‖Z m ω‖) + A' ^ 2 * ‖Z m ω‖ ^ 2 :=
          fun ω => by ring
        simp_rw [h_id]
        rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul]
        · exact h_u_memLp.norm.integrable_sq.const_mul _
        · exact (h_u_memLp.norm.integrable_mul h_Z_memLp.norm).const_mul _
        · exact (h_u_memLp.norm.integrable_sq.const_mul _).sub
            ((h_u_memLp.norm.integrable_mul h_Z_memLp.norm).const_mul _)
        · exact h_Z_memLp.norm.integrable_sq.const_mul _
      rw [e5, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at e0
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ ω, ‖q3 ω‖ ^ 2 ∂P)) with hA0 | hA_pos
      · have hu0 : ∫ ω, ‖q3 ω‖ ^ 2 ∂P = 0 := by
          have := Real.sq_sqrt (integral_nonneg (μ := P) fun ω => sq_nonneg ‖q3 ω‖)
          rw [← hA0] at this; linarith
        have hu_ae : ∀ᵐ ω ∂P, ‖q3 ω‖ = 0 := by
          have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg ‖q3 ω‖)
            h_u_memLp.norm.integrable_sq).mp hu0
          filter_upwards [this] with ω hω
          exact sq_eq_zero_iff.mp hω
        have huv0 : ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P = 0 :=
          integral_eq_zero_of_ae (hu_ae.mono fun ω hω => by simp [hω])
        rw [huv0, ← hA0, zero_mul]
      · rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ ω, ‖Z m ω‖ ^ 2 ∂P)) with hB0 | hB_pos
        · have hz0 : ∫ ω, ‖Z m ω‖ ^ 2 ∂P = 0 := by
            have := Real.sq_sqrt (integral_nonneg (μ := P) fun ω => sq_nonneg ‖Z m ω‖)
            rw [← hB0] at this; linarith
          have hz_ae : ∀ᵐ ω ∂P, ‖Z m ω‖ = 0 := by
            have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg ‖Z m ω‖)
              h_Z_memLp.norm.integrable_sq).mp hz0
            filter_upwards [this] with ω hω
            exact sq_eq_zero_iff.mp hω
          have huv0 : ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P = 0 :=
            integral_eq_zero_of_ae (hz_ae.mono fun ω hω => by simp [hω])
          rw [huv0, ← hB0, mul_zero]
        · change ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P ≤ A' * B'
          have hA2 : ∫ ω, ‖q3 ω‖ ^ 2 ∂P = A' ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
          have hB2 : ∫ ω, ‖Z m ω‖ ^ 2 ∂P = B' ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
          rw [hA2, hB2] at e0
          have r3 : 0 < 2 * A' * B' := by positivity
          have t1 : 0 ≤ (2 * A' * B') * (A' * B' - ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P) := by
            linarith
          have h_diff : 0 ≤ A' * B' - ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P :=
            nonneg_of_mul_nonneg_right t1 r3
          linarith
    have h_u_sqrt : Real.sqrt (∫ ω, ‖q3 ω‖ ^ 2 ∂P) ≤ 34 * Real.sqrt m * (N : ℝ) := by
      have h1 := Real.sqrt_le_sqrt h_u_norm_sq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)] at h1
      exact h1
    have h_Z_sqrt : Real.sqrt (∫ ω, ‖Z m ω‖ ^ 2 ∂P) ≤ 2 * Real.sqrt (Real.exp 1) * (M : ℝ) := by
      have h1 := Real.sqrt_le_sqrt (hZ_bound m w4)
      have h_eq : 4 * Real.exp 1 * (M : ℝ) ^ 2 = (2 * Real.sqrt (Real.exp 1) * (M : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le]
        ring
      rw [h_eq, Real.sqrt_sq (by positivity)] at h1
      exact h1
    calc
      ∫ ω, ⟪q3 ω, Z m ω⟫ ∂P
        ≤ ∫ ω, ‖q3 ω‖ * ‖Z m ω‖ ∂P := h_int_le
      _ ≤ Real.sqrt (∫ ω, ‖q3 ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖Z m ω‖ ^ 2 ∂P) := h_cs
      _ ≤ (34 * Real.sqrt m * (N : ℝ)) * (2 * Real.sqrt (Real.exp 1) * (M : ℝ)) :=
          mul_le_mul h_u_sqrt h_Z_sqrt (Real.sqrt_nonneg _) (by positivity)
  have e1 : (K : ℝ) * Real.log K * Real.sqrt (δ / (2 * K)) ≤
      34 * Real.sqrt m * (N : ℝ) * (2 * Real.sqrt (Real.exp 1) * (M : ℝ)) :=
    hLHS_lb.trans hLHS_ub
  have h_sqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr y5)
  have h_lhs_simp : (K : ℝ) * Real.log K * Real.sqrt (δ / (2 * K)) =
      Real.sqrt (K : ℝ) * (Real.sqrt (δ / 2) * Real.log K) := by
    have h_sqK : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt (Nat.cast_nonneg K)).symm
    have h_div : δ / (2 * (K : ℝ)) = (δ / 2) * ((K : ℝ)⁻¹) := by ring
    rw [h_div, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    have h_cancel : Real.sqrt K * (Real.sqrt K)⁻¹ = 1 := mul_inv_cancel₀ h_sqrtK_pos.ne'
    calc
      (K : ℝ) * Real.log K * (Real.sqrt (δ / 2) * (Real.sqrt K)⁻¹)
        = (Real.sqrt K * Real.sqrt K) * Real.log K * (Real.sqrt (δ / 2) * (Real.sqrt K)⁻¹) := by
            rw [← h_sqK]
      _ = Real.sqrt K * (Real.sqrt (δ / 2) * Real.log K) * (Real.sqrt K * (Real.sqrt K)⁻¹) := by
            ring
      _ = Real.sqrt (K : ℝ) * (Real.sqrt (δ / 2) * Real.log K) := by
            rw [h_cancel, mul_one]
  have h_rhs_simp : 34 * Real.sqrt m * (N : ℝ) * (2 * Real.sqrt (Real.exp 1) * (M : ℝ)) =
      Real.sqrt (K : ℝ) * w2 := by
    have hm_eq : (m : ℝ) = 2 * (K : ℝ) := by simp [m]
    rw [hm_eq, Real.sqrt_mul (by positivity)]
    simp only [w2]
    ring
  rw [h_lhs_simp, h_rhs_simp] at e1
  have h_final : Real.sqrt (δ / 2) * Real.log K ≤ w2 :=
    le_of_mul_le_mul_left e1 h_sqrtK_pos
  have hK_gt : Real.exp (w2 / Real.sqrt (δ / 2) + 1) < (K : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (w2 / Real.sqrt (δ / 2) + 1))
    have h2 : (Nat.ceil (Real.exp (w2 / Real.sqrt (δ / 2) + 1)) : ℝ) < (K : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    exact h1.trans_lt h2
  have h_log_gt : w2 / Real.sqrt (δ / 2) + 1 < Real.log K := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hK_gt
    rwa [Real.log_exp] at h1
  have h_sqrt_pos : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.mpr (by positivity)
  have h_mul_gt : w2 + Real.sqrt (δ / 2) < Real.sqrt (δ / 2) * Real.log K := by
    have h1 := mul_lt_mul_of_pos_left h_log_gt h_sqrt_pos
    rw [mul_add, mul_div_cancel₀ _ h_sqrt_pos.ne', mul_one] at h1
    exact h1
  linarith

end


