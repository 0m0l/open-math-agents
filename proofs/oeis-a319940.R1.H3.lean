import OMAReductions.R_oeis_a319940_R1

-- Step oeis-a319940.R1.H3: hypothesis H3 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: the rows are turned into an integer recursion (`c`, counting pointer structures reachable from a
-- root; `lemma1` is the identity linking it to the row series). Modulo 2 the recursion gives the odd-row
-- parity directly (`star0`, `star1`, `odd_even`).

open PowerSeries Finset

namespace A319940

/-- the row series `exp(-t A) / (1 - t x)^t`, written exactly as in the board statement -/
noncomputable def F (A : PowerSeries ℚ) (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.C (-(t : ℚ)) * A) (PowerSeries.exp ℚ) *
    ((1 - PowerSeries.C (t : ℚ) * PowerSeries.X) ^ t)⁻¹

theorem inv_one_sub (r : ℚ) :
    ((1 : PowerSeries ℚ) - C r * X)⁻¹ = PowerSeries.mk (fun j => r ^ j) := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C r * X) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hP]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ]

theorem deriv_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) :
    derivative ℚ (F A t) =
      F A t * (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹) := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ≠ 0 := by simp
  have hPt : constantCoeff (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t) ≠ 0 := by simp
  have hE : derivative ℚ ((exp ℚ).subst (C (-(t : ℚ)) * A)) =
      (exp ℚ).subst (C (-(t : ℚ)) * A) * derivative ℚ (C (-(t : ℚ)) * A) := by
    rw [derivative_subst hg, derivative_exp]
  have hdP : derivative ℚ ((1 : PowerSeries ℚ) - C (t : ℚ) * X) = - C (t : ℚ) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivative_X, derivative_C]
    simp
  have hQ : (((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ t)⁻¹ * ((1 : PowerSeries ℚ) - C (t : ℚ) * X) ^ (t - 1)
      = ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hP, mul_assoc, ← pow_succ, Nat.sub_add_cancel ht]
    exact PowerSeries.inv_mul_cancel _ hPt
  have hC2 : (C ((t : ℚ) ^ 2) : PowerSeries ℚ) = C (t : ℚ) * C (t : ℚ) := by
    rw [← map_mul, pow_two]
  have hCt : ((t : ℕ) : PowerSeries ℚ) = C (t : ℚ) := by simp
  unfold F
  rw [Derivation.leibniz, hE, derivative_inv', derivative_pow, hdP, ← hQ, hC2, hCt]
  simp only [smul_eq_mul]
  ring

theorem coeff_G (A : PowerSeries ℚ) (t j : ℕ) :
    coeff j (derivative ℚ (C (-(t : ℚ)) * A) +
        C ((t : ℚ) ^ 2) * ((1 : PowerSeries ℚ) - C (t : ℚ) * X)⁻¹)
      = (t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t := by
  rw [inv_one_sub, map_add, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_mk]
  ring

/-- identity (3): `u e_u = Σ_{j<u} (t^(j+2) - (j+1) a_(j+1) t) e_(u-1-j)` -/
theorem deriv_rec (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) (ht : 0 < t) (u : ℕ) :
    (u : ℚ) * coeff u (F A t) =
      ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t) *
        coeff (u - 1 - j) (F A t) := by
  cases u with
  | zero => simp
  | succ v =>
    have h := congrArg (coeff v) (deriv_F A hA0 t ht)
    rw [coeff_derivative, mul_comm (F A t), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp only [coeff_G] at h
    rw [mul_comm]
    push_cast
    rw [h]

theorem coeff_zero_F (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (t : ℕ) :
    coeff 0 (F A t) = 1 := by
  have hg : HasSubst (C (-(t : ℚ)) * A) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h1 : constantCoeff ((exp ℚ).subst (C (-(t : ℚ)) * A)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hA0, zero_pow hd]
  unfold F
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv, map_pow, h1]
  simp

/-- the stack recursion: `c a m k d` = signed number of ways `k` pending pointers, with `d` vertices
already discovered, discover exactly `m` new vertices -/
def c (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | m, 0, _ => if m = 0 then 1 else 0
  | m, k + 1, d =>
      (d : ℤ) * c a m k d
      + ∑ j : Fin m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j : Fin m, ((j : ℕ) + 1 : ℤ) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)
termination_by m k _ => (m, k)

theorem c_zero (a : ℕ → ℤ) (m d : ℕ) : c a m 0 d = if m = 0 then 1 else 0 := by
  rw [c]

theorem c_succ (a : ℕ → ℤ) (m k d : ℕ) :
    c a m (k + 1) d = (d : ℤ) * c a m k d
      + ∑ j ∈ range m, c a (m - 1 - j) (k + 2 + j) (d + 1 + j)
      - ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j) := by
  rw [c, Fin.sum_univ_eq_sum_range (fun j => c a (m - 1 - j) (k + 2 + j) (d + 1 + j)) m,
    Fin.sum_univ_eq_sum_range
      (fun j => ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)) m]

theorem tri_swap (u : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ range (u + 1), ∑ j ∈ range i, f i j
      = ∑ j ∈ range u, ∑ i ∈ range (u - j), f (j + 1 + i) j := by
  have h := Finset.sum_Ico_Ico_comm' 0 (u + 1) (fun j i => f i j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- Lemma 1 in stack form -/
theorem lemma1 (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ)) (t : ℕ) (ht : 0 < t) :
    ∀ u s k, s + u = t →
      ∑ i ∈ range (u + 1), (c a i k s : ℚ) * coeff (u - i) (F A t)
        = (t : ℚ) ^ k * coeff u (F A t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
    intro s k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_eq_single 0]
      · simp [c_zero]
      · intro i _ hi
        simp [c_zero, hi]
      · simp
    | succ k ihk =>
      intro hs
      have h1 := ihk hs
      have e1 : ∀ i, (c a i (k + 1) s : ℚ) * coeff (u - i) (F A t)
          = (s : ℚ) * ((c a i k s : ℚ) * coeff (u - i) (F A t))
            + ∑ j ∈ range i,
                (c a (i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ) * coeff (u - i) (F A t)
            - ∑ j ∈ range i, (((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * (c a (i - 1 - j) (k + 1) (s + 1 + j) : ℚ)) * coeff (u - i) (F A t) := by
        intro i
        rw [c_succ]
        push_cast
        rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, tri_swap, tri_swap]
      have i2 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (c a (j + 1 + i - 1 - j) (k + 2 + j) (s + 1 + j) : ℚ)
              * coeff (u - (j + 1 + i)) (F A t)
            = (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 2 + j) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
      have i3 : ∀ j ∈ range u, ∑ i ∈ range (u - j),
            (((j : ℚ) + 1) * (a (j + 1) : ℚ)
              * (c a (j + 1 + i - 1 - j) (k + 1) (s + 1 + j) : ℚ))
              * coeff (u - (j + 1 + i)) (F A t)
            = ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        intro j hj
        have hj' : j < u := Finset.mem_range.mp hj
        have h := ihu (u - 1 - j) (by omega) (s + 1 + j) (k + 1) (by omega)
        rw [← h, show u - j = u - 1 - j + 1 by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < u - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show u - (j + 1 + i) = u - 1 - j - i by omega]
        ring
      rw [Finset.sum_congr rfl i2, Finset.sum_congr rfl i3]
      have hd := deriv_rec A hA0 t ht u
      have htq : (t : ℚ) = (s : ℚ) + (u : ℚ) := by
        rw [← hs]; push_cast; ring
      have key : (t : ℚ) ^ k * ((u : ℚ) * coeff u (F A t))
          = ∑ j ∈ range u, (t : ℚ) ^ (k + 2 + j) * coeff (u - 1 - j) (F A t)
            - ∑ j ∈ range u, ((j : ℚ) + 1) * (a (j + 1) : ℚ)
                * ((t : ℚ) ^ (k + 1) * coeff (u - 1 - j) (F A t)) := by
        rw [hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [ha]
        ring
      linear_combination (-1 : ℚ) * key - (t : ℚ) ^ k * coeff u (F A t) * htq

/-- rows give `c a m (k+1) 0 = 0` -/
theorem c_at_zero (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) :
    ∀ m k, c a m (k + 1) 0 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [c_succ]
      simp
    · have h := lemma1 A hA0 a ha m hm m 0 (k + 1) (by omega)
      rw [hrow m hm, mul_zero, Finset.sum_range_succ] at h
      have hz : ∑ i ∈ range m, (c a i (k + 1) 0 : ℚ) * coeff (m - i) (F A m) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        rw [ih i (Finset.mem_range.mp hi) k]
        simp
      rw [hz, zero_add, Nat.sub_self, coeff_zero_F A hA0, mul_one] at h
      exact_mod_cast h

theorem cz_succ (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a m (k + 1) d : ℤ) : ZMod 2) = (d : ZMod 2) * ((c a m k d : ℤ) : ZMod 2)
      + ∑ j ∈ range m, ((c a (m - 1 - j) (k + 2 + j) (d + 1 + j) : ℤ) : ZMod 2)
      - ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 2) := by
  rw [c_succ]
  push_cast
  rfl

theorem cz_shift (a : ℕ → ℤ) :
    ∀ m k d, ((c a m k (d + 2) : ℤ) : ZMod 2) = ((c a m k d : ℤ) : ZMod 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro k
    induction k with
    | zero =>
      intro d
      rw [c_zero, c_zero]
    | succ k ihk =>
      intro d
      have e2 : ((d + 2 : ℕ) : ZMod 2) = (d : ZMod 2) := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, add_zero]
      rw [cz_succ, cz_succ, ihk d, e2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 2 + 1 + j = d + 1 + j + 2 by ring]
        exact ihm (m - 1 - j) (by omega) (k + 2 + j) (d + 1 + j)
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 2 + 1 + j = d + 1 + j + 2 by ring,
          ihm (m - 1 - j) (by omega) (k + 1) (d + 1 + j)]

theorem cz_even (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k q : ℕ) :
    ((c a m (k + 1) (2 * q) : ℤ) : ZMod 2) = 0 := by
  induction q with
  | zero => simp [hzero]
  | succ q ih => rw [show 2 * (q + 1) = 2 * q + 2 by ring, cz_shift, ih]

theorem cz_odd (a : ℕ → ℤ) (m k q : ℕ) :
    ((c a m k (2 * q + 1) : ℤ) : ZMod 2) = ((c a m k 1 : ℤ) : ZMod 2) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 2 by ring, cz_shift, ih]

theorem star1 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m : ℕ) :
    ((c a m (1 + 1) 1 : ℤ) : ZMod 2) = ((c a m 1 1 : ℤ) : ZMod 2)
      + ∑ j ∈ range m, (if Odd j then ((c a (m - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
  rw [cz_succ]
  have hS1 : ∑ j ∈ range m, ((c a (m - 1 - j) (1 + 2 + j) (1 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range m, (if Odd j then ((c a (m - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hno : ¬ Odd j := by
        rw [Nat.not_odd_iff_even]
        exact ⟨q, by omega⟩
      rw [if_neg hno, show 1 + 1 + j = 2 * (q + 1) by omega,
        show 1 + 2 + j = (2 + j) + 1 by omega]
      exact cz_even a hzero _ _ _
    · have hod : Odd j := ⟨q, hq⟩
      rw [if_pos hod, show 1 + 1 + j = 2 * (q + 1) + 1 by omega, cz_odd,
        show 1 + 2 + j = 3 + j by omega]
  have hS2 : ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (1 + 1) (1 + 1 + j) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · rw [show 1 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
    · have hj0 : ((j : ZMod 2) + 1) = 0 := by
        rw [hq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination ((q : ZMod 2) + 1) * h2
      rw [hj0, zero_mul, zero_mul]
  rw [hS1, hS2]
  simp

theorem star0 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (n : ℕ) :
    ∑ j ∈ range n, (if Even j then ((c a (n - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0)
      = ∑ j ∈ range n, (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) 1 1 : ℤ) : ZMod 2) else 0) := by
  have h := cz_succ a n 0 0
  rw [hzero n 0] at h
  have hS1 : ∑ j ∈ range n, ((c a (n - 1 - j) (0 + 2 + j) (0 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range n, (if Even j then ((c a (n - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hev : Even j := ⟨q, by omega⟩
      rw [if_pos hev, show 0 + 1 + j = 2 * q + 1 by omega, cz_odd,
        show 0 + 2 + j = 2 + j by omega]
    · have hne : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hne, show 0 + 1 + j = 2 * (q + 1) by omega,
        show 0 + 2 + j = (1 + j) + 1 by omega]
      exact cz_even a hzero _ _ _
  have hS2 : ∑ j ∈ range n, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) (0 + 1) (0 + 1 + j) : ℤ) : ZMod 2)
      = ∑ j ∈ range n, (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n - 1 - j) 1 1 : ℤ) : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hev : Even j := ⟨q, by omega⟩
      have hj1 : ((j : ZMod 2) + 1) = 1 := by
        rw [hq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        linear_combination (q : ZMod 2) * h2
      rw [if_pos hev, hj1, one_mul, show 0 + 1 + j = 2 * q + 1 by omega, cz_odd]
    · have hne : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hne, show 0 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
  rw [hS1, hS2, Int.cast_zero, Nat.cast_zero, zero_mul, zero_add] at h
  exact sub_eq_zero.mp h.symm

theorem a_one (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) : a 1 = 1 := by
  have h := deriv_rec A hA0 1 (by norm_num) 1
  rw [hrow 1 (by norm_num), Finset.sum_range_one] at h
  norm_num [coeff_zero_F A hA0, ha] at h
  have h' : (a 1 : ℚ) = 1 := by linarith
  exact_mod_cast h'

/-- the odd-row parity step, in terms of the integer sequence `a` -/
theorem odd_even (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0)
    (n : ℕ) (hn : 2 < n) (hodd : Odd n)
    (hprev : ∀ j, 2 < j → j < n → ((a j : ℤ) : ZMod 2) = 0) :
    ((a n : ℤ) : ZMod 2) = 0 := by
  have hzero := c_at_zero A hA0 a ha hrow
  have ha1 : a 1 = 1 := a_one A hA0 a ha hrow
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h00 : Even 0 := ⟨0, rfl⟩
  have hev' : Even n' := by
    rcases hodd with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  have h0 := star0 a hzero (n' + 1)
  have h1 : ((c a n' 2 1 : ℤ) : ZMod 2) = ((c a n' 1 1 : ℤ) : ZMod 2)
      + ∑ j ∈ range n', (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) :=
    star1 a hzero n'
  have hL : ∑ j ∈ range (n' + 1),
        (if Even j then ((c a (n' + 1 - 1 - j) (2 + j) 1 : ℤ) : ZMod 2) else 0)
      = ((c a n' 1 1 : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ']
    have hS : ∑ j ∈ range n', (if Even (j + 1)
          then ((c a (n' + 1 - 1 - (j + 1)) (2 + (j + 1)) 1 : ℤ) : ZMod 2) else 0)
        = ∑ j ∈ range n',
            (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [show n' + 1 - 1 - (j + 1) = n' - 1 - j by omega, show 2 + (j + 1) = 3 + j by omega]
      by_cases hj : Odd j
      · have hj1 : Even (j + 1) := by
          rcases hj with ⟨q, hq⟩
          exact ⟨q + 1, by omega⟩
        rw [if_pos hj, if_pos hj1]
      · have hj1 : ¬ Even (j + 1) := by
          intro he
          apply hj
          rcases he with ⟨q, hq⟩
          exact ⟨q - 1, by omega⟩
        rw [if_neg hj, if_neg hj1]
    have ht0 : (if Even 0 then ((c a (n' + 1 - 1 - 0) (2 + 0) 1 : ℤ) : ZMod 2) else 0)
        = ((c a n' 2 1 : ℤ) : ZMod 2) := by
      rw [if_pos h00]
      rfl
    rw [hS, ht0, h1]
    have h2 := CharTwo.add_self_eq_zero
      (∑ j ∈ range n', (if Odd j then ((c a (n' - 1 - j) (3 + j) 1 : ℤ) : ZMod 2) else 0))
    linear_combination h2
  have hc01 : c a 0 1 1 = 1 := by
    rw [c_succ, c_zero]
    simp
  have hR : ∑ j ∈ range (n' + 1), (if Even j then ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (n' + 1 - 1 - j) 1 1 : ℤ) : ZMod 2) else 0)
      = ((c a n' 1 1 : ℤ) : ZMod 2) + ((a (n' + 1) : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
    · have e1 : a (0 + 1) = 1 := ha1
      rw [if_pos h00, if_pos hev', e1, show n' + 1 - 1 - 0 = n' from rfl,
        show n' + 1 - 1 - n' = 0 by omega, hc01]
      push_cast
      ring
    · intro j hj hj0
      by_cases hje : Even j
      · have hjn := Finset.mem_range.mp hj
        rw [if_pos hje]
        rcases hje with ⟨q, hq⟩
        rw [hprev (j + 1) (by omega) (by omega), zero_mul]
      · rw [if_neg hje]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega
  rw [hL, hR] at h0
  linear_combination (-1 : ZMod 2) * h0

/-- H3 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H3_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    ∀ n : ℕ, 2 < n → Odd n →
      (∀ j : ℕ, 2 < j → j < n → (PowerSeries.coeff j A).num % 2 = 0) →
      (PowerSeries.coeff n A).num % 2 = 0 := by
  intro A hA hden n hn hodd hprev
  obtain ⟨hA0, hrows⟩ := hA
  have ha : ∀ j, PowerSeries.coeff j A = (((PowerSeries.coeff j A).num : ℤ) : ℚ) :=
    fun j => (Rat.coe_int_num_of_den_eq_one (hden j)).symm
  have hrow : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (F A n) = 0 := fun n hn => hrows n hn
  have hz := odd_even A hA0 (fun j => (PowerSeries.coeff j A).num) ha hrow n hn hodd (by
    intro j h2 hjn
    have h := hprev j h2 hjn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero h))
  exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)

end A319940

theorem OMA.solution : OMA.R_oeis_a319940_R1.H3 := by
  exact A319940.H3_holds
