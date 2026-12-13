import OMAReductions.R_oeis_a319940_R1

-- Step oeis-a319940.R1.H4: hypothesis H4 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: the rows are turned into an integer recursion (`c`, counting pointer structures reachable from a
-- root; `lemma1` links it to the row series). Reduced modulo 4, the recursion gives
-- a (2p+3) = 2 * c (2p) 1 1 for every p (`main4`), and c (2^(k+1) - 2) 1 1 is odd (`gamma_pow`).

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

/-! ### Extra lemmas for the residue modulo 4 -/

theorem tri_swapZ (u : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ i ∈ range (u + 1), ∑ j ∈ range i, f i j
      = ∑ j ∈ range u, ∑ i ∈ range (u - j), f (j + 1 + i) j := by
  have h := Finset.sum_Ico_Ico_comm' 0 (u + 1) (fun j i => f i j)
  simp only [← Finset.range_eq_Ico] at h
  rw [← h, Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- composition: `l` pointers first, then `k` more -/
theorem comp (a : ℕ → ℤ) :
    ∀ m l k d, c a m (k + l) d = ∑ i ∈ range (m + 1), c a i l d * c a (m - i) k (d + i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro l
    induction l with
    | zero =>
      intro k d
      rw [Finset.sum_eq_single 0]
      · simp [c_zero]
      · intro i _ hi
        simp [c_zero, hi]
      · simp
    | succ l ihl =>
      intro k d
      have e1 : ∀ i, c a i (l + 1) d * c a (m - i) k (d + i)
          = (d : ℤ) * (c a i l d * c a (m - i) k (d + i))
            + ∑ j ∈ range i, c a (i - 1 - j) (l + 2 + j) (d + 1 + j) * c a (m - i) k (d + i)
            - ∑ j ∈ range i, (((j : ℤ) + 1) * a (j + 1) * c a (i - 1 - j) (l + 1) (d + 1 + j))
                * c a (m - i) k (d + i) := by
        intro i
        rw [c_succ, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← ihl k d,
        tri_swapZ, tri_swapZ]
      have i2 : ∀ j ∈ range m, ∑ i ∈ range (m - j),
            c a (j + 1 + i - 1 - j) (l + 2 + j) (d + 1 + j)
              * c a (m - (j + 1 + i)) k (d + (j + 1 + i))
            = c a (m - 1 - j) (k + l + 2 + j) (d + 1 + j) := by
        intro j hj
        have hj' : j < m := Finset.mem_range.mp hj
        have h := ihm (m - 1 - j) (by omega) (l + 2 + j) k (d + 1 + j)
        rw [show k + l + 2 + j = k + (l + 2 + j) by ring, h,
          show m - j = m - 1 - j + 1 by omega]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < m - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show m - (j + 1 + i) = m - 1 - j - i by omega,
          show d + (j + 1 + i) = d + 1 + j + i by ring]
      have i3 : ∀ j ∈ range m, ∑ i ∈ range (m - j),
            (((j : ℤ) + 1) * a (j + 1) * c a (j + 1 + i - 1 - j) (l + 1) (d + 1 + j))
              * c a (m - (j + 1 + i)) k (d + (j + 1 + i))
            = ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + l + 1) (d + 1 + j) := by
        intro j hj
        have hj' : j < m := Finset.mem_range.mp hj
        have h := ihm (m - 1 - j) (by omega) (l + 1) k (d + 1 + j)
        rw [show k + l + 1 = k + (l + 1) by ring, h,
          show m - j = m - 1 - j + 1 by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi' : i < m - 1 - j + 1 := Finset.mem_range.mp hi
        rw [show j + 1 + i - 1 - j = i by omega, show m - (j + 1 + i) = m - 1 - j - i by omega,
          show d + (j + 1 + i) = d + 1 + j + i by ring]
        ring
      rw [Finset.sum_congr rfl i2, Finset.sum_congr rfl i3,
        show k + (l + 1) = k + l + 1 by ring, c_succ]

/-- the second-order form (S2) of the recursion -/
theorem c_succ2 (a : ℕ → ℤ) (m k d : ℕ) :
    c a (m + 1) (k + 1) d = (d : ℤ) * c a (m + 1) k d + 2 * c a m (k + 2) (d + 1)
      - ((d : ℤ) + 1) * c a m (k + 1) (d + 1)
      + ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 2) (d + 2 + j)
      - ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * a (j + 1) * c a (m - j) (k + 1) (d + 1 + j) := by
  have h1 := c_succ a (m + 1) k d
  have hsplit : ∑ j ∈ range (m + 1), c a (m + 1 - 1 - j) (k + 2 + j) (d + 1 + j)
      = ∑ j ∈ range m, c a (m + 1 - 1 - (j + 1)) (k + 2 + (j + 1)) (d + 1 + (j + 1))
        + c a (m + 1 - 1 - 0) (k + 2 + 0) (d + 1 + 0) := Finset.sum_range_succ' _ _
  have hs : ∑ j ∈ range m, c a (m + 1 - 1 - (j + 1)) (k + 2 + (j + 1)) (d + 1 + (j + 1))
      = ∑ j ∈ range m, c a (m - 1 - j) (k + 1 + 2 + j) (d + 1 + 1 + j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show m + 1 - 1 - (j + 1) = m - 1 - j by omega,
      show k + 2 + (j + 1) = k + 1 + 2 + j by ring, show d + 1 + (j + 1) = d + 1 + 1 + j by ring]
  have ht : c a (m + 1 - 1 - 0) (k + 2 + 0) (d + 1 + 0) = c a m (k + 2) (d + 1) := rfl
  have hs3 : ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * a (j + 1) * c a (m + 1 - 1 - j) (k + 1) (d + 1 + j)
      = ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * a (j + 1) * c a (m - j) (k + 1) (d + 1 + j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show m + 1 - 1 - j = m - j by omega]
  rw [hsplit, hs, ht, hs3] at h1
  have h2 : c a m (k + 2) (d + 1) = ((d : ℤ) + 1) * c a m (k + 1) (d + 1)
      + ∑ j ∈ range m, c a (m - 1 - j) (k + 1 + 2 + j) (d + 1 + 1 + j)
      - ∑ j ∈ range m, ((j : ℤ) + 1) * a (j + 1) * c a (m - 1 - j) (k + 2) (d + 2 + j) := by
    have h := c_succ a m (k + 1) (d + 1)
    push_cast at h
    exact h
  linear_combination h1 - h2

theorem a_two (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) : a 2 = 3 := by
  have ha1 := a_one A hA0 a ha hrow
  have h1 := deriv_rec A hA0 2 (by norm_num) 1
  have h2 := deriv_rec A hA0 2 (by norm_num) 2
  rw [hrow 2 (by norm_num)] at h2
  rw [Finset.sum_range_one] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  norm_num [coeff_zero_F A hA0, ha, ha1] at h1 h2
  have h' : (a 2 : ℚ) = 3 := by linarith
  exact_mod_cast h'

theorem bridge (x y : ℤ) (h : ((x : ℤ) : ZMod 2) = ((y : ℤ) : ZMod 2)) :
    (2 : ZMod 4) * ((x : ℤ) : ZMod 4) = 2 * ((y : ℤ) : ZMod 4) := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub x y 2).mp h
  obtain ⟨t, ht⟩ := h1
  have h4 : ((2 * x : ℤ) : ZMod 4) = ((2 * y : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨t, ?_⟩
    push_cast at ht ⊢
    linarith
  push_cast at h4
  exact h4

theorem bridge_mul (e x y : ℤ) (he : ((e : ℤ) : ZMod 2) = 0)
    (h : ((x : ℤ) : ZMod 2) = ((y : ℤ) : ZMod 2)) :
    ((e : ℤ) : ZMod 4) * ((x : ℤ) : ZMod 4) = ((e : ℤ) : ZMod 4) * ((y : ℤ) : ZMod 4) := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub x y 2).mp h
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd e 2).mp he
  obtain ⟨t, ht⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have h4 : ((e * x : ℤ) : ZMod 4) = ((e * y : ℤ) : ZMod 4) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨s * t, ?_⟩
    push_cast at ht hs ⊢
    rw [hs]
    linear_combination (2 * s) * ht
  push_cast at h4
  exact h4

theorem two_even (e x : ℤ) (he : ((e : ℤ) : ZMod 2) = 0) (hx : ((x : ℤ) : ZMod 2) = 0) :
    ((e : ℤ) : ZMod 4) * ((x : ℤ) : ZMod 4) = 0 := by
  have h := bridge_mul e x 0 he (by rw [hx]; simp)
  rw [h]
  simp

theorem cz4_succ (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a m (k + 1) d : ℤ) : ZMod 4) = (d : ZMod 4) * ((c a m k d : ℤ) : ZMod 4)
      + ∑ j ∈ range m, ((c a (m - 1 - j) (k + 2 + j) (d + 1 + j) : ℤ) : ZMod 4)
      - ∑ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 4) := by
  rw [c_succ]
  push_cast
  rfl

theorem cz4_shift (a : ℕ → ℤ) :
    ∀ m k d, ((c a m k (d + 4) : ℤ) : ZMod 4) = ((c a m k d : ℤ) : ZMod 4) := by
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
      have e4 : ((d + 4 : ℕ) : ZMod 4) = (d : ZMod 4) := by
        push_cast
        have h4 : (4 : ZMod 4) = 0 := by decide
        rw [h4, add_zero]
      rw [cz4_succ, cz4_succ, ihk d, e4]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 4 + 1 + j = d + 1 + j + 4 by ring]
        exact ihm (m - 1 - j) (by omega) (k + 2 + j) (d + 1 + j)
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show d + 4 + 1 + j = d + 1 + j + 4 by ring,
          ihm (m - 1 - j) (by omega) (k + 1) (d + 1 + j)]

theorem c4_class0 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k q : ℕ) :
    ((c a m (k + 1) (4 * q) : ℤ) : ZMod 4) = 0 := by
  induction q with
  | zero => simp [hzero]
  | succ q ih => rw [show 4 * (q + 1) = 4 * q + 4 by ring, cz4_shift, ih]

theorem cz2_succ2 (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a (m + 1) (k + 1) d : ℤ) : ZMod 2) = (d : ZMod 2) * ((c a (m + 1) k d : ℤ) : ZMod 2)
      - ((d : ZMod 2) + 1) * ((c a m (k + 1) (d + 1) : ℤ) : ZMod 2)
      + ∑ j ∈ range m, ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - 1 - j) (k + 2) (d + 2 + j) : ℤ) : ZMod 2)
      - ∑ j ∈ range (m + 1), ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 2) := by
  rw [c_succ2]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination ((c a m (k + 2) (d + 1) : ℤ) : ZMod 2) * h2

theorem cz4_succ2 (a : ℕ → ℤ) (m k d : ℕ) :
    ((c a (m + 1) (k + 1) d : ℤ) : ZMod 4) = (d : ZMod 4) * ((c a (m + 1) k d : ℤ) : ZMod 4)
      + 2 * ((c a m (k + 2) (d + 1) : ℤ) : ZMod 4)
      - ((d : ZMod 4) + 1) * ((c a m (k + 1) (d + 1) : ℤ) : ZMod 4)
      + ∑ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (k + 2) (d + 2 + j) : ℤ) : ZMod 4)
      - ∑ j ∈ range (m + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - j) (k + 1) (d + 1 + j) : ℤ) : ZMod 4) := by
  rw [c_succ2]
  push_cast
  ring

/-- (T): `γ(m+2, k+1) = γ(m+2, k) + γ(m, k+2)` -/
theorem three_term (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (m k : ℕ) :
    ((c a (m + 1 + 1) (k + 1) 1 : ℤ) : ZMod 2)
      = ((c a (m + 1 + 1) k 1 : ℤ) : ZMod 2) + ((c a m (k + 2) 1 : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hSA : ∑ j ∈ range (m + 1), ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m + 1 - 1 - j) (k + 2) (1 + 2 + j) : ℤ) : ZMod 2)
      = ((c a m (k + 2) 1 : ℤ) : ZMod 2) := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    · have e0 : ((c a (m + 1 - 1 - 0) (k + 2) (1 + 2 + 0) : ℤ) : ZMod 2)
          = ((c a m (k + 2) 1 : ℤ) : ZMod 2) := cz_odd a m (k + 2) 1
      have e1 : a (0 + 1) = 1 := ha1
      rw [e0, e1]
      simp
    · intro j _
      rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
      · have hc : (((j + 1 : ℕ) : ZMod 2) + 1) = 0 := by
          rw [hq]
          push_cast
          linear_combination ((q : ZMod 2) + 1) * h2
        rw [hc, zero_mul, zero_mul]
      · rw [hev (j + 1 + 1) (by omega), mul_zero, zero_mul]
  have hSB : ∑ j ∈ range (m + 1 + 1), ((j : ZMod 2) + 1) * ((a (j + 1) : ℤ) : ZMod 2)
          * ((c a (m + 1 - j) (k + 1) (1 + 1 + j) : ℤ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j _
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · rw [show 1 + 1 + j = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]
    · have hc : ((j : ZMod 2) + 1) = 0 := by
        rw [hq]
        push_cast
        linear_combination ((q : ZMod 2) + 1) * h2
      rw [hc, zero_mul, zero_mul]
  rw [cz2_succ2, hSA, hSB]
  have h11 : (((1 : ℕ) : ZMod 2) + 1) = 0 := by decide
  rw [h11]
  simp

/-- (AB): composition with one pointer first, modulo 2 at an odd argument -/
theorem comp_mod2 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (M k : ℕ) :
    ((c a M (k + 1 + 1) 1 : ℤ) : ZMod 2)
      = ∑ i ∈ range (M + 1), (if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (M - i) (k + 1) 1 : ℤ) : ZMod 2) else 0) := by
  have h := congrArg (Int.cast : ℤ → ZMod 2) (comp a M 1 (k + 1) 1)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro i _
  rcases Nat.even_or_odd' i with ⟨q, hq | hq⟩
  · have hev : Even i := ⟨q, by omega⟩
    rw [if_pos hev, show 1 + i = 2 * q + 1 by omega, cz_odd]
  · have hne : ¬ Even i := by
      rw [Nat.not_even_iff_odd]
      exact ⟨q, hq⟩
    rw [if_neg hne, show 1 + i = 2 * (q + 1) by omega, cz_even a hzero, mul_zero]

/-- a term of the first sum of (S2) at an even argument, modulo 4 -/
theorem termA (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1) (ha2 : a 2 = 3)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (r K m j : ℕ) :
    ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
        * ((c a (m - 1 - j) (K + 1) (2 * r + j) : ℤ) : ZMod 4)
      = if j = 0 then ((c a (m - 1 - j) (K + 1) (2 * r + j) : ℤ) : ZMod 4)
        else if j = 1 then 2 * ((c a (m - 1 - j) (K + 1) 1 : ℤ) : ZMod 4) else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [if_pos rfl]
      have e1 : a (0 + 1) = 1 := ha1
      rw [e1]
      simp
    · have hne : ¬ ((1 : ℕ) = 0) := by norm_num
      rw [if_neg hne, if_pos rfl]
      have e2 : a (1 + 1) = 3 := ha2
      rw [e2]
      have hb := bridge (3 * c a (m - 1 - 1) (K + 1) (2 * r + 1)) (c a (m - 1 - 1) (K + 1) 1) (by
        push_cast
        rw [cz_odd]
        have h3 : (3 : ZMod 2) = 1 := by decide
        rw [h3, one_mul])
      push_cast at hb ⊢
      linear_combination hb
  · have hne0 : ¬ (j = 0) := by omega
    have hne1 : ¬ (j = 1) := by omega
    rw [if_neg hne0, if_neg hne1]
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have h1 := two_even (a (j + 1)) (c a (m - 1 - j) (K + 1) (2 * r + j))
        (hev (j + 1) (by omega))
        (by rw [show 2 * r + j = 2 * (r + q) by omega]; exact cz_even a hzero _ _ _)
      rw [mul_assoc, h1, mul_zero]
    · have h1 := two_even ((j : ℤ) + 1) (a (j + 1)) (by
        rw [hq]
        push_cast
        linear_combination ((q : ZMod 2) + 1) * h2) (hev (j + 1) (by omega))
      push_cast at h1
      rw [h1, zero_mul]

/-- a term of the second sum of (S2) at an odd argument, modulo 4 -/
theorem termB (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (r K m j : ℕ) :
    ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
        * ((c a (m - j) (K + 1) (2 * r + 1 + j) : ℤ) : ZMod 4)
      = if j = 0 then ((c a (m - j) (K + 1) (2 * r + 1 + j) : ℤ) : ZMod 4)
        else if Even j then ((a (j + 1) : ℤ) : ZMod 4) * ((c a (m - j) (K + 1) 1 : ℤ) : ZMod 4)
        else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [if_pos rfl]
    have e1 : a (0 + 1) = 1 := ha1
    rw [e1]
    simp
  · have hne0 : ¬ (j = 0) := by omega
    rw [if_neg hne0]
    rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
    · have hje : Even j := ⟨q, by omega⟩
      rw [if_pos hje]
      have hb := bridge_mul (a (j + 1)) (((j : ℤ) + 1) * c a (m - j) (K + 1) (2 * r + 1 + j))
        (c a (m - j) (K + 1) 1) (hev (j + 1) (by omega)) (by
          push_cast
          rw [show 2 * r + 1 + j = 2 * (r + q) + 1 by omega, cz_odd]
          have hc : ((j : ZMod 2) + 1) = 1 := by
            rw [hq]
            push_cast
            linear_combination (q : ZMod 2) * h2
          rw [hc, one_mul])
      push_cast at hb
      linear_combination hb
    · have hjo : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        exact ⟨q, hq⟩
      rw [if_neg hjo]
      have h1 := two_even ((j : ℤ) + 1) (c a (m - j) (K + 1) (2 * r + 1 + j)) (by
        rw [hq]
        push_cast
        linear_combination ((q : ZMod 2) + 1) * h2)
        (by rw [show 2 * r + 1 + j = 2 * (r + q + 1) by omega]; exact cz_even a hzero _ _ _)
      push_cast at h1
      rw [mul_right_comm, h1, zero_mul]

/-- the class 2 value with two pending pointers, modulo 4 -/
theorem class2 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1) (ha2 : a 2 = 3)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (m : ℕ) :
    ((c a (m + 1) (1 + 1) 2 : ℤ) : ZMod 4)
      = 2 * ((c a m 3 1 : ℤ) : ZMod 4)
        + (if 1 < m then 2 * ((c a (m - 1 - 1) 3 1 : ℤ) : ZMod 4) else 0)
        - ∑ j ∈ range m, (if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (m - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hT1 : ((2 : ℕ) : ZMod 4) * ((c a (m + 1) 1 2 : ℤ) : ZMod 4) = 0 := by
    have hb := bridge (c a (m + 1) 1 2) 0 (by
      have h := cz_even a hzero (m + 1) 0 1
      simpa using h)
    simpa using hb
  have hT2 : (2 : ZMod 4) * ((c a m (1 + 2) (2 + 1) : ℤ) : ZMod 4)
      = 2 * ((c a m 3 1 : ℤ) : ZMod 4) := bridge _ _ (cz_odd a m 3 1)
  have hSA : ∑ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
      = if 1 < m then 2 * ((c a (m - 1 - 1) 3 1 : ℤ) : ZMod 4) else 0 := by
    have hterm : ∀ j ∈ range m, ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
        = if j = 1 then 2 * ((c a (m - 1 - j) 3 1 : ℤ) : ZMod 4) else 0 := by
      intro j _
      have h : ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
            * ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
          = if j = 0 then ((c a (m - 1 - j) (1 + 2) (2 + 2 + j) : ℤ) : ZMod 4)
            else if j = 1 then 2 * ((c a (m - 1 - j) 3 1 : ℤ) : ZMod 4) else 0 :=
        termA a hzero ha1 ha2 hev 2 2 m j
      rw [h]
      by_cases hj0 : j = 0
      · subst hj0
        have hne : ¬ ((0 : ℕ) = 1) := by norm_num
        rw [if_pos rfl, if_neg hne]
        exact c4_class0 a hzero (m - 1 - 0) 2 1
      · rw [if_neg hj0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  have hSB : ∑ j ∈ range (m + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (m - j) (1 + 1) (2 + 1 + j) : ℤ) : ZMod 4)
      = ∑ j ∈ range m, (if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (m - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0)
        + ((c a m (1 + 1) (2 + 1) : ℤ) : ZMod 4) := by
    rw [Finset.sum_range_succ']
    have hrest : ∀ j ∈ range m, (((j + 1 : ℕ) : ZMod 4) + 1) * ((a (j + 1 + 1) : ℤ) : ZMod 4)
          * ((c a (m - (j + 1)) (1 + 1) (2 + 1 + (j + 1)) : ℤ) : ZMod 4)
        = if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (m - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0 := by
      intro j _
      have h := termB a hzero ha1 hev 1 1 m (j + 1)
      have hne : ¬ (j + 1 = 0) := by omega
      rw [if_neg hne] at h
      exact h
    have h0 : (((0 : ℕ) : ZMod 4) + 1) * ((a (0 + 1) : ℤ) : ZMod 4)
          * ((c a (m - 0) (1 + 1) (2 + 1 + 0) : ℤ) : ZMod 4)
        = ((c a m (1 + 1) (2 + 1) : ℤ) : ZMod 4) := by
      have h := termB a hzero ha1 hev 1 1 m 0
      rw [if_pos rfl] at h
      exact h
    rw [Finset.sum_congr rfl hrest, h0]
  rw [cz4_succ2, hSA, hSB, hT1, hT2]
  push_cast
  linear_combination (-((c a m (1 + 1) (2 + 1) : ℤ) : ZMod 4)) * h4

/-- the class 2 value, given the residues of the earlier odd terms -/
theorem class2_ih (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (ha2 : a 2 = 3) (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (p : ℕ)
    (ih : ∀ q < p, ((a (2 * q + 1 + 1 + 1) : ℤ) : ZMod 4) = 2 * ((c a (2 * q) 1 1 : ℤ) : ZMod 4)) :
    ((c a (2 * p + 1) (1 + 1) 2 : ℤ) : ZMod 4) = 2 * ((c a (2 * p) 3 1 : ℤ) : ZMod 4) := by
  rcases p with _ | p'
  · have h := class2 a hzero ha1 ha2 hev 0
    simpa using h
  · show ((c a (2 * p' + 1 + 1 + 1) (1 + 1) 2 : ℤ) : ZMod 4)
        = 2 * ((c a (2 * p' + 1 + 1) 3 1 : ℤ) : ZMod 4)
    have h := class2 a hzero ha1 ha2 hev (2 * p' + 1 + 1)
    have hlt : 1 < 2 * p' + 1 + 1 := by omega
    rw [if_pos hlt] at h
    have hS2 : (((∑ j ∈ range (2 * p' + 1),
          (if Even j then c a j 1 1 * c a (2 * p' - j) 2 1 else 0) : ℤ)) : ZMod 2)
        = ((c a (2 * p') 3 1 : ℤ) : ZMod 2) := by
      have hc : ((c a (2 * p') 3 1 : ℤ) : ZMod 2) = ∑ i ∈ range (2 * p' + 1),
          (if Even i then ((c a i 1 1 : ℤ) : ZMod 2) * ((c a (2 * p' - i) 2 1 : ℤ) : ZMod 2)
            else 0) := comp_mod2 a hzero (2 * p') 1
      rw [hc, Int.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    have hb : (2 : ZMod 4) * (((∑ j ∈ range (2 * p' + 1),
          (if Even j then c a j 1 1 * c a (2 * p' - j) 2 1 else 0) : ℤ)) : ZMod 4)
        = 2 * ((c a (2 * p' + 1 + 1 - 1 - 1) 3 1 : ℤ) : ZMod 4) := bridge _ _ hS2
    have hsum : ∑ j ∈ range (2 * p' + 1 + 1), (if Even (j + 1) then ((a (j + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p' + 1 + 1 - (j + 1)) 2 1 : ℤ) : ZMod 4) else 0)
        = 2 * ((c a (2 * p' + 1 + 1 - 1 - 1) 3 1 : ℤ) : ZMod 4) := by
      rw [Finset.sum_range_succ']
      have hno : ¬ Even (0 + 1) := by decide
      rw [if_neg hno, add_zero, ← hb, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
      · subst hq
        have hE1 : Even (2 * q) := ⟨q, by ring⟩
        have hE2 : Even (2 * q + 1 + 1) := ⟨q + 1, by ring⟩
        rw [if_pos hE2, if_pos hE1, ih q (by omega),
          show 2 * p' + 1 + 1 - (2 * q + 1 + 1) = 2 * p' - 2 * q by omega]
        push_cast
        ring
      · have hE1 : ¬ Even j := by
          rw [Nat.not_even_iff_odd]
          exact ⟨q, hq⟩
        have hE2 : ¬ Even (j + 1 + 1) := by
          rw [Nat.not_even_iff_odd]
          exact ⟨q + 1, by omega⟩
        rw [if_neg hE2, if_neg hE1]
        simp
    rw [h, hsum]
    ring

/-- the integer sum that appears in the main computation -/
def S1 (a : ℕ → ℤ) (p : ℕ) : ℤ :=
  ∑ i ∈ range (2 * p), (if Even i then c a i 1 1 * c a (2 * p - i) 1 1 else 0)

/-- for odd `n = 2p + 3`: `a_n ≡ 2 c(n-3, 1, 1) (mod 4)` -/
theorem main4 (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1) (ha2 : a 2 = 3)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) :
    ∀ p : ℕ, ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4) = 2 * ((c a (2 * p) 1 1 : ℤ) : ZMod 4) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hc01 : c a 0 1 1 = 1 := by
      rw [c_succ, c_zero]
      simp
    have hrow := cz4_succ2 a (2 * p + 1 + 1) 0 0
    rw [hzero (2 * p + 1 + 1 + 1) 0] at hrow
    have hSA : ∑ j ∈ range (2 * p + 1 + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (2 * p + 1 + 1 - 1 - j) (0 + 2) (0 + 2 + j) : ℤ) : ZMod 4)
        = 2 * ((c a (2 * p) 2 1 : ℤ) : ZMod 4) + ((c a (2 * p + 1) (1 + 1) 2 : ℤ) : ZMod 4) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
      · have hA1 := termA a hzero ha1 ha2 hev 1 1 (2 * p + 1 + 1) (0 + 1)
        have hne : ¬ (0 + 1 = 0) := by norm_num
        rw [if_neg hne, if_pos rfl] at hA1
        have hA0 := termA a hzero ha1 ha2 hev 1 1 (2 * p + 1 + 1) 0
        rw [if_pos rfl] at hA0
        exact congrArg₂ (fun x y => x + y) hA1 hA0
      · intro j _
        have hA := termA a hzero ha1 ha2 hev 1 1 (2 * p + 1 + 1) (j + 1 + 1)
        have hne0 : ¬ (j + 1 + 1 = 0) := by omega
        have hne1 : ¬ (j + 1 + 1 = 1) := by omega
        rw [if_neg hne0, if_neg hne1] at hA
        exact hA
    have hSB : ∑ j ∈ range (2 * p + 1 + 1 + 1), ((j : ZMod 4) + 1) * ((a (j + 1) : ℤ) : ZMod 4)
          * ((c a (2 * p + 1 + 1 - j) (0 + 1) (0 + 1 + j) : ℤ) : ZMod 4)
        = 2 * ((S1 a p : ℤ) : ZMod 4) + ((c a (2 * p + 1 + 1) (0 + 1) (0 + 1) : ℤ) : ZMod 4)
          + ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
      have hlast : (((2 * p + 1 + 1 : ℕ) : ZMod 4) + 1) * ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - (2 * p + 1 + 1)) (0 + 1) (0 + 1 + (2 * p + 1 + 1)) : ℤ) : ZMod 4)
          = ((a (2 * p + 1 + 1 + 1) : ℤ) : ZMod 4) := by
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) (2 * p + 1 + 1)
        have hne : ¬ (2 * p + 1 + 1 = 0) := by omega
        have hE : Even (2 * p + 1 + 1) := ⟨p + 1, by ring⟩
        rw [if_neg hne, if_pos hE] at h
        refine Eq.trans h ?_
        rw [Nat.sub_self, show (0 + 1 : ℕ) = 1 from rfl, hc01, Int.cast_one, mul_one]
      have h0 : (((0 : ℕ) : ZMod 4) + 1) * ((a (0 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - 0) (0 + 1) (0 + 1 + 0) : ℤ) : ZMod 4)
          = ((c a (2 * p + 1 + 1) (0 + 1) (0 + 1) : ℤ) : ZMod 4) := by
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) 0
        rw [if_pos rfl] at h
        exact h
      have h1 : (((0 + 1 : ℕ) : ZMod 4) + 1) * ((a (0 + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - (0 + 1)) (0 + 1) (0 + 1 + (0 + 1)) : ℤ) : ZMod 4) = 0 := by
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) (0 + 1)
        have hne : ¬ (0 + 1 = 0) := by norm_num
        have hno : ¬ Even (0 + 1) := by decide
        rw [if_neg hne, if_neg hno] at h
        exact h
      have hmid : ∑ j ∈ range (2 * p), (((j + 1 + 1 : ℕ) : ZMod 4) + 1)
            * ((a (j + 1 + 1 + 1) : ℤ) : ZMod 4)
            * ((c a (2 * p + 1 + 1 - (j + 1 + 1)) (0 + 1) (0 + 1 + (j + 1 + 1)) : ℤ) : ZMod 4)
          = 2 * ((S1 a p : ℤ) : ZMod 4) := by
        unfold S1
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have h := termB a hzero ha1 hev 0 0 (2 * p + 1 + 1) (j + 1 + 1)
        have hne : ¬ (j + 1 + 1 = 0) := by omega
        rw [if_neg hne] at h
        refine Eq.trans h ?_
        rcases Nat.even_or_odd' j with ⟨q, hq | hq⟩
        · subst hq
          have hE1 : Even (2 * q) := ⟨q, by ring⟩
          have hE2 : Even (2 * q + 1 + 1) := ⟨q + 1, by ring⟩
          rw [if_pos hE2, if_pos hE1, ih q (by omega),
            show 2 * p + 1 + 1 - (2 * q + 1 + 1) = 2 * p - 2 * q by omega,
            show (0 + 1 : ℕ) = 1 from rfl]
          push_cast
          ring
        · have hE1 : ¬ Even j := by
            rw [Nat.not_even_iff_odd]
            exact ⟨q, hq⟩
          have hE2 : ¬ Even (j + 1 + 1) := by
            rw [Nat.not_even_iff_odd]
            exact ⟨q + 1, by omega⟩
          rw [if_neg hE2, if_neg hE1]
          simp
      rw [hlast, h0, h1, hmid]
      ring
    rw [hSA, hSB] at hrow
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Int.cast_zero] at hrow
    have hC2 := class2_ih a hzero ha1 ha2 hev p ih
    have hb1 : (2 : ZMod 4) * ((c a (2 * p + 1 + 1) (0 + 2) (0 + 1) : ℤ) : ZMod 4)
        = 2 * (((c a (2 * p + 1 + 1) (0 + 1) (0 + 1) : ℤ) : ZMod 4)
            + ((c a (2 * p) 3 1 : ℤ) : ZMod 4)) := by
      have h := bridge (c a (2 * p + 1 + 1) (1 + 1) 1)
        (c a (2 * p + 1 + 1) 1 1 + c a (2 * p) (1 + 2) 1) (by
          rw [Int.cast_add]
          exact three_term a hzero ha1 hev (2 * p) 1)
      rw [Int.cast_add] at h
      exact h
    have hb2 : (2 : ZMod 4) * ((c a (2 * p) 2 1 : ℤ) : ZMod 4)
        = 2 * (((S1 a p : ℤ) : ZMod 4) + ((c a (2 * p) 1 1 : ℤ) : ZMod 4)) := by
      have hm2 : ((c a (2 * p) 2 1 : ℤ) : ZMod 2) = ((S1 a p + c a (2 * p) 1 1 : ℤ) : ZMod 2) := by
        have hc : ((c a (2 * p) 2 1 : ℤ) : ZMod 2) = ∑ i ∈ range (2 * p + 1),
            (if Even i then ((c a i 1 1 : ℤ) : ZMod 2) * ((c a (2 * p - i) 1 1 : ℤ) : ZMod 2)
              else 0) := comp_mod2 a hzero (2 * p) 0
        have hE : Even (2 * p) := ⟨p, by ring⟩
        rw [hc, Finset.sum_range_succ, if_pos hE, Nat.sub_self, hc01, Int.cast_add]
        unfold S1
        rw [Int.cast_sum, Int.cast_one, mul_one]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp
      have h := bridge _ _ hm2
      rw [Int.cast_add] at h
      exact h
    linear_combination hrow + hb1 + hb2 + hC2 + ((c a (2 * p) 3 1 : ℤ) : ZMod 4) * h4

theorem gamma_shift (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (M : ℕ) :
    ((c a (M + 1 + 1) 1 1 : ℤ) : ZMod 2) = ((c a M 2 1 : ℤ) : ZMod 2) := by
  have h := three_term a hzero ha1 hev M 0
  have hne : ¬ (M + 1 + 1 = 0) := by omega
  rw [c_zero, if_neg hne] at h
  simpa using h

theorem frob (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (M : ℕ) (hM : Even M) :
    ((c a (2 * M) 2 1 : ℤ) : ZMod 2) = ((c a M 1 1 : ℤ) : ZMod 2) := by
  have hc : ((c a (2 * M) 2 1 : ℤ) : ZMod 2) = ∑ i ∈ range (2 * M + 1),
      (if Even i then ((c a i 1 1 : ℤ) : ZMod 2) * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2)
        else 0) := comp_mod2 a hzero (2 * M) 0
  have hx : ∀ x : ZMod 2, x * x = x := by decide
  rw [hc, show 2 * M + 1 = M + (M + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have hrefl : ∑ i ∈ range M, (if Even (M + (i + 1)) then ((c a (M + (i + 1)) 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - (M + (i + 1))) 1 1 : ℤ) : ZMod 2) else 0)
      = ∑ i ∈ range M, (if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2) else 0) := by
    rw [← Finset.sum_range_reflect (fun i => if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2) else 0) M]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e1 : 2 * M - (M + (i + 1)) = M - 1 - i := by omega
    have e2 : 2 * M - (M - 1 - i) = M + (i + 1) := by omega
    rw [e1, e2]
    by_cases h : Even (M - 1 - i)
    · have h' : Even (M + (i + 1)) := by
        rcases h with ⟨t, ht⟩
        exact ⟨M - t, by omega⟩
      rw [if_pos h, if_pos h', mul_comm]
    · have h' : ¬ Even (M + (i + 1)) := by
        intro he
        apply h
        rcases he with ⟨t, ht⟩
        exact ⟨M - t, by omega⟩
      rw [if_neg h, if_neg h']
  rw [hrefl, Nat.add_zero, if_pos hM, show 2 * M - M = M by omega, hx]
  have h2 := CharTwo.add_self_eq_zero (∑ i ∈ range M, (if Even i then ((c a i 1 1 : ℤ) : ZMod 2)
          * ((c a (2 * M - i) 1 1 : ℤ) : ZMod 2) else 0))
  linear_combination h2

theorem gamma_pow (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (ha1 : a 1 = 1)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) :
    ∀ k : ℕ, ((c a (2 ^ (k + 1) - 2) 1 1 : ℤ) : ZMod 2) = 1 := by
  intro k
  induction k with
  | zero =>
    have hc01 : c a 0 1 1 = 1 := by
      rw [c_succ, c_zero]
      simp
    rw [show 2 ^ (0 + 1) - 2 = 0 by norm_num, hc01]
    simp
  | succ k ih =>
    have h1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ]
      ring
    have h1' : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1 + 1) - 2 = 2 * (2 ^ (k + 1) - 2) + 1 + 1 := by omega
    have hMe : Even (2 ^ (k + 1) - 2) := ⟨2 ^ k - 1, by omega⟩
    rw [e, gamma_shift a hzero ha1 hev, frob a hzero _ hMe, ih]

/-- the residue modulo 4 at `n = 2^(k+1) + 1`, in terms of the integer sequence -/
theorem residue4 (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ))
    (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0)
    (hev : ∀ j, 2 < j → ((a j : ℤ) : ZMod 2) = 0) (k : ℕ) :
    a (2 ^ (k + 1) + 1) % 4 = 2 := by
  have hzero := c_at_zero A hA0 a ha hrow
  have ha1 := a_one A hA0 a ha hrow
  have ha2 := a_two A hA0 a ha hrow
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm := main4 a hzero ha1 ha2 hev (2 ^ k - 1)
  have hg := gamma_pow a hzero ha1 hev k
  have e1 : 2 * (2 ^ k - 1) + 1 + 1 + 1 = 2 ^ (k + 1) + 1 := by omega
  have e2 : 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 2 := by omega
  rw [e1, e2] at hm
  have hb := bridge (c a (2 ^ (k + 1) - 2) 1 1) 1 (by rw [hg]; simp)
  rw [hb] at hm
  have h4 : ((a (2 ^ (k + 1) + 1) : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
    rw [hm]
    push_cast
    ring
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp h4
  push_cast at hd
  omega

/-- H4 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H4_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    (∀ j : ℕ, (PowerSeries.coeff j A).den = 1) →
    (∀ j : ℕ, 2 < j → (PowerSeries.coeff j A).num % 2 = 0) →
    ∀ k : ℕ, 1 ≤ k → (PowerSeries.coeff (2 ^ k + 1) A).num % 4 = 2 := by
  intro A hA hden hpar k hk
  obtain ⟨hA0, hrows⟩ := hA
  have ha : ∀ j, PowerSeries.coeff j A = (((PowerSeries.coeff j A).num : ℤ) : ℚ) :=
    fun j => (Rat.coe_int_num_of_den_eq_one (hden j)).symm
  have hrow : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (F A n) = 0 := fun n hn => hrows n hn
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact residue4 A hA0 (fun j => (PowerSeries.coeff j A).num) ha hrow (by
    intro j hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero (hpar j hj))) k'

end A319940

theorem OMA.solution : OMA.R_oeis_a319940_R1.H4 := by
  exact A319940.H4_holds
