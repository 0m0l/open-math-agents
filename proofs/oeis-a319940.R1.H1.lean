import OMAReductions.R_oeis_a319940_R1

-- Step oeis-a319940.R1.H1: hypothesis H1 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: induction on n. Replace A by its integer truncation below n (`trunc_setup`). An integer
-- recursion (`c`, `lemma1`) shows that n^2 * a_n is an integer (`den_dvd_sq`). The expansion of the
-- exponential and Legendre's bound on the p-adic valuation of d! show that the denominator of a_n is
-- coprime to n (`legendre_mem`, `den_coprime`). Together the denominator is 1.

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

/-! ### Integrality (H1) -/

/-- the coefficient of `x^u` in the row series depends only on the coefficients of `A` up to `u` -/
theorem F_congr (A B : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (hB0 : constantCoeff B = 0)
    (t : ℕ) (ht : 0 < t) :
    ∀ u, (∀ j, j ≤ u → coeff j A = coeff j B) → coeff u (F A t) = coeff u (F B t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu
      rw [coeff_zero_F A hA0, coeff_zero_F B hB0]
    · have hA := deriv_rec A hA0 t ht u
      have hB := deriv_rec B hB0 t ht u
      have hsum : ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A * t)
            * coeff (u - 1 - j) (F A t)
          = ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) B * t)
            * coeff (u - 1 - j) (F B t) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [h (j + 1) (by omega), ih (u - 1 - j) (by omega) (fun i hi => h i (by omega))]
      rw [hsum, ← hB] at hA
      have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
      exact mul_left_cancel₀ hu' hA

/-- rows below `n` give `c a m (k+1) 0 = 0` for `m < n` -/
theorem c_at_zero_lt (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = (a j : ℚ)) (n : ℕ)
    (hrow : ∀ u : ℕ, 0 < u → u < n → coeff u (F A u) = 0) :
    ∀ m, m < n → ∀ k, c a m (k + 1) 0 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmn k
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [c_succ]
      simp
    · have h := lemma1 A hA0 a ha m hm m 0 (k + 1) (by omega)
      rw [hrow m hm hmn, mul_zero, Finset.sum_range_succ] at h
      have hz : ∑ i ∈ range m, (c a i (k + 1) 0 : ℚ) * coeff (m - i) (F A m) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [ih i hi' (by omega) k]
        simp
      rw [hz, zero_add, Nat.sub_self, coeff_zero_F A hA0, mul_one] at h
      exact_mod_cast h

/-- replace `A` by its integer truncation below `n`: the rows below `n` still hold, and
`n * a_n` is the coefficient of `x^n` in the row series of the truncation -/
theorem trunc_setup (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → (coeff j A).den = 1) :
    ∃ (b : ℕ → ℤ) (B : PowerSeries ℚ), constantCoeff B = 0 ∧ (∀ j, coeff j B = (b j : ℚ)) ∧
      (∀ u : ℕ, 0 < u → u < n → coeff u (F B u) = 0) ∧
      (n : ℚ) * coeff n A = coeff n (F B n) := by
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ → ℤ, (∀ j, j < n → (b j : ℚ) = coeff j A) ∧ (∀ j, n ≤ j → b j = 0) := by
    refine ⟨fun j => if j < n then (coeff j A).num else 0, ?_, ?_⟩
    · intro j hj
      simp only [if_pos hj]
      exact Rat.coe_int_num_of_den_eq_one (ih j hj)
    · intro j hj
      have hnot : ¬ (j < n) := by omega
      simp only [if_neg hnot]
  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℚ, ∀ j, coeff j B = (b j : ℚ) :=
    ⟨PowerSeries.mk (fun j => (b j : ℚ)), fun j => coeff_mk _ _⟩
  have hagree : ∀ j, j < n → coeff j B = coeff j A := fun j hj => by rw [hB, hb1 j hj]
  have hB0 : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hagree 0 hn, coeff_zero_eq_constantCoeff_apply, hA0]
  have hBn : coeff n B = 0 := by
    rw [hB, hb2 n le_rfl]
    simp
  refine ⟨b, B, hB0, hB, ?_, ?_⟩
  · intro u hu hun
    rw [F_congr B A hB0 hA0 u hu u (fun j hj => hagree j (by omega))]
    exact hrow u hu
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hA := deriv_rec A hA0 (n' + 1) hn (n' + 1)
    have hBr := deriv_rec B hB0 (n' + 1) hn (n' + 1)
    rw [hrow (n' + 1) hn, mul_zero, Finset.sum_range_succ] at hA
    rw [Finset.sum_range_succ] at hBr
    have hsum : ∑ j ∈ range n', (((n' + 1 : ℕ) : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) A
            * ((n' + 1 : ℕ) : ℚ)) * coeff (n' + 1 - 1 - j) (F A (n' + 1))
        = ∑ j ∈ range n', (((n' + 1 : ℕ) : ℚ) ^ (j + 2) - ((j : ℚ) + 1) * coeff (j + 1) B
            * ((n' + 1 : ℕ) : ℚ)) * coeff (n' + 1 - 1 - j) (F B (n' + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hagree (j + 1) (by omega),
        F_congr A B hA0 hB0 (n' + 1) hn (n' + 1 - 1 - j) (fun i hi => (hagree i (by omega)).symm)]
    rw [hsum, show n' + 1 - 1 - n' = 0 by omega, coeff_zero_F A hA0] at hA
    rw [show n' + 1 - 1 - n' = 0 by omega, coeff_zero_F B hB0, hBn] at hBr
    have hn0 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn0
    push_cast at hA hBr ⊢
    linear_combination hA - hBr

theorem den_dvd_of_mul_int (q : ℚ) (m : ℕ) (z : ℤ) (h : q * m = z) : q.den ∣ m := by
  have h1 : (q.num : ℚ) * m = z * q.den := by
    rw [← Rat.mul_den_eq_num q]
    linear_combination (q.den : ℚ) * h
  have h2 : q.num * (m : ℤ) = z * (q.den : ℤ) := by exact_mod_cast h1
  have h3 : (q.den : ℤ) ∣ (m : ℤ) * q.num := ⟨z, by rw [mul_comm, h2]; ring⟩
  have hc : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact q.reduced
  exact Int.natCast_dvd_natCast.mp (hc.dvd_of_dvd_mul_right h3)

/-- the easy half: `n^2 a_n` is an integer -/
theorem den_dvd_sq (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → (coeff j A).den = 1) : (coeff n A).den ∣ n ^ 2 := by
  obtain ⟨b, B, hB0, hB, hBrow, hrel⟩ := trunc_setup A hA0 hrow n hn ih
  have hz := c_at_zero_lt B hB0 b hB n hBrow
  have h := lemma1 B hB0 b hB n hn n 0 1 (by omega)
  rw [Finset.sum_range_succ] at h
  have hs : ∑ i ∈ range n, (c b i 1 0 : ℚ) * coeff (n - i) (F B n) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hzi : c b i 1 0 = 0 := hz i (Finset.mem_range.mp hi) 0
    rw [hzi]
    simp
  rw [hs, zero_add, Nat.sub_self, coeff_zero_F B hB0, mul_one, pow_one, ← hrel] at h
  refine den_dvd_of_mul_int (coeff n A) (n ^ 2) (c b n 1 0) ?_
  push_cast
  linear_combination -h

/-- rationals whose denominator is coprime to `n` -/
def Rn (n : ℕ) : Subring ℚ where
  carrier := {q | Nat.Coprime q.den n}
  mul_mem' := by
    intro x y hx hy
    exact Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd x y) (Nat.coprime_mul_iff_left.mpr ⟨hx, hy⟩)
  one_mem' := by
    show Nat.Coprime (1 : ℚ).den n
    simp
  add_mem' := by
    intro x y hx hy
    exact Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd x y) (Nat.coprime_mul_iff_left.mpr ⟨hx, hy⟩)
  zero_mem' := by
    show Nat.Coprime (0 : ℚ).den n
    simp
  neg_mem' := by
    intro x hx
    show Nat.Coprime (-x).den n
    rw [Rat.neg_den]
    exact hx

/-- Legendre: `n^(d-1) / d!` has denominator coprime to `n` -/
theorem legendre_mem (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)) ∈ Rn n := by
  show Nat.Coprime (((n : ℚ) ^ (d - 1) / (d.factorial : ℚ))).den n
  apply Nat.coprime_of_dvd
  intro p hp hpd hpn
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hf0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hval : 0 ≤ padicValRat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)) := by
    rw [padicValRat.div (pow_ne_zero _ hn0) hf0, padicValRat.pow, padicValRat.of_nat,
      padicValRat.of_nat]
    have h1 : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn.ne' hpn
    have h2 : padicValNat p d.factorial < d := padicValNat_factorial_lt_of_ne_zero p hd.ne'
    have h3 : padicValNat p d.factorial ≤ (d - 1) * padicValNat p n := by
      calc padicValNat p d.factorial ≤ d - 1 := by omega
        _ ≤ (d - 1) * padicValNat p n := Nat.le_mul_of_pos_right _ h1
    have h3' : (padicValNat p d.factorial : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * (padicValNat p n : ℤ) := by
      exact_mod_cast h3
    linarith
  have hneg : padicValRat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)) < 0 := by
    rw [padicValRat_def]
    have hden : 1 ≤ padicValNat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).den :=
      one_le_padicValNat_of_dvd (Rat.den_nz _) hpd
    have hnum : padicValInt p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).num = 0 := by
      apply padicValInt.eq_zero_of_not_dvd
      intro hdiv
      have h1 : p ∣ ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).num.natAbs := Int.natCast_dvd.mp hdiv
      have h2 := Nat.dvd_gcd h1 hpd
      rw [show Nat.gcd ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).num.natAbs
          ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).den = 1 from Rat.reduced _] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    rw [hnum, Nat.cast_zero]
    have hden' : (1 : ℤ) ≤ (padicValNat p ((n : ℚ) ^ (d - 1) / (d.factorial : ℚ)).den : ℤ) := by
      exact_mod_cast hden
    linarith
  linarith

/-- a series that is `1` modulo `n`, over the rationals with denominator coprime to `n` -/
def ModOne (n : ℕ) (φ : PowerSeries ℚ) : Prop :=
  coeff 0 φ = 1 ∧ ∀ u, 0 < u → coeff u φ / (n : ℚ) ∈ Rn n

theorem ModOne.coeff_mem {n : ℕ} (hn : 0 < n) {φ : PowerSeries ℚ} (h : ModOne n φ) (u : ℕ) :
    coeff u φ ∈ Rn n := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    rw [h.1]
    exact Subring.one_mem _
  · have h1 := (Rn n).mul_mem (natCast_mem (Rn n) n) (h.2 u hu)
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : (n : ℚ) * (coeff u φ / (n : ℚ)) = coeff u φ := by field_simp
    rw [h2] at h1
    exact h1

theorem ModOne.mul {n : ℕ} (hn : 0 < n) {φ ψ : PowerSeries ℚ} (h1 : ModOne n φ)
    (h2 : ModOne n ψ) : ModOne n (φ * ψ) := by
  constructor
  · have e1 := h1.1
    have e2 := h2.1
    rw [coeff_zero_eq_constantCoeff_apply] at e1 e2 ⊢
    rw [map_mul, e1, e2, mul_one]
  · intro u hu
    rw [coeff_mul, Finset.sum_div]
    refine (Rn n).sum_mem ?_
    intro p hp
    have hp' : p.1 + p.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, h1.1, one_mul]
      exact h2.2 p.2 (by omega)
    · have ha := h1.2 p.1 h0
      have hb := h2.coeff_mem hn p.2
      have hre : coeff p.1 φ * coeff p.2 ψ / (n : ℚ) = (coeff p.1 φ / (n : ℚ)) * coeff p.2 ψ := by
        ring
      rw [hre]
      exact (Rn n).mul_mem ha hb

theorem ModOne.one (n : ℕ) : ModOne n (1 : PowerSeries ℚ) := by
  constructor
  · simp
  · intro u hu
    rw [coeff_one, if_neg hu.ne', zero_div]
    exact Subring.zero_mem _

theorem ModOne.pow {n : ℕ} (hn : 0 < n) {φ : PowerSeries ℚ} (h : ModOne n φ) (k : ℕ) :
    ModOne n (φ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ModOne.one n
  | succ k ih =>
    rw [pow_succ]
    exact ModOne.mul hn ih h

theorem ModOne.geom (n : ℕ) (hn : 0 < n) : ModOne n (PowerSeries.mk (fun j => (n : ℚ) ^ j)) := by
  constructor
  · simp
  · intro u hu
    rw [coeff_mk]
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hre : (n : ℚ) ^ (v + 1) / (n : ℚ) = ((n ^ v : ℕ) : ℚ) := by
      push_cast
      field_simp
      ring
    rw [hre]
    exact natCast_mem (Rn n) _

theorem inv_pow_eq (n : ℕ) :
    (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n)⁻¹ = (PowerSeries.mk (fun j => (n : ℚ) ^ j)) ^ n := by
  have hP : constantCoeff ((1 : PowerSeries ℚ) - C (n : ℚ) * X) ≠ 0 := by simp
  have hPn : constantCoeff (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n) ≠ 0 := by simp
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hPn, ← inv_one_sub, ← mul_pow,
    PowerSeries.inv_mul_cancel _ hP, one_pow]

theorem ModOne.expsubst (n : ℕ) (hn : 0 < n) (B : PowerSeries ℚ) (hB0 : constantCoeff B = 0)
    (b : ℕ → ℤ) (hB : ∀ j, coeff j B = (b j : ℚ)) :
    ModOne n ((exp ℚ).subst (C (-(n : ℚ)) * B)) := by
  have hg : HasSubst (C (-(n : ℚ)) * B) := HasSubst.of_constantCoeff_zero' (by simp [hB0])
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hBpow : ∀ d u, coeff u (B ^ d) ∈ Rn n := by
    intro d
    induction d with
    | zero =>
      intro u
      rw [pow_zero, coeff_one]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    | succ d ihd =>
      intro u
      rw [pow_succ, coeff_mul]
      refine (Rn n).sum_mem ?_
      intro p _
      rw [hB]
      exact (Rn n).mul_mem (ihd p.1) (intCast_mem (Rn n) _)
  constructor
  · rw [coeff_subst' hg, finsum_eq_single _ 0]
    · simp
    · intro d hd
      simp [hB0, zero_pow hd]
  · intro u hu
    have hterm : ∀ d, coeff d (exp ℚ) • coeff u ((C (-(n : ℚ)) * B) ^ d)
        = (1 / (d.factorial : ℚ)) * ((-(n : ℚ)) ^ d * coeff u (B ^ d)) := by
      intro d
      rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul, smul_eq_mul]
      simp
    have hsupp : (Function.support fun d => coeff d (exp ℚ) • coeff u ((C (-(n : ℚ)) * B) ^ d))
        ⊆ ↑(range (u + 1)) := by
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      apply hd
      have hX : (X : PowerSeries ℚ) ^ d ∣ (C (-(n : ℚ)) * B) ^ d :=
        pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hB0])) d
      rw [(X_pow_dvd_iff.mp hX) u (by omega), smul_zero]
    rw [coeff_subst' hg, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_div]
    refine (Rn n).sum_mem ?_
    intro d _
    rw [hterm d]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have h0 : (1 / ((0 : ℕ).factorial : ℚ)) * ((-(n : ℚ)) ^ 0 * coeff u (B ^ 0)) / (n : ℚ) = 0 := by
        rw [pow_zero, pow_zero, coeff_one, if_neg hu.ne']
        simp
      rw [h0]
      exact Subring.zero_mem _
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have hL := legendre_mem n (e + 1) hn (by omega)
      have hf0 : ((e + 1).factorial : ℚ) ≠ 0 := by positivity
      have hrew : (1 / ((e + 1).factorial : ℚ)) * ((-(n : ℚ)) ^ (e + 1) * coeff u (B ^ (e + 1)))
            / (n : ℚ)
          = (-1) ^ (e + 1) * ((n : ℚ) ^ (e + 1 - 1) / ((e + 1).factorial : ℚ))
            * coeff u (B ^ (e + 1)) := by
        rw [Nat.add_sub_cancel]
        field_simp
        ring
      rw [hrew]
      exact (Rn n).mul_mem ((Rn n).mul_mem
        ((Rn n).pow_mem ((Rn n).neg_mem (Subring.one_mem _)) _) hL) (hBpow _ _)

/-- the hard half: the denominator of `a_n` is coprime to `n` -/
theorem den_coprime (A : PowerSeries ℚ) (hA0 : constantCoeff A = 0)
    (hrow : ∀ u : ℕ, 0 < u → coeff u (F A u) = 0) (n : ℕ) (hn : 0 < n)
    (ih : ∀ j, j < n → (coeff j A).den = 1) : Nat.Coprime (coeff n A).den n := by
  obtain ⟨b, B, hB0, hB, hBrow, hrel⟩ := trunc_setup A hA0 hrow n hn ih
  have hE := ModOne.expsubst n hn B hB0 b hB
  have hW : ModOne n (((1 : PowerSeries ℚ) - C (n : ℚ) * X) ^ n)⁻¹ := by
    rw [inv_pow_eq]
    exact ModOne.pow hn (ModOne.geom n hn) n
  have hF : ModOne n (F B n) := ModOne.mul hn hE hW
  have h := hF.2 n hn
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : coeff n (F B n) / (n : ℚ) = coeff n A := by
    rw [← hrel]
    field_simp
  rw [heq] at h
  exact h

/-- H1 of the reduction `oeis-a319940.R1`, as stated on the board -/
theorem H1_holds : ∀ A : PowerSeries ℚ, OMA.S_oeis_a319940.IsSol A →
    ∀ n : ℕ, (PowerSeries.coeff n A).den = 1 := by
  intro A hA n
  obtain ⟨hA0, hrows⟩ := hA
  have hrow : ∀ u : ℕ, 0 < u → PowerSeries.coeff u (F A u) = 0 := fun u hu => hrows u hu
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [coeff_zero_eq_constantCoeff_apply, hA0]
      rfl
    · have h1 := den_dvd_sq A hA0 hrow n hn ih
      have h2 := den_coprime A hA0 hrow n hn ih
      exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 h2) h1

end A319940

theorem OMA.solution : OMA.R_oeis_a319940_R1.H1 := by
  exact A319940.H1_holds
