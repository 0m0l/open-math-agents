import OMAReductions.R_oeis_a128318_R1

/-!
# Interior convolution of the nested series A128318

The interior convolution is negligible without an assumed asymptotic for the
coefficients. At cutoff L at most half the total index, the interior
convolution divided by the full coefficient is at most 4/(L-1) at depth one.
The proof first bounds how fast each coefficient grows with depth, then applies
that bound to the tail of the series in its quadratic recurrence.

The stabilization and functional equation of the shifted series
below come from @tarnhold's OMA reduction of @max-otc's statement of
Kotešovec's conjecture.
-/

-- Credit: @vincentkoc

namespace NestedConvolution
open PowerSeries

private lemma coeff_zero_trunc (m k : ℕ) :
    coeff 0 (OMA.S_oeis_a128318.trunc m k) = 1 := by
  cases m with
  | zero => simp [OMA.S_oeis_a128318.trunc]
  | succ m =>
    rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_pos rfl]
    have hz : coeff 0 (C (k + 1) * X * (OMA.S_oeis_a128318.trunc m (k + 1)) ^ 2) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]
    rw [hz, add_zero]

private lemma coeff_succ_trunc_succ (d m k : ℕ) :
    coeff (d + 1) (OMA.S_oeis_a128318.trunc (m + 1) k) =
      (k + 1) * ∑ j ∈ Finset.range (d + 1),
        coeff j (OMA.S_oeis_a128318.trunc m (k + 1)) *
          coeff (d - j) (OMA.S_oeis_a128318.trunc m (k + 1)) := by
  rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_neg (by omega), zero_add]
  have hmul : C (k + 1) * X * (OMA.S_oeis_a128318.trunc m (k + 1)) ^ 2 =
      X * (C (k + 1) * (OMA.S_oeis_a128318.trunc m (k + 1) *
        OMA.S_oeis_a128318.trunc m (k + 1))) := by
    ring
  rw [hmul, coeff_succ_X_mul, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (OMA.S_oeis_a128318.trunc m (k + 1)) *
        coeff b (OMA.S_oeis_a128318.trunc m (k + 1))) d]

private lemma coeff_trunc_stabilize (d : ℕ) :
    ∀ (m₁ m₂ k : ℕ), d < m₁ → d < m₂ →
      coeff d (OMA.S_oeis_a128318.trunc m₁ k) =
        coeff d (OMA.S_oeis_a128318.trunc m₂ k) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | d
    · intro m₁ m₂ k _ _
      rw [coeff_zero_trunc, coeff_zero_trunc]
    · intro m₁ m₂ k hm₁ hm₂
      rcases m₁ with _ | m₁
      · omega
      rcases m₂ with _ | m₂
      · omega
      rw [coeff_succ_trunc_succ, coeff_succ_trunc_succ]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j (by omega) m₁ m₂ (k + 1) (by omega) (by omega),
        ih (d - j) (by omega) m₁ m₂ (k + 1) (by omega) (by omega)]

private noncomputable def B (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun d => coeff d (OMA.S_oeis_a128318.trunc (d + 1) k)

private lemma coeff_B_eq_trunc (d m k : ℕ) (hdm : d < m) :
    coeff d (B k) = coeff d (OMA.S_oeis_a128318.trunc m k) := by
  rw [B, coeff_mk]
  exact coeff_trunc_stabilize d (d + 1) m k (by omega) hdm

private lemma coeff_zero_B (k : ℕ) : coeff 0 (B k) = 1 := by
  rw [coeff_B_eq_trunc 0 1 k (by omega), coeff_zero_trunc]

private lemma coeff_succ_B (d k : ℕ) :
    coeff (d + 1) (B k) =
      (k + 1) * ∑ j ∈ Finset.range (d + 1),
        coeff j (B (k + 1)) * coeff (d - j) (B (k + 1)) := by
  rw [coeff_B_eq_trunc (d + 1) (d + 2) k (by omega), coeff_succ_trunc_succ]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← coeff_B_eq_trunc j (d + 1) (k + 1) (by omega),
    ← coeff_B_eq_trunc (d - j) (d + 1) (k + 1) (by omega)]

private lemma B_functional_eq (k : ℕ) :
    B k = 1 + C (k + 1) * X * (B (k + 1)) ^ 2 := by
  ext d
  cases d with
  | zero =>
    rw [coeff_zero_B, map_add, coeff_one, if_pos rfl]
    have hz : coeff 0 (C (k + 1) * X * (B (k + 1)) ^ 2) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]
    rw [hz, add_zero]
  | succ d =>
    rw [coeff_succ_B, map_add, coeff_one, if_neg (by omega), zero_add]
    have hmul : C (k + 1) * X * (B (k + 1)) ^ 2 =
        X * (C (k + 1) * (B (k + 1) * B (k + 1))) := by
      ring
    rw [hmul, coeff_succ_X_mul, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a (B (k + 1)) * coeff b (B (k + 1))) d]


private theorem shifted_term {a i j u v U V : ℕ} (ha : 0 < a)
    (h₁ : (i + a) * u ≤ a * U) (h₂ : (j + a) * v ≤ a * V) :
    (i + j + a) * (u * v) ≤ a * (U * V) := by
  refine Nat.le_of_mul_le_mul_left (c := a) ?_ ha
  calc
    a * ((i + j + a) * (u * v)) ≤ ((i + a) * u) * ((j + a) * v) := by
      nlinarith only [Nat.zero_le (i*j*u*v)]
    _ ≤ (a * U) * (a * V) := Nat.mul_le_mul h₁ h₂
    _ = a * (a * (U * V)) := by ring

private theorem shift_bound (n k : ℕ) :
    (n + k + 1) * coeff n (B k) ≤ (k + 1) * coeff n (B (k + 1)) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simp only [zero_add, coeff_zero_B, mul_one, le_refl]
    | succ d =>
      rw [coeff_succ_B d k, coeff_succ_B d (k + 1), Nat.mul_left_comm]
      apply Nat.mul_le_mul_left
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have ei : i + (k + 1) + 1 = i + (k + 1 + 1) := by omega
      have ej : (d-i) + (k+1) + 1 = (d-i) + (k+1+1) := by omega
      have h₁ := ih i (by omega) (k + 1)
      have h₂ := ih (d-i) (by omega) (k + 1)
      rw [ei] at h₁
      rw [ej] at h₂
      have e : d + 1 + k + 1 = i + (d-i) + (k+1+1) := by omega
      rw [e]
      exact shifted_term (by omega) h₁ h₂

private noncomputable def E (k : ℕ) : PowerSeries ℕ := C (k+1) * X * B (k+1)^2

private theorem B_split (k : ℕ) : B k = 1 + E k := B_functional_eq k

private noncomputable def tail (L k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun i => if L ≤ i then coeff i (B k) else 0

private theorem tail_le (L k i : ℕ) : coeff i (tail L k) ≤ coeff i (B k) := by
  rw [tail, coeff_mk]
  split <;> omega

private theorem tail_shift (L k i : ℕ) :
    (k+1+L) * coeff i (tail L k) ≤ (k+1) * coeff i (tail L (k+1)) := by
  simp only [tail, coeff_mk]
  by_cases h : L ≤ i
  · simp only [if_pos h]
    exact le_trans (Nat.mul_le_mul_right _ (show k+1+L ≤ i+k+1 by omega)) (shift_bound i k)
  · simp [h]

private theorem coeff_mul_bound {A F G : PowerSeries ℕ} {a b n : ℕ}
    (h : ∀ i ≤ n, a * coeff i F ≤ b * coeff i G) :
    a * coeff n (A * F) ≤ b * coeff n (A * G) := by
  simp only [coeff_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij hij
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left (coeff ij.1 A) (h ij.2 (by omega))

private theorem E_mul_succ (n k : ℕ) (F : PowerSeries ℕ) :
    coeff (n+1) (E k * F) = (k+1) * coeff n (B (k+1) * (B (k+1) * F)) := by
  have he : E k * F = X * (C (k+1) * (B (k+1) * (B (k+1) * F))) := by
    unfold E
    ring
  rw [he, coeff_succ_X_mul, coeff_C_mul]

private theorem B_succ_prod (n k : ℕ) :
    coeff (n+1) (B k) = (k+1) * coeff n (B (k+1) * B (k+1)) := by
  have h := E_mul_succ n k 1
  rw [B_split k, map_add, coeff_one, if_neg (by omega), zero_add]
  simpa only [mul_one] using h

private theorem tail_convolution (n L k : ℕ) (hL : 1 ≤ L) :
    (L-1) * coeff n (E k * tail L k) ≤ (k+1) * coeff n (B k) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero =>
      have h0 : coeff 0 (E k * tail L k) = 0 := by
        simp only [E, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, mul_zero, zero_mul]
      rw [h0, mul_zero]
      exact Nat.zero_le _
    | succ d =>
      let U := B (k+1)
      let T := tail L k
      let V := tail L (k+1)
      have hx (i : ℕ) (hi : i ≤ d) :
          (L-1) * coeff i (U * V) ≤ (k+1+L) * coeff i U := by
        have hr : coeff i (U * V) = coeff i V + coeff i (E (k+1) * V) := by
          change coeff i (B (k+1) * V) = _
          rw [B_split (k+1), add_mul, one_mul, map_add]
        have h₁ := Nat.mul_le_mul_left (L-1) (tail_le L (k+1) i)
        have h₂ := ih i (by omega) (k+1)
        rw [hr, Nat.mul_add]
        change (L-1) * coeff i V + (L-1) * coeff i (E (k+1) * V) ≤ _
        calc
          _ ≤ (L-1) * coeff i U + (k+1+1) * coeff i U := Nat.add_le_add h₁ h₂
          _ = (k+1+L) * coeff i U := by rw [← Nat.add_mul]; congr 1; omega
      have hbig := coeff_mul_bound (A := U) hx
      have hshift : (k+1+L) * coeff d (U * (U * T)) ≤ (k+1) * coeff d (U * (U * V)) := by
        rw [← mul_assoc, ← mul_assoc]
        exact coeff_mul_bound (fun i _ => tail_shift L k i)
      rw [E_mul_succ, B_succ_prod, Nat.mul_left_comm]
      apply Nat.mul_le_mul_left
      change (L-1) * coeff d (U * (U * T)) ≤ (k+1) * coeff d (U * U)
      refine Nat.le_of_mul_le_mul_left (c := k+1+L) ?_ (by omega)
      calc
        (k+1+L) * ((L-1) * coeff d (U * (U * T))) =
            (L-1) * ((k+1+L) * coeff d (U * (U * T))) := Nat.mul_left_comm ..
        _ ≤ (L-1) * ((k+1) * coeff d (U * (U * V))) := Nat.mul_le_mul_left _ hshift
        _ = (k+1) * ((L-1) * coeff d (U * (U * V))) := Nat.mul_left_comm ..
        _ ≤ (k+1) * ((k+1+L) * coeff d (U * U)) := Nat.mul_le_mul_left _ hbig
        _ = (k+1+L) * ((k+1) * coeff d (U * U)) := Nat.mul_left_comm ..

private theorem coeff_E_le (i k : ℕ) : coeff i (E k) ≤ coeff i (B k) := by
  rw [B_split k, map_add]
  omega

private theorem coeff_E_pos_index (i k : ℕ) (hi : 0 < i) : coeff i (E k) = coeff i (B k) := by
  rw [B_split k, map_add, coeff_one, if_neg (by omega), zero_add]

private theorem interior_le_twice (n L k : ℕ) (hn : 2 * L ≤ n) :
    coeff n (E k * E k) ≤ 2 * coeff n (E k * tail L k) := by
  have h : coeff n (E k * E k) ≤ coeff n (E k * tail L k + tail L k * E k) := by
    rw [map_add, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h : L ≤ p.2
    · have he : coeff p.2 (E k) ≤ coeff p.2 (tail L k) := by
        simpa only [tail, coeff_mk, if_pos h] using coeff_E_le p.2 k
      exact le_trans (Nat.mul_le_mul_left _ he) (Nat.le_add_right _ _)
    · have h' : L ≤ p.1 := by omega
      have he : coeff p.1 (E k) ≤ coeff p.1 (tail L k) := by
        simpa only [tail, coeff_mk, if_pos h'] using coeff_E_le p.1 k
      exact le_trans (Nat.mul_le_mul_right _ he) (Nat.le_add_left _ _)
  simpa only [mul_comm (tail L k) (E k), map_add, two_mul] using h

private noncomputable def interior (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (n-1), coeff j (B k) * coeff (n-j) (B k)

private theorem interior_le_coeff (n k : ℕ) :
    interior n k ≤ coeff n (E k * E k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (E k) * coeff j (E k)) n]
  unfold interior
  calc
    _ = ∑ j ∈ Finset.Icc 1 (n-1), coeff j (E k) * coeff (n-j) (E k) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
      rw [coeff_E_pos_index j k (by omega), coeff_E_pos_index (n-j) k (by omega)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj =>
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)) (by intros; exact Nat.zero_le _)

private theorem interior_bound (n L k : ℕ) (hL : 1 ≤ L) (hn : 2*L ≤ n) :
    (L-1) * interior n k ≤ (2*(k+1)) * coeff n (B k) := by
  have h := le_trans (interior_le_coeff n k) (interior_le_twice n L k hn)
  calc
    _ ≤ (L-1) * (2 * coeff n (E k * tail L k)) := Nat.mul_le_mul_left _ h
    _ = 2 * ((L-1) * coeff n (E k * tail L k)) := Nat.mul_left_comm ..
    _ ≤ 2 * ((k+1) * coeff n (B k)) := Nat.mul_le_mul_left _ (tail_convolution n L k hL)
    _ = _ := (Nat.mul_assoc ..).symm

end NestedConvolution

private theorem NestedConvolution.interior_limit :
    Filter.Tendsto (fun n : ℕ => (NestedConvolution.interior n 1 : ℝ) /
    ((PowerSeries.coeff n (NestedConvolution.B 1) : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (4 / ε)
  refine ⟨2 * (R+1), ?_⟩
  intro n hn
  let u := NestedConvolution.interior n 1
  let v := PowerSeries.coeff n (NestedConvolution.B 1)
  have h₀ := NestedConvolution.interior_bound n (R+1) 1 (by omega) hn
  have h : R * u ≤ 4 * v := by simpa [u, v] using h₀
  change dist ((u : ℝ) / v) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hz : v = 0
  · simpa [hz] using hε
  have hv : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hh : (R : ℝ) * (u : ℝ) ≤ 4 * (v : ℝ) := by exact_mod_cast h
  have he : (4 : ℝ) < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR
  apply (div_lt_iff₀ hv).2
  by_contra! hneg
  have hh' := mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (α := ℝ) R)
  have hh'' := mul_lt_mul_of_pos_right he hv
  nlinarith only [hh, hh', hh'']

theorem OMA.solution : OMA.R_oeis_a128318_R1.H1 := by
  simpa only [OMA.R_oeis_a128318_R1.H1, NestedConvolution.interior,
    NestedConvolution.B, PowerSeries.coeff_mk] using NestedConvolution.interior_limit
