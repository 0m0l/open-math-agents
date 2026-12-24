import OMAReductions.R_oeis_a003273_R1

-- Step oeis-a003273.R1.H1: hypothesis H1 of reduction oeis-a003273.R1
-- Credit: @Qwert-ly

namespace OMA.P_oeis_a003273_R1_H1

open OMA.S_oeis_a003273
open scoped PowerSeries.WithPiTopology BigOperators

private abbrev PS := PowerSeries ℤ
private noncomputable abbrev PX : PS := PowerSeries.X
private abbrev anti (n : ℕ) : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n

private lemma mem_anti {n : ℕ} {p : ℕ × ℕ} : p ∈ anti n ↔ p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

/-! ### Part 1: Congruence of power series up to degree d -/

private def EqLe (d : ℕ) (f g : PS) : Prop :=
  ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g

private lemma eqLe_refl (d : ℕ) (f : PS) : EqLe d f f := fun _ _ => rfl

private lemma eqLe_symm {d : ℕ} {f g : PS} (h : EqLe d f g) : EqLe d g f :=
  fun m hm => (h m hm).symm

private lemma eqLe_trans {d : ℕ} {f g h : PS} (h1 : EqLe d f g) (h2 : EqLe d g h) :
    EqLe d f h :=
  fun m hm => (h1 m hm).trans (h2 m hm)

private lemma eqLe_mono {d₁ d₂ : ℕ} {f g : PS} (hd : d₁ ≤ d₂) (h : EqLe d₂ f g) :
    EqLe d₁ f g :=
  fun m hm => h m (le_trans hm hd)

private lemma eqLe_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f g : ι → PS)
    (h : ∀ i ∈ s, EqLe d (f i) (g i)) :
    EqLe d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m hm
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi m hm)

private lemma eqLe_mul {d : ℕ} {f₁ f₂ g₁ g₂ : PS}
    (hf : EqLe d f₁ f₂) (hg : EqLe d g₁ g₂) : EqLe d (f₁ * g₁) (f₂ * g₂) := by
  intro m hm
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = m := mem_anti.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma eqLe_prod {ι : Type*} (s : Finset ι) (d : ℕ) (f g : ι → PS)
    (h : ∀ i ∈ s, EqLe d (f i) (g i)) :
    EqLe d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact eqLe_refl d 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqLe_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eqLe_one_add_X_pow (d e : ℕ) (c : ℤ) (he : d < e) :
    EqLe d (1 + PowerSeries.C c * PX ^ e) 1 := by
  intro m hm
  rw [map_add, PowerSeries.coeff_C_mul_X_pow]
  have hne : m ≠ e := by omega
  simp [hne]

private lemma eqLe_one_sub_X_pow (d e : ℕ) (he : d < e) :
    EqLe d (1 - PX ^ e) 1 := by
  have h : (1 : PS) - PX ^ e = 1 + PowerSeries.C (-1 : ℤ) * PX ^ e := by
    simp [sub_eq_add_neg]
  rw [h]
  exact eqLe_one_add_X_pow d e (-1) he

private lemma eqLe_one_add_X_pow_one (d e : ℕ) (he : d < e) :
    EqLe d (1 + PX ^ e) 1 := by
  have h : (1 : PS) + PX ^ e = 1 + PowerSeries.C (1 : ℤ) * PX ^ e := by simp
  rw [h]
  exact eqLe_one_add_X_pow d e 1 he

private lemma eqLe_prod_one_eq_one {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → PS)
    (h : ∀ i ∈ s, EqLe d (f i) 1) : EqLe d (∏ i ∈ s, f i) 1 := by
  simpa using eqLe_prod s d f (fun _ => 1) h

private lemma eqLe_mul_X_pow {d k : ℕ} {f g : PS} (h : EqLe (d - k) f g) :
    EqLe d (PX ^ k * f) (PX ^ k * g) := by
  intro m hm
  rw [mul_comm (PX ^ k) f, mul_comm (PX ^ k) g,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
  split_ifs with hkm
  · exact h (m - k) (by omega)
  · rfl

private lemma eqLe_mul_left_cancel {d : ℕ} {u f g : PS}
    (hu : PowerSeries.constantCoeff u = 1) (h : EqLe d (u * f) (u * g)) :
    EqLe d f g := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hmul := h m hm
    simp only [PowerSeries.coeff_mul] at hmul
    have hmem : (0, m) ∈ anti m := mem_anti.mpr (zero_add m)
    change ∑ p ∈ anti m, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 f =
      ∑ p ∈ anti m, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 g at hmul
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hmul
    have hsum : ∑ p ∈ (anti m).erase (0, m),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 f =
      ∑ p ∈ (anti m).erase (0, m),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 g := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (0, m) := (Finset.mem_erase.mp hp).1
      have hsum_eq : p.1 + p.2 = m := mem_anti.mp (Finset.mem_erase.mp hp).2
      have hp2 : p.2 < m := by
        by_contra hge
        have hp2eq : p.2 = m := by omega
        have hp1eq : p.1 = 0 := by omega
        exact hne (Prod.ext hp1eq hp2eq)
      rw [ih p.2 hp2 (le_trans (le_of_lt hp2) hm)]
    rw [hsum] at hmul
    have h0 : PowerSeries.coeff 0 u = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hu]
    rw [h0, one_mul, one_mul] at hmul
    exact add_right_cancel hmul

private lemma constantCoeff_prod_one_sub {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (he : ∀ i ∈ s, 0 < e i) :
    PowerSeries.constantCoeff (∏ i ∈ s, ((1 : PS) - PX ^ (e i))) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt (he i hi)),
    sub_zero]

/-! ### Part 2: Finite Cauchy Jacobi triple product in Polynomial (PowerSeries ℤ) -/

private lemma poly_coeff_mul_X (f : Polynomial PS) (m : ℕ) :
    (f * Polynomial.X).coeff m = if 1 ≤ m then f.coeff (m - 1) else 0 := by
  cases m with
  | zero => simp [Polynomial.coeff_mul_X_zero]
  | succ k => simp [Polynomial.coeff_mul_X]

private lemma poly_coeff_X_mul (f : Polynomial PS) (m : ℕ) :
    (Polynomial.X * f).coeff m = if 1 ≤ m then f.coeff (m - 1) else 0 := by
  rw [mul_comm]
  exact poly_coeff_mul_X f m

private noncomputable def factor (n : ℕ) : Polynomial PS :=
  (1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X) *
    (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))

private noncomputable def P (N : ℕ) : Polynomial PS :=
  ∏ n ∈ Finset.range N, factor n

private lemma factor_eq_quad (n : ℕ) :
    factor n = Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X ^ 2 +
      Polynomial.C (1 + PX ^ (4 * n + 2)) * Polynomial.X +
      Polynomial.C (PX ^ (2 * n + 1)) := by
  unfold factor
  have hpow : PX ^ (2 * n + 1) * PX ^ (2 * n + 1) = PX ^ (4 * n + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [map_add, map_one, ← hpow, map_mul]
  ring

private lemma P_coeff_eq_zero_of_gt : ∀ (N j : ℕ), 2 * N < j → (P N).coeff j = 0
  | 0, j, hj => by
    simp only [P, Finset.range_zero, Finset.prod_empty]
    rw [Polynomial.coeff_one]
    have : j ≠ 0 := by omega
    simp [this]
  | N + 1, j, hj => by
    rw [P, Finset.prod_range_succ, ← P, factor_eq_quad]
    have hj0 : 2 * N < j := by omega
    have hj1 : 2 * N < j - 1 := by omega
    have hj2 : 2 * N < j - 2 := by omega
    have h1 : 1 ≤ j := by omega
    have h2 : 2 ≤ j := by omega
    rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have t1 : (P N * (Polynomial.C (PX ^ (2 * N + 1)) * Polynomial.X ^ 2)).coeff j = 0 := by
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow', if_pos h2,
        Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (j - 2) hj2, zero_mul]
    have t2 : (P N * (Polynomial.C (1 + PX ^ (4 * N + 2)) * Polynomial.X)).coeff j = 0 := by
      rw [← mul_assoc, poly_coeff_mul_X, if_pos h1,
        Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (j - 1) hj1, zero_mul]
    have t3 : (P N * Polynomial.C (PX ^ (2 * N + 1))).coeff j = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N j hj0, zero_mul]
    rw [t1, t2, t3, add_zero, add_zero]

private lemma P_coeff_top : ∀ N : ℕ, (P N).coeff (2 * N) = PX ^ (N ^ 2)
  | 0 => by simp [P]
  | N + 1 => by
    rw [P, Finset.prod_range_succ, ← P, factor_eq_quad]
    rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have t1 : (P N * (Polynomial.C (PX ^ (2 * N + 1)) * Polynomial.X ^ 2)).coeff (2 * (N + 1)) =
        PX ^ ((N + 1) ^ 2) := by
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow', if_pos (by omega : 2 ≤ 2 * (N + 1)),
        show 2 * (N + 1) - 2 = 2 * N by omega, Polynomial.coeff_mul_C, P_coeff_top N, ← pow_add]
      congr 1
      ring
    have t2 : (P N * (Polynomial.C (1 + PX ^ (4 * N + 2)) * Polynomial.X)).coeff (2 * (N + 1)) = 0 := by
      rw [← mul_assoc, poly_coeff_mul_X, if_pos (by omega : 1 ≤ 2 * (N + 1)),
        Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (2 * (N + 1) - 1) (by omega), zero_mul]
    have t3 : (P N * Polynomial.C (PX ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (2 * (N + 1)) (by omega), zero_mul]
    rw [t1, t2, t3, add_zero, add_zero]

private lemma P_coeff_symm : ∀ (N j : ℕ), j ≤ 2 * N → (P N).coeff (2 * N - j) = (P N).coeff j
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this
    rfl
  | N + 1, j, hj => by
    rw [P, Finset.prod_range_succ, ← P, factor_eq_quad]
    set c1 : PS := PX ^ (2 * N + 1)
    set c2 : PS := 1 + PX ^ (4 * N + 2)
    have expand (m : ℕ) :
        (P N * (Polynomial.C c1 * Polynomial.X ^ 2 + Polynomial.C c2 * Polynomial.X + Polynomial.C c1)).coeff m =
        (if 2 ≤ m then (P N).coeff (m - 2) * c1 else 0) +
        (if 1 ≤ m then (P N).coeff (m - 1) * c2 else 0) +
        (P N).coeff m * c1 := by
      rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
        ← mul_assoc, Polynomial.coeff_mul_X_pow', ← mul_assoc, poly_coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
    rw [expand (2 * (N + 1) - j), expand j]
    have termA : (if 2 ≤ 2 * (N + 1) - j then (P N).coeff (2 * (N + 1) - j - 2) * c1 else 0) =
        (P N).coeff j * c1 := by
      by_cases h : j ≤ 2 * N
      · rw [if_pos (by omega : 2 ≤ 2 * (N + 1) - j)]
        have heq : 2 * (N + 1) - j - 2 = 2 * N - j := by omega
        rw [heq, P_coeff_symm N j h]
      · rw [if_neg (by omega : ¬ 2 ≤ 2 * (N + 1) - j), P_coeff_eq_zero_of_gt N j (by omega),
          zero_mul]
    have termC : (P N).coeff (2 * (N + 1) - j) * c1 =
        (if 2 ≤ j then (P N).coeff (j - 2) * c1 else 0) := by
      by_cases h : 2 ≤ j
      · rw [if_pos h]
        have heq : 2 * (N + 1) - j = 2 * N - (j - 2) := by omega
        rw [heq, P_coeff_symm N (j - 2) (by omega)]
      · rw [if_neg h, P_coeff_eq_zero_of_gt N (2 * (N + 1) - j) (by omega), zero_mul]
    have termB : (if 1 ≤ 2 * (N + 1) - j then (P N).coeff (2 * (N + 1) - j - 1) * c2 else 0) =
        (if 1 ≤ j then (P N).coeff (j - 1) * c2 else 0) := by
      by_cases h0 : j = 0
      · subst h0
        rw [if_pos (by omega), if_neg (by omega),
          P_coeff_eq_zero_of_gt N (2 * (N + 1) - 0 - 1) (by omega), zero_mul]
      · by_cases htop : j = 2 * (N + 1)
        · subst htop
          rw [if_neg (by omega), if_pos (by omega),
            P_coeff_eq_zero_of_gt N (2 * (N + 1) - 1) (by omega), zero_mul]
        · rw [if_pos (by omega), if_pos (by omega)]
          have heq : 2 * (N + 1) - j - 1 = 2 * N - (j - 1) := by omega
          rw [heq, P_coeff_symm N (j - 1) (by omega)]
    rw [termA, termB, termC]
    ring

private lemma P_func_eq (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C (PX ^ (2 * N - 1))) *
      (P N).comp (Polynomial.C (PX ^ 2) * Polynomial.X) =
    Polynomial.C (PX ^ (2 * N - 1)) *
      (1 + Polynomial.C (PX ^ (2 * N + 1)) * Polynomial.X) * P N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hcomp_prod : (P (M + 1)).comp (Polynomial.C (PX ^ 2) * Polynomial.X) =
      (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 3)) * Polynomial.X)) *
      (∏ n ∈ Finset.range (M + 1),
        (Polynomial.C (PX ^ 2) * Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))) := by
    unfold P factor
    rw [Finset.prod_mul_distrib, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
    congr 1
    · refine Finset.prod_congr rfl fun n _ => ?_
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_add]
    · refine Finset.prod_congr rfl fun n _ => ?_
      simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [hcomp_prod]
  have hprod1 :
      (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 3)) * Polynomial.X)) *
        (1 + Polynomial.C (PX ^ 1) * Polynomial.X) =
      (1 + Polynomial.C (PX ^ (2 * (M + 1) + 1)) * Polynomial.X) *
        (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X)) := by
    have hshift : ∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 3)) * Polynomial.X) =
        ∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * (n + 1) + 1)) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun n _ => ?_
      have : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
      rw [this]
    rw [hshift]
    have hL := Finset.prod_range_succ'
      (fun n => 1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X) (M + 1)
    have hR := Finset.prod_range_succ
      (fun n => 1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X) (M + 1)
    have h0 : 2 * 0 + 1 = 1 := rfl
    rw [h0] at hL
    have heq := hL.symm.trans hR
    rw [mul_comm (1 + Polynomial.C (PX ^ (2 * (M + 1) + 1)) * Polynomial.X)]
    exact heq
  have hprod2 :
      (∏ n ∈ Finset.range (M + 1),
        (Polynomial.C (PX ^ 2) * Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))) =
      Polynomial.C (PX ^ (2 * M + 1)) * (1 + Polynomial.C (PX ^ 1) * Polynomial.X) *
        (∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))) := by
    rw [Finset.prod_range_succ']
    have h0 : Polynomial.C (PX ^ 2) * Polynomial.X + Polynomial.C (PX ^ (2 * 0 + 1)) =
        Polynomial.C (PX ^ 1) * (1 + Polynomial.C (PX ^ 1) * Polynomial.X) := by
      have hx2 : (PX ^ 2 : PS) = PX ^ 1 * PX ^ 1 := by ring
      rw [hx2, map_mul]
      ring
    have hrest : ∏ n ∈ Finset.range M,
        (Polynomial.C (PX ^ 2) * Polynomial.X + Polynomial.C (PX ^ (2 * (n + 1) + 1))) =
        Polynomial.C (PX ^ (2 * M)) *
          ∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1))) := by
      have hfac : ∀ n ∈ Finset.range M,
          Polynomial.C (PX ^ 2) * Polynomial.X + Polynomial.C (PX ^ (2 * (n + 1) + 1)) =
          Polynomial.C (PX ^ 2) * (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1))) := by
        intro n _
        have hexp : PX ^ (2 * (n + 1) + 1) = PX ^ 2 * PX ^ (2 * n + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp, map_mul]
        ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← map_pow, ← pow_mul]
    rw [h0, hrest]
    have hexp : PX ^ (2 * M + 1) = PX ^ 1 * PX ^ (2 * M) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp, map_mul]
    ring
  rw [hprod2]
  have hPsplit : P (M + 1) =
      (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X)) *
      ((∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))) *
        (Polynomial.X + Polynomial.C (PX ^ (2 * M + 1)))) := by
    unfold P factor
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_range_succ (fun n => Polynomial.X + Polynomial.C (PX ^ (2 * n + 1))) M
  rw [hPsplit]
  have h2m : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [h2m]
  calc
    (Polynomial.X + Polynomial.C (PX ^ (2 * M + 1))) *
      ((∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 3)) * Polynomial.X)) *
        (Polynomial.C (PX ^ (2 * M + 1)) * (1 + Polynomial.C (PX ^ 1) * Polynomial.X) *
          ∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))))
      = Polynomial.C (PX ^ (2 * M + 1)) *
        ((∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 3)) * Polynomial.X)) *
          (1 + Polynomial.C (PX ^ 1) * Polynomial.X)) *
        ((∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))) *
          (Polynomial.X + Polynomial.C (PX ^ (2 * M + 1)))) := by ring
    _ = Polynomial.C (PX ^ (2 * M + 1)) *
        ((1 + Polynomial.C (PX ^ (2 * (M + 1) + 1)) * Polynomial.X) *
          (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X))) *
        ((∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))) *
          (Polynomial.X + Polynomial.C (PX ^ (2 * M + 1)))) := by rw [hprod1]
    _ = _ := by ring

private lemma coeff_comp_C_mul_X (f : Polynomial PS) (c : PS) (j : ℕ) :
    (f.comp (Polynomial.C c * Polynomial.X)).coeff j = f.coeff j * c ^ j := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

private lemma P_coeff_rec (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (1 - PX ^ (2 * N + 2 * k)) * (P N).coeff (N + k) =
      PX ^ (2 * k - 1) * (1 - PX ^ (2 * N - 2 * k + 2)) * (P N).coeff (N + k - 1) := by
  have hN : 1 ≤ N := le_trans hk1 hkN
  have hfe := congrArg (fun q => q.coeff (N + k)) (P_func_eq N hN)
  have hL :
      ((Polynomial.X + Polynomial.C (PX ^ (2 * N - 1))) *
        (P N).comp (Polynomial.C (PX ^ 2) * Polynomial.X)).coeff (N + k) =
      (P N).coeff (N + k - 1) * (PX ^ 2) ^ (N + k - 1) +
        PX ^ (2 * N - 1) * ((P N).coeff (N + k) * (PX ^ 2) ^ (N + k)) := by
    rw [add_mul, Polynomial.coeff_add, poly_coeff_X_mul,
      if_pos (by omega : 1 ≤ N + k), Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X]
  have hR :
      (Polynomial.C (PX ^ (2 * N - 1)) *
        (1 + Polynomial.C (PX ^ (2 * N + 1)) * Polynomial.X) * P N).coeff (N + k) =
      PX ^ (2 * N - 1) * (P N).coeff (N + k) +
        PX ^ (2 * N - 1) * (PX ^ (2 * N + 1) * (P N).coeff (N + k - 1)) := by
    have hrew : Polynomial.C (PX ^ (2 * N - 1)) *
        (1 + Polynomial.C (PX ^ (2 * N + 1)) * Polynomial.X) * P N =
        Polynomial.C (PX ^ (2 * N - 1)) * P N +
        Polynomial.C (PX ^ (2 * N - 1)) * (Polynomial.C (PX ^ (2 * N + 1)) * (Polynomial.X * P N)) := by
      ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, poly_coeff_X_mul, if_pos (by omega : 1 ≤ N + k)]
  rw [hL, hR] at hfe
  have hpow1 : (PX ^ 2 : PS) ^ (N + k) = PX ^ (2 * N + 2 * k) := by
    rw [← pow_mul]; congr 1; omega
  have hpow2 : (PX ^ 2 : PS) ^ (N + k - 1) = PX ^ (2 * N - 1) * PX ^ (2 * k - 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hpow3 : (PX ^ (2 * N + 1) : PS) = PX ^ (2 * k - 1) * PX ^ (2 * N - 2 * k + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow1, hpow2, hpow3] at hfe
  have hfact : PX ^ (2 * N - 1) * ((1 - PX ^ (2 * N + 2 * k)) * (P N).coeff (N + k)) =
      PX ^ (2 * N - 1) * (PX ^ (2 * k - 1) * (1 - PX ^ (2 * N - 2 * k + 2)) *
        (P N).coeff (N + k - 1)) := by
    linear_combination -hfe
  have hXne : (PX : PS) ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  exact mul_left_cancel₀ hXne hfact

private lemma P_coeff_formula (N : ℕ) :
    ∀ m ≤ N,
      (∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) * (P N).coeff (2 * N - m) =
        PX ^ ((N - m) ^ 2) *
          ∏ i ∈ Finset.range m, (1 - PX ^ (2 * N + 2 * (N - m + i + 1))) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, mul_one, Nat.sub_zero]
    exact P_coeff_top N
  | succ m ih =>
    intro hm
    have hmle : m ≤ N := Nat.le_of_succ_le hm
    have hih := ih hmle
    set k : ℕ := N - (m + 1)
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hkN : k + 1 ≤ N := by omega
    have hrec := P_coeff_rec N (k + 1) hk1 hkN
    have hidx2 : N + (k + 1) - 1 = 2 * N - (m + 1) := by omega
    have hidx1 : N + (k + 1) = 2 * N - m := by omega
    have hidx3 : 2 * N - 2 * (k + 1) + 2 = 2 * (m + 1) := by omega
    have hidx4 : N - m = k + 1 := by omega
    have hidx5 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hidx2, hidx1, hidx3, hidx5] at hrec
    rw [hidx4] at hih
    have hmul : (∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) *
        ((1 - PX ^ (2 * N + 2 * (k + 1))) * (P N).coeff (2 * N - m)) =
        (∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) *
          (PX ^ (2 * k + 1) * (1 - PX ^ (2 * (m + 1))) * (P N).coeff (2 * N - (m + 1))) :=
      congrArg _ hrec
    have hL : (∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) *
        ((1 - PX ^ (2 * N + 2 * (k + 1))) * (P N).coeff (2 * N - m)) =
        PX ^ (2 * k + 1) * (PX ^ (k ^ 2) *
          ∏ i ∈ Finset.range (m + 1), (1 - PX ^ (2 * N + 2 * (k + i + 1)))) := by
      have hre : (∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) *
          ((1 - PX ^ (2 * N + 2 * (k + 1))) * (P N).coeff (2 * N - m)) =
          (1 - PX ^ (2 * N + 2 * (k + 1))) *
            ((∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) * (P N).coeff (2 * N - m)) := by ring
      rw [hre, hih]
      have hprod_shift :
          (1 - PX ^ (2 * N + 2 * (k + 1))) *
            (∏ i ∈ Finset.range m, (1 - PX ^ (2 * N + 2 * (k + 1 + i + 1)))) =
          ∏ i ∈ Finset.range (m + 1), (1 - PX ^ (2 * N + 2 * (k + i + 1))) := by
        conv_rhs => rw [Finset.prod_range_succ', mul_comm]
        refine congrArg₂ (· * ·) (by congr 3) (Finset.prod_congr rfl fun i _ => ?_)
        congr 3
        omega
      have hsq : PX ^ ((k + 1) ^ 2) = PX ^ (2 * k + 1) * PX ^ (k ^ 2) := by
        rw [← pow_add]; congr 1; ring
      rw [hsq]
      calc
        (1 - PX ^ (2 * N + 2 * (k + 1))) *
          (PX ^ (2 * k + 1) * PX ^ (k ^ 2) *
            ∏ i ∈ Finset.range m, (1 - PX ^ (2 * N + 2 * (k + 1 + i + 1))))
          = PX ^ (2 * k + 1) * (PX ^ (k ^ 2) *
            ((1 - PX ^ (2 * N + 2 * (k + 1))) *
              ∏ i ∈ Finset.range m, (1 - PX ^ (2 * N + 2 * (k + 1 + i + 1))))) := by ring
        _ = PX ^ (2 * k + 1) * (PX ^ (k ^ 2) *
            ∏ i ∈ Finset.range (m + 1), (1 - PX ^ (2 * N + 2 * (k + i + 1)))) := by
            rw [hprod_shift]
    have hR : (∏ i ∈ Finset.range m, (1 - PX ^ (2 * (i + 1)))) *
        (PX ^ (2 * k + 1) * (1 - PX ^ (2 * (m + 1))) * (P N).coeff (2 * N - (m + 1))) =
        PX ^ (2 * k + 1) *
          ((∏ i ∈ Finset.range (m + 1), (1 - PX ^ (2 * (i + 1)))) *
            (P N).coeff (2 * N - (m + 1))) := by
      rw [Finset.prod_range_succ]
      ring
    rw [hL, hR] at hmul
    have hXne : (PX : PS) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    exact (mul_left_cancel₀ hXne hmul).symm

private lemma P_coeff_eqLe (N j : ℕ) (hj : j ≤ 2 * N) :
    EqLe (2 * N)
      ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) * (P N).coeff j)
      (PX ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2)) := by
  have hge : ∀ k ≤ N,
      EqLe (2 * N)
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) * (P N).coeff (N + k))
        (PX ^ (k ^ 2)) := by
    intro k hk
    have hform := P_coeff_formula N (N - k) (Nat.sub_le N k)
    have h1 : 2 * N - (N - k) = N + k := by omega
    have h2 : N - (N - k) = k := by omega
    rw [h1, h2] at hform
    have hsplit : ∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1))) =
        (∏ i ∈ Finset.range (N - k), (1 - PX ^ (2 * (i + 1)))) *
        (∏ i ∈ Finset.range k, (1 - PX ^ (2 * (N - k + i + 1)))) := by
      have hN : N = (N - k) + k := by omega
      conv_lhs => rw [hN, Finset.prod_range_add]
    rw [hsplit, mul_assoc, mul_comm (∏ i ∈ Finset.range k, _), ← mul_assoc, hform]
    have hre : PX ^ (k ^ 2) * (∏ i ∈ Finset.range (N - k), (1 - PX ^ (2 * N + 2 * (k + i + 1)))) *
        (∏ i ∈ Finset.range k, (1 - PX ^ (2 * (N - k + i + 1)))) =
        PX ^ (k ^ 2) *
          ((∏ i ∈ Finset.range (N - k), (1 - PX ^ (2 * N + 2 * (k + i + 1)))) *
            (∏ i ∈ Finset.range k, (1 - PX ^ (2 * (N - k + i + 1))))) := by ring
    rw [hre]
    have hprod_eq1 : EqLe (2 * N - k ^ 2)
        ((∏ i ∈ Finset.range (N - k), (1 - PX ^ (2 * N + 2 * (k + i + 1)))) *
          (∏ i ∈ Finset.range k, (1 - PX ^ (2 * (N - k + i + 1))))) 1 := by
      conv_rhs => rw [← mul_one (1 : PS)]
      refine eqLe_mul ?_ ?_
      · refine eqLe_prod_one_eq_one _ _ _ fun i _ => eqLe_one_sub_X_pow _ _ ?_
        have hsq : 0 ≤ k ^ 2 := Nat.zero_le _
        omega
      · refine eqLe_prod_one_eq_one _ _ _ fun i _ => eqLe_one_sub_X_pow _ _ ?_
        have hquad : (k : ℤ) ^ 2 + 2 * ((N : ℤ) - k + i + 1) > 2 * (N : ℤ) := by nlinarith
        have hquadN : 2 * N < k ^ 2 + 2 * (N - k + i + 1) := by
          zify [hk]
          linarith
        omega
    simpa [mul_one] using eqLe_mul_X_pow (d := 2 * N) (k := k ^ 2) hprod_eq1
  by_cases hNj : N ≤ j
  · have hk : j - N ≤ N := by omega
    have hsub : j = N + (j - N) := by omega
    have habs : Int.natAbs ((j : ℤ) - (N : ℤ)) = j - N := by omega
    rw [habs]
    conv_lhs => rw [hsub]
    exact hge (j - N) hk
  · have hsym := P_coeff_symm N j hj
    have hk : (2 * N - j) - N ≤ N := by omega
    have hsub : 2 * N - j = N + ((2 * N - j) - N) := by omega
    have habs : Int.natAbs ((j : ℤ) - (N : ℤ)) = (2 * N - j) - N := by omega
    rw [← hsym, habs]
    conv_lhs => rw [hsub]
    exact hge ((2 * N - j) - N) hk

/-! ### Part 3: The two Gauss theta identities and Euler's identity -/

private lemma eval_P_eq_sum (N : ℕ) (z : PS) :
    (P N).eval z = ∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * N + 1)]
  by_contra h
  have hle : 2 * N + 1 ≤ (P N).natDegree := by omega
  have hne : (P N).leadingCoeff ≠ 0 := by
    intro h0
    have hP0 : P N = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hP0, Polynomial.natDegree_zero] at hle
    omega
  have htop : (P N).coeff (P N).natDegree = 0 :=
    P_coeff_eq_zero_of_gt N (P N).natDegree (by omega)
  exact hne htop

private lemma P_eval_neg_one (N : ℕ) :
    (P N).eval (-1) = (-1 : PS) ^ N * ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2 := by
  unfold P factor
  rw [Polynomial.eval_prod]
  have hfac : ∀ n ∈ Finset.range N,
      ((1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))).eval (-1) =
      (-1 : PS) * (1 - PX ^ (2 * n + 1)) ^ 2 := by
    intro n _
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma gauss_phi_neg (N : ℕ) :
    EqLe (2 * N)
      ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
        (∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2))
      (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2)) := by
  have heval := P_eval_neg_one N
  rw [eval_P_eq_sum] at heval
  have hmul : (∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
      (∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * (-1 : PS) ^ j) =
      (-1 : PS) ^ N *
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2) := by
    rw [heval]
    ring
  have hsum_eq : EqLe (2 * N)
      ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
        ∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * (-1 : PS) ^ j)
      (∑ j ∈ Finset.range (2 * N + 1),
        PX ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2) * (-1 : PS) ^ j) := by
    rw [Finset.mul_sum]
    refine eqLe_sum _ _ _ _ fun j hj => ?_
    rw [← mul_assoc]
    exact eqLe_mul (P_coeff_eqLe N j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (eqLe_refl _ _)
  rw [hmul] at hsum_eq
  have hreindex :
      (∑ j ∈ Finset.range (2 * N + 1),
        PX ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2) * (-1 : PS) ^ j) =
      (-1 : PS) ^ N *
        ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (j : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro z hz
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hz
      refine ⟨Int.toNat (z + N), Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro j _
      have hsign : (-1 : PS) ^ j =
          (-1 : PS) ^ N * PowerSeries.C ((-1 : ℤ) ^ Int.natAbs ((j : ℤ) - N)) := by
        rw [map_pow, map_neg, map_one, ← pow_add]
        by_cases hj2 : j % 2 = 0
        · have h1 : Even j := Nat.even_iff.mpr hj2
          have h2 : Even (N + Int.natAbs ((j : ℤ) - N)) := Nat.even_iff.mpr (by omega)
          rw [h1.neg_one_pow, h2.neg_one_pow]
        · have h1 : Odd j := Nat.odd_iff.mpr (by omega)
          have h2 : Odd (N + Int.natAbs ((j : ℤ) - N)) := Nat.odd_iff.mpr (by omega)
          rw [h1.neg_one_pow, h2.neg_one_pow]
      rw [hsign]
      ring
  rw [hreindex] at hsum_eq
  have hcancel : EqLe (2 * N)
      ((-1 : PS) ^ N * ((-1 : PS) ^ N *
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2)))
      ((-1 : PS) ^ N * ((-1 : PS) ^ N *
        ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2))) :=
    eqLe_mul (eqLe_refl _ _) hsum_eq
  have hsq : (-1 : PS) ^ N * (-1 : PS) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  simpa [← mul_assoc, hsq] using hcancel

private lemma P_eval_X (N : ℕ) (hN : 1 ≤ N) :
    (P N).eval PX =
      PowerSeries.C (2 : ℤ) * PX ^ N * (1 + PX ^ (2 * N)) *
        ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (2 * (n + 1))) ^ 2 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  unfold P factor
  rw [Polynomial.eval_prod]
  have h1 : ∏ n ∈ Finset.range (M + 1),
      ((1 + Polynomial.C (PX ^ (2 * n + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C (PX ^ (2 * n + 1)))).eval PX =
      (∏ n ∈ Finset.range (M + 1), (1 + PX ^ (2 * (n + 1)))) *
      (∏ n ∈ Finset.range (M + 1), (PX + PX ^ (2 * n + 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    have hpow : PX ^ (2 * n + 1) * PX = PX ^ (2 * (n + 1)) := by
      rw [← pow_succ]
      congr 1
    rw [hpow]
  rw [h1]
  have h2 : ∏ n ∈ Finset.range (M + 1), (PX + PX ^ (2 * n + 1)) =
      PowerSeries.C (2 : ℤ) * PX ^ (M + 1) *
        ∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1))) := by
    rw [Finset.prod_range_succ']
    have h0 : (PX : PS) + PX ^ (2 * 0 + 1) = PowerSeries.C (2 : ℤ) * PX := by
      have : PowerSeries.C (2 : ℤ) = (1 : PS) + 1 := by norm_num
      rw [this]; ring
    have hrest : ∏ n ∈ Finset.range M, (PX + PX ^ (2 * (n + 1) + 1)) =
        PX ^ M * ∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1))) := by
      have hfac : ∀ n ∈ Finset.range M,
          (PX : PS) + PX ^ (2 * (n + 1) + 1) = PX * (1 + PX ^ (2 * (n + 1))) := by
        intro n _
        have : (PX : PS) ^ (2 * (n + 1) + 1) = PX * PX ^ (2 * (n + 1)) := by
          rw [pow_succ']
        rw [this]; ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h0, hrest, pow_succ']
    ring
  rw [h2, Finset.prod_range_succ, Nat.add_sub_cancel]
  have hsq : (∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1)))) *
      (∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1)))) =
      ∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1))) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => by ring
  calc
    (∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1)))) * (1 + PX ^ (2 * (M + 1))) *
        (PowerSeries.C 2 * PX ^ (M + 1) * ∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1))))
      = PowerSeries.C 2 * PX ^ (M + 1) * (1 + PX ^ (2 * (M + 1))) *
        ((∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1)))) *
          ∏ n ∈ Finset.range M, (1 + PX ^ (2 * (n + 1)))) := by ring
    _ = _ := by rw [hsq]

private lemma gauss_psi_even (d N : ℕ) (hN : 2 * d + 1 ≤ N) :
    PowerSeries.coeff (2 * d)
      ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
        (1 + PX ^ (2 * N)) *
        (∏ n ∈ Finset.range (N - 1), (1 + PX ^ (2 * (n + 1))) ^ 2)) =
    PowerSeries.coeff (2 * d)
      (∑ r ∈ Finset.range N, PX ^ (r * (r + 1))) := by
  have hN1 : 1 ≤ N := by omega
  have heval := P_eval_X N hN1
  rw [eval_P_eq_sum] at heval
  have hmul : (∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
      (∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * PX ^ j) =
      PowerSeries.C (2 : ℤ) * PX ^ N *
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          (1 + PX ^ (2 * N)) *
          ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (2 * (n + 1))) ^ 2) := by
    rw [heval]
    ring
  have hcoeff_sum :
      PowerSeries.coeff (N + 2 * d)
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          ∑ j ∈ Finset.range (2 * N + 1), (P N).coeff j * PX ^ j) =
      PowerSeries.coeff (N + 2 * d)
        (∑ j ∈ Finset.range (2 * N + 1),
          PX ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2) * PX ^ j) := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    split_ifs with hjm
    · exact P_coeff_eqLe N j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (N + 2 * d - j) (by omega)
    · rfl
  rw [hmul] at hcoeff_sum
  have hL : PowerSeries.coeff (N + 2 * d)
      (PowerSeries.C (2 : ℤ) * PX ^ N *
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          (1 + PX ^ (2 * N)) *
          ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (2 * (n + 1))) ^ 2)) =
      2 * PowerSeries.coeff (2 * d)
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          (1 + PX ^ (2 * N)) *
          ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (2 * (n + 1))) ^ 2) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PX ^ N), PowerSeries.coeff_mul_X_pow',
      if_pos (by omega : N ≤ N + 2 * d), show N + 2 * d - N = 2 * d by omega]
  have hR : PowerSeries.coeff (N + 2 * d)
      (∑ j ∈ Finset.range (2 * N + 1),
        PX ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2) * PX ^ j) =
      2 * PowerSeries.coeff (2 * d) (∑ r ∈ Finset.range N, PX ^ (r * (r + 1))) := by
    rw [map_sum, map_sum, Finset.mul_sum]
    rw [Finset.sum_range_succ]
    have htop : PowerSeries.coeff (N + 2 * d)
        (PX ^ ((Int.natAbs (((2 * N : ℕ) : ℤ) - (N : ℤ))) ^ 2) * PX ^ (2 * N)) = 0 := by
      rw [← pow_add, PowerSeries.coeff_X_pow, if_neg]
      have habs : Int.natAbs (((2 * N : ℕ) : ℤ) - (N : ℤ)) = N := by
        push_cast
        omega
      rw [habs]
      intro heq
      nlinarith
    rw [htop, add_zero]
    have h2N : 2 * N = N + N := by omega
    rw [h2N, Finset.sum_range_add]
    have hpart1 : ∑ r ∈ Finset.range N,
        PowerSeries.coeff (N + 2 * d)
          (PX ^ ((Int.natAbs (((r : ℕ) : ℤ) - (N : ℤ))) ^ 2) * PX ^ r) =
        ∑ r ∈ Finset.range N, PowerSeries.coeff (2 * d) (PX ^ (r * (r + 1))) := by
      refine Finset.sum_bij (fun r _ => N - 1 - r) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega
      · intro r hr
        have := Finset.mem_range.mp hr
        exact ⟨N - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hrN := Finset.mem_range.mp hr
        rw [← pow_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
        have habs : Int.natAbs (((r : ℕ) : ℤ) - (N : ℤ)) = N - r := by omega
        rw [habs]
        have hexp : (N - r) ^ 2 + r = N + (N - 1 - r) * (N - 1 - r + 1) := by
          zify [show r ≤ N by omega, show r ≤ N - 1 by omega, show 1 ≤ N by omega]
          ring
        rw [hexp]
        have hiff : N + 2 * d = N + (N - 1 - r) * (N - 1 - r + 1) ↔
            2 * d = (N - 1 - r) * (N - 1 - r + 1) := by omega
        simp [hiff]
    have hpart2 : ∑ r ∈ Finset.range N,
        PowerSeries.coeff (N + 2 * d)
          (PX ^ ((Int.natAbs (((N + r : ℕ) : ℤ) - (N : ℤ))) ^ 2) * PX ^ (N + r)) =
        ∑ r ∈ Finset.range N, PowerSeries.coeff (2 * d) (PX ^ (r * (r + 1))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
      have habs : Int.natAbs (((N + r : ℕ) : ℤ) - (N : ℤ)) = r := by
        push_cast
        omega
      rw [habs]
      have hexp : r ^ 2 + (N + r) = N + r * (r + 1) := by ring
      rw [hexp]
      have hiff : N + 2 * d = N + r * (r + 1) ↔ 2 * d = r * (r + 1) := by omega
      simp [hiff]
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hL, hR] at hcoeff_sum
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hcoeff_sum

/-! ### Part 4: Expansion homomorphisms `X ↦ X^s` and base identity -/

private noncomputable def expand (s : ℕ) (hs : 0 < s) : PS →+* PS where
  toFun f := PowerSeries.mk fun n => if s ∣ n then PowerSeries.coeff (n / s) f else 0
  map_zero' := by
    ext n
    simp
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · split_ifs with h1 h2
      · obtain ⟨q, rfl⟩ := h1
        have hq : q ≠ 0 := fun hq => hn (by simp [hq])
        rw [Nat.mul_div_cancel_left q hs] at h2
        exact False.elim (hq h2)
      · rfl
      · rfl
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hdiv : s ∣ n
    · rw [if_pos hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left q hs]
      change ∑ p ∈ anti q, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
        ∑ p ∈ anti (s * q),
          (if s ∣ p.1 then PowerSeries.coeff (p.1 / s) f else 0) *
          (if s ∣ p.2 then PowerSeries.coeff (p.2 / s) g else 0)
      have hfilt : ∑ p ∈ anti (s * q),
          (if s ∣ p.1 then PowerSeries.coeff (p.1 / s) f else 0) *
          (if s ∣ p.2 then PowerSeries.coeff (p.2 / s) g else 0) =
          ∑ p ∈ (anti (s * q)).filter (fun p => s ∣ p.1 ∧ s ∣ p.2),
            PowerSeries.coeff (p.1 / s) f * PowerSeries.coeff (p.2 / s) g := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp_all
      rw [hfilt]
      refine Finset.sum_bij (fun p _ => (s * p.1, s * p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        have hsum : p.1 + p.2 = q := mem_anti.mp hp
        exact Finset.mem_filter.mpr ⟨mem_anti.mpr (by rw [← mul_add, hsum]),
          dvd_mul_right s p.1, dvd_mul_right s p.2⟩
      · intro p₁ _ p₂ _ h
        have h1 : s * p₁.1 = s * p₂.1 := congrArg Prod.fst h
        have h2 : s * p₁.2 = s * p₂.2 := congrArg Prod.snd h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs h1) (Nat.eq_of_mul_eq_mul_left hs h2)
      · intro p hp
        obtain ⟨hpanti, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.mp hp
        have hsum0 : p.1 + p.2 = s * q := mem_anti.mp hpanti
        have hsum : s * (a + b) = s * q := by linarith
        refine ⟨(a, b), mem_anti.mpr (Nat.eq_of_mul_eq_mul_left hs hsum),
          Prod.ext ha.symm hb.symm⟩
      · intro p _
        simp [Nat.mul_div_cancel_left _ hs]
    · rw [if_neg hdiv]
      symm
      change ∑ p ∈ anti n,
          (if s ∣ p.1 then PowerSeries.coeff (p.1 / s) f else 0) *
          (if s ∣ p.2 then PowerSeries.coeff (p.2 / s) g else 0) = 0
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := mem_anti.mp hp
      by_cases h1 : s ∣ p.1
      · have h2 : ¬ s ∣ p.2 := fun h2 => hdiv (hsum ▸ dvd_add h1 h2)
        simp [h1, h2]
      · simp [h1]

private lemma expand_coeff_mul (s : ℕ) (hs : 0 < s) (f : PS) (d : ℕ) :
    PowerSeries.coeff (s * d) (expand s hs f) = PowerSeries.coeff d f := by
  simp [expand, Nat.mul_div_cancel_left d hs]

private lemma expand_X_pow (s : ℕ) (hs : 0 < s) (k : ℕ) :
    expand s hs (PX ^ k) = PX ^ (s * k) := by
  ext n
  simp only [expand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases h : n = s * k
  · subst h
    simp [Nat.mul_div_cancel_left k hs]
  · split_ifs with h1 h2
    · obtain ⟨q, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left q hs] at h2
      exact False.elim (h (by rw [h2]))
    · rfl
    · rfl

private lemma expand_X (s : ℕ) (hs : 0 < s) : expand s hs PX = PX ^ s := by
  simpa using expand_X_pow s hs 1

private lemma expand_C (s : ℕ) (hs : 0 < s) (c : ℤ) :
    expand s hs (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  simp only [expand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn; simp
  · split_ifs with h1 h2
    · obtain ⟨q, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left q hs] at h2
      exact False.elim (hn (by simp [h2]))
    · rfl
    · rfl

private lemma gauss_psi_base (d N : ℕ) (hN : 2 * d + 2 ≤ N) :
    EqLe d
      ((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
        ∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) ^ 2)
      (∑ r ∈ Finset.range N, PX ^ (r * (r + 1) / 2)) := by
  intro m hm
  have hN2 : 2 * m + 1 ≤ N := by omega
  have heven := gauss_psi_even m N hN2
  have hexp_L : expand 2 (by decide)
      ((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
        (1 + PX ^ N) *
        ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) =
      (∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
        (1 + PX ^ (2 * N)) *
        ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (2 * (n + 1))) ^ 2 := by
    rw [map_mul, map_mul, map_prod, map_prod, map_add, map_one, expand_X_pow]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_sub, map_one, expand_X_pow]
    · refine Finset.prod_congr rfl fun n _ => ?_
      rw [map_pow, map_add, map_one, expand_X_pow]
  have hexp_R : expand 2 (by decide) (∑ r ∈ Finset.range N, PX ^ (r * (r + 1) / 2)) =
      ∑ r ∈ Finset.range N, PX ^ (r * (r + 1)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [expand_X_pow]
    congr 1
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
  rw [← hexp_L, ← hexp_R, expand_coeff_mul, expand_coeff_mul] at heven
  have h1 : EqLe m
      ((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
        ∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) ^ 2)
      ((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
        (1 + PX ^ N) *
        ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) := by
    have hsplit : ∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) ^ 2 =
        (∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) * (1 + PX ^ N) ^ 2 := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.prod_range_succ]
      rw [← hN1]
    rw [hsplit]
    have hre1 : (∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
        ((∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) * (1 + PX ^ N) ^ 2) =
        ((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
          ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) * ((1 + PX ^ N) * (1 + PX ^ N)) := by
      ring
    have hre2 : (∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) * (1 + PX ^ N) *
        (∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) =
        ((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
          ∏ n ∈ Finset.range (N - 1), (1 + PX ^ (n + 1)) ^ 2) * (1 + PX ^ N) := by
      ring
    rw [hre1, hre2]
    refine eqLe_mul (eqLe_refl _ _) ?_
    simpa [mul_one] using eqLe_mul (eqLe_refl m (1 + PX ^ N)) (eqLe_one_add_X_pow_one m N (by omega))
  exact (h1 m le_rfl).trans heven

private lemma prod_one_sub_split (M : ℕ) :
    (∏ n ∈ Finset.range (2 * M), (1 - PX ^ (n + 1))) =
    (∏ n ∈ Finset.range M, (1 - PX ^ (2 * n + 1))) *
      (∏ n ∈ Finset.range M, (1 - PX ^ (2 * (n + 1)))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have e1 : 2 * M + 1 + 1 = 2 * (M + 1) := by omega
    rw [e1]
    ring

private lemma euler_odd_distinct (d N : ℕ) (hN : d < N) :
    EqLe d
      ((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
        ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)))
      1 := by
  have hprod_split := prod_one_sub_split N
  have hprod_diff :
      (∏ n ∈ Finset.range (2 * N), (1 + PX ^ (n + 1))) *
        (∏ n ∈ Finset.range (2 * N), (1 - PX ^ (n + 1))) =
      ∏ n ∈ Finset.range (2 * N), (1 - PX ^ (2 * (n + 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    have : (PX : PS) ^ (n + 1) * PX ^ (n + 1) = PX ^ (2 * (n + 1)) := by
      rw [← pow_add]; congr 1; omega
    linear_combination -this
  have htail_plus : EqLe d
      (∏ n ∈ Finset.range (2 * N), (1 + PX ^ (n + 1)))
      (∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) := by
    have h2 : 2 * N = N + N := by omega
    rw [h2, Finset.prod_range_add]
    simpa [mul_one] using eqLe_mul (eqLe_refl d _)
      (eqLe_prod_one_eq_one (Finset.range N) d _ fun i _ =>
        eqLe_one_add_X_pow_one d (N + i + 1) (by omega))
  have htail_even : EqLe d
      (∏ n ∈ Finset.range (2 * N), (1 - PX ^ (2 * (n + 1))))
      (∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1)))) := by
    have h2 : 2 * N = N + N := by omega
    rw [h2, Finset.prod_range_add]
    simpa [mul_one] using eqLe_mul (eqLe_refl d _)
      (eqLe_prod_one_eq_one (Finset.range N) d _ fun i _ =>
        eqLe_one_sub_X_pow d (2 * (N + i + 1)) (by omega))
  have hcomb : EqLe d
      ((∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1)))) *
        ((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))))
      ((∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1)))) * 1) := by
    have hre1 : EqLe d
        ((∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1)))) *
          ((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
            ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))))
        ((∏ n ∈ Finset.range (2 * N), (1 + PX ^ (n + 1))) *
          ((∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))) *
            ∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1))))) := by
      have hcomm : (∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1)))) *
          ((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
            ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))) =
          (∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
            ((∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))) *
              ∏ n ∈ Finset.range N, (1 - PX ^ (2 * (n + 1)))) := by ring
      rw [hcomm]
      exact eqLe_mul (eqLe_symm htail_plus) (eqLe_refl _ _)
    rw [← hprod_split, hprod_diff] at hre1
    simpa [mul_one] using eqLe_trans hre1 htail_even
  exact eqLe_mul_left_cancel
    (constantCoeff_prod_one_sub _ _ fun i _ => by omega) hcomb

private lemma base_eta_identity (d N : ℕ) (hN : 2 * d + 2 ≤ N) :
    EqLe d
      ((∑ r ∈ Finset.range N, PX ^ (r * (r + 1) / 2)) *
        (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2)))
      ((∏ j ∈ Finset.range N, (1 - PX ^ (j + 1))) *
        ∏ j ∈ Finset.range N, (1 - PX ^ (2 * (j + 1)))) := by
  have hpsi := gauss_psi_base d N hN
  have hphi := eqLe_mono (show d ≤ 2 * N by omega) (gauss_phi_neg N)
  have heul := euler_odd_distinct d N (by omega)
  have h1 : EqLe d
      ((∑ r ∈ Finset.range N, PX ^ (r * (r + 1) / 2)) *
        (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2)))
      (((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
          ∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) ^ 2) *
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2)) :=
    eqLe_mul (eqLe_symm hpsi) (eqLe_symm hphi)
  have hre :
      (((∏ i ∈ Finset.range N, (1 - PX ^ (i + 1))) *
          ∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) ^ 2) *
        ((∏ i ∈ Finset.range N, (1 - PX ^ (2 * (i + 1)))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2)) =
      ((∏ j ∈ Finset.range N, (1 - PX ^ (j + 1))) *
        ∏ j ∈ Finset.range N, (1 - PX ^ (2 * (j + 1)))) *
      (((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))) *
        ((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)))) := by
    have hsq1 : (∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) ^ 2) =
        (∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
          ∏ n ∈ Finset.range N, (1 + PX ^ (n + 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring
    have hsq2 : (∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) ^ 2) =
        (∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))) *
          ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ => by ring
    rw [hsq1, hsq2]
    ring
  rw [hre] at h1
  have h2 : EqLe d
      (((∏ j ∈ Finset.range N, (1 - PX ^ (j + 1))) *
          ∏ j ∈ Finset.range N, (1 - PX ^ (2 * (j + 1)))) *
        (((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
            ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1))) *
          ((∏ n ∈ Finset.range N, (1 + PX ^ (n + 1))) *
            ∏ n ∈ Finset.range N, (1 - PX ^ (2 * n + 1)))))
      ((∏ j ∈ Finset.range N, (1 - PX ^ (j + 1))) *
        ∏ j ∈ Finset.range N, (1 - PX ^ (2 * (j + 1)))) := by
    simpa [mul_one] using eqLe_mul (eqLe_refl d _) (eqLe_mul heul heul)
  exact eqLe_trans h1 h2

/-! ### Part 5: Bridge from infinite tprod/tsum to finite sums and reps -/

private lemma multipliable_one_sub_X_mul (c : ℕ) (hc : 0 < c) :
    Multipliable (fun j : ℕ => (1 : PS) - PX ^ (c * (j + 1))) := by
  simp_rw [sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩
  intro m hm
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  norm_cast
  nlinarith

private lemma eqLe_tprod_one_sub_X_mul (c d N : ℕ) (hc : 0 < c) (hN : d < c * (N + 1)) :
    EqLe d
      (∏' j : ℕ, ((1 : PS) - PX ^ (c * (j + 1))))
      (∏ j ∈ Finset.range N, ((1 : PS) - PX ^ (c * (j + 1)))) := by
  intro m hm
  have hmult := multipliable_one_sub_X_mul c hc
  have ht1 : Filter.Tendsto
      (fun s : Finset ℕ => PowerSeries.coeff m (∏ j ∈ s, ((1 : PS) - PX ^ (c * (j + 1)))))
      Filter.atTop
      (nhds (PowerSeries.coeff m (∏' j : ℕ, ((1 : PS) - PX ^ (c * (j + 1)))))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) m).tendsto _).comp hmult.hasProd
  have ht2 : Filter.Tendsto
      (fun s : Finset ℕ => PowerSeries.coeff m (∏ j ∈ s, ((1 : PS) - PX ^ (c * (j + 1)))))
      Filter.atTop
      (nhds (PowerSeries.coeff m (∏ j ∈ Finset.range N, ((1 : PS) - PX ^ (c * (j + 1)))))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with s hs
    have hunion : s = Finset.range N ∪ (s \ Finset.range N) := (Finset.union_sdiff_of_subset hs).symm
    have hdisj : Disjoint (Finset.range N) (s \ Finset.range N) := Finset.disjoint_sdiff
    conv_rhs => rw [hunion, Finset.prod_union hdisj]
    have htail : EqLe m (∏ j ∈ s \ Finset.range N, ((1 : PS) - PX ^ (c * (j + 1)))) 1 := by
      refine eqLe_prod_one_eq_one _ _ _ fun j hj => ?_
      have hjge : N ≤ j := by
        have := (Finset.mem_sdiff.mp hj).2
        simp only [Finset.mem_range, not_lt] at this
        exact this
      exact eqLe_one_sub_X_pow m (c * (j + 1)) (by nlinarith)
    have hmul_eq := (eqLe_mul (eqLe_refl m (∏ j ∈ Finset.range N, ((1 : PS) - PX ^ (c * (j + 1))))) htail) m le_rfl
    rw [mul_one] at hmul_eq
    exact hmul_eq.symm
  exact tendsto_nhds_unique ht1 ht2

private lemma coeff_tsum_theta (c d : ℕ) (hc : 0 < c) :
    PowerSeries.coeff d (∑' x : ℤ, PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) =
      ∑ x ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), if c * x.natAbs ^ 2 = d then (1 : ℤ) else 0 := by
  have hfin : ∀ n : ℕ, ∀ x : ℤ, x ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) →
      PowerSeries.coeff n (PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) = 0 := by
    intro n x hx
    rw [PowerSeries.coeff_monomial, if_neg]
    intro heq
    apply hx
    have hle : x.natAbs ≤ n := by nlinarith
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsumm : Summable (fun x : ℤ => PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) := by
    rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    intro n
    exact (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
      (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) (hfin n)).summable
  have hhas : HasSum (fun x : ℤ => PowerSeries.coeff d (PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)))
      (PowerSeries.coeff d (∑' x : ℤ, PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ))) :=
    (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mp hsumm.hasSum d
  have hhas2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ)
    (s := Finset.Icc (-(d : ℤ)) (d : ℤ)) (hfin d)
  have heq := hhas.unique hhas2
  rw [heq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_monomial]
  by_cases h : c * x.natAbs ^ 2 = d
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private lemma eta_coeff_eq (m : ℕ) :
    PowerSeries.coeff m
      (PX * ((∏' j : ℕ, (1 - PX ^ (8 * (j + 1)))) * (∏' j : ℕ, (1 - PX ^ (16 * (j + 1)))))) =
    ∑ r ∈ Finset.range (2 * m + 2),
      ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
        if (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = m then (-1 : ℤ) ^ z.natAbs else 0 := by
  set N : ℕ := 2 * m + 2
  have h8 : EqLe m
      (∏' j : ℕ, (1 - PX ^ (8 * (j + 1))))
      (∏ j ∈ Finset.range N, (1 - PX ^ (8 * (j + 1)))) :=
    eqLe_tprod_one_sub_X_mul 8 m N (by decide) (by omega)
  have h16 : EqLe m
      (∏' j : ℕ, (1 - PX ^ (16 * (j + 1))))
      (∏ j ∈ Finset.range N, (1 - PX ^ (16 * (j + 1)))) :=
    eqLe_tprod_one_sub_X_mul 16 m N (by decide) (by omega)
  have hstep1 : PowerSeries.coeff m
      (PX * ((∏' j : ℕ, (1 - PX ^ (8 * (j + 1)))) * (∏' j : ℕ, (1 - PX ^ (16 * (j + 1)))))) =
      PowerSeries.coeff m
      (PX * ((∏ j ∈ Finset.range N, (1 - PX ^ (8 * (j + 1)))) *
        (∏ j ∈ Finset.range N, (1 - PX ^ (16 * (j + 1)))))) :=
    (eqLe_mul (eqLe_refl m PX) (eqLe_mul h8 h16)) m le_rfl
  rw [hstep1]
  have hexp_R : expand 8 (by decide)
      ((∏ j ∈ Finset.range N, (1 - PX ^ (j + 1))) *
        ∏ j ∈ Finset.range N, (1 - PX ^ (2 * (j + 1)))) =
      (∏ j ∈ Finset.range N, (1 - PX ^ (8 * (j + 1)))) *
        ∏ j ∈ Finset.range N, (1 - PX ^ (16 * (j + 1))) := by
    rw [map_mul, map_prod, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, expand_X_pow]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, expand_X_pow]
      congr 2; omega
  have hexp_L : expand 8 (by decide)
      ((∑ r ∈ Finset.range N, PX ^ (r * (r + 1) / 2)) *
        (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2))) =
      (∑ r ∈ Finset.range N, PX ^ (4 * r * (r + 1))) *
        (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (8 * z.natAbs ^ 2)) := by
    rw [map_mul, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [expand_X_pow]
      congr 1
      have hev := (Nat.even_mul_succ_self r).two_dvd
      have h84 : 8 * (r * (r + 1) / 2) = 4 * (2 * (r * (r + 1) / 2)) := by ring
      rw [h84, Nat.mul_div_cancel' hev]
      ring
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, expand_C, expand_X_pow]
  have heq_expand : PowerSeries.coeff m
      (PX * expand 8 (by decide)
        ((∏ j ∈ Finset.range N, (1 - PX ^ (j + 1))) *
          ∏ j ∈ Finset.range N, (1 - PX ^ (2 * (j + 1))))) =
      PowerSeries.coeff m
      (PX * expand 8 (by decide)
        ((∑ r ∈ Finset.range N, PX ^ (r * (r + 1) / 2)) *
          (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (z.natAbs ^ 2)))) := by
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ m' =>
      rw [← pow_one PX, mul_comm (PX ^ 1), mul_comm (PX ^ 1),
        PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
        if_pos (Nat.succ_le_succ (Nat.zero_le m')), if_pos (Nat.succ_le_succ (Nat.zero_le m')),
        Nat.add_sub_cancel]
      simp only [expand, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
        pow_one]
      split_ifs with hdiv
      · exact (base_eta_identity (m' + 1) N (by omega) (m' / 8) (by omega)).symm
      · rfl
  rw [← hexp_R, heq_expand, hexp_L]
  rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hterm : PX * PX ^ (4 * r * (r + 1)) *
      (PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (8 * z.natAbs ^ 2)) =
      PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ ((2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2) := by
    have hexp : 1 + 4 * r * (r + 1) + 8 * z.natAbs ^ 2 = (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 := by
      ring
    calc
      PX * PX ^ (4 * r * (r + 1)) *
          (PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (8 * z.natAbs ^ 2))
        = PowerSeries.C ((-1 : ℤ) ^ z.natAbs) *
          (PX ^ 1 * PX ^ (4 * r * (r + 1)) * PX ^ (8 * z.natAbs ^ 2)) := by ring
      _ = PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * PX ^ (1 + 4 * r * (r + 1) + 8 * z.natAbs ^ 2) := by
          rw [← pow_add, ← pow_add]
      _ = _ := by rw [hexp]
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = m
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

private lemma reps_eq_card_Icc (k p q r c m : ℕ)
    (hiff : ∀ x y z : ℤ, (p : ℤ) * x ^ 2 + q * y ^ 2 + r * z ^ 2 = k ↔
      (c : ℤ) * x ^ 2 + y ^ 2 + (if r = 8 ∨ r = 16 then 8 else 32) * z ^ 2 = m) :
    reps k p q r =
      ((Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ
        Finset.Icc (-(k : ℤ)) (k : ℤ)).filter fun t : ℤ × ℤ × ℤ =>
          (c : ℤ) * t.1 ^ 2 + t.2.1 ^ 2 + (if r = 8 ∨ r = 16 then 8 else 32) * t.2.2 ^ 2 = m).card := by
  unfold reps
  refine Finset.card_bij
    (fun t _ => ((t.1 : ℤ) - k, (t.2.1 : ℤ) - k, (t.2.2 : ℤ) - k)) ?_ ?_ ?_
  · rintro ⟨a, b, d⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨ha, hb, hd⟩, heq⟩ := ht
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, (hiff _ _ _).mp heq⟩
  · rintro ⟨a₁, b₁, d₁⟩ _ ⟨a₂, b₂, d₂⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
    obtain ⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩, heq⟩ := hu
    refine ⟨(Int.toNat (x + k), Int.toNat (y + k), Int.toNat (z + k)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      have e1 : ((Int.toNat (x + k) : ℕ) : ℤ) - k = x := by omega
      have e2 : ((Int.toNat (y + k) : ℕ) : ℤ) - k = y := by omega
      have e3 : ((Int.toNat (z + k) : ℕ) : ℤ) - k = z := by omega
      rw [e1, e2, e3]
      exact (hiff x y z).mpr heq
    · simp only [Prod.mk.injEq]
      omega

private lemma reps_eq_signed_box (k m c : ℕ) (hc : 0 < c) (hce : Even c) (hm : Odd m)
    (hkm : m ≤ k)
    (heq8 : ∀ x y z : ℤ,
      ((if Odd k then 2 else 8 : ℕ) : ℤ) * x ^ 2 +
        ((if Odd k then 1 else 2 : ℕ) : ℤ) * y ^ 2 +
        ((if Odd k then 8 else 16 : ℕ) : ℤ) * z ^ 2 = (k : ℤ) ↔
      (c : ℤ) * x ^ 2 + y ^ 2 + 8 * z ^ 2 = (m : ℤ))
    (heq32 : ∀ x y z : ℤ,
      ((if Odd k then 2 else 8 : ℕ) : ℤ) * x ^ 2 +
        ((if Odd k then 1 else 2 : ℕ) : ℤ) * y ^ 2 +
        ((if Odd k then 32 else 64 : ℕ) : ℤ) * z ^ 2 = (k : ℤ) ↔
      (c : ℤ) * x ^ 2 + y ^ 2 + 32 * z ^ 2 = (m : ℤ)) :
    (if Odd k then 2 * (reps k 2 1 32 : ℤ) - (reps k 2 1 8 : ℤ)
      else 2 * (reps k 8 2 64 : ℤ) - (reps k 8 2 16 : ℤ)) =
    2 * ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ∑ r ∈ Finset.range (2 * m + 2),
            ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
              if c * x.natAbs ^ 2 + (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = m
                then (-1 : ℤ) ^ z.natAbs else 0 := by
  let B := Finset.Icc (-(k : ℤ)) (k : ℤ)
  let S8 := (B ×ˢ B ×ˢ B).filter fun t : ℤ × ℤ × ℤ =>
    (c : ℤ) * t.1 ^ 2 + t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = (m : ℤ)
  let S32 := (B ×ˢ B ×ˢ B).filter fun t : ℤ × ℤ × ℤ =>
    (c : ℤ) * t.1 ^ 2 + t.2.1 ^ 2 + 32 * t.2.2 ^ 2 = (m : ℤ)
  have hreps8 : (if Odd k then reps k 2 1 8 else reps k 8 2 16) = S8.card := by
    by_cases hk : Odd k
    · simp only [hk, if_true]
      simpa [S8, B] using reps_eq_card_Icc k 2 1 8 c m (fun x y z => by simpa [hk] using heq8 x y z)
    · simp only [hk, if_false]
      simpa [S8, B] using reps_eq_card_Icc k 8 2 16 c m (fun x y z => by simpa [hk] using heq8 x y z)
  have hreps32 : (if Odd k then reps k 2 1 32 else reps k 8 2 64) = S32.card := by
    by_cases hk : Odd k
    · simp only [hk, if_true]
      simpa [S32, B] using reps_eq_card_Icc k 2 1 32 c m (fun x y z => by simpa [hk] using heq32 x y z)
    · simp only [hk, if_false]
      simpa [S32, B] using reps_eq_card_Icc k 8 2 64 c m (fun x y z => by simpa [hk] using heq32 x y z)
  have hdiff_eq : (if Odd k then 2 * (reps k 2 1 32 : ℤ) - (reps k 2 1 8 : ℤ)
      else 2 * (reps k 8 2 64 : ℤ) - (reps k 8 2 16 : ℤ)) =
      2 * (S32.card : ℤ) - (S8.card : ℤ) := by
    by_cases hk : Odd k
    · simp only [hk, if_true] at hreps8 hreps32 ⊢
      rw [hreps8, hreps32]
    · simp only [hk, if_false] at hreps8 hreps32 ⊢
      rw [hreps8, hreps32]
  rw [hdiff_eq]
  have hS32_eq : S32.card = (S8.filter fun t => Even t.2.2.natAbs).card := by
    refine Finset.card_bij (fun t _ => (t.1, t.2.1, 2 * t.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      simp only [S32, S8, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
      obtain ⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, _⟩, heq⟩ := ht
      have hz2 : (2 * z) ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hzabs : |2 * z| ≤ (m : ℤ) := by
        have hsq : |2 * z| ^ 2 ≤ (m : ℤ) := by rw [sq_abs]; exact hz2
        nlinarith [abs_nonneg (2 * z)]
      have hzbnd := abs_le.mp hzabs
      refine ⟨⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨by omega, by omega⟩⟩, by linarith⟩, ?_⟩
      rw [Int.natAbs_mul]
      exact even_two_mul _
    · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨x, y, w⟩ hu
      simp only [S8, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
      obtain ⟨⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hwl, hwu⟩⟩, heq⟩, hev⟩ := hu
      have h2dvd : (2 : ℤ) ∣ w := by
        obtain ⟨q, hq⟩ := hev
        have h2a : 2 ∣ w.natAbs := ⟨q, by omega⟩
        exact Int.natCast_dvd.mpr h2a
      obtain ⟨z, hz⟩ := h2dvd
      refine ⟨(x, y, z), ?_, ?_⟩
      · simp only [S32, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨by omega, by omega⟩⟩, by rw [hz] at heq; linarith⟩
      · simp only [Prod.mk.injEq, true_and]
        exact hz.symm
  have hsigned : 2 * (S32.card : ℤ) - (S8.card : ℤ) =
      ∑ t ∈ S8, (-1 : ℤ) ^ t.2.2.natAbs := by
    rw [hS32_eq]
    have hsplit := Finset.sum_filter_add_sum_filter_not S8 (fun t => Even t.2.2.natAbs)
      (fun t => (-1 : ℤ) ^ t.2.2.natAbs)
    have hpos : ∑ t ∈ S8.filter (fun t => Even t.2.2.natAbs), (-1 : ℤ) ^ t.2.2.natAbs =
        ((S8.filter (fun t => Even t.2.2.natAbs)).card : ℤ) := by
      have : ∀ t ∈ S8.filter (fun t => Even t.2.2.natAbs), (-1 : ℤ) ^ t.2.2.natAbs = 1 :=
        fun t ht => (Finset.mem_filter.mp ht).2.neg_one_pow
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg : ∑ t ∈ S8.filter (fun t => ¬ Even t.2.2.natAbs), (-1 : ℤ) ^ t.2.2.natAbs =
        -((S8.filter (fun t => ¬ Even t.2.2.natAbs)).card : ℤ) := by
      have : ∀ t ∈ S8.filter (fun t => ¬ Even t.2.2.natAbs), (-1 : ℤ) ^ t.2.2.natAbs = -1 :=
        fun t ht => (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ht).2).neg_one_pow
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hcard_sum : (S8.filter (fun t => Even t.2.2.natAbs)).card +
        (S8.filter (fun t => ¬ Even t.2.2.natAbs)).card = S8.card :=
      Finset.card_filter_add_card_filter_not _
    rw [← hsplit, hpos, hneg]
    omega
  rw [hsigned]
  have hy_odd : ∀ t ∈ S8, Odd t.2.1.natAbs := by
    rintro ⟨x, y, z⟩ ht
    have heq := (Finset.mem_filter.mp ht).2
    dsimp only at heq ⊢
    have hnat : c * x.natAbs ^ 2 + y.natAbs ^ 2 + 8 * z.natAbs ^ 2 = m := by
      zify
      simpa only [sq_abs, Int.natCast_natAbs] using heq
    obtain ⟨c', hc'⟩ := hce
    obtain ⟨m', hm'⟩ := hm
    have hc2 : c = 2 * c' := by omega
    have h2 : y.natAbs ^ 2 % 2 = 1 := by
      rw [hc2, hm'] at hnat
      have : 2 * (c' * x.natAbs ^ 2 + 4 * z.natAbs ^ 2) + y.natAbs ^ 2 = 2 * m' + 1 := by
        linarith
      omega
    rw [Nat.odd_iff]
    by_contra h
    have h0 : y.natAbs % 2 = 0 := by omega
    have hsq0 : y.natAbs ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
    omega
  have hsplit_y := Finset.sum_filter_add_sum_filter_not S8 (fun t => 0 < t.2.1)
    (fun t => (-1 : ℤ) ^ t.2.2.natAbs)
  have hneg_eq_pos : ∑ t ∈ S8.filter (fun t => ¬ 0 < t.2.1), (-1 : ℤ) ^ t.2.2.natAbs =
      ∑ t ∈ S8.filter (fun t => 0 < t.2.1), (-1 : ℤ) ^ t.2.2.natAbs := by
    refine Finset.sum_bij (fun t _ => (t.1, -t.2.1, t.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      have hne0 : y ≠ 0 := by
        intro h0
        have hodd := hy_odd (x, y, z) (Finset.mem_filter.mp ht).1
        dsimp only at hodd
        rw [h0] at hodd
        exact Nat.not_odd_zero hodd
      simp only [S8, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
      obtain ⟨⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩, heq⟩, hle⟩ := ht
      exact ⟨⟨⟨⟨hxl, hxu⟩, ⟨by omega, by omega⟩, ⟨hzl, hzu⟩⟩, by simpa [neg_sq] using heq⟩, by omega⟩
    · rintro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ hu
      simp only [S8, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hu
      obtain ⟨⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩, heq⟩, hpos⟩ := hu
      refine ⟨(x, -y, z), ?_, by simp⟩
      simp only [S8, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hxl, hxu⟩, ⟨by omega, by omega⟩, ⟨hzl, hzu⟩⟩, by simpa [neg_sq] using heq⟩, by omega⟩
    · rintro ⟨x, y, z⟩ _; rfl
  rw [← hsplit_y, hneg_eq_pos, ← two_mul]
  congr 1
  let T := (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.range (2 * m + 2) ×ˢ
      Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ)).filter
    fun u : ℤ × ℕ × ℤ => c * u.1.natAbs ^ 2 + (2 * u.2.1 + 1) ^ 2 + 8 * u.2.2.natAbs ^ 2 = m
  have hTsum : ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      ∑ r ∈ Finset.range (2 * m + 2),
        ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
          (if c * x.natAbs ^ 2 + (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = m
            then (-1 : ℤ) ^ z.natAbs else 0) =
      ∑ u ∈ T, (-1 : ℤ) ^ u.2.2.natAbs := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_product]
  rw [hTsum]
  refine Finset.sum_bij (fun t _ => (t.1, (t.2.1.natAbs - 1) / 2, t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ht
    have hodd := hy_odd (x, y, z) (Finset.mem_filter.mp ht).1
    dsimp only at hodd
    simp only [S8, B, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at ht ⊢
    obtain ⟨⟨_, heq⟩, hypos⟩ := ht
    have hnat : c * x.natAbs ^ 2 + y.natAbs ^ 2 + 8 * z.natAbs ^ 2 = m := by
      zify
      simpa only [sq_abs, Int.natCast_natAbs] using heq
    have hr_eq : 2 * ((y.natAbs - 1) / 2) + 1 = y.natAbs := by
      obtain ⟨r, hr⟩ := hodd; omega
    have hxle : x.natAbs ≤ m := by nlinarith only [hnat, hc]
    have hyle : y.natAbs ≤ m := by nlinarith only [hnat]
    have hzle : z.natAbs ≤ m := by nlinarith only [hnat]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩⟩, ?_⟩
    rw [hr_eq]
    exact hnat
  · rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ h
    have ht1p : 0 < y₁ := (Finset.mem_filter.mp ht₁).2
    have ht2p : 0 < y₂ := (Finset.mem_filter.mp ht₂).2
    have hodd1 : Odd y₁.natAbs := hy_odd (x₁, y₁, z₁) (Finset.mem_filter.mp ht₁).1
    have hodd2 : Odd y₂.natAbs := hy_odd (x₂, y₂, z₂) (Finset.mem_filter.mp ht₂).1
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨r₁, hr₁⟩ := hodd1
    obtain ⟨r₂, hr₂⟩ := hodd2
    omega
  · rintro ⟨x, r, z⟩ hu
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hu
    obtain ⟨_, heq⟩ := hu
    have hxle : x.natAbs ≤ m := by nlinarith only [heq, hc]
    have hyle : 2 * r + 1 ≤ m := by nlinarith only [heq]
    have hzle : z.natAbs ≤ m := by nlinarith only [heq]
    refine ⟨(x, (2 * r + 1 : ℤ), z), ?_, ?_⟩
    · simp only [S8, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, by omega⟩
      have heqZ : (c : ℤ) * (x.natAbs : ℤ) ^ 2 + ((2 * r + 1 : ℕ) : ℤ) ^ 2 +
          8 * (z.natAbs : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast heq
      simpa only [sq_abs, Int.natCast_natAbs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] using heqZ
    · simp only [Prod.mk.injEq, true_and, and_true]
      have hna : ((2 * (r : ℤ) + 1)).natAbs = 2 * r + 1 := by omega
      rw [hna]
      omega
  · rintro ⟨x, y, z⟩ _; rfl

end OMA.P_oeis_a003273_R1_H1

theorem OMA.solution : OMA.R_oeis_a003273_R1.H1 := by
  open OMA.S_oeis_a003273 OMA.P_oeis_a003273_R1_H1 in
  open scoped PowerSeries.WithPiTopology in
  intro k hsq
  dsimp only
  set m : ℕ := if Odd k then k else k / 2
  set c : ℕ := if Odd k then 2 else 4
  have hc : 0 < c := by dsimp [c]; split_ifs <;> decide
  have hce : Even c := by dsimp [c]; split_ifs <;> decide
  have hm : Odd m := by
    dsimp [m]
    by_cases hk : Odd k
    · simp [hk]
    · simp only [hk, if_false]
      have hev : Even k := Nat.not_odd_iff_even.mp hk
      obtain ⟨q, hq⟩ := hev
      have hqeq : k / 2 = q := by omega
      rw [hqeq]
      by_contra hnot
      obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
      have h4 : 2 * 2 ∣ k := ⟨r, by omega⟩
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 h4)
  have hkm : m ≤ k := by dsimp [m]; split_ifs <;> omega
  have heq8 : ∀ x y z : ℤ,
      ((if Odd k then 2 else 8 : ℕ) : ℤ) * x ^ 2 +
        ((if Odd k then 1 else 2 : ℕ) : ℤ) * y ^ 2 +
        ((if Odd k then 8 else 16 : ℕ) : ℤ) * z ^ 2 = (k : ℤ) ↔
      (c : ℤ) * x ^ 2 + y ^ 2 + 8 * z ^ 2 = (m : ℤ) := by
    intro x y z
    dsimp [c, m]
    by_cases hk : Odd k
    · simp [hk]
    · simp only [hk, if_false]
      have hev : 2 * (k / 2) = k := Nat.mul_div_cancel' (Nat.not_odd_iff_even.mp hk).two_dvd
      omega
  have heq32 : ∀ x y z : ℤ,
      ((if Odd k then 2 else 8 : ℕ) : ℤ) * x ^ 2 +
        ((if Odd k then 1 else 2 : ℕ) : ℤ) * y ^ 2 +
        ((if Odd k then 32 else 64 : ℕ) : ℤ) * z ^ 2 = (k : ℤ) ↔
      (c : ℤ) * x ^ 2 + y ^ 2 + 32 * z ^ 2 = (m : ℤ) := by
    intro x y z
    dsimp [c, m]
    by_cases hk : Odd k
    · simp [hk]
    · simp only [hk, if_false]
      have hev : 2 * (k / 2) = k := Nat.mul_div_cancel' (Nat.not_odd_iff_even.mp hk).two_dvd
      omega
  rw [reps_eq_signed_box k m c hc hce hm hkm heq8 heq32]
  congr 1
  rw [PowerSeries.coeff_mul]
  have hconv :
      ∑ p ∈ anti m,
        PowerSeries.coeff p.1
          (PX * ((∏' j : ℕ, (1 - PX ^ (8 * (j + 1)))) * (∏' j : ℕ, (1 - PX ^ (16 * (j + 1)))))) *
        PowerSeries.coeff p.2
          (∑' x : ℤ, PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) =
      ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ∑ r ∈ Finset.range (2 * m + 2),
          ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
            if c * x.natAbs ^ 2 + (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = m
              then (-1 : ℤ) ^ z.natAbs else 0 := by
    have hstep : ∀ p ∈ anti m,
        PowerSeries.coeff p.1
          (PX * ((∏' j : ℕ, (1 - PX ^ (8 * (j + 1)))) * (∏' j : ℕ, (1 - PX ^ (16 * (j + 1)))))) *
        PowerSeries.coeff p.2
          (∑' x : ℤ, PowerSeries.monomial (c * x.natAbs ^ 2) (1 : ℤ)) =
        ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ∑ r ∈ Finset.range (2 * m + 2),
            ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
              if c * x.natAbs ^ 2 = p.2 ∧ (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = p.1
                then (-1 : ℤ) ^ z.natAbs else 0 := by
      intro p hp
      have hsum : p.1 + p.2 = m := mem_anti.mp hp
      have hp1 : p.1 ≤ m := by omega
      have hp2 : p.2 ≤ m := by omega
      rw [eta_coeff_eq p.1, coeff_tsum_theta c p.2 hc]
      have hx_widen :
          ∑ x ∈ Finset.Icc (-(p.2 : ℤ)) (p.2 : ℤ), (if c * x.natAbs ^ 2 = p.2 then (1 : ℤ) else 0) =
          ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (if c * x.natAbs ^ 2 = p.2 then (1 : ℤ) else 0) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun x _ hnx => ?_
        rw [if_neg]
        intro heq
        apply hnx
        have : x.natAbs ≤ p.2 := by nlinarith
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hrz_widen :
          ∑ r ∈ Finset.range (2 * p.1 + 2),
            ∑ z ∈ Finset.Icc (-(2 * p.1 + 2 : ℤ)) (2 * p.1 + 2 : ℤ),
              (if (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = p.1 then (-1 : ℤ) ^ z.natAbs else 0) =
          ∑ r ∈ Finset.range (2 * m + 2),
            ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
              (if (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = p.1 then (-1 : ℤ) ^ z.natAbs else 0) := by
        trans (∑ r ∈ Finset.range (2 * p.1 + 2),
            ∑ z ∈ Finset.Icc (-(2 * m + 2 : ℤ)) (2 * m + 2 : ℤ),
              (if (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = p.1 then (-1 : ℤ) ^ z.natAbs else 0))
        · refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun z _ hnz => ?_
          rw [if_neg]; intro heq; apply hnz
          have : z.natAbs ≤ p.1 := by nlinarith
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnr => ?_
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [if_neg]; intro heq; apply hnr
          have : r ≤ p.1 := by nlinarith
          exact Finset.mem_range.mpr (by omega)
      rw [hx_widen, hrz_widen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h1 : c * x.natAbs ^ 2 = p.2 <;>
        by_cases h2 : (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = p.1 <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases htot : c * x.natAbs ^ 2 + (2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2 = m
    · rw [if_pos htot]
      have hmem : ((2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2, c * x.natAbs ^ 2) ∈ anti m :=
        mem_anti.mpr (by omega)
      rw [Finset.sum_eq_single ((2 * r + 1) ^ 2 + 8 * z.natAbs ^ 2, c * x.natAbs ^ 2)]
      · simp
      · intro p _ hne
        rw [if_neg]
        intro ⟨h2, h1⟩
        exact hne (Prod.ext h1.symm h2.symm)
      · intro hnm
        exact False.elim (hnm hmem)
    · rw [if_neg htot]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg]
      intro ⟨h2, h1⟩
      have hsum : p.1 + p.2 = m := mem_anti.mp hp
      exact htot (by omega)
  exact hconv.symm
