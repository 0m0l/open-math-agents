import OMAReductions.R_PartitionParity_ahlgren_odd_R1_H2_R1

/-!
Jacobi's mod-2 triple product identity `pent ^ 3 = sum_{j >= 0} X ^ (j * (j + 1) / 2)`
in `PowerSeries (ZMod 2)`, proved via Euler's pentagonal number theorem and Gauss's
finite polynomial form of the triple product over `PowerSeries ℤ`.
-/

open Finset
open scoped Classical

private noncomputable def Q (n : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range n, (1 - PowerSeries.X ^ (k + 1))

private lemma Q_zero : Q 0 = 1 := by simp [Q]

private lemma Q_succ (n : ℕ) : Q (n + 1) = Q n * (1 - PowerSeries.X ^ (n + 1)) := by
  simp [Q, Finset.prod_range_succ]

private lemma coeff_zero_mul (f g : PowerSeries ℤ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff]

private lemma Q_coeff_zero (n : ℕ) : PowerSeries.coeff 0 (Q n) = 1 := by
  induction n with
  | zero => simp [Q_zero]
  | succ k ih =>
    rw [Q_succ, coeff_zero_mul, ih, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    simp

private def ModEqPS (m : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ k ≤ m, PowerSeries.coeff k f = PowerSeries.coeff k g

private lemma ModEqPS_refl (m : ℕ) (f : PowerSeries ℤ) : ModEqPS m f f :=
  fun _ _ => rfl

private lemma ModEqPS_symm {m : ℕ} {f g : PowerSeries ℤ} (h : ModEqPS m f g) : ModEqPS m g f :=
  fun k hk => (h k hk).symm

private lemma ModEqPS_trans {m : ℕ} {f g h : PowerSeries ℤ}
    (h1 : ModEqPS m f g) (h2 : ModEqPS m g h) : ModEqPS m f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma ModEqPS_add {m : ℕ} {f₁ g₁ f₂ g₂ : PowerSeries ℤ}
    (h1 : ModEqPS m f₁ g₁) (h2 : ModEqPS m f₂ g₂) : ModEqPS m (f₁ + f₂) (g₁ + g₂) := by
  intro k hk
  rw [map_add, map_add, h1 k hk, h2 k hk]

private lemma ModEqPS_mul {m : ℕ} {f₁ g₁ f₂ g₂ : PowerSeries ℤ}
    (h1 : ModEqPS m f₁ g₁) (h2 : ModEqPS m f₂ g₂) : ModEqPS m (f₁ * f₂) (g₁ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = k := by simpa using hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma ModEqPS_sum {ι : Type*} (s : Finset ι) {m : ℕ} (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, ModEqPS m (f i) (g i)) : ModEqPS m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k hk

private lemma coeff_mul_X_pow_of_lt {k d : ℕ} (h : k < d) (f : PowerSeries ℤ) :
    PowerSeries.coeff k (f * PowerSeries.X ^ d) = 0 := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

private lemma ModEqPS_mul_one_sub_X_pow {m d : ℕ} (hd : m < d) (f : PowerSeries ℤ) :
    ModEqPS m (f * (1 - PowerSeries.X ^ d)) f := by
  intro k hk
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow_of_lt (by omega), sub_zero]

private lemma ModEqPS_Q_of_ge {m n : ℕ} (hn : m ≤ n) : ModEqPS m (Q n) (Q m) := by
  induction n, hn using Nat.le_induction with
  | base => exact ModEqPS_refl m _
  | succ k hk ih =>
    rw [Q_succ]
    exact ModEqPS_trans (ModEqPS_mul_one_sub_X_pow (by omega) _) ih

private lemma ModEqPS_Q_eq {m n₁ n₂ : ℕ} (h1 : m ≤ n₁) (h2 : m ≤ n₂) :
    ModEqPS m (Q n₁) (Q n₂) :=
  ModEqPS_trans (ModEqPS_Q_of_ge h1) (ModEqPS_symm (ModEqPS_Q_of_ge h2))

private lemma ModEqPS_cancel {m : ℕ} {u v f g : PowerSeries ℤ}
    (hu0 : PowerSeries.coeff 0 u = 1) (huv : ModEqPS m u v)
    (hfg : ModEqPS m (u * f) (v * g)) : ModEqPS m f g := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have heq := hfg k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    have hmem : (0, k) ∈ HasAntidiagonal.antidiagonal k := by simp
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at heq
    have hsum_eq :
        ∑ p ∈ (HasAntidiagonal.antidiagonal k).erase (0, k), PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 f =
        ∑ p ∈ (HasAntidiagonal.antidiagonal k).erase (0, k), PowerSeries.coeff p.1 v * PowerSeries.coeff p.2 g := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (0, k) := (Finset.mem_erase.mp hp).1
      have hadd : p.1 + p.2 = k := by simpa using (Finset.mem_erase.mp hp).2
      have hp1_ne : p.1 ≠ 0 := by
        intro h0
        apply hne
        exact Prod.ext h0 (by omega)
      have hp2_lt : p.2 < k := by omega
      rw [huv p.1 (by omega), ih p.2 hp2_lt (by omega)]
    rw [hsum_eq] at heq
    have h0 : PowerSeries.coeff 0 u * PowerSeries.coeff k f =
        PowerSeries.coeff 0 v * PowerSeries.coeff k g := by linarith
    have hv0 : PowerSeries.coeff 0 v = 1 := (huv 0 (Nat.zero_le m)).symm.trans hu0
    rw [hu0, hv0, one_mul, one_mul] at h0
    exact h0

private def triExp (N r : ℕ) : ℕ :=
  (((r : ℤ) - (N : ℤ)) * ((r : ℤ) - (N : ℤ) + 1) / 2).toNat

private lemma two_mul_triExp (N r : ℕ) :
    2 * (triExp N r : ℤ) = ((r : ℤ) - (N : ℤ)) * ((r : ℤ) - (N : ℤ) + 1) := by
  set z : ℤ := (r : ℤ) - (N : ℤ)
  have hnn : 0 ≤ z * (z + 1) := by
    rcases le_or_gt 0 z with hz | hz
    · nlinarith
    · nlinarith
  have heven : Even (z * (z + 1)) := Int.even_mul_succ_self z
  have hdiv_nn : 0 ≤ z * (z + 1) / 2 := Int.ediv_nonneg hnn (by norm_num)
  dsimp only [triExp]
  rw [Int.toNat_of_nonneg hdiv_nn]
  exact Int.two_mul_ediv_two_of_even heven

private lemma triExp_zero (N : ℕ) : triExp N 0 = N * (N - 1) / 2 := by
  have h := two_mul_triExp N 0
  have hnat : 2 * (N * (N - 1) / 2) = N * (N - 1) := by
    have hev : Even (N * (N - 1)) := by
      cases N with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [mul_comm]
        exact Nat.even_mul_succ_self k
    exact Nat.two_mul_div_two_of_even hev
  have hnatZ : (2 : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
    cases N with
    | zero => simp
    | succ k =>
      have : (2 : ℕ) * ((k + 1) * k / 2) = (k + 1) * k := hnat
      have hZ : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
        exact_mod_cast this
      simpa using hZ
  have heq : (triExp N 0 : ℤ) = ((N * (N - 1) / 2 : ℕ) : ℤ) := by
    push_cast at h
    nlinarith
  exact_mod_cast heq

private lemma triExp_step {N r : ℕ} (hN : 1 ≤ N) :
    r + triExp N r = (N - 1) + triExp N (r + 1) := by
  have h1 := two_mul_triExp N r
  have h2 := two_mul_triExp N (r + 1)
  have hN' : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  have heq : ((r + triExp N r : ℕ) : ℤ) = (((N - 1) + triExp N (r + 1) : ℕ) : ℤ) := by
    push_cast at h2 ⊢
    rw [hN']
    linarith
  exact_mod_cast heq

private noncomputable def P (N : ℕ) : Polynomial (PowerSeries ℤ) :=
  (∏ k ∈ Finset.range N, (1 - Polynomial.C (PowerSeries.X ^ (k + 1)) * Polynomial.X)) *
  (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (PowerSeries.X ^ k)))

private lemma P_natDegree_le (N : ℕ) : (P N).natDegree ≤ 2 * N := by
  dsimp only [P]
  have hdeg1 :
      (∏ k ∈ Finset.range N, (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * Polynomial.X)).natDegree ≤ N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ Finset.range N, (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * Polynomial.X).natDegree
        ≤ ∑ _k ∈ Finset.range N, 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = N := by simp
  have hdeg2 :
      (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ k))).natDegree ≤ N := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ Finset.range N, (Polynomial.X - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ k)).natDegree
        ≤ ∑ _k ∈ Finset.range N, 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      _ = N := by simp
  exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma P_func_eq {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.X - Polynomial.C (PowerSeries.X ^ (N - 1))) *
      (P N).comp (Polynomial.C PowerSeries.X * Polynomial.X) =
    -(Polynomial.C (PowerSeries.X ^ (N - 1)) *
      (1 - Polynomial.C (PowerSeries.X ^ (N + 1)) * Polynomial.X)) * P N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [show M.succ - 1 = M by omega, show M.succ = M + 1 from rfl]
  dsimp only [P]
  set q : PowerSeries ℤ := PowerSeries.X
  set s : Polynomial (PowerSeries ℤ) := Polynomial.C q * Polynomial.X
  have hcomp_mul : ∀ A B : Polynomial (PowerSeries ℤ), (A * B).comp s = A.comp s * B.comp s :=
    fun A B => Polynomial.mul_comp A B s
  have hcomp_prod : ∀ (t : Finset ℕ) (f : ℕ → Polynomial (PowerSeries ℤ)),
      (∏ k ∈ t, f k).comp s = ∏ k ∈ t, (f k).comp s := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hcomp_mul, ih]
  rw [hcomp_mul, hcomp_prod, hcomp_prod]
  have h1 :
      (∏ k ∈ Finset.range (M + 1), (1 - Polynomial.C (q ^ (k + 1)) * Polynomial.X).comp s) =
      (∏ k ∈ Finset.range M, (1 - Polynomial.C (q ^ (k + 2)) * Polynomial.X)) *
        (1 - Polynomial.C (q ^ (M + 2)) * Polynomial.X) := by
    rw [Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      simp only [s, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, pow_succ]
    · simp only [s, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, pow_succ]
  have h2 :
      (∏ k ∈ Finset.range (M + 1), (Polynomial.X - Polynomial.C (q ^ k)).comp s) =
      (Polynomial.C q * Polynomial.X - 1) *
        (Polynomial.C (q ^ M) * ∏ k ∈ Finset.range M, (Polynomial.X - Polynomial.C (q ^ k))) := by
    rw [Finset.prod_range_succ']
    have hhead : (Polynomial.X - Polynomial.C (q ^ 0)).comp s = Polynomial.C q * Polynomial.X - 1 := by
      simp [s]
    have htail :
        (∏ k ∈ Finset.range M, (Polynomial.X - Polynomial.C (q ^ (k + 1))).comp s) =
        Polynomial.C (q ^ M) * ∏ k ∈ Finset.range M, (Polynomial.X - Polynomial.C (q ^ k)) := by
      have hterm : ∀ k : ℕ,
          (Polynomial.X - Polynomial.C (q ^ (k + 1))).comp s =
          Polynomial.C q * (Polynomial.X - Polynomial.C (q ^ k)) := by
        intro k
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, pow_succ',
          map_mul, mul_sub]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow]
    rw [hhead, htail, mul_comm]
  have h1_orig :
      (∏ k ∈ Finset.range (M + 1), (1 - Polynomial.C (q ^ (k + 1)) * Polynomial.X)) =
      (1 - Polynomial.C q * Polynomial.X) *
        (∏ k ∈ Finset.range M, (1 - Polynomial.C (q ^ (k + 2)) * Polynomial.X)) := by
    rw [Finset.prod_range_succ', mul_comm]
    simp only [zero_add, pow_one]
  have h2_orig :
      (∏ k ∈ Finset.range (M + 1), (Polynomial.X - Polynomial.C (q ^ k))) =
      (∏ k ∈ Finset.range M, (Polynomial.X - Polynomial.C (q ^ k))) *
        (Polynomial.X - Polynomial.C (q ^ M)) := by
    rw [Finset.prod_range_succ]
  rw [h1, h2, h1_orig, h2_orig]
  ring

private lemma coeff_comp_C_mul_X (f : Polynomial (PowerSeries ℤ)) (q : PowerSeries ℤ) (k : ℕ) :
    (f.comp (Polynomial.C q * Polynomial.X)).coeff k = q ^ k * f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

private lemma P_coeff_recurrence {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (hr : r < 2 * N) :
    PowerSeries.X ^ (N - 1) * (1 - PowerSeries.X ^ (r + 1)) * (P N).coeff (r + 1) =
    -(PowerSeries.X ^ r * (1 - PowerSeries.X ^ (2 * N - r)) * (P N).coeff r) := by
  have hfeq := congrArg (fun F => F.coeff (r + 1)) (P_func_eq hN)
  set q : PowerSeries ℤ := PowerSeries.X
  have hlhs :
      ((Polynomial.X - Polynomial.C (q ^ (N - 1))) * (P N).comp (Polynomial.C q * Polynomial.X)).coeff (r + 1) =
      q ^ r * (P N).coeff r - q ^ (N + r) * (P N).coeff (r + 1) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← mul_assoc, ← pow_add,
      show N - 1 + (r + 1) = N + r by omega]
  have hrhs :
      (-(Polynomial.C (q ^ (N - 1)) * (1 - Polynomial.C (q ^ (N + 1)) * Polynomial.X)) * P N).coeff (r + 1) =
      q ^ (2 * N) * (P N).coeff r - q ^ (N - 1) * (P N).coeff (r + 1) := by
    have hexp :
        -(Polynomial.C (q ^ (N - 1)) * (1 - Polynomial.C (q ^ (N + 1)) * Polynomial.X)) * P N =
        Polynomial.C (q ^ (2 * N)) * (Polynomial.X * P N) - Polynomial.C (q ^ (N - 1)) * P N := by
      have hpow : q ^ (N - 1) * q ^ (N + 1) = q ^ (2 * N) := by
        rw [← pow_add, show N - 1 + (N + 1) = 2 * N by omega]
      calc -(Polynomial.C (q ^ (N - 1)) * (1 - Polynomial.C (q ^ (N + 1)) * Polynomial.X)) * P N
          = Polynomial.C (q ^ (N - 1) * q ^ (N + 1)) * (Polynomial.X * P N) -
              Polynomial.C (q ^ (N - 1)) * P N := by
            rw [map_mul]; ring
        _ = Polynomial.C (q ^ (2 * N)) * (Polynomial.X * P N) - Polynomial.C (q ^ (N - 1)) * P N := by
            rw [hpow]
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hfeq
  have h1 : q ^ (N - 1) * (1 - q ^ (r + 1)) = q ^ (N - 1) - q ^ (N + r) := by
    rw [mul_sub, mul_one, ← pow_add, show N - 1 + (r + 1) = N + r by omega]
  have h2 : q ^ r * (1 - q ^ (2 * N - r)) = q ^ r - q ^ (2 * N) := by
    rw [mul_sub, mul_one, ← pow_add, show r + (2 * N - r) = 2 * N by omega]
  rw [h1, h2]
  linear_combination hfeq

private lemma P_coeff_zero (N : ℕ) :
    (P N).coeff 0 = (-1 : PowerSeries ℤ) ^ N * PowerSeries.X ^ (triExp N 0) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  have h1 : (∏ k ∈ Finset.range N, Polynomial.eval 0 (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) * Polynomial.X)) = 1 := by
    simp
  have h2 :
      (∏ k ∈ Finset.range N, Polynomial.eval 0 (Polynomial.X - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ k))) =
      (-1 : PowerSeries ℤ) ^ N * PowerSeries.X ^ (∑ k ∈ Finset.range N, k) := by
    have hterm : ∀ k : ℕ, Polynomial.eval 0 (Polynomial.X - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ k)) =
        (-1 : PowerSeries ℤ) * PowerSeries.X ^ k := by
      intro k; simp
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [h1, one_mul, h2, triExp_zero, Finset.sum_range_id]

private lemma P_coeff_formula {N : ℕ} (hN : 1 ≤ N) :
    ∀ r ≤ 2 * N,
      Q r * Q (2 * N - r) * (P N).coeff r =
        (-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r) * Q (2 * N) := by
  intro r hr
  induction r with
  | zero =>
    simp only [Nat.sub_zero, add_zero, Q_zero, one_mul, P_coeff_zero]
    ring
  | succ k ih =>
    have hk : k < 2 * N := by omega
    have hrec := P_coeff_recurrence hN hk
    have hstep := congrArg (fun t => Q k * Q (2 * N - (k + 1)) * t) hrec
    have hQ1 : Q k * (1 - PowerSeries.X ^ (k + 1)) = Q (k + 1) := (Q_succ k).symm
    have hQ2 : Q (2 * N - (k + 1)) * (1 - PowerSeries.X ^ (2 * N - k)) = Q (2 * N - k) := by
      have hsub : 2 * N - (k + 1) + 1 = 2 * N - k := by omega
      rw [← hsub, Q_succ]
    have hlhs :
        Q k * Q (2 * N - (k + 1)) *
          (PowerSeries.X ^ (N - 1) * (1 - PowerSeries.X ^ (k + 1)) * (P N).coeff (k + 1)) =
        PowerSeries.X ^ (N - 1) * (Q (k + 1) * Q (2 * N - (k + 1)) * (P N).coeff (k + 1)) := by
      rw [← hQ1]; ring
    have hrhs :
        Q k * Q (2 * N - (k + 1)) *
          (-(PowerSeries.X ^ k * (1 - PowerSeries.X ^ (2 * N - k)) * (P N).coeff k)) =
        PowerSeries.X ^ (N - 1) *
          ((-1 : PowerSeries ℤ) ^ (N + (k + 1)) * PowerSeries.X ^ (triExp N (k + 1)) * Q (2 * N)) := by
      have heq1 :
          Q k * Q (2 * N - (k + 1)) *
            (-(PowerSeries.X ^ k * (1 - PowerSeries.X ^ (2 * N - k)) * (P N).coeff k)) =
          -(PowerSeries.X ^ k * (Q k * Q (2 * N - k) * (P N).coeff k)) := by
        rw [← hQ2]; ring
      rw [heq1, ih (by omega)]
      have hpow : (PowerSeries.X : PowerSeries ℤ) ^ k * PowerSeries.X ^ (triExp N k) =
          PowerSeries.X ^ (N - 1) * PowerSeries.X ^ (triExp N (k + 1)) := by
        rw [← pow_add, ← pow_add, triExp_step hN]
      have hsign : -((-1 : PowerSeries ℤ) ^ (N + k)) = (-1 : PowerSeries ℤ) ^ (N + (k + 1)) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      calc -(PowerSeries.X ^ k * ((-1 : PowerSeries ℤ) ^ (N + k) * PowerSeries.X ^ (triExp N k) * Q (2 * N)))
          = -((-1 : PowerSeries ℤ) ^ (N + k)) * (PowerSeries.X ^ k * PowerSeries.X ^ (triExp N k)) * Q (2 * N) := by
            ring
        _ = (-1 : PowerSeries ℤ) ^ (N + (k + 1)) *
              (PowerSeries.X ^ (N - 1) * PowerSeries.X ^ (triExp N (k + 1))) * Q (2 * N) := by
            rw [hsign, hpow]
        _ = PowerSeries.X ^ (N - 1) *
              ((-1 : PowerSeries ℤ) ^ (N + (k + 1)) * PowerSeries.X ^ (triExp N (k + 1)) * Q (2 * N)) := by
            ring
    rw [hlhs, hrhs] at hstep
    exact mul_left_cancel₀ (pow_ne_zero (N - 1) PowerSeries.X_ne_zero) hstep

private lemma P_deriv_eval_one {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.derivative (P N)).eval 1 = Q N * Q (N - 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [show M.succ - 1 = M by omega]
  have hfac : P (M + 1) = (Polynomial.X - 1) *
      ((∏ k ∈ Finset.range (M + 1), (1 - Polynomial.C (PowerSeries.X ^ (k + 1)) * Polynomial.X)) *
       (∏ k ∈ Finset.range M, (Polynomial.X - Polynomial.C (PowerSeries.X ^ (k + 1))))) := by
    dsimp only [P]
    have h2 :
        (∏ k ∈ Finset.range (M + 1), (Polynomial.X - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ k))) =
        (∏ k ∈ Finset.range M, (Polynomial.X - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (k + 1)))) *
          (Polynomial.X - 1) := by
      rw [Finset.prod_range_succ']
      simp
    rw [h2]
    ring
  rw [show M.succ = M + 1 from rfl, hfac, Polynomial.derivative_mul, Polynomial.eval_add]
  have hlin : Polynomial.derivative (Polynomial.X - 1 : Polynomial (PowerSeries ℤ)) = 1 := by
    simp
  rw [hlin]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, zero_mul, add_zero, one_mul, Polynomial.eval_prod]
  dsimp only [Q]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => by simp

private lemma P_deriv_eval_one_eq_sum (N : ℕ) :
    (Polynomial.derivative (P N)).eval 1 =
      ∑ r ∈ Finset.range (2 * N + 1), (r : PowerSeries ℤ) * (P N).coeff r := by
  have hdeg : (Polynomial.derivative (P N)).natDegree < 2 * N + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_derivative_le (P N)) (by have := P_natDegree_le N; omega)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  simp only [one_pow, mul_one, Polynomial.coeff_derivative]
  have htop : (P N).coeff (2 * N + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (P_natDegree_le N) (Nat.lt_succ_self _))
  rw [Finset.sum_range_succ, htop, zero_mul, add_zero]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => by push_cast; ring

private lemma ModEqPS_Q_pentagonal (m : ℕ) :
    ModEqPS m (Q (2 * m + 2)) (PowerSeries.pentagonalSeries ℤ) := by
  intro k hk
  obtain ⟨s, hs_eq⟩ := Filter.eventually_atTop.mp (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (R := ℤ) k)
  let t : Finset ℕ := s ∪ Finset.range (2 * m + 2)
  have ht_eq : (∏ i ∈ t, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff k =
      (PowerSeries.pentagonalSeries ℤ).coeff k := hs_eq t Finset.subset_union_left
  have hdiff : t = Finset.range (2 * m + 2) ∪ (t \ Finset.range (2 * m + 2)) :=
    (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
  have hdisj : Disjoint (Finset.range (2 * m + 2)) (t \ Finset.range (2 * m + 2)) :=
    Finset.disjoint_sdiff
  have hprod_split :
      (∏ i ∈ t, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) =
      Q (2 * m + 2) * ∏ i ∈ t \ Finset.range (2 * m + 2), (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) := by
    conv_lhs => rw [hdiff]
    rw [Finset.prod_union hdisj, Q]
  have htail_one : ∀ u : Finset ℕ, (∀ i ∈ u, k < i + 1) →
      ModEqPS k (∏ i ∈ u, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) 1 := by
    intro u hu
    induction u using Finset.induction_on with
    | empty => exact ModEqPS_refl k 1
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha, mul_comm]
      have h1 := ModEqPS_mul_one_sub_X_pow (hu a (Finset.mem_insert_self a u))
        (∏ i ∈ u, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ))
      exact ModEqPS_trans h1 (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
  have hmod := ModEqPS_mul (ModEqPS_refl k (Q (2 * m + 2)))
    (htail_one (t \ Finset.range (2 * m + 2)) fun i hi => by
      have hnot : i ∉ Finset.range (2 * m + 2) := (Finset.mem_sdiff.mp hi).2
      rw [Finset.mem_range] at hnot
      omega)
  rw [mul_one, ← hprod_split] at hmod
  exact (hmod k le_rfl).symm.trans ht_eq

private lemma jacobi_int_coeff (m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.pentagonalSeries ℤ) ^ 3) =
      if h : ∃ j : ℕ, 2 * m = j * (j + 1) then (-1 : ℤ) ^ h.choose * (2 * (h.choose : ℤ) + 1) else 0 := by
  set N : ℕ := 2 * m + 2
  have hN1 : 1 ≤ N := by omega
  have hpent : ModEqPS m (Q N ^ 3) ((PowerSeries.pentagonalSeries ℤ) ^ 3) := by
    have h1 := ModEqPS_Q_pentagonal m
    simpa only [pow_three] using ModEqPS_mul h1 (ModEqPS_mul h1 h1)
  have hQ_step : ModEqPS m (Q N ^ 3) (Q N * (Q N * Q (N - 1))) := by
    have h1 : ModEqPS m (Q N) (Q (N - 1)) := ModEqPS_Q_eq (by omega) (by omega)
    simpa only [pow_three, mul_assoc] using ModEqPS_mul (ModEqPS_refl m (Q N)) (ModEqPS_mul (ModEqPS_refl m (Q N)) h1)
  have hsum_ident :
      Q N * (Q N * Q (N - 1)) =
      ∑ r ∈ Finset.range (2 * N + 1), (r : PowerSeries ℤ) * (Q N * (P N).coeff r) := by
    rw [← P_deriv_eval_one hN1, P_deriv_eval_one_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hterm_mod : ∀ r ∈ Finset.range (2 * N + 1),
      ModEqPS m (Q N * (P N).coeff r) ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r)) := by
    intro r hr
    have hr_le : r ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hform := P_coeff_formula hN1 r hr_le
    have hmul : Q r * Q (2 * N - r) * (Q N * (P N).coeff r) =
        Q N * Q (2 * N) * ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r)) := by
      calc Q r * Q (2 * N - r) * (Q N * (P N).coeff r)
          = Q N * (Q r * Q (2 * N - r) * (P N).coeff r) := by ring
        _ = Q N * ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r) * Q (2 * N)) := by
            rw [hform]
        _ = Q N * Q (2 * N) * ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r)) := by
            ring
    by_cases hle : triExp N r ≤ m
    · have hdist : m ≤ r ∧ m ≤ 2 * N - r := by
        have h2 := two_mul_triExp N r
        have hleZ : (triExp N r : ℤ) ≤ (m : ℤ) := by exact_mod_cast hle
        set z : ℤ := (r : ℤ) - (N : ℤ)
        have hz_bound : -((m : ℤ) + 1) ≤ z ∧ z ≤ (m : ℤ) := by
          constructor <;> nlinarith
        omega
      have hu0 : PowerSeries.coeff 0 (Q r * Q (2 * N - r)) = 1 := by
        rw [coeff_zero_mul, Q_coeff_zero, Q_coeff_zero, mul_one]
      have huv : ModEqPS m (Q r * Q (2 * N - r)) (Q N * Q (2 * N)) :=
        ModEqPS_mul (ModEqPS_Q_eq hdist.1 (by omega)) (ModEqPS_Q_eq hdist.2 (by omega))
      exact ModEqPS_cancel hu0 huv (hmul ▸ ModEqPS_refl m _)
    · have hgt : m < triExp N r := by omega
      have hu0 : PowerSeries.coeff 0 (Q r * Q (2 * N - r)) = 1 := by
        rw [coeff_zero_mul, Q_coeff_zero, Q_coeff_zero, mul_one]
      have hzero1 : ModEqPS m (Q r * Q (2 * N - r) * (Q N * (P N).coeff r)) (Q r * Q (2 * N - r) * 0) := by
        rw [hmul, mul_zero]
        intro k hk
        rw [map_zero]
        have : Q N * Q (2 * N) * ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r)) =
            (Q N * Q (2 * N) * (-1 : PowerSeries ℤ) ^ (N + r)) * PowerSeries.X ^ (triExp N r) := by ring
        rw [this, coeff_mul_X_pow_of_lt (by omega)]
      have hzero2 : ModEqPS m ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r)) 0 := by
        intro k hk
        rw [map_zero, coeff_mul_X_pow_of_lt (by omega)]
      exact ModEqPS_trans (ModEqPS_cancel hu0 (ModEqPS_refl m _) hzero1) (ModEqPS_symm hzero2)
  have htotal : ModEqPS m ((PowerSeries.pentagonalSeries ℤ) ^ 3)
      (∑ r ∈ Finset.range (2 * N + 1),
        (r : PowerSeries ℤ) * ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r))) := by
    refine ModEqPS_trans (ModEqPS_symm hpent) (ModEqPS_trans hQ_step ?_)
    rw [hsum_ident]
    exact ModEqPS_sum _ _ _ fun r hr => ModEqPS_mul (ModEqPS_refl m _) (hterm_mod r hr)
  rw [htotal m le_rfl, map_sum]
  have hterm_coeff : ∀ r : ℕ,
      PowerSeries.coeff m ((r : PowerSeries ℤ) * ((-1 : PowerSeries ℤ) ^ (N + r) * PowerSeries.X ^ (triExp N r))) =
        if triExp N r = m then (r : ℤ) * (-1 : ℤ) ^ (N + r) else 0 := by
    intro r
    have hC : (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (N + r) =
        PowerSeries.C ((r : ℤ) * (-1 : ℤ) ^ (N + r)) := by
      simp [map_mul, map_pow]
    rw [← mul_assoc, hC, PowerSeries.coeff_C_mul_X_pow]
    by_cases h : triExp N r = m
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm_coeff]
  rw [← Finset.sum_filter]
  split_ifs with hex
  · set j := hex.choose
    have hj : 2 * m = j * (j + 1) := hex.choose_spec
    have hj_le : j ≤ m := by nlinarith
    have hfilt : (Finset.range (2 * N + 1)).filter (fun r => triExp N r = m) = {N + j, N - 1 - j} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hr⟩
        have h2 := two_mul_triExp N r
        rw [hr] at h2
        have hfact : ((r : ℤ) - (N : ℤ) - (j : ℤ)) * ((r : ℤ) - (N : ℤ) + (j : ℤ) + 1) = 0 := by
          have hjZ : (2 : ℤ) * (m : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast hj
          linarith
        rcases mul_eq_zero.mp hfact with h | h
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · refine ⟨by omega, ?_⟩
          have h2 := two_mul_triExp N (N + j)
          have hjZ : (2 : ℤ) * (m : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast hj
          push_cast at h2
          have heq : (triExp N (N + j) : ℤ) = (m : ℤ) := by linarith
          exact_mod_cast heq
        · refine ⟨by omega, ?_⟩
          have h2 := two_mul_triExp N (N - 1 - j)
          have hsub : ((N - 1 - j : ℕ) : ℤ) = (N : ℤ) - 1 - (j : ℤ) := by omega
          rw [hsub] at h2
          have hjZ : (2 : ℤ) * (m : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by exact_mod_cast hj
          have heq : (triExp N (N - 1 - j) : ℤ) = (m : ℤ) := by linarith
          exact_mod_cast heq
    rw [hfilt, Finset.sum_pair (by omega : N + j ≠ N - 1 - j)]
    have hpow1 : (-1 : ℤ) ^ (N + (N + j)) = (-1 : ℤ) ^ j := by
      rw [show N + (N + j) = 2 * N + j by omega, pow_add, pow_mul]
      norm_num
    have hpow2 : (-1 : ℤ) ^ (N + (N - 1 - j)) = -((-1 : ℤ) ^ j) := by
      have hexp : N + (N - 1 - j) + (j + 1) = 2 * N := by omega
      have hmul : (-1 : ℤ) ^ (N + (N - 1 - j)) * (-1 : ℤ) ^ (j + 1) = 1 := by
        rw [← pow_add, hexp, pow_mul]; norm_num
      have hmul2 : (-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (j + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hneg : (-1 : ℤ) ^ (j + 1) = -((-1 : ℤ) ^ j) := by rw [pow_succ]; ring
      calc (-1 : ℤ) ^ (N + (N - 1 - j))
          = (-1 : ℤ) ^ (N + (N - 1 - j)) * ((-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (j + 1)) := by
            rw [hmul2, mul_one]
        _ = ((-1 : ℤ) ^ (N + (N - 1 - j)) * (-1 : ℤ) ^ (j + 1)) * (-1 : ℤ) ^ (j + 1) := by ring
        _ = (-1 : ℤ) ^ (j + 1) := by rw [hmul, one_mul]
        _ = -((-1 : ℤ) ^ j) := hneg
    have hcast : ((N - 1 - j : ℕ) : ℤ) = (N : ℤ) - 1 - (j : ℤ) := by omega
    rw [hpow1, hpow2, hcast]
    push_cast
    ring
  · have hemp : (Finset.range (2 * N + 1)).filter (fun r => triExp N r = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hr
      apply hex
      have h2 := two_mul_triExp N r
      rw [hr] at h2
      by_cases hge : N ≤ r
      · refine ⟨r - N, ?_⟩
        have hsub : ((r - N : ℕ) : ℤ) = (r : ℤ) - (N : ℤ) := by omega
        have hjZ : (2 : ℤ) * (m : ℤ) = ((r - N : ℕ) : ℤ) * (((r - N : ℕ) : ℤ) + 1) := by
          rw [hsub]; exact h2
        exact_mod_cast hjZ
      · refine ⟨N - 1 - r, ?_⟩
        have hsub : ((N - 1 - r : ℕ) : ℤ) = (N : ℤ) - 1 - (r : ℤ) := by omega
        have hjZ : (2 : ℤ) * (m : ℤ) = ((N - 1 - r : ℕ) : ℤ) * (((N - 1 - r : ℕ) : ℤ) + 1) := by
          rw [hsub]; linarith
        exact_mod_cast hjZ
    rw [hemp, Finset.sum_empty]

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_odd_R1_H2_R1.H1 := by
  dsimp only [OMA.R_PartitionParity_ahlgren_odd_R1_H2_R1.H1]
  set pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ) = pent := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases h : ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1)
    · rw [if_pos h]
      obtain ⟨k, hk⟩ := h
      have hpk : pentagonal k = m := by
        have h2 := two_mul_natCast_pentagonal k
        omega
      rw [← hpk, PowerSeries.coeff_pentagonalSeries_pentagonal]
      simp only [Int.coe_castRingHom]
      rcases Int.units_eq_one_or (Int.negOnePow k) with h1 | h1
      · rw [h1]; decide
      · rw [h1]; decide
    · rw [if_neg h]
      have hnot : m ∉ Set.range pentagonal := by
        rintro ⟨k, rfl⟩
        exact h ⟨k, two_mul_natCast_pentagonal k⟩
      rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot, map_zero]
  intro m
  rw [← hmap, ← map_pow, PowerSeries.coeff_map, jacobi_int_coeff m]
  split_ifs with h
  · simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hm1 : (-1 : ZMod 2) = 1 := by decide
    rw [h2, hm1, one_pow, zero_mul, zero_add, one_mul]
  · simp
