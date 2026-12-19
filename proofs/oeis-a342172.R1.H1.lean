-- Credit: @longvvy
import OMAReductions.R_oeis_a342172_R1

namespace OMA.P_oeis_a342172_R1_H1


namespace Sec1

open scoped Chebyshev ArithmeticFunction
open Finset Real

/-- `T x = ∑_{1 ≤ k ≤ ⌊x⌋} log k = log (⌊x⌋!)`. -/
noncomputable def T (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log k

lemma T_nat (n : ℕ) : T (n : ℝ) = ∑ k ∈ Icc 1 n, Real.log k := by
  simp [T]

lemma T_eq_log_factorial (n : ℕ) : T (n : ℝ) = Real.log (n.factorial : ℝ) := by
  rw [T_nat]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

lemma floor_div_nat (N b : ℕ) : ⌊(N : ℝ) / (b : ℝ)⌋₊ = N / b := by
  simpa using (Nat.floor_div_eq_div (K := ℝ) N b)

lemma T_eq_sum_psi (n : ℕ) : T (n : ℝ) = ∑ k ∈ Icc 1 n, ψ ((n : ℝ) / k) := by
  rw [T_nat]
  have hlog : ∀ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d := fun m _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [sum_congr rfl hlog]
  have hswap : ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, Λ d =
      ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), Λ d := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ h
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
      obtain ⟨⟨hm1, hmn⟩, hdvd, _⟩ := h
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hqpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      refine ⟨⟨hqpos, (Nat.div_le_self m d).trans hmn⟩, hdpos, ?_⟩
      exact (Nat.le_div_iff_mul_le hqpos).mpr (by rw [Nat.mul_div_cancel' hdvd]; exact hmn)
    · rintro ⟨m1, d1⟩ h1 ⟨m2, d2⟩ h2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hq, rfl⟩ := heq
      simp only [mem_coe, mem_sigma, mem_Icc, Nat.mem_divisors] at h1 h2
      have : m1 = m2 := by
        rw [← Nat.div_mul_cancel h1.2.1, ← Nat.div_mul_cancel h2.2.1, hq]
      subst this; rfl
    · rintro ⟨k, d⟩ h
      simp only [mem_coe, mem_sigma, mem_Icc] at h
      obtain ⟨⟨hk1, _⟩, ⟨hd1, hdn⟩⟩ := h
      have hkd : k * d ≤ n := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdn
        linarith
      refine ⟨⟨k * d, d⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith, hkd⟩, dvd_mul_left d k, by nlinarith⟩
      · simp [Nat.mul_div_cancel k (by omega : 0 < d)]
    · intro p _; rfl
  rw [hswap]
  refine sum_congr rfl fun k _ => ?_
  rw [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc, zero_add, floor_div_nat]

/-- General Chebyshev identity: for weights `a` on positive integers `s`,
`∑ b ∈ s, a b * T (N / b) = ∑ m ∈ Icc 1 N, S m * (ψ (N / m) - ψ (N / (m + 1)))`. -/
lemma sum_T_eq_sum_S_diff (s : Finset ℕ) (hs : ∀ b ∈ s, 0 < b) (a : ℕ → ℤ) (N : ℕ) :
    let S : ℕ → ℤ := fun m => ∑ b ∈ s, a b * ((m / b : ℕ) : ℤ)
    ∑ b ∈ s, (a b : ℝ) * T ((N : ℝ) / b) =
      ∑ m ∈ Icc 1 N, (S m : ℝ) * (ψ ((N : ℝ) / m) - ψ ((N : ℝ) / (m + 1))) := by
  intro S
  let c : ℕ → ℤ := fun m => ∑ b ∈ s, if b ∣ m then a b else 0
  have hSc : ∀ m, S m = ∑ j ∈ Icc 1 m, c j := by
    intro m
    dsimp only [S, c]
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := hs b hb
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hbij : (Icc 1 m).filter (b ∣ ·) = (Icc 1 (m / b)).image (b * ·) := by
      ext j
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hj1, hjm⟩, k, rfl⟩
        refine ⟨k, ⟨by nlinarith, (Nat.le_div_iff_mul_le hbpos).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
        exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hbpos).mp hkm |> fun h => by linarith⟩, dvd_mul_right b k⟩
    rw [hbij, card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hbpos h)]
    simp
  have h1 : ∑ b ∈ s, (a b : ℝ) * T ((N : ℝ) / b) =
      ∑ m ∈ Icc 1 N, (c m : ℝ) * ψ ((N : ℝ) / m) := by
    have hTb : ∀ b ∈ s, T ((N : ℝ) / b) = ∑ k ∈ Icc 1 (N / b), ψ ((N : ℝ) / (b * k)) := by
      intro b hb
      have hT : T ((N : ℝ) / b) = T ((N / b : ℕ) : ℝ) := by
        simp only [T, floor_div_nat, Nat.floor_natCast]
      rw [hT, T_eq_sum_psi]
      refine sum_congr rfl fun k _ => ?_
      rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_psi_coe_floor ((N : ℝ) / (b * k))]
      congr 1
      have hfl1 : ⌊((N / b : ℕ) : ℝ) / (k : ℝ)⌋₊ = (N / b) / k := floor_div_nat (N / b) k
      have hfl2 : ⌊(N : ℝ) / ((b : ℝ) * (k : ℝ))⌋₊ = N / (b * k) := by
        rw [← Nat.cast_mul]; exact floor_div_nat N (b * k)
      rw [hfl1, hfl2, Nat.div_div_eq_div_mul]
    rw [sum_congr rfl fun b hb => by rw [hTb b hb, mul_sum]]
    have hcm : ∀ m ∈ Icc 1 N, (c m : ℝ) * ψ ((N : ℝ) / m) =
        ∑ b ∈ s, if b ∣ m then (a b : ℝ) * ψ ((N : ℝ) / m) else 0 := by
      intro m _
      simp only [c, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_congr rfl hcm, sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := hs b hb
    rw [← sum_filter]
    refine sum_nbij (fun k => b * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc, mem_filter] at hk ⊢
      refine ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hbpos).mp hk.2 |> fun h => by linarith⟩,
        dvd_mul_right b k⟩
    · intro k1 _ k2 _ h; exact Nat.eq_of_mul_eq_mul_left hbpos h
    · intro m hm
      simp only [mem_coe, mem_filter, mem_Icc] at hm
      obtain ⟨⟨hm1, hmn⟩, k, rfl⟩ := hm
      refine ⟨k, ?_, rfl⟩
      simp only [mem_coe, mem_Icc]
      refine ⟨by nlinarith, (Nat.le_div_iff_mul_le hbpos).mpr (by linarith)⟩
    · intro k _; simp [Nat.cast_mul]
  rw [h1]
  have hS0 : S 0 = 0 := by simp [S]
  have hSstep : ∀ m, 1 ≤ m → c m = S m - S (m - 1) := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change c (m' + 1) = S (m' + 1) - S (m' + 1 - 1)
    rw [Nat.add_sub_cancel, hSc (m' + 1), hSc m', sum_Icc_succ_top (by omega : 1 ≤ m' + 1)]
    ring
  have hpsi_end : ψ ((N : ℝ) / ((N : ℝ) + 1)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    linarith
  have hsplit : ∑ m ∈ Icc 1 N, (c m : ℝ) * ψ ((N : ℝ) / m) =
      ∑ m ∈ Icc 1 N, (S m : ℝ) * ψ ((N : ℝ) / m) -
      ∑ m ∈ Icc 1 N, (S (m - 1) : ℝ) * ψ ((N : ℝ) / m) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    rw [hSstep m hm1]; push_cast; ring
  rw [hsplit]
  have hshift : ∑ m ∈ Icc 1 N, (S (m - 1) : ℝ) * ψ ((N : ℝ) / m) =
      ∑ m ∈ Icc 1 N, (S m : ℝ) * ψ ((N : ℝ) / ((m : ℝ) + 1)) := by
    rcases N with _ | N
    · simp
    conv_rhs => rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hzero : (S (N + 1) : ℝ) * ψ (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) + 1)) = 0 := by
      rw [hpsi_end, mul_zero]
    rw [hzero, add_zero]
    have hfirst : ∑ m ∈ Icc 1 (N + 1), (S (m - 1) : ℝ) * ψ (((N + 1 : ℕ) : ℝ) / m) =
        (S 0 : ℝ) * ψ (((N + 1 : ℕ) : ℝ) / 1) +
        ∑ m ∈ Icc 2 (N + 1), (S (m - 1) : ℝ) * ψ (((N + 1 : ℕ) : ℝ) / m) := by
      rw [← add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ N + 1)]
      congr 1
      simp
    rw [hfirst, hS0, Int.cast_zero, zero_mul, zero_add]
    refine sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro m1 h1 m2 h2 heq; simp only [mem_coe, mem_Icc] at h1 h2; dsimp only at heq; omega
    · intro m hm; simp only [mem_coe, mem_Icc] at hm
      exact ⟨m + 1, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
    · intro m hm; simp only [mem_Icc] at hm
      have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      rw [h1]
  rw [hshift, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => by ring

/-! ### Elementary tight Stirling bounds for `T y = log (⌊y⌋!)` -/

private lemma hasDerivAt_log_ratio {x : ℝ} (hx1 : 1 + x ≠ 0) (hx2 : 1 - x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
  have hd1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd_div : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    HasDerivAt.div hd1 hd2 hx2
  have hd3 := hd_div.log (div_ne_zero hx1 hx2)
  have h1x2 : 1 - x ^ 2 ≠ 0 := by
    intro h; exact mul_ne_zero hx1 hx2 (by linarith)
  have heq : (1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) = 2 / (1 - x ^ 2) := by
    field_simp [hx1, hx2, h1x2]; ring
  rwa [heq] at hd3

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ 2 * t + (3 / 4) * t ^ 3 := by
  constructor
  · let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x
    have hfd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt f (2 / (1 - x ^ 2) - 2) x := by
      intro x hx
      have h1 := hasDerivAt_log_ratio (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      exact h1.sub h2
    have hf : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hfd x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hfd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
        rw [(hfd x hx').deriv]
        have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        rw [sub_nonneg, le_div_iff₀ hsq]
        nlinarith [hx'.1, hx'.2]
    have := hf (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht0, ht1⟩ ht0
    simp only [f, add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self] at this
    linarith
  · let g : ℝ → ℝ := fun x => 2 * x + (3 / 4) * x ^ 3 - Real.log ((1 + x) / (1 - x))
    have hgd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3),
        HasDerivAt g (2 + (9 / 4) * x ^ 2 - 2 / (1 - x ^ 2)) x := by
      intro x hx
      have h1 := hasDerivAt_log_ratio (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have h3 : HasDerivAt (fun y : ℝ => (3 / 4 : ℝ) * y ^ 3) ((9 / 4 : ℝ) * x ^ 2) x := by
        have hpow := (hasDerivAt_pow 3 x).const_mul (3 / 4 : ℝ)
        have heq : (3 / 4 : ℝ) * ((3 : ℕ) * x ^ (3 - 1)) = (9 / 4 : ℝ) * x ^ 2 := by norm_num; ring
        rwa [heq] at hpow
      exact (h2.add h3).sub h1
    have hg : MonotoneOn g (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hgd x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hx
        rw [(hgd x hx').deriv]
        have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        rw [sub_nonneg, div_le_iff₀ hsq]
        have h9 : 0 ≤ 1 - 9 * x ^ 2 := by nlinarith [hx'.1, hx'.2]
        nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) h9]
    have := hg (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht0, ht1⟩ ht0
    simp only [g, add_zero, sub_zero, div_one, Real.log_one, mul_zero,
      zero_pow (by norm_num : 3 ≠ 0), sub_self] at this
    linarith

lemma stirling_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1 / 2) * Real.log n - n + 7 / 8 ≤ Real.log (n.factorial : ℝ) ∧
      Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log n - n + 1 := by
  have hmain : ∀ k : ℕ, 1 ≤ k →
      let g : ℝ := Real.log (k.factorial : ℝ) - (((k : ℝ) + 1 / 2) * Real.log k - k)
      7 / 8 + 1 / (8 * (k : ℝ)) ≤ g ∧ g ≤ 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp only
      norm_num
    | succ k hk ih =>
      dsimp only at ih ⊢
      have hkpos : (0 : ℝ) < k := by positivity
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have ht0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) := by positivity
      have ht1 : (1 : ℝ) / (2 * (k : ℝ) + 1) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      obtain ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds ht0 ht1
      have hfrac : (1 + 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) + 1)) = ((k : ℝ) + 1) / k := by
        field_simp; ring
      rw [hfrac, Real.log_div hk1pos.ne' hkpos.ne'] at hlo hhi
      have hstep : Real.log ((k + 1).factorial : ℝ) -
            ((((k + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) -
          (Real.log (k.factorial : ℝ) - (((k : ℝ) + 1 / 2) * Real.log k - k)) =
          1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        push_cast; ring
      have hdiff_le : 1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 0 := by
        have : 1 ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
          calc (1 : ℝ) = ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * (k : ℝ) + 1))) := by field_simp
            _ ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by gcongr
        linarith
      have hdiff_ge : -(1 / (8 * (k : ℝ) * ((k : ℝ) + 1))) ≤
          1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
        have hmul : ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤
            1 + 3 / (8 * (2 * (k : ℝ) + 1) ^ 2) := by
          calc ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k)
              ≤ ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * (k : ℝ) + 1)) +
                  (3 / 4) * (1 / (2 * (k : ℝ) + 1)) ^ 3) := by gcongr
            _ = 1 + 3 / (8 * (2 * (k : ℝ) + 1) ^ 2) := by field_simp; ring
        have hcmp : 3 / (8 * (2 * (k : ℝ) + 1) ^ 2) ≤ 1 / (8 * (k : ℝ) * ((k : ℝ) + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have htel : 1 / (8 * (k : ℝ)) - 1 / (8 * (((k + 1 : ℕ) : ℝ))) =
          1 / (8 * (k : ℝ) * ((k : ℝ) + 1)) := by
        push_cast; field_simp; ring
      constructor <;> linarith
  obtain ⟨h1, h2⟩ := hmain n hn
  have hpos : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
  constructor <;> linarith

private lemma hasDerivAt_phi {t : ℝ} (ht : t ≠ 0) (c : ℝ) :
    HasDerivAt (fun x : ℝ => (x + c) * Real.log x - x) (Real.log t + c / t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x + c) 1 t := (hasDerivAt_id t).add_const c
  have h2 := (h1.mul (Real.hasDerivAt_log ht)).sub (hasDerivAt_id t)
  have heq : 1 * Real.log t + (t + c) * t⁻¹ - 1 = Real.log t + c / t := by
    field_simp; ring
  rwa [heq] at h2

/-- Tight Stirling bounds on `T y` for all real `y ≥ 1`. -/
lemma T_bounds {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y - y - Real.log y / 2 ≤ T y ∧
      T y ≤ y * Real.log y - y + Real.log y / 2 + 1 := by
  set n := ⌊y⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff y).mpr hy
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn1 : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hTn : T y = Real.log (n.factorial : ℝ) := by
    rw [← T_eq_log_factorial n, T, T_nat]
  rw [hTn]
  obtain ⟨hlo_n, hhi_n⟩ := stirling_nat_bounds hn1
  constructor
  · by_cases hy2 : y < 2
    · have hlog_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hfac_nonneg : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
      have hneg : y * Real.log y - y - Real.log y / 2 ≤ 0 := by
        have : (y - 1 / 2) * Real.log y ≤ (y - 1 / 2) * (y - 1) := by
          gcongr; linarith
        nlinarith
      linarith
    · push Not at hy2
      obtain ⟨hlo_n1, _⟩ := stirling_nat_bounds (by omega : 1 ≤ n + 1)
      have hfac_step : Real.log ((n + 1).factorial : ℝ) =
          Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        push_cast; rfl
      have hphi_mono : MonotoneOn (fun t : ℝ => (t + (-1 / 2)) * Real.log t - t) (Set.Ici 2) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
        · exact fun t ht => (hasDerivAt_phi (by linarith [Set.mem_Ici.mp ht]) (-1 / 2)).continuousAt.continuousWithinAt
        · exact fun t ht => (hasDerivAt_phi (by linarith [Set.mem_Ici.mp (interior_subset ht)]) (-1 / 2)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht2 : (2 : ℝ) ≤ t := Set.mem_Ici.mp (interior_subset ht)
          rw [(hasDerivAt_phi (by linarith) (-1 / 2)).deriv]
          have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
          have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
          have hinv : (-1 / 2 : ℝ) / t ≥ -1 / 4 := by
            rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          linarith
      have hphi := hphi_mono hy2 (by linarith : (2 : ℝ) ≤ (n : ℝ) + 1) hyn1.le
      have hlo_n1' : ((n : ℝ) + 1 + (-1 / 2)) * Real.log ((n : ℝ) + 1) - ((n : ℝ) + 1) + 7 / 8 ≤
          Real.log (n.factorial : ℝ) := by
        push_cast at hlo_n1; linarith
      linarith
  · have hpsi_mono : MonotoneOn (fun t : ℝ => (t + (1 / 2)) * Real.log t - t) (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun t ht => (hasDerivAt_phi (by linarith [Set.mem_Ici.mp ht]) (1 / 2)).continuousAt.continuousWithinAt
      · exact fun t ht => (hasDerivAt_phi (by linarith [Set.mem_Ici.mp (interior_subset ht)]) (1 / 2)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp (interior_subset ht)
        rw [(hasDerivAt_phi (by linarith) (1 / 2)).deriv]
        have : 0 ≤ Real.log t := Real.log_nonneg ht1
        positivity
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hmono := hpsi_mono h1 hy hny
    linarith

/-! ### Direct MILP Chebyshev lower & upper bounds on `ψ (2n) - ψ n` -/

lemma sum_list_weighted_T_bounds (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    (hbal : (L.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum = 0)
    {n : ℕ} (hn : 0 < n) (hbig : ∀ p ∈ L, p.1 ≤ 2 * n) :
    let C : ℝ := -2 * (L.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ))).sum
    let L1 : ℝ := (L.map (fun p => |(p.2 : ℝ)|)).sum
    let posSum : ℝ := (L.map (fun p => max (p.2 : ℝ) 0)).sum
    let negSum : ℝ := (L.map (fun p => max (-(p.2 : ℝ)) 0)).sum
    let logSum : ℝ := (L.map (fun p => |(p.2 : ℝ)| * Real.log (p.1 : ℝ))).sum
    C * n - (L1 / 2) * Real.log (2 * n) + logSum / 2 - negSum ≤
        (L.map (fun p => (p.2 : ℝ) * T ((2 * n : ℝ) / p.1))).sum ∧
      (L.map (fun p => (p.2 : ℝ) * T ((2 * n : ℝ) / p.1))).sum ≤
        C * n + (L1 / 2) * Real.log (2 * n) - logSum / 2 + posSum := by
  intro C L1 posSum negSum logSum
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  -- Prove by list induction on an auxiliary lemma without hbal, then specialize with hbal
  have hgen : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, 0 < p.1) → (∀ p ∈ l, p.1 ≤ 2 * n) →
      ((l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * (2 * (n : ℝ) * (Real.log (2 * n) - 1)) -
        2 * (l.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ))).sum * n -
        ((l.map (fun p => |(p.2 : ℝ)|)).sum / 2) * Real.log (2 * n) +
        (l.map (fun p => |(p.2 : ℝ)| * Real.log (p.1 : ℝ))).sum / 2 -
        (l.map (fun p => max (-(p.2 : ℝ)) 0)).sum ≤
        (l.map (fun p => (p.2 : ℝ) * T ((2 * n : ℝ) / p.1))).sum) ∧
      ((l.map (fun p => (p.2 : ℝ) * T ((2 * n : ℝ) / p.1))).sum ≤
        (l.map (fun p => (p.2 : ℝ) / (p.1 : ℝ))).sum * (2 * (n : ℝ) * (Real.log (2 * n) - 1)) -
        2 * (l.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ))).sum * n +
        ((l.map (fun p => |(p.2 : ℝ)|)).sum / 2) * Real.log (2 * n) -
        (l.map (fun p => |(p.2 : ℝ)| * Real.log (p.1 : ℝ))).sum / 2 +
        (l.map (fun p => max (p.2 : ℝ) 0)).sum) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons p ps ih =>
      intro hp hb
      have hih := ih (fun q hq => hp q (by simp [hq])) (fun q hq => hb q (by simp [hq]))
      have hdpos : (0 : ℝ) < p.1 := by exact_mod_cast hp p (by simp)
      have hy1 : 1 ≤ (2 * (n : ℝ)) / p.1 := by
        rw [one_le_div hdpos]; exact_mod_cast hb p (by simp)
      obtain ⟨hlo, hhi⟩ := T_bounds hy1
      rw [Real.log_div hn_pos.ne' hdpos.ne'] at hlo hhi
      have h1 : (p.2 : ℝ) / p.1 * (2 * (n : ℝ) * (Real.log (2 * n) - 1)) -
          2 * ((p.2 : ℝ) * Real.log p.1 / p.1) * n =
          (p.2 : ℝ) * ((2 * (n : ℝ) / p.1) * (Real.log (2 * n) - Real.log p.1) - 2 * (n : ℝ) / p.1) := by
        field_simp; ring
      have hterm_lo : (p.2 : ℝ) / p.1 * (2 * (n : ℝ) * (Real.log (2 * n) - 1)) -
          2 * ((p.2 : ℝ) * Real.log p.1 / p.1) * n -
          (|(p.2 : ℝ)| / 2) * Real.log (2 * n) + |(p.2 : ℝ)| * Real.log p.1 / 2 -
          max (-(p.2 : ℝ)) 0 ≤ (p.2 : ℝ) * T ((2 * n : ℝ) / p.1) := by
        rw [h1]
        by_cases ha : 0 ≤ (p.2 : ℝ)
        · rw [abs_of_nonneg ha, max_eq_right (by linarith : -(p.2 : ℝ) ≤ 0)]; nlinarith
        · push Not at ha
          rw [abs_of_neg ha, max_eq_left (by linarith : 0 ≤ -(p.2 : ℝ))]; nlinarith
      have hterm_hi : (p.2 : ℝ) * T ((2 * n : ℝ) / p.1) ≤
          (p.2 : ℝ) / p.1 * (2 * (n : ℝ) * (Real.log (2 * n) - 1)) -
          2 * ((p.2 : ℝ) * Real.log p.1 / p.1) * n +
          (|(p.2 : ℝ)| / 2) * Real.log (2 * n) - |(p.2 : ℝ)| * Real.log p.1 / 2 +
          max (p.2 : ℝ) 0 := by
        rw [h1]
        by_cases ha : 0 ≤ (p.2 : ℝ)
        · rw [abs_of_nonneg ha, max_eq_left ha]; nlinarith
        · push Not at ha
          rw [abs_of_neg ha, max_eq_right ha.le]; nlinarith
      simp only [List.map_cons, List.sum_cons]
      constructor <;> linarith [hih.1, hih.2]
  obtain ⟨g1, g2⟩ := hgen L hpos hbig
  rw [hbal, zero_mul, zero_sub] at g1 g2
  dsimp only [C, L1, posSum, negSum, logSum]
  constructor <;> linarith

/-- Period-2520 sparse integer weights for lower bound on `ψ(2n) - ψ(n)`. -/
def weightsLo : List (ℕ × ℤ) :=
  [(1, 1), (2, -2), (3, -1), (4, 1), (5, -1), (6, 2), (7, -1), (10, 1),
   (12, -2), (14, 1), (15, 1), (18, -1), (21, 1), (24, 1), (30, -2),
   (36, 1), (60, 1), (90, 1), (180, -1), (360, 1), (1260, 2)]

/-- Period-420 sparse integer weights for upper bound on `ψ(2u) - ψ(u)`. -/
def weightsHi : List (ℕ × ℤ) :=
  [(1, 1), (2, -2), (3, -1), (4, 1), (6, 1), (7, -1), (10, 1), (12, -1),
   (14, 1), (20, -1), (21, 1), (42, -1), (420, -1)]

def coeffFromList (L : List (ℕ × ℤ)) (b : ℕ) : ℤ :=
  (L.filter (fun p => p.1 == b)).foldl (fun acc p => acc + p.2) 0

def S_list (L : List (ℕ × ℤ)) (m : ℕ) : ℤ :=
  L.foldl (fun acc p => acc + p.2 * ((m / p.1 : ℕ) : ℤ)) 0

lemma S_list_eq_sum (L : List (ℕ × ℤ)) (m : ℕ) :
    S_list L m = (L.map (fun p => p.2 * ((m / p.1 : ℕ) : ℤ))).sum := by
  unfold S_list
  have h : ∀ (l : List (ℕ × ℤ)) (init : ℤ),
      l.foldl (fun acc p => acc + p.2 * ((m / p.1 : ℕ) : ℤ)) init =
      init + (l.map (fun p => p.2 * ((m / p.1 : ℕ) : ℤ))).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  simpa using h L 0

lemma S_list_add (L : List (ℕ × ℤ)) (P : ℕ) (hdvd : ∀ p ∈ L, p.1 ∣ P) (m : ℕ) :
    S_list L (m + P) = S_list L m + S_list L P := by
  rw [S_list_eq_sum, S_list_eq_sum, S_list_eq_sum]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : x.1 ∣ P := hdvd x (by simp)
    rw [Nat.add_div_of_dvd_left hx, ih (fun p hp => hdvd p (by simp [hp]))]
    push_cast; ring

lemma S_list_mod (L : List (ℕ × ℤ)) (P : ℕ)
    (hdvd : ∀ p ∈ L, p.1 ∣ P) (hSP : S_list L P = 0) (m : ℕ) :
    S_list L m = S_list L (m % P) := by
  have hq : m = m % P + P * (m / P) := (Nat.mod_add_div m P).symm
  conv_lhs => rw [hq]
  generalize m / P = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, S_list_add L P hdvd, hSP, add_zero, ih]

lemma S_lo_check :
    (∀ p ∈ weightsLo, p.1 ∣ 2520) ∧
    S_list weightsLo 2520 = 0 ∧
    S_list weightsLo 1 = 1 ∧
    (∀ m ∈ List.range' 2 2519, S_list weightsLo m ≤ 0) := by
  decide +kernel

lemma S_hi_check :
    (∀ p ∈ weightsHi, p.1 ∣ 420) ∧
    S_list weightsHi 420 = 0 ∧
    S_list weightsHi 1 = 1 ∧
    (∀ m ∈ List.range' 1 420, 0 ≤ S_list weightsHi m) := by
  decide +kernel

/-- Bridge `(L.map (fun p => p.2 * T (N / p.1))).sum` to `∑ m ∈ Icc 1 N, S_list L m * (ψ(N/m) - ψ(N/(m+1)))`. -/
lemma sum_list_T_eq_sum_S_list (L : List (ℕ × ℤ)) (hpos : ∀ p ∈ L, 0 < p.1)
    (hnd1 : (L.map Prod.fst).Nodup) (N : ℕ) :
    (L.map (fun p => (p.2 : ℝ) * T ((N : ℝ) / p.1))).sum =
      ∑ m ∈ Icc 1 N, (S_list L m : ℝ) * (ψ ((N : ℝ) / m) - ψ ((N : ℝ) / (m + 1))) := by
  let s : Finset ℕ := (L.map Prod.fst).toFinset
  let a : ℕ → ℤ := coeffFromList L
  have ha_eq : ∀ p ∈ L, a p.1 = p.2 := by
    intro p hp
    unfold a coeffFromList
    have hfilt : ∀ (l : List (ℕ × ℤ)), (l.map Prod.fst).Nodup → p ∈ l →
        l.filter (fun q => q.1 == p.1) = [p] := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons x xs ih =>
        intro hn hmem
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
        rcases List.mem_cons.mp hmem with rfl | hpxs
        · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
          congr 1
          rw [List.filter_eq_nil_iff]
          intro q hq hbeq
          simp only [beq_iff_eq] at hbeq
          exact hn.1 ⟨q, hq, hbeq⟩
        · have hne : x.1 ≠ p.1 := fun he => hn.1 ⟨p, hpxs, he.symm⟩
          simp only [List.filter_cons, beq_iff_eq, hne, ↓reduceIte]
          exact ih hn.2 hpxs
    simp [hfilt L hnd1 hp]
  have hs_pos : ∀ b ∈ s, 0 < b := by
    intro b hb
    simp only [s, List.mem_toFinset, List.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    exact hpos p hp
  have hmap_sum_R : ∀ (f : ℕ → ℤ → ℝ),
      (L.map (fun p => f p.1 p.2)).sum = ∑ b ∈ s, f b (a b) := by
    intro f
    have hgen : ∀ (l : List (ℕ × ℤ)), (l.map Prod.fst).Nodup →
        (∀ p ∈ l, a p.1 = p.2) →
        (l.map (fun p => f p.1 p.2)).sum = ∑ b ∈ (l.map Prod.fst).toFinset, f b (a b) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro hn ha
        simp only [List.map_cons, List.nodup_cons, List.sum_cons, List.toFinset_cons] at hn ⊢
        have hxnot : x.1 ∉ (xs.map Prod.fst).toFinset := by simp [List.mem_toFinset, hn.1]
        rw [sum_insert hxnot, ha x (by simp), ih hn.2 (fun p hp => ha p (by simp [hp]))]
    exact hgen L hnd1 ha_eq
  have hmap_sum_Z : ∀ (f : ℕ → ℤ → ℤ),
      (L.map (fun p => f p.1 p.2)).sum = ∑ b ∈ s, f b (a b) := by
    intro f
    have hgen : ∀ (l : List (ℕ × ℤ)), (l.map Prod.fst).Nodup →
        (∀ p ∈ l, a p.1 = p.2) →
        (l.map (fun p => f p.1 p.2)).sum = ∑ b ∈ (l.map Prod.fst).toFinset, f b (a b) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro hn ha
        simp only [List.map_cons, List.nodup_cons, List.sum_cons, List.toFinset_cons] at hn ⊢
        have hxnot : x.1 ∉ (xs.map Prod.fst).toFinset := by simp [List.mem_toFinset, hn.1]
        rw [sum_insert hxnot, ha x (by simp), ih hn.2 (fun p hp => ha p (by simp [hp]))]
    exact hgen L hnd1 ha_eq
  have h1 : (L.map (fun p => (p.2 : ℝ) * T ((N : ℝ) / p.1))).sum =
      ∑ b ∈ s, (a b : ℝ) * T ((N : ℝ) / b) :=
    hmap_sum_R (fun b c => (c : ℝ) * T ((N : ℝ) / b))
  rw [h1, sum_T_eq_sum_S_diff s hs_pos a N]
  refine sum_congr rfl fun m _ => ?_
  congr 2
  rw [S_list_eq_sum]
  exact (hmap_sum_Z (fun b c => c * ((m / b : ℕ) : ℤ))).symm

private lemma log_seven_bounds : (1.9458 : ℝ) < Real.log 7 ∧ Real.log 7 < (1.9466 : ℝ) := by
  constructor
  · have h1 : (2 : ℝ) ^ 5 * 3 * 5 ^ 2 < 7 ^ 4 := by norm_num
    have h2 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at h2
    have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; have := Real.log_five_gt_d9
    push_cast at h2; linarith
  · have h1 : (7 : ℝ) ^ 6 < 2 * 3 ^ 10 := by norm_num
    have h2 := Real.log_lt_log (by norm_num) h1
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h2
    have := Real.log_two_lt_d9; have := Real.log_three_lt_d9
    push_cast at h2; linarith

/-- MILP lower bound on `ψ(2n) - ψ(n)` for `n ≥ 630` (using period-2520 identity). -/
lemma psi_diff_ge_milp {n : ℕ} (hn : 630 ≤ n) :
    (0.8471 : ℝ) * n - 13 * Real.log (2 * n) ≤
      (ψ ((2 * n : ℕ) : ℝ) - ψ (n : ℝ)) + ψ ((2 * n : ℝ) / 2521) := by
  have hbig : ∀ p ∈ weightsLo, p.1 ≤ 2 * n := by
    intro p hp
    have h1260 : p.1 ≤ 1260 := by revert p hp; decide
    omega
  have hst := sum_list_weighted_T_bounds weightsLo (by decide) (by norm_num [weightsLo]) (by omega) hbig
  have hS := sum_list_T_eq_sum_S_list weightsLo (by decide) (by decide) (2 * n)
  obtain ⟨hdvd, hSP, hS1, hSneg⟩ := S_lo_check
  have hS_le_one : ∀ m, S_list weightsLo m ≤ 1 := by
    intro m
    rw [S_list_mod weightsLo 2520 hdvd hSP m]
    have hlt : m % 2520 < 2520 := Nat.mod_lt m (by decide)
    rcases (show m % 2520 = 0 ∨ m % 2520 = 1 ∨ 2 ≤ m % 2520 by omega) with h0 | h1 | h2
    · rw [h0]; decide
    · rw [h1, hS1]
    · have hm : m % 2520 ∈ List.range' 2 2519 := by
        rw [List.mem_range']; exact ⟨m % 2520 - 2, by omega, by omega⟩
      linarith [hSneg _ hm]
  have hS_le_zero : ∀ m, 2 ≤ m → m ≤ 2520 → S_list weightsLo m ≤ 0 := by
    intro m h1 h2
    by_cases he : m = 2520
    · rw [he, hSP]
    · exact hSneg m (by rw [List.mem_range']; exact ⟨m - 2, by omega, by omega⟩)
  have hdiff_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ ψ ((2 * n : ℝ) / m) - ψ ((2 * n : ℝ) / (m + 1)) := by
    intro m hm
    apply sub_nonneg.mpr
    apply Chebyshev.psi_mono
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hrhs_le : ∑ m ∈ Icc 1 (2 * n),
        (S_list weightsLo m : ℝ) * (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) ≤
      (ψ ((2 * n : ℕ) : ℝ) - ψ (n : ℝ)) + ψ ((2 * n : ℝ) / 2521) := by
    have hsplit1 : ∑ m ∈ Icc 1 (2 * n),
          (S_list weightsLo m : ℝ) * (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) =
        (ψ ((2 * n : ℕ) : ℝ) - ψ (n : ℝ)) +
        ∑ m ∈ Icc 2 (2 * n),
          (S_list weightsLo m : ℝ) * (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) := by
      rw [← add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ 2 * n)]
      congr 1
      rw [hS1]; push_cast
      have h2 : (2 * (n : ℝ)) / (1 + 1) = (n : ℝ) := by ring
      rw [div_one, one_mul, h2]
    rw [hsplit1]
    gcongr
    have htail : ∑ m ∈ Icc 2 (2 * n),
          (S_list weightsLo m : ℝ) * (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) ≤
        ∑ m ∈ Icc 2521 (2 * n),
          (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) := by
      by_cases h2520 : 2 * n ≤ 2520
      · have hemp : Icc 2521 (2 * n) = ∅ := by ext m; simp; omega
        rw [hemp, sum_empty]
        apply sum_nonpos
        intro m hm
        have hm' := mem_Icc.mp hm
        have hSm : (S_list weightsLo m : ℝ) ≤ 0 := by exact_mod_cast hS_le_zero m hm'.1 (by omega)
        have hd := hdiff_nonneg m (by omega)
        push_cast; nlinarith
      · push Not at h2520
        have hdisj : Icc 2 (2 * n) = Icc 2 2520 ∪ Icc 2521 (2 * n) := by
          ext m; simp only [mem_Icc, mem_union]; omega
        rw [hdisj, sum_union (by rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega)]
        have hpart1 : ∑ m ∈ Icc 2 2520,
            (S_list weightsLo m : ℝ) * (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) ≤ 0 := by
          apply sum_nonpos
          intro m hm
          have hm' := mem_Icc.mp hm
          have hSm : (S_list weightsLo m : ℝ) ≤ 0 := by exact_mod_cast hS_le_zero m hm'.1 hm'.2
          have hd := hdiff_nonneg m (by omega)
          push_cast; nlinarith
        have hpart2 : ∑ m ∈ Icc 2521 (2 * n),
            (S_list weightsLo m : ℝ) * (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) ≤
            ∑ m ∈ Icc 2521 (2 * n),
            (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) := by
          apply sum_le_sum
          intro m hm
          have hm' := mem_Icc.mp hm
          have hSm : (S_list weightsLo m : ℝ) ≤ 1 := by exact_mod_cast hS_le_one m
          have hd := hdiff_nonneg m (by omega)
          push_cast; nlinarith
        linarith
    have htel : ∑ m ∈ Icc 2521 (2 * n),
          (ψ (((2 * n : ℕ) : ℝ) / m) - ψ (((2 * n : ℕ) : ℝ) / (m + 1))) ≤
        ψ ((2 * n : ℝ) / 2521) := by
      by_cases h2521 : 2 * n < 2521
      · have hemp : Icc 2521 (2 * n) = ∅ := by ext m; simp; omega
        rw [hemp, sum_empty]; exact Chebyshev.psi_nonneg _
      · push Not at h2521
        have htel_eq : ∀ k : ℕ, 2521 ≤ k →
            ∑ m ∈ Icc 2521 k, (ψ ((2 * n : ℝ) / m) - ψ ((2 * n : ℝ) / ((m : ℝ) + 1))) =
            ψ ((2 * n : ℝ) / 2521) - ψ ((2 * n : ℝ) / ((k : ℝ) + 1)) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hk ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
        have := htel_eq (2 * n) h2521
        push_cast at this ⊢
        rw [this]
        linarith [Chebyshev.psi_nonneg ((2 * (n : ℝ)) / (2 * (n : ℝ) + 1))]
    exact htail.trans htel
  have hL1 : (weightsLo.map (fun p => |(p.2 : ℝ)|)).sum = 26 := by norm_num [weightsLo]
  have hneg : (weightsLo.map (fun p => max (-(p.2 : ℝ)) 0)).sum = 11 := by norm_num [weightsLo]
  have hC_ge : (0.8471 : ℝ) ≤ -2 * (weightsLo.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ))).sum := by
    have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
    have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
    have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
    obtain ⟨hl7_lo, hl7_hi⟩ := log_seven_bounds
    simp only [weightsLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Real.log_one]
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h14 : Real.log 14 = Real.log 2 + Real.log 7 := by rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h21 : Real.log 21 = Real.log 3 + Real.log 7 := by rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h24 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have h36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
      rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
    have h60 : Real.log 60 = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h90 : Real.log 90 = Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (90 : ℝ) = 2 * 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h180 : Real.log 180 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (180 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
    have h360 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (360 : ℝ) = 2 ^ 3 * 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
    have h1260 : Real.log 1260 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (1260 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
    rw [h4, h6, h10, h12, h14, h15, h18, h21, h24, h30, h36, h60, h90, h180, h360, h1260]
    linarith
  have hlogSum_ge : (22 : ℝ) ≤ (weightsLo.map (fun p => |(p.2 : ℝ)| * Real.log (p.1 : ℝ))).sum := by
    simp only [weightsLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Real.log_one]
    have hnn : ∀ k : ℝ, 1 ≤ k → 0 ≤ Real.log k := fun k hk => Real.log_nonneg hk
    have h1260 : (6.5 : ℝ) < Real.log 1260 := by
      have : (2 : ℝ) ^ 10 < 1260 := by norm_num
      have h := Real.log_lt_log (by norm_num) this
      rw [Real.log_pow] at h; have := Real.log_two_gt_d9; push_cast at h; linarith
    have h360 : (5.5 : ℝ) < Real.log 360 := by
      have : (2 : ℝ) ^ 8 < 360 := by norm_num
      have h := Real.log_lt_log (by norm_num) this
      rw [Real.log_pow] at h; have := Real.log_two_gt_d9; push_cast at h; linarith
    have h180 : (4.8 : ℝ) < Real.log 180 := by
      have : (2 : ℝ) ^ 7 < 180 := by norm_num
      have h := Real.log_lt_log (by norm_num) this
      rw [Real.log_pow] at h; have := Real.log_two_gt_d9; push_cast at h; linarith
    norm_num
    linarith [hnn 2 (by norm_num), hnn 3 (by norm_num), hnn 4 (by norm_num), hnn 5 (by norm_num),
      hnn 6 (by norm_num), hnn 7 (by norm_num), hnn 10 (by norm_num), hnn 12 (by norm_num),
      hnn 14 (by norm_num), hnn 15 (by norm_num), hnn 18 (by norm_num), hnn 21 (by norm_num),
      hnn 24 (by norm_num), hnn 30 (by norm_num), hnn 36 (by norm_num), hnn 60 (by norm_num),
      hnn 90 (by norm_num)]
  have h1 := hst.1
  rw [hL1, hneg] at h1
  have h2 : (weightsLo.map (fun p => (p.2 : ℝ) * T (((2 * n : ℕ) : ℝ) / p.1))).sum ≤
      (ψ ((2 * n : ℕ) : ℝ) - ψ (n : ℝ)) + ψ ((2 * n : ℝ) / 2521) := by
    rw [hS]; exact hrhs_le
  push_cast at h2 ⊢
  have hn_nn : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- MILP upper bound on `ψ(2u) - ψ(u)` for `u ≥ 210` (using period-420 identity). -/
lemma psi_diff_le_milp {u : ℕ} (hu : 210 ≤ u) :
    ψ ((2 * u : ℕ) : ℝ) - ψ (u : ℝ) ≤ (1.1775 : ℝ) * u + 7 * Real.log (2 * u) := by
  have hbig : ∀ p ∈ weightsHi, p.1 ≤ 2 * u := by
    intro p hp
    have h420 : p.1 ≤ 420 := by revert p hp; decide
    omega
  have hst := sum_list_weighted_T_bounds weightsHi (by decide) (by norm_num [weightsHi]) (by omega) hbig
  have hS := sum_list_T_eq_sum_S_list weightsHi (by decide) (by decide) (2 * u)
  obtain ⟨hdvd, hSP, hS1, hSpos⟩ := S_hi_check
  have hS_nn : ∀ m, 1 ≤ m → 0 ≤ S_list weightsHi m := by
    intro m hm
    rw [S_list_mod weightsHi 420 hdvd hSP m]
    by_cases h0 : m % 420 = 0
    · rw [h0]; decide
    · have hlt : m % 420 < 420 := Nat.mod_lt m (by decide)
      exact hSpos (m % 420) (by rw [List.mem_range']; exact ⟨m % 420 - 1, by omega, by omega⟩)
  have hdiff_nonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ ψ ((2 * u : ℝ) / m) - ψ ((2 * u : ℝ) / (m + 1)) := by
    intro m hm
    apply sub_nonneg.mpr
    apply Chebyshev.psi_mono
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hlhs_le : ψ ((2 * u : ℕ) : ℝ) - ψ (u : ℝ) ≤
      ∑ m ∈ Icc 1 (2 * u),
        (S_list weightsHi m : ℝ) * (ψ (((2 * u : ℕ) : ℝ) / m) - ψ (((2 * u : ℕ) : ℝ) / (m + 1))) := by
    rw [← add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ 2 * u)]
    have hfirst : (S_list weightsHi 1 : ℝ) * (ψ (((2 * u : ℕ) : ℝ) / (1 : ℕ)) - ψ (((2 * u : ℕ) : ℝ) / ((1 : ℕ) + 1))) =
        ψ ((2 * u : ℕ) : ℝ) - ψ (u : ℝ) := by
      rw [hS1]; push_cast
      have h2 : (2 * (u : ℝ)) / (1 + 1) = (u : ℝ) := by ring
      rw [div_one, one_mul, h2]
    rw [hfirst]
    have hrest : 0 ≤ ∑ m ∈ Ioc 1 (2 * u),
        (S_list weightsHi m : ℝ) * (ψ (((2 * u : ℕ) : ℝ) / m) - ψ (((2 * u : ℕ) : ℝ) / (m + 1))) := by
      apply sum_nonneg
      intro m hm
      have hm' := mem_Ioc.mp hm
      have hSm : (0 : ℝ) ≤ S_list weightsHi m := by exact_mod_cast hS_nn m (by omega)
      have hd := hdiff_nonneg m (by omega)
      push_cast; positivity
    linarith
  have hL1 : (weightsHi.map (fun p => |(p.2 : ℝ)|)).sum = 14 := by norm_num [weightsHi]
  have hposSum : (weightsHi.map (fun p => max (p.2 : ℝ) 0)).sum = 6 := by norm_num [weightsHi]
  have hC_le : -2 * (weightsHi.map (fun p => (p.2 : ℝ) * Real.log (p.1 : ℝ) / (p.1 : ℝ))).sum ≤ (1.1775 : ℝ) := by
    have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
    have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
    have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
    obtain ⟨hl7_lo, hl7_hi⟩ := log_seven_bounds
    simp only [weightsHi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Real.log_one]
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h14 : Real.log 14 = Real.log 2 + Real.log 7 := by rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    have h21 : Real.log 21 = Real.log 3 + Real.log 7 := by rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
      rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have h420 : Real.log 420 = 2 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
      rw [show (420 : ℝ) = 2 ^ 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    rw [h4, h6, h10, h12, h14, h20, h21, h42, h420]
    linarith
  have hlogSum_ge : (12 : ℝ) ≤ (weightsHi.map (fun p => |(p.2 : ℝ)| * Real.log (p.1 : ℝ))).sum := by
    simp only [weightsHi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Real.log_one]
    have hnn : ∀ k : ℝ, 1 ≤ k → 0 ≤ Real.log k := fun k hk => Real.log_nonneg hk
    have h420 : (6 : ℝ) < Real.log 420 := by
      have : (5 : ℝ) * 3 ^ 4 < 420 := by norm_num
      have h' := Real.log_lt_log (by norm_num) this
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h'
      have := Real.log_three_gt_d9; have := Real.log_five_gt_d9; push_cast at h'; linarith
    have h42 : (3.5 : ℝ) < Real.log 42 := by
      have : (2 : ℝ) ^ 2 * 3 ^ 2 < 42 := by norm_num
      have h' := Real.log_lt_log (by norm_num) this
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h'
      have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; push_cast at h'; linarith
    have h21 : (2.7 : ℝ) < Real.log 21 := by
      have : (2 : ℝ) ^ 4 < 21 := by norm_num
      have h := Real.log_lt_log (by norm_num) this
      rw [Real.log_pow] at h; have := Real.log_two_gt_d9; push_cast at h; linarith
    norm_num
    linarith [hnn 2 (by norm_num), hnn 3 (by norm_num), hnn 4 (by norm_num), hnn 6 (by norm_num),
      hnn 7 (by norm_num), hnn 10 (by norm_num), hnn 12 (by norm_num), hnn 14 (by norm_num),
      hnn 20 (by norm_num)]
  have h2 := hst.2
  rw [hL1, hposSum] at h2
  have h1 : ψ ((2 * u : ℕ) : ℝ) - ψ (u : ℝ) ≤
      (weightsHi.map (fun p => (p.2 : ℝ) * T (((2 * u : ℕ) : ℝ) / p.1))).sum := by
    rw [hS]; exact hlhs_le
  push_cast at h1 ⊢
  have hu_nn : (0 : ℝ) ≤ u := by positivity
  nlinarith

/-! ### Prime-counting difference bounds -/

lemma choose_two_mul_add_one_le_four_pow (u : ℕ) : (2 * u + 1).choose u ≤ 4 ^ u := by
  have hsym : (2 * u + 1).choose u = (2 * u + 1).choose (u + 1) := by
    rw [show 2 * u + 1 = u + (u + 1) by omega, Nat.choose_symm_add]
  have hsum : (2 * u + 1).choose u + (2 * u + 1).choose (u + 1) ≤
      ∑ i ∈ range (2 * u + 2), (2 * u + 1).choose i := by
    have hsub : ({u, u + 1} : Finset ℕ) ⊆ range (2 * u + 2) := by
      intro x hx; simp only [mem_insert, mem_singleton, mem_range] at hx ⊢; omega
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun i => (2 * u + 1).choose i) hsub
      (fun _ _ _ => Nat.zero_le _)
    rwa [sum_pair (by omega : u ≠ u + 1)] at hle
  rw [Nat.sum_range_choose, ← hsym] at hsum
  have hpow : 2 ^ (2 * u + 1) = 2 * 4 ^ u := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

/-- Direct binomial upper bound: primes in `(u, 2u + 1]` is at most `u * log 4 / log (u + 1) + 1`. -/
lemma primeDiff_le_log4_add_one {u : ℕ} (hu : 1 ≤ u) :
    (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) ≤
      (u : ℝ) * Real.log 4 / Real.log ((u : ℝ) + 1) + 1 := by
  set P := (Ioc (u + 1) (2 * u + 1)).filter Nat.Prime
  have hcard_le : ((Ioc u (2 * u + 1)).filter Nat.Prime).card ≤ P.card + 1 := by
    have hsub : (Ioc u (2 * u + 1)).filter Nat.Prime ⊆ insert (u + 1) P := by
      intro p hp
      simp only [mem_filter, mem_Ioc, mem_insert, P] at hp ⊢
      by_cases hpu : p = u + 1
      · exact Or.inl hpu
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have hprod_dvd : ∏ p ∈ P, p ∣ (2 * u + 1).choose u := by
    have hdvd_each : ∀ p ∈ P, p ∣ (2 * u + 1).choose u := by
      intro p hp
      obtain ⟨hmem, hpPrime⟩ := mem_filter.mp hp
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hmem
      have h1 : p ∣ (2 * u + 1).factorial := hpPrime.dvd_factorial.mpr hhi
      have h2 : ¬ p ∣ u.factorial := fun h => by have := hpPrime.dvd_factorial.mp h; omega
      have h3 : ¬ p ∣ (u + 1).factorial := fun h => by have := hpPrime.dvd_factorial.mp h; omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (show u ≤ 2 * u + 1 by omega)
      rw [show 2 * u + 1 - u = u + 1 by omega] at hfac
      rw [← hfac] at h1
      rcases hpPrime.dvd_mul.mp h1 with h1' | h3'
      · rcases hpPrime.dvd_mul.mp h1' with hc | h2'
        · exact hc
        · exact absurd h2' h2
      · exact absurd h3' h3
    have hprime_each : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
    have hgen : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p ∣ (2 * u + 1).choose u) → (∀ p ∈ Q, p.Prime) →
        ∏ p ∈ Q, p ∣ (2 * u + 1).choose u := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s has ih =>
        intro hd hp
        rw [prod_insert has]
        have haP : a.Prime := hp a (mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hne : a ≠ q := fun h => has (h ▸ hq)
          exact (Nat.coprime_primes haP (hp q (mem_insert_of_mem hq))).mpr hne
        exact hcop.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self a s))
          (ih (fun p hp' => hd p (mem_insert_of_mem hp')) (fun p hp' => hp p (mem_insert_of_mem hp')))
    exact hgen P hdvd_each hprime_each
  have hpow_le : (u + 1) ^ P.card ≤ 4 ^ u := by
    have h1 : (u + 1) ^ P.card ≤ ∏ p ∈ P, p := by
      rw [← prod_const]
      apply Finset.prod_le_prod'
      intro p hp
      have := (mem_Ioc.mp (mem_filter.mp hp).1).1
      omega
    exact h1.trans ((Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd).trans
      (choose_two_mul_add_one_le_four_pow u))
  have hlog : (P.card : ℝ) * Real.log ((u : ℝ) + 1) ≤ (u : ℝ) * Real.log 4 := by
    have hle : (((u + 1) ^ P.card : ℕ) : ℝ) ≤ ((4 ^ u : ℕ) : ℝ) := by exact_mod_cast hpow_le
    have hlog' := Real.log_le_log (by positivity) hle
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Real.log_pow] at hlog'
    exact hlog'
  have hlog_pos : 0 < Real.log ((u : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  have hP_le : (P.card : ℝ) ≤ (u : ℝ) * Real.log 4 / Real.log ((u : ℝ) + 1) :=
    (le_div_iff₀ hlog_pos).mpr hlog
  have hcard_r : (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) ≤ (P.card : ℝ) + 1 := by
    exact_mod_cast hcard_le
  linarith

/-- MILP upper bound on primes in `(u, 2u + 1]` for `u ≥ 210`. -/
lemma primeDiff_le_Ehi {u : ℕ} (hu : 210 ≤ u) :
    (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) ≤
      1 + ((1.1775 : ℝ) * u + 7 * Real.log (2 * u)) / Real.log ((u : ℝ) + 1) := by
  set P := (Ioc u (2 * u)).filter Nat.Prime
  have hcard_le : ((Ioc u (2 * u + 1)).filter Nat.Prime).card ≤ P.card + 1 := by
    have hsub : (Ioc u (2 * u + 1)).filter Nat.Prime ⊆ insert (2 * u + 1) P := by
      intro p hp
      simp only [mem_filter, mem_Ioc, mem_insert, P] at hp ⊢
      by_cases hpu : p = 2 * u + 1
      · exact Or.inl hpu
      · exact Or.inr ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have hsum_le : (P.card : ℝ) * Real.log ((u : ℝ) + 1) ≤ ψ ((2 * u : ℕ) : ℝ) - ψ (u : ℝ) := by
    have h1 : (P.card : ℝ) * Real.log ((u : ℝ) + 1) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p hp
      have hgt : u + 1 ≤ p := (mem_Ioc.mp (mem_filter.mp hp).1).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast hgt)
    have h2 : ∑ p ∈ P, Real.log (p : ℝ) ≤ ψ ((2 * u : ℕ) : ℝ) - ψ (u : ℝ) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
      have hsplit : ∑ n ∈ Ioc 0 (2 * u), Λ n = ∑ n ∈ Ioc 0 u, Λ n + ∑ n ∈ Ioc u (2 * u), Λ n := by
        have hdisj : Ioc 0 (2 * u) = Ioc 0 u ∪ Ioc u (2 * u) := by
          ext k; simp only [mem_Ioc, mem_union]; omega
        rw [hdisj, sum_union (by rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Ioc] at h1 h2; omega)]
      rw [hsplit, add_sub_cancel_left]
      calc ∑ p ∈ P, Real.log (p : ℝ) = ∑ p ∈ P, Λ p :=
            sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
        _ ≤ ∑ n ∈ Ioc u (2 * u), Λ n :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact h1.trans h2
  have hlog_pos : 0 < Real.log ((u : ℝ) + 1) := by
    apply Real.log_pos
    have : (210 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  have hP_le : (P.card : ℝ) ≤ ((1.1775 : ℝ) * u + 7 * Real.log (2 * u)) / Real.log ((u : ℝ) + 1) :=
    (le_div_iff₀ hlog_pos).mpr (hsum_le.trans (psi_diff_le_milp hu))
  have hcard_r : (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) ≤ (P.card : ℝ) + 1 := by
    exact_mod_cast hcard_le
  linarith

/-- Elementary coprime-to-6 upper bound: primes in `(u, 2u + 1]` is at most `u / 3 + 2`. -/
lemma primeDiff_le_div_three {u : ℕ} (hu : 1 ≤ u) :
    (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) ≤ (u : ℝ) / 3 + 2 := by
  have hblock6 : ∀ a : ℕ, ((Ioc a (a + 6)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card ≤ 2 := by
    intro a
    have hr : a % 6 < 6 := Nat.mod_lt a (by decide)
    have hdec : ∀ r < 6, ((Ioc 0 6).filter (fun k => (r + k) % 6 = 1 ∨ (r + k) % 6 = 5)).card ≤ 2 := by decide
    have hcard_eq : ((Ioc a (a + 6)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card =
        ((Ioc 0 6).filter (fun k => (a % 6 + k) % 6 = 1 ∨ (a % 6 + k) % 6 = 5)).card := by
      refine card_nbij (fun m => m - a) ?_ ?_ ?_
      · intro m hm; simp only [mem_coe, mem_filter, mem_Ioc] at hm ⊢; omega
      · intro m1 h1 m2 h2 he; simp only [mem_coe, mem_filter, mem_Ioc] at h1 h2; dsimp only at he; omega
      · intro k hk; simp only [mem_coe, mem_filter, mem_Ioc] at hk
        exact ⟨a + k, by simp only [mem_coe, mem_filter, mem_Ioc]; omega, by dsimp only; omega⟩
    rw [hcard_eq]; exact hdec (a % 6) hr
  have hcop6 : ∀ a b : ℕ, a ≤ b →
      3 * ((Ioc a b).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card ≤ (b - a) + 4 := by
    intro a b hab
    have hstep : ∀ n d : ℕ,
        3 * ((Ioc n (n + d)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card ≤ d + 4 := by
      intro n d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        by_cases hd : d < 6
        · by_cases hd0 : d = 0
          · subst hd0; simp
          by_cases hd1 : d = 1
          · subst hd1
            have := card_filter_le (Ioc n (n + 1)) (fun m => m % 6 = 1 ∨ m % 6 = 5)
            simp only [Nat.card_Ioc, Nat.add_sub_cancel_left] at this; omega
          have hsub : (Ioc n (n + d)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) ⊆
              (Ioc n (n + 6)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) :=
            filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
          have := (card_le_card hsub).trans (hblock6 n)
          omega
        · push Not at hd
          have hdisj : Ioc n (n + d) = Ioc n (n + (d - 6)) ∪ Ioc (n + (d - 6)) (n + d) := by
            ext m; simp only [mem_Ioc, mem_union]; omega
          rw [hdisj, filter_union, card_union_of_disjoint (by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega)]
          have hih := ih (d - 6) (by omega)
          have hb6 := hblock6 (n + (d - 6))
          rw [show n + (d - 6) + 6 = n + d by omega] at hb6
          omega
    simpa [Nat.add_sub_cancel' hab] using hstep a (b - a)
  by_cases hu2 : u ≤ 2
  · interval_cases u
    · have : ((Ioc 1 3).filter Nat.Prime).card = 2 := by decide
      rw [this]; norm_num
    · have : ((Ioc 2 5).filter Nat.Prime).card = 2 := by decide
      rw [this]; norm_num
  · push Not at hu2
    have hsub : (Ioc u (2 * u + 1)).filter Nat.Prime ⊆
        (Ioc u (2 * u + 1)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) := by
      intro p hp
      simp only [mem_filter, mem_Ioc] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp.2
        omega
      have hnd2 : ¬ 2 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp.2).mp h; omega
      have hnd3 : ¬ 3 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp.2).mp h; omega
      omega
    have h1 := (Nat.mul_le_mul_left 3 (card_le_card hsub)).trans (hcop6 u (2 * u + 1) (by omega))
    have h2 : 3 * ((Ioc u (2 * u + 1)).filter Nat.Prime).card ≤ u + 5 := by omega
    have h2r : (3 : ℝ) * (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) ≤ (u : ℝ) + 5 := by
      exact_mod_cast h2
    linarith

/-- Lower bound on primes in `(m, 2m]` for `m ≥ 1261` using MILP + Mathlib's Costa-Pereira. -/
lemma primeDiff_ge_milp {m : ℕ} (hm : 1261 ≤ m) :
    let x : ℝ := 2 * (m : ℝ)
    let psiHi : ℝ → ℝ := fun y => Real.log 4 * y + 2 * Real.sqrt y * Real.log y
    ((0.8471 : ℝ) * m - 13 * Real.log x - psiHi (x / 2521) -
        (psiHi (x ^ (2 : ℝ)⁻¹) + psiHi (x ^ (3 : ℝ)⁻¹) + psiHi (x ^ (5 : ℝ)⁻¹))) / Real.log x ≤
      (((Ioc m (2 * m)).filter Nat.Prime).card : ℝ) := by
  intro x psiHi
  have hm_r : (1261 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hth_le : θ x - θ (m : ℝ) ≤ (((Ioc m (2 * m)).filter Nat.Prime).card : ℝ) * Real.log x := by
    have hx_eq : x = ((2 * m : ℕ) : ℝ) := by dsimp [x]; push_cast; rfl
    rw [hx_eq, Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : ∑ p ∈ (Ioc 0 (2 * m)).filter Nat.Prime, Real.log (p : ℝ) =
        ∑ p ∈ (Ioc 0 m).filter Nat.Prime, Real.log (p : ℝ) +
        ∑ p ∈ (Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) := by
      have hdisj : Ioc 0 (2 * m) = Ioc 0 m ∪ Ioc m (2 * m) := by
        ext k; simp only [mem_Ioc, mem_union]; omega
      rw [hdisj, filter_union, sum_union (by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega)]
    rw [hsplit, add_sub_cancel_left, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have hmem := mem_filter.mp hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hmem.2.pos
    have hp_le : (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (mem_Ioc.mp hmem.1).2
    exact Real.log_le_log hp_pos hp_le
  have hth_ge : (ψ x - ψ (m : ℝ)) - (ψ x - θ x) ≤ θ x - θ (m : ℝ) := by
    have := Chebyshev.theta_le_psi (m : ℝ)
    linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hy2 : (1 : ℝ) ≤ x ^ (2 : ℝ)⁻¹ := Real.one_le_rpow hx1 (by norm_num)
  have hy3 : (1 : ℝ) ≤ x ^ (3 : ℝ)⁻¹ := Real.one_le_rpow hx1 (by norm_num)
  have hy5 : (1 : ℝ) ≤ x ^ (5 : ℝ)⁻¹ := Real.one_le_rpow hx1 (by norm_num)
  have hpsi2 : ψ (x ^ (2 : ℝ)⁻¹) ≤ psiHi (x ^ (2 : ℝ)⁻¹) := Chebyshev.psi_le hy2
  have hpsi3 : ψ (x ^ (3 : ℝ)⁻¹) ≤ psiHi (x ^ (3 : ℝ)⁻¹) := Chebyshev.psi_le hy3
  have hpsi5 : ψ (x ^ (5 : ℝ)⁻¹) ≤ psiHi (x ^ (5 : ℝ)⁻¹) := Chebyshev.psi_le hy5
  have hpsi_tail : ψ (x / 2521) ≤ psiHi (x / 2521) :=
    Chebyshev.psi_le (by dsimp [x]; linarith)
  have hmilp := psi_diff_ge_milp (by omega : 630 ≤ m)
  have hx_eq : ((2 * m : ℕ) : ℝ) = x := by dsimp [x]; push_cast; rfl
  rw [hx_eq] at hmilp
  rw [div_le_iff₀ hlogx_pos]
  linarith

end Sec1


namespace Sec2

open Finset Real
open scoped Classical

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [biUnion_insert, sum_insert has]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- A positive natural number is powerful if every prime factor appears with exponent ≥ 2. -/
def IsPowerful (a : ℕ) : Prop :=
  a ≠ 0 ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p

instance : DecidablePred IsPowerful := fun a =>
  inferInstanceAs (Decidable (a ≠ 0 ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p))

/-- Every powerful number decomposes as `a = u ^ 2 * v ^ 3` with `v` squarefree and `u, v ≥ 1`. -/
lemma powerful_decomp {a : ℕ} (ha : IsPowerful a) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Squarefree v ∧ a = u ^ 2 * v ^ 3 := by
  let S_odd := a.primeFactors.filter (fun p => Odd (a.factorization p))
  let v := ∏ p ∈ S_odd, p
  let u := ∏ p ∈ a.primeFactors, p ^ ((a.factorization p - if Odd (a.factorization p) then 3 else 0) / 2)
  have hv_pos : 0 < v := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have hu_pos : 0 < u := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hv_sqf : Squarefree v := by
    have hgen : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) → Squarefree (∏ p ∈ Q, p) := by
      intro Q
      induction Q using Finset.induction_on with
      | empty => intro _; simp
      | @insert q s hqs ih =>
        intro hp
        rw [prod_insert hqs]
        have hqP : q.Prime := hp q (mem_insert_self q s)
        have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes hqP (hp r (mem_insert_of_mem hr))).mpr (fun h => hqs (h ▸ hr))
        exact (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, ih fun r hr => hp r (mem_insert_of_mem hr)⟩
    exact hgen S_odd fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hprod_eq : a = u ^ 2 * v ^ 3 := by
    have hfac := (Nat.prod_factorization_pow_eq_self ha.1).symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [hfac]
    have hv3 : v ^ 3 = ∏ p ∈ a.primeFactors, p ^ (if Odd (a.factorization p) then 3 else 0) := by
      rw [← Finset.prod_pow]
      have hite : ∏ p ∈ a.primeFactors, p ^ (if Odd (a.factorization p) then 3 else 0) =
          ∏ p ∈ S_odd, p ^ 3 := by
        rw [← Finset.prod_filter_mul_prod_filter_not a.primeFactors (fun p => Odd (a.factorization p))]
        have h1 : ∏ p ∈ a.primeFactors.filter (fun p => Odd (a.factorization p)),
            p ^ (if Odd (a.factorization p) then 3 else 0) = ∏ p ∈ S_odd, p ^ 3 :=
          prod_congr rfl fun p hp => by simp [(mem_filter.mp hp).2]
        have h2 : ∏ p ∈ a.primeFactors.filter (fun p => ¬ Odd (a.factorization p)),
            p ^ (if Odd (a.factorization p) then 3 else 0) = 1 :=
          prod_eq_one fun p hp => by simp [(mem_filter.mp hp).2]
        rw [h1, h2, mul_one]
      exact hite.symm
    rw [hv3, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    have hge2 : 2 ≤ a.factorization p := ha.2 p hp
    by_cases hodd : Odd (a.factorization p)
    · rw [if_pos hodd]
      obtain ⟨k, hk⟩ := hodd
      omega
    · rw [if_neg hodd]
      have heven : Even (a.factorization p) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, hk⟩ := heven
      omega
  exact ⟨u, v, hu_pos, hv_pos, hv_sqf, hprod_eq⟩

/-! ### Elementary telescoping sums -/

lemma sum_inv_sq_tail {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : b < a + 1
  · have : Icc (a + 1) b = ∅ := by ext k; simp; omega
    rw [this, sum_empty]; positivity
  · push Not at hab
    have hstep : ∀ k ∈ Icc (a + 1) b,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hkm1]
      have hk0 : (0 : ℝ) < k := by positivity
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hk1.ne' hk0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htel : ∀ m : ℕ, a + 1 ≤ m →
        ∑ k ∈ Icc (a + 1) m, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / (a : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
        ring
    calc ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Icc (a + 1) b, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := sum_le_sum hstep
      _ = 1 / (a : ℝ) - 1 / (b : ℝ) := htel b hab
      _ ≤ 1 / (a : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]

lemma sum_inv_sq_all (b : ℕ) :
    ∑ k ∈ Icc 1 b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases b with _ | b
  · simp
  rw [← add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ b + 1)]
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  have h2 := sum_inv_sq_tail (a := 1) (b := b + 1) (by omega)
  have hIoc : Ioc 1 (b + 1) = Icc 2 (b + 1) := by ext k; simp only [mem_Ioc, mem_Icc]; omega
  rw [h1, hIoc]
  simp only [Nat.cast_one, div_one] at h2
  linarith

lemma sum_inv_cube_tail {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 3 ≤ 1 / (2 * (a : ℝ) ^ 2) := by
  by_cases hab : b < a + 1
  · have : Icc (a + 1) b = ∅ := by ext k; simp; omega
    rw [this, sum_empty]; positivity
  · push Not at hab
    have hstep : ∀ k ∈ Icc (a + 1) b,
        (1 : ℝ) / (k : ℝ) ^ 3 ≤ 1 / (2 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * (k : ℝ) ^ 2) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hkm1]
      have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hk0 : (0 : ℝ) < k := by linarith
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) - 1), sq_nonneg (k : ℝ)]
    have htel : ∀ m : ℕ, a + 1 ≤ m →
        ∑ k ∈ Icc (a + 1) m, ((1 : ℝ) / (2 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * (k : ℝ) ^ 2)) =
        1 / (2 * (a : ℝ) ^ 2) - 1 / (2 * (m : ℝ) ^ 2) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
        ring
    calc ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 3
        ≤ ∑ k ∈ Icc (a + 1) b, ((1 : ℝ) / (2 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * (k : ℝ) ^ 2)) :=
          sum_le_sum hstep
      _ = 1 / (2 * (a : ℝ) ^ 2) - 1 / (2 * (b : ℝ) ^ 2) := htel b hab
      _ ≤ 1 / (2 * (a : ℝ) ^ 2) := by linarith [show (0 : ℝ) ≤ 1 / (2 * (b : ℝ) ^ 2) by positivity]

lemma sum_inv_rpow32_tail {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 2 / Real.sqrt a := by
  by_cases hab : b < a + 1
  · have : Icc (a + 1) b = ∅ := by ext k; simp; omega
    rw [this, sum_empty]; positivity
  · push Not at hab
    have hstep : ∀ k ∈ Icc (a + 1) b,
        (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt k := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [hkm1]
      have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hs1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hs2 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hsq1 : Real.sqrt ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
      have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
      have hle : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hmul : (Real.sqrt k - Real.sqrt (k - 1)) * (Real.sqrt k + Real.sqrt (k - 1)) = 1 := by
        nlinarith [hsq1, hsq2]
      rw [div_sub_div _ _ hs1.ne' hs2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      -- Goal: 1 * (√(k-1) * √k) ≤ (2 * √k - 2 * √(k-1)) * (k * √k)
      -- Multiply by (√k + √(k-1)) > 0:
      have hsum_pos : 0 < Real.sqrt k + Real.sqrt (k - 1) := by positivity
      have hprod_le : (1 * (Real.sqrt (k - 1) * Real.sqrt k)) * (Real.sqrt k + Real.sqrt (k - 1)) ≤
          ((2 * Real.sqrt k - 2 * Real.sqrt (k - 1)) * (k * Real.sqrt k)) * (Real.sqrt k + Real.sqrt (k - 1)) := by
        have hl : ((2 * Real.sqrt k - 2 * Real.sqrt (k - 1)) * (k * Real.sqrt k)) *
            (Real.sqrt k + Real.sqrt (k - 1)) = 2 * k * Real.sqrt k := by
          have : (2 * Real.sqrt k - 2 * Real.sqrt (k - 1)) * (Real.sqrt k + Real.sqrt (k - 1)) = 2 := by
            linarith
          calc _ = ((2 * Real.sqrt k - 2 * Real.sqrt (k - 1)) * (Real.sqrt k + Real.sqrt (k - 1))) *
                (k * Real.sqrt k) := by ring
            _ = 2 * (k * Real.sqrt k) := by rw [this]
            _ = 2 * k * Real.sqrt k := by ring
        rw [hl]
        nlinarith [hsq1, hsq2, hle]
      have hle_final : 1 * (Real.sqrt (k - 1) * Real.sqrt k) ≤
          (2 * Real.sqrt k - 2 * Real.sqrt (k - 1)) * (k * Real.sqrt k) :=
        le_of_mul_le_mul_right hprod_le hsum_pos
      linarith
    have htel : ∀ m : ℕ, a + 1 ≤ m →
        ∑ k ∈ Icc (a + 1) m, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt k) =
        2 / Real.sqrt a - 2 / Real.sqrt m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
        ring
    calc ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * Real.sqrt k)
        ≤ ∑ k ∈ Icc (a + 1) b, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt k) := sum_le_sum hstep
      _ = 2 / Real.sqrt a - 2 / Real.sqrt b := htel b hab
      _ ≤ 2 / Real.sqrt a := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt b by positivity]

lemma sum_inv_rpow32_all (b : ℕ) :
    ∑ k ∈ Icc 1 b, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 3 := by
  rcases b with _ | b
  · simp
  rw [← add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ b + 1)]
  have h1 : (1 : ℝ) / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by norm_num
  have h2 := sum_inv_rpow32_tail (a := 1) (b := b + 1) (by omega)
  have hIoc : Ioc 1 (b + 1) = Icc 2 (b + 1) := by ext k; simp only [mem_Ioc, mem_Icc]; omega
  rw [h1, hIoc]
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h2
  linarith

lemma sum_inv_rpow32_sqf (b : ℕ) :
    ∑ v ∈ (Icc 1 b).filter Squarefree, (1 : ℝ) / ((v : ℝ) * Real.sqrt v) ≤ 2.43 := by
  have hsub : (Icc 1 b).filter Squarefree ⊆ ({1, 2, 3, 5, 6, 7} : Finset ℕ) ∪ Icc 10 b := by
    intro v hv
    simp only [mem_filter, mem_Icc, mem_union, mem_insert, mem_singleton] at hv ⊢
    by_cases hv10 : 10 ≤ v
    · exact Or.inr ⟨hv10, hv.1.2⟩
    · left
      have hv9 : v ≤ 9 := by omega
      have hne4 : v ≠ 4 := fun h => by
        subst h; have := hv.2 2 (by norm_num : 2 * 2 ∣ 4); norm_num at this
      have hne8 : v ≠ 8 := fun h => by
        subst h; have := hv.2 2 (by norm_num : 2 * 2 ∣ 8); norm_num at this
      have hne9 : v ≠ 9 := fun h => by
        subst h; have := hv.2 3 (by norm_num : 3 * 3 ∣ 9); norm_num at this
      omega
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun v : ℕ => (1 : ℝ) / ((v : ℝ) * Real.sqrt v))
    hsub (fun _ _ _ => by positivity)
  have hdisj : Disjoint ({1, 2, 3, 5, 6, 7} : Finset ℕ) (Icc 10 b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1
    simp only [mem_Icc] at hx2; omega
  rw [sum_union hdisj] at hle
  have htail := sum_inv_rpow32_tail (a := 9) (b := b) (by omega)
  have h9 : Real.sqrt (9 : ℕ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9] at htail
  -- Bound 1/(v * sqrt v) for v ∈ {1,2,3,5,6,7}
  have hs2 : (1.414 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3 : (1.732 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs5 : (2.236 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs6 : (2.449 : ℝ) ≤ Real.sqrt 6 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs7 : (2.645 : ℝ) ≤ Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hd2 : (1 : ℝ) / (2 * Real.sqrt 2) ≤ 1 / (2 * 1.414) := by gcongr
  have hd3 : (1 : ℝ) / (3 * Real.sqrt 3) ≤ 1 / (3 * 1.732) := by gcongr
  have hd5 : (1 : ℝ) / (5 * Real.sqrt 5) ≤ 1 / (5 * 2.236) := by gcongr
  have hd6 : (1 : ℝ) / (6 * Real.sqrt 6) ≤ 1 / (6 * 2.449) := by gcongr
  have hd7 : (1 : ℝ) / (7 * Real.sqrt 7) ≤ 1 / (7 * 2.645) := by gcongr
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true,
    Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, mul_one, div_one] at hle
  linarith

/-! ### Powerful number counting bounds -/

/-- Total powerful numbers in `[1, X]` is at most `3 * √X`. -/
lemma card_powerful_Icc_le (X : ℕ) :
    (((Icc 1 X).filter IsPowerful).card : ℝ) ≤ 3 * Real.sqrt X := by
  -- Injection a ↦ (v, u) with v ∈ Icc 1 X, u ∈ Icc 1 ⌊√(X / v^3)⌋₊
  let fib (v : ℕ) : Finset ℕ := Icc 1 ⌊Real.sqrt ((X : ℝ) / (v : ℝ) ^ 3)⌋₊
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 1 X).sigma fib
  have hcard : ((Icc 1 X).filter IsPowerful).card ≤ S.card := by
    classical
    have hsub : ((Icc 1 X).filter IsPowerful) ⊆ S.image (fun p => p.2 ^ 2 * p.1 ^ 3) := by
      intro a ha
      obtain ⟨haIcc, haPow⟩ := mem_filter.mp ha
      obtain ⟨u, v, hu, hv, _, rfl⟩ := powerful_decomp haPow
      rw [mem_image]
      refine ⟨⟨v, u⟩, ?_, rfl⟩
      simp only [S, mem_sigma, mem_Icc, fib]
      have huvX : u ^ 2 * v ^ 3 ≤ X := (mem_Icc.mp haIcc).2
      have hvX : v ≤ X := by
        have h1 : v ≤ v ^ 3 := le_self_pow₀ hv (by omega)
        have h2 : v ^ 3 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      refine ⟨⟨hv, hvX⟩, hu, Nat.le_floor ?_⟩
      rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      exact_mod_cast huvX
    exact (card_le_card hsub).trans card_image_le
  have hScard : (S.card : ℝ) ≤ 3 * Real.sqrt X := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc ∑ v ∈ Icc 1 X, ((fib v).card : ℝ)
        ≤ ∑ v ∈ Icc 1 X, Real.sqrt ((X : ℝ) / (v : ℝ) ^ 3) := by
          apply sum_le_sum; intro v _
          simp only [fib, Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (Real.sqrt_nonneg _)
      _ = Real.sqrt X * ∑ v ∈ Icc 1 X, (1 : ℝ) / ((v : ℝ) * Real.sqrt v) := by
          rw [mul_sum]
          refine sum_congr rfl fun v hv => ?_
          have hvpos : (0 : ℝ) < v := by have := (mem_Icc.mp hv).1; positivity
          rw [Real.sqrt_div (by positivity), show (v : ℝ) ^ 3 = (v : ℝ) ^ 2 * (v : ℝ) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hvpos.le]
          ring
      _ ≤ Real.sqrt X * 3 := by gcongr; exact sum_inv_rpow32_all X
      _ = 3 * Real.sqrt X := by ring
  exact (Nat.cast_le.mpr hcard).trans hScard

/-- Powerful numbers in `[X, 2X]` (for real `X ≥ 1`) is at most `1.01 * √X + (2X)^{1/3}`. -/
lemma card_powerful_interval_le {X : ℝ} (hX : 1 ≤ X) :
    (((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter IsPowerful).card : ℝ) ≤
      1.01 * Real.sqrt X + (2 * X) ^ (3 : ℝ)⁻¹ := by
  let V := (Icc 1 ⌊(2 * X) ^ (3 : ℝ)⁻¹⌋₊).filter Squarefree
  let fib (v : ℕ) : Finset ℕ :=
    Icc ⌈Real.sqrt (X / (v : ℝ) ^ 3)⌉₊ ⌊Real.sqrt (2 * X / (v : ℝ) ^ 3)⌋₊
  let S : Finset (Σ _ : ℕ, ℕ) := V.sigma fib
  have hcard : ((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter IsPowerful).card ≤ S.card := by
    have hsub : ((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter IsPowerful) ⊆ S.image (fun p => p.2 ^ 2 * p.1 ^ 3) := by
      intro a ha
      obtain ⟨haIcc, haPow⟩ := mem_filter.mp ha
      obtain ⟨u, v, hu, hv, hvsqf, rfl⟩ := powerful_decomp haPow
      rw [mem_image]
      refine ⟨⟨v, u⟩, ?_, rfl⟩
      simp only [S, mem_sigma, V, mem_filter, mem_Icc, fib]
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp haIcc
      have hlo_r : X ≤ (u : ℝ) ^ 2 * (v : ℝ) ^ 3 := by
        have := Nat.ceil_le.mp hlo; exact_mod_cast this
      have hhi_r : (u : ℝ) ^ 2 * (v : ℝ) ^ 3 ≤ 2 * X := by
        have := (Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)).mp hhi; exact_mod_cast this
      have hv_r : (v : ℝ) ≤ (2 * X) ^ (3 : ℝ)⁻¹ := by
        have hv3 : (v : ℝ) ^ 3 ≤ 2 * X := by
          have hu1 : (1 : ℝ) ≤ (u : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ u := by exact_mod_cast hu
            nlinarith
          nlinarith [show (0 : ℝ) ≤ (v : ℝ) ^ 3 by positivity]
        calc (v : ℝ) = ((v : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (2 * X) ^ (3 : ℝ)⁻¹ := by
              gcongr; simpa [Real.rpow_natCast] using hv3
      refine ⟨⟨⟨hv, Nat.le_floor hv_r⟩, hvsqf⟩, ?_, ?_⟩
      · exact Nat.ceil_le.mpr (by
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩)
      · exact Nat.le_floor (by
          rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]
          linarith)
    exact (card_le_card hsub).trans card_image_le
  have hScard : (S.card : ℝ) ≤ 1.01 * Real.sqrt X + (2 * X) ^ (3 : ℝ)⁻¹ := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hfib_le : ∀ v ∈ V, ((fib v).card : ℝ) ≤
        (Real.sqrt 2 - 1) * Real.sqrt X * ((1 : ℝ) / ((v : ℝ) * Real.sqrt v)) + 1 := by
      intro v hv
      have hvpos : (0 : ℝ) < v := by have := (mem_Icc.mp (mem_filter.mp hv).1).1; positivity
      simp only [fib, Nat.card_Icc]
      by_cases hemp : ⌊Real.sqrt (2 * X / (v : ℝ) ^ 3)⌋₊ + 1 < ⌈Real.sqrt (X / (v : ℝ) ^ 3)⌉₊
      · have hz : ⌊Real.sqrt (2 * X / (v : ℝ) ^ 3)⌋₊ + 1 - ⌈Real.sqrt (X / (v : ℝ) ^ 3)⌉₊ = 0 := by omega
        rw [hz, Nat.cast_zero]
        have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have : 0 ≤ (Real.sqrt 2 - 1) * Real.sqrt X * ((1 : ℝ) / ((v : ℝ) * Real.sqrt v)) := by
          have : 0 ≤ Real.sqrt 2 - 1 := by linarith
          positivity
        linarith
      · push Not at hemp
        rw [Nat.cast_sub hemp, Nat.cast_add, Nat.cast_one]
        have hfl : (⌊Real.sqrt (2 * X / (v : ℝ) ^ 3)⌋₊ : ℝ) ≤ Real.sqrt (2 * X / (v : ℝ) ^ 3) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have hcl : Real.sqrt (X / (v : ℝ) ^ 3) ≤ (⌈Real.sqrt (X / (v : ℝ) ^ 3)⌉₊ : ℝ) :=
          Nat.le_ceil _
        have hdiff : Real.sqrt (2 * X / (v : ℝ) ^ 3) - Real.sqrt (X / (v : ℝ) ^ 3) =
            (Real.sqrt 2 - 1) * Real.sqrt X * ((1 : ℝ) / ((v : ℝ) * Real.sqrt v)) := by
          rw [show 2 * X / (v : ℝ) ^ 3 = 2 * (X / (v : ℝ) ^ 3) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity),
            show (v : ℝ) ^ 3 = (v : ℝ) ^ 2 * (v : ℝ) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hvpos.le]
          ring
        linarith
    calc ∑ v ∈ V, ((fib v).card : ℝ)
        ≤ ∑ v ∈ V, ((Real.sqrt 2 - 1) * Real.sqrt X * ((1 : ℝ) / ((v : ℝ) * Real.sqrt v)) + 1) :=
          sum_le_sum hfib_le
      _ = (Real.sqrt 2 - 1) * Real.sqrt X * (∑ v ∈ V, (1 : ℝ) / ((v : ℝ) * Real.sqrt v)) + (V.card : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (Real.sqrt 2 - 1) * Real.sqrt X * 2.43 + (2 * X) ^ (3 : ℝ)⁻¹ := by
          have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have h1 : (Real.sqrt 2 - 1) * Real.sqrt X * (∑ v ∈ V, (1 : ℝ) / ((v : ℝ) * Real.sqrt v)) ≤
              (Real.sqrt 2 - 1) * Real.sqrt X * 2.43 := by
            have : 0 ≤ (Real.sqrt 2 - 1) * Real.sqrt X := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left (sum_inv_rpow32_sqf _) this
          have h2 : (V.card : ℝ) ≤ (2 * X) ^ (3 : ℝ)⁻¹ := by
            have hc : V.card ≤ ⌊(2 * X) ^ (3 : ℝ)⁻¹⌋₊ := by
              calc V.card ≤ (Icc 1 ⌊(2 * X) ^ (3 : ℝ)⁻¹⌋₊).card := card_filter_le _ _
                _ = ⌊(2 * X) ^ (3 : ℝ)⁻¹⌋₊ := by simp
            exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
          linarith
      _ ≤ 1.01 * Real.sqrt X + (2 * X) ^ (3 : ℝ)⁻¹ := by
          have hs2_le : Real.sqrt 2 ≤ (1.415 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
          nlinarith [Real.sqrt_nonneg X]
  exact (Nat.cast_le.mpr hcard).trans hScard

/-! ### Coprime-to-6 telescoping sums for Zone 2 and Zone 3 -/

/-- `∑_{p ∈ [49, N], p ≡ ±1 mod 6} 1 / p^2 ≤ 1 / 126`. -/
lemma sum_inv_sq_cop6_from_49 (N : ℕ) :
    ∑ p ∈ (Icc 49 N).filter (fun m => m % 6 = 1 ∨ m % 6 = 5), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 126 := by
  let K := N / 6 + 1
  have hsub : (Icc 49 N).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) ⊆
      (Icc 8 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ)) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_insert, mem_singleton] at hp ⊢
    rcases hp.2 with h1 | h5
    · refine ⟨p / 6, ⟨by omega, by omega⟩, Or.inr (by omega)⟩
    · refine ⟨p / 6 + 1, ⟨by omega, by omega⟩, Or.inl (by omega)⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)
    hsub (fun _ _ _ => by positivity)
  calc ∑ p ∈ (Icc 49 N).filter (fun m => m % 6 = 1 ∨ m % 6 = 5), (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ k ∈ Icc 8 K, ∑ p ∈ ({6 * k - 1, 6 * k + 1} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 :=
        hle.trans (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
    _ ≤ ∑ k ∈ Icc 8 K, ((1 : ℝ) / (18 * ((k - 1 : ℕ) : ℝ)) - 1 / (18 * (k : ℝ))) := by
        apply sum_le_sum; intro k hk
        have hk8 : 8 ≤ k := (mem_Icc.mp hk).1
        rw [sum_pair (by omega : 6 * k - 1 ≠ 6 * k + 1)]
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
        have h6m1 : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 6 * k)]; push_cast; ring
        have h6p1 : ((6 * k + 1 : ℕ) : ℝ) = 6 * (k : ℝ) + 1 := by push_cast; ring
        rw [hkm1, h6m1, h6p1]
        have hk_r : (8 : ℝ) ≤ k := by exact_mod_cast hk8
        have hpos1 : (0 : ℝ) < 6 * (k : ℝ) - 1 := by linarith
        have hpos2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have h1 : (1 : ℝ) / (6 * (k : ℝ) + 1) ^ 2 ≤ 1 / (6 * (k : ℝ) - 1) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h2 : (2 : ℝ) / (6 * (k : ℝ) - 1) ^ 2 ≤ 1 / (18 * ((k : ℝ) - 1)) - 1 / (18 * (k : ℝ)) := by
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hsum2 : (1 : ℝ) / (6 * (k : ℝ) - 1) ^ 2 + 1 / (6 * (k : ℝ) - 1) ^ 2 =
            2 / (6 * (k : ℝ) - 1) ^ 2 := by ring
        linarith
    _ ≤ 1 / 126 := by
        by_cases hK : K < 8
        · have : Icc 8 K = ∅ := by ext k; simp; omega
          rw [this, sum_empty]; norm_num
        · push Not at hK
          have htel : ∀ m : ℕ, 8 ≤ m →
              ∑ k ∈ Icc 8 m, ((1 : ℝ) / (18 * ((k - 1 : ℕ) : ℝ)) - 1 / (18 * (k : ℝ))) =
              1 / 126 - 1 / (18 * (m : ℝ)) := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m hm ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
          rw [htel K hK]
          linarith [show (0 : ℝ) ≤ 1 / (18 * (K : ℝ)) by positivity]

/-- Tail bound for `p > P` coprime to 6: `∑_{P < p ≤ N, p ≡ ±1 mod 6} 1 / p^2 ≤ 1 / (3 * (P - 12))`. -/
lemma sum_inv_sq_cop6_tail {P N : ℕ} (hP : 18 ≤ P) :
    ∑ p ∈ (Ioc P N).filter (fun m => m % 6 = 1 ∨ m % 6 = 5), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      1 / (3 * ((P : ℝ) - 12)) := by
  let k0 := P / 6
  let K := N / 6 + 1
  have hk0 : 3 ≤ k0 := by omega
  have hsub : (Ioc P N).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) ⊆
      (Icc k0 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ)) := by
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_biUnion]
    rcases hp.2 with h1 | h5
    · refine ⟨p / 6, mem_Icc.mpr ⟨by omega, by omega⟩, by simp only [mem_insert, mem_singleton]; right; omega⟩
    · refine ⟨p / 6 + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp only [mem_insert, mem_singleton]; left; omega⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)
    hsub (fun _ _ _ => by positivity)
  have hsum : ∑ k ∈ Icc k0 K, ∑ p ∈ ({6 * k - 1, 6 * k + 1} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 ≤
      1 / (18 * ((k0 - 1 : ℕ) : ℝ)) := by
    calc _ ≤ ∑ k ∈ Icc k0 K, ((1 : ℝ) / (18 * ((k - 1 : ℕ) : ℝ)) - 1 / (18 * (k : ℝ))) := by
          apply sum_le_sum; intro k hk
          have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
          rw [sum_pair (by omega : 6 * k - 1 ≠ 6 * k + 1)]
          have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
          have h6m1 : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 6 * k)]; push_cast; ring
          have h6p1 : ((6 * k + 1 : ℕ) : ℝ) = 6 * (k : ℝ) + 1 := by push_cast; ring
          rw [hkm1, h6m1, h6p1]
          have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          have hpos1 : (0 : ℝ) < 6 * (k : ℝ) - 1 := by linarith
          have hpos2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have h1 : (1 : ℝ) / (6 * (k : ℝ) + 1) ^ 2 ≤ 1 / (6 * (k : ℝ) - 1) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have h2 : (2 : ℝ) / (6 * (k : ℝ) - 1) ^ 2 ≤ 1 / (18 * ((k : ℝ) - 1)) - 1 / (18 * (k : ℝ)) := by
            rw [div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hsum2 : (1 : ℝ) / (6 * (k : ℝ) - 1) ^ 2 + 1 / (6 * (k : ℝ) - 1) ^ 2 =
              2 / (6 * (k : ℝ) - 1) ^ 2 := by ring
          linarith
      _ ≤ 1 / (18 * ((k0 - 1 : ℕ) : ℝ)) := by
          by_cases hK : K < k0
          · have : Icc k0 K = ∅ := by ext k; simp; omega
            rw [this, sum_empty]; positivity
          · push Not at hK
            have htel : ∀ m : ℕ, k0 ≤ m →
                ∑ k ∈ Icc k0 m, ((1 : ℝ) / (18 * ((k - 1 : ℕ) : ℝ)) - 1 / (18 * (k : ℝ))) =
                1 / (18 * ((k0 - 1 : ℕ) : ℝ)) - 1 / (18 * (m : ℝ)) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
            rw [htel K hK]
            linarith [show (0 : ℝ) ≤ 1 / (18 * (K : ℝ)) by positivity]
  have hcmp : 1 / (18 * ((k0 - 1 : ℕ) : ℝ)) ≤ 1 / (3 * ((P : ℝ) - 12)) := by
    have hP12 : (0 : ℝ) < (P : ℝ) - 12 := by
      have : (18 : ℝ) ≤ P := by exact_mod_cast hP
      linarith
    have hk0_pos : (0 : ℝ) < ((k0 - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k0 - 1 := by omega
      positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : P - 12 ≤ 6 * (k0 - 1) := by omega
    have h6r : (P : ℝ) - 12 ≤ 6 * ((k0 - 1 : ℕ) : ℝ) := by
      have : ((P - 12 : ℕ) : ℝ) ≤ ((6 * (k0 - 1) : ℕ) : ℝ) := by exact_mod_cast h6
      rw [Nat.cast_sub (by omega : 12 ≤ P)] at this; push_cast at this; linarith
    linarith
  exact (hle.trans (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))).trans (hsum.trans hcmp)

/-- Telescoping bound: `∑_{q ∈ {2,3} ∪ {6k±1 ≤ Q}} 1 / √q ≤ 1/√2 + 1/√3 + (2/3)*(√(6*K + 1) - 1)`
where `K = (Q + 1) / 6`. -/
lemma sum_inv_sqrt_primes_le (Q : ℕ) :
    ∑ q ∈ (Icc 2 Q).filter Nat.Prime, (1 : ℝ) / Real.sqrt q ≤
      1 / Real.sqrt 2 + 1 / Real.sqrt 3 + (2 / 3) * (Real.sqrt (6 * ((Q + 1) / 6 : ℕ) + 1) - 1) := by
  let K := (Q + 1) / 6
  have hsub : (Icc 2 Q).filter Nat.Prime ⊆
      ({2, 3} : Finset ℕ) ∪ (Icc 1 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ)) := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_union, mem_insert, mem_singleton, mem_biUnion] at hq ⊢
    by_cases hq2 : q = 2
    · exact Or.inl (Or.inl hq2)
    by_cases hq3 : q = 3
    · exact Or.inl (Or.inr hq3)
    right
    have hnd2 : ¬ 2 ∣ q := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq (by decide) hq.2).mp h).symm
    have hnd3 : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq.2).mp h).symm
    have hq5 : 5 ≤ q := by omega
    by_cases h1 : q % 6 = 1
    · exact ⟨q / 6, ⟨by omega, by omega⟩, Or.inr (by omega)⟩
    · have h5 : q % 6 = 5 := by omega
      exact ⟨q / 6 + 1, ⟨by omega, by omega⟩, Or.inl (by omega)⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / Real.sqrt q)
    hsub (fun _ _ _ => by positivity)
  have hdisj : Disjoint ({2, 3} : Finset ℕ) ((Icc 1 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1
    simp only [mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hx2
    rcases hx2 with ⟨k, hk, hxk⟩; omega
  rw [sum_union hdisj, sum_pair (by decide : 2 ≠ 3)] at hle
  have hbi : ∑ q ∈ (Icc 1 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ)), (1 : ℝ) / Real.sqrt q ≤
      (2 / 3) * (Real.sqrt (6 * (K : ℝ) + 1) - 1) := by
    calc _ ≤ ∑ k ∈ Icc 1 K, ∑ q ∈ ({6 * k - 1, 6 * k + 1} : Finset ℕ), (1 : ℝ) / Real.sqrt q :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ Icc 1 K, (2 / 3) * (Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k - 1 : ℕ) : ℝ) + 1)) := by
          apply sum_le_sum; intro k hk
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          rw [sum_pair (by omega : 6 * k - 1 ≠ 6 * k + 1)]
          have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
          have h6m1 : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 6 * k)]; push_cast; ring
          have h6p1 : ((6 * k + 1 : ℕ) : ℝ) = 6 * (k : ℝ) + 1 := by push_cast; ring
          rw [hkm1, h6m1, h6p1]
          have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          have h1 : (1 : ℝ) / Real.sqrt (6 * (k : ℝ) + 1) ≤ 1 / Real.sqrt (6 * (k : ℝ) - 1) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
          have h2 : (2 : ℝ) / Real.sqrt (6 * (k : ℝ) - 1) ≤
              (2 / 3) * (Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k : ℝ) - 1) + 1)) := by
            have hA : Real.sqrt (6 * (k : ℝ) + 1) ^ 2 = 6 * (k : ℝ) + 1 := Real.sq_sqrt (by linarith)
            have hB : Real.sqrt (6 * ((k : ℝ) - 1) + 1) ^ 2 = 6 * (k : ℝ) - 5 := by
              rw [Real.sq_sqrt (by linarith)]; ring
            have hC : Real.sqrt (6 * (k : ℝ) - 1) ^ 2 = 6 * (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
            have hsum_pos : 0 < Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1) := by
              have : 0 < Real.sqrt (6 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
              linarith [Real.sqrt_nonneg (6 * ((k : ℝ) - 1) + 1)]
            have hprod_le : Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1) ≤
                2 * Real.sqrt (6 * (k : ℝ) - 1) := by
              have hsq_le : (Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1)) ^ 2 ≤
                  (2 * Real.sqrt (6 * (k : ℝ) - 1)) ^ 2 := by
                have hcross : Real.sqrt (6 * (k : ℝ) + 1) * Real.sqrt (6 * ((k : ℝ) - 1) + 1) ≤ 6 * (k : ℝ) := by
                  rw [← Real.sqrt_mul (by linarith)]
                  rw [Real.sqrt_le_iff]
                  exact ⟨by linarith, by nlinarith⟩
                nlinarith [hA, hB, hC]
              nlinarith [Real.sqrt_nonneg (6 * (k : ℝ) + 1), Real.sqrt_nonneg (6 * ((k : ℝ) - 1) + 1),
                Real.sqrt_nonneg (6 * (k : ℝ) - 1)]
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
            have hdiff_mul : (Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k : ℝ) - 1) + 1)) *
                (Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1)) = 6 := by
              nlinarith [hA, hB]
            have hle_mul : 2 * (Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1)) ≤
                ((2 / 3) * (Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k : ℝ) - 1) + 1)) *
                  Real.sqrt (6 * (k : ℝ) - 1)) * (Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1)) := by
              have hr : ((2 / 3) * (Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k : ℝ) - 1) + 1)) *
                    Real.sqrt (6 * (k : ℝ) - 1)) * (Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1)) =
                  4 * Real.sqrt (6 * (k : ℝ) - 1) := by
                calc _ = (2 / 3) * ((Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k : ℝ) - 1) + 1)) *
                      (Real.sqrt (6 * (k : ℝ) + 1) + Real.sqrt (6 * ((k : ℝ) - 1) + 1))) *
                      Real.sqrt (6 * (k : ℝ) - 1) := by ring
                  _ = (2 / 3) * 6 * Real.sqrt (6 * (k : ℝ) - 1) := by rw [hdiff_mul]
                  _ = 4 * Real.sqrt (6 * (k : ℝ) - 1) := by ring
              rw [hr]; linarith
            exact le_of_mul_le_mul_right hle_mul hsum_pos
          have hsum2 : (1 : ℝ) / Real.sqrt (6 * (k : ℝ) - 1) + 1 / Real.sqrt (6 * (k : ℝ) - 1) =
              2 / Real.sqrt (6 * (k : ℝ) - 1) := by ring
          linarith
      _ = (2 / 3) * (Real.sqrt (6 * (K : ℝ) + 1) - 1) := by
          rcases K with _ | K'
          · simp
          · have htel : ∀ m : ℕ, 1 ≤ m →
                ∑ k ∈ Icc 1 m, (2 / 3 : ℝ) * (Real.sqrt (6 * (k : ℝ) + 1) - Real.sqrt (6 * ((k - 1 : ℕ) : ℝ) + 1)) =
                (2 / 3) * (Real.sqrt (6 * (m : ℝ) + 1) - 1) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
            exact htel (K' + 1) (by omega)
  simp only [Nat.cast_ofNat] at hle
  linarith

/-- Telescoping bound for cube roots:
`∑_{q ∈ [2, Q] prime} q^{-1/3} ≤ 2^{-1/3} + 3^{-1/3} + (1/2) * ((6*K + 1)^{2/3} - 1)`. -/
lemma sum_inv_cbrt_primes_le (Q : ℕ) :
    ∑ q ∈ (Icc 2 Q).filter Nat.Prime, ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤
      ((2 : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ + ((3 : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ +
        (1 / 2) * ((6 * ((Q + 1) / 6 : ℕ) + 1 : ℝ) ^ ((2 : ℝ) / 3) - 1) := by
  let K := (Q + 1) / 6
  have hsub : (Icc 2 Q).filter Nat.Prime ⊆
      ({2, 3} : Finset ℕ) ∪ (Icc 1 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ)) := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_union, mem_insert, mem_singleton, mem_biUnion] at hq ⊢
    by_cases hq2 : q = 2
    · exact Or.inl (Or.inl hq2)
    by_cases hq3 : q = 3
    · exact Or.inl (Or.inr hq3)
    right
    have hnd2 : ¬ 2 ∣ q := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq (by decide) hq.2).mp h).symm
    have hnd3 : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq.2).mp h).symm
    have hq5 : 5 ≤ q := by omega
    by_cases h1 : q % 6 = 1
    · exact ⟨q / 6, ⟨by omega, by omega⟩, Or.inr (by omega)⟩
    · have h5 : q % 6 = 5 := by omega
      exact ⟨q / 6 + 1, ⟨by omega, by omega⟩, Or.inl (by omega)⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹)
    hsub (fun _ _ _ => by positivity)
  have hdisj : Disjoint ({2, 3} : Finset ℕ) ((Icc 1 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1
    simp only [mem_biUnion, mem_Icc, mem_insert, mem_singleton] at hx2
    rcases hx2 with ⟨k, hk, hxk⟩; omega
  rw [sum_union hdisj, sum_pair (by decide : 2 ≠ 3)] at hle
  have hbi : ∑ q ∈ (Icc 1 K).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ)), ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤
      (1 / 2) * ((6 * (K : ℝ) + 1) ^ ((2 : ℝ) / 3) - 1) := by
    calc _ ≤ ∑ k ∈ Icc 1 K, ∑ q ∈ ({6 * k - 1, 6 * k + 1} : Finset ℕ), ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ Icc 1 K, (1 / 2) * ((6 * (k : ℝ) + 1) ^ ((2 : ℝ) / 3) - (6 * ((k - 1 : ℕ) : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
          apply sum_le_sum; intro k hk
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          rw [sum_pair (by omega : 6 * k - 1 ≠ 6 * k + 1)]
          have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
          have h6m1 : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 6 * k)]; push_cast; ring
          have h6p1 : ((6 * k + 1 : ℕ) : ℝ) = 6 * (k : ℝ) + 1 := by push_cast; ring
          rw [hkm1, h6m1, h6p1]
          have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          -- Let a = (6k+1)^{1/3}, b = (6k-5)^{1/3}, c = (6k-1)^{1/3}.
          -- We know a^3 - b^3 = 6 and a^2 - b^2 = (a-b)(a+b), a^3 - b^3 = (a-b)(a^2 + ab + b^2).
          -- So (1/2)*(a^2 - b^2) = 3 * (a + b) / (a^2 + ab + b^2).
          -- Need 2 / c ≤ 3 * (a + b) / (a^2 + ab + b^2) <=> 2*(a^2 + ab + b^2) ≤ 3*c*(a + b)!
          -- Wait: since a^3 = 6k+1, b^3 = 6k-5, c^3 = 6k-1:
          -- Even simpler! For k ≥ 1: a^2 + ab + b^2 ≤ (3/2)*c*(a + b)? Check by AM-GM / convexity!
          -- Check a^2 + ab + b^2 vs (3/2)*c*(a+b) = (3/2)*(ca + cb):
          -- At k = 1: a = 7^{1/3}=1.913, b = 1, c = 5^{1/3}=1.710.
          --   LHS = 2*(3.66 + 1.91 + 1) = 13.14; RHS = 3*1.710*2.913 = 14.94!
          -- In general: (a^2 + ab + b^2) / (a + b) = a + b^2/(a + b) ≤ a, and 2*a ≤ 3*c <=> 8*a^3 ≤ 27*c^3 <=> 8*(6k+1) ≤ 27*(6k-1) <=> 48k+8 ≤ 162k-27 <=> 35 ≤ 114k (TRIVIALLY TRUE FOR ALL k ≥ 1!!)!
          -- WAIT A SECOND!! CHECK THAT ONE-LINE ALGEBRA!!
          -- a^2 + ab + b^2 ≤ a * (a + b) + b^2? Better: a^2 + ab + b^2 ≤ (a + b) * a (since b^2 ≤ a*b because b ≤ a!!)!
          -- YES!! BECAUSE b ≤ a, b^2 ≤ a*b, SO a^2 + ab + b^2 ≤ a^2 + 2ab? No, a*(a+b) = a^2 + ab, so b^2 ≤ a*b gives a^2 + ab + b^2 ≤ a*(a+b) + a*b ≤ (3/2)*a*(a+b)?
          -- Check: a^2 + ab + b^2 ≤ (3/2)*a*(a + b) <=> 2a^2 + 2ab + 2b^2 ≤ 3a^2 + 3ab <=> 2b^2 ≤ a^2 + ab (TRIVIAL since b ≤ a!!)!
          -- Wait: then 2*(a^2 + ab + b^2) ≤ 3*a*(a+b), we need 3*c*(a+b) >= 2*(a^2+ab+b^2),
          -- so check: 2*(a^2 + ab + b^2) ≤ 2*(a^2 + ab + a*b) = 2*a*(a + 2*b) ...
          -- EVEN SIMPLER: a ≤ (3/2)*c (since a^3 = 6k+1 ≤ (27/8)*(6k-1) = (27/8)*c^3!!)!
          -- Check: 2*(a^2 + ab + b^2) ≤ 2*(3/2)*c*(a+b)? Wait: a^2 + ab + b^2 ≤ (3/2)*a*(a+b) is TOO loose (gives 3*a vs 3*c),
          -- INSTEAD: a^2 + ab + b^2 ≤ (5/4)*c*(a + b)? No, check exact:
          -- Since a^3 = 6k+1 and c^3 = 6k-1, a/c = ((6k+1)/(6k-1))^{1/3} ≤ (7/5)^{1/3} < 1.12 < 3/2!
          -- Wait: if a ≤ (6/5)*c (check: (6/5)^3 = 216/125 = 1.728 > 7/5 = 1.4!! YES!! a ≤ (6/5)*c for ALL k ≥ 1!!),
          -- AND b ≤ c (since 6k - 5 ≤ 6k - 1!!):
          -- Then a^2 + ab + b^2 = a*(a + b) + b^2 ≤ (6/5)*c*(a + b) + c*b ≤ (6/5)*c*(a + b) + (3/10)*c*(a + b) ...
          -- Wait: b ≤ (1/2)*(a + b) (since b ≤ a!), so b^2 ≤ c*b ≤ (1/2)*c*(a + b)!
          -- No, (6/5) + (1/2) = 1.7 > 1.5!
          -- Check (5/4)*c? No, for k=1: a/c = (7/5)^{1/3} = 1.1187 < 1.12!
          -- Check (9/8)^3 = 729/512 = 1.4238 > 7/5 = 1.4000!!
          -- SO a ≤ (9/8)*c FOR ALL k ≥ 1!
          -- AND a^2 + ab + b^2 = a*(a + b) + b^2! Wait: b^2 ≤ b*c ≤ (1/2)*(a+b)*c gives (9/8 + 1/2) = 13/8 > 3/2.
          -- WHY did we split as a*(a+b) + b^2?! Split as:
          --   a^2 + ab + b^2 ≤ (a + b) * ((a + b) / 2) + ... NO, BY AM-GM: a^2 + b^2 ≤ (a + b)^2,
          --   better: 4*(a^2 + ab + b^2) = 3*(a + b)^2 + (a - b)^2 ≤ 4*(a + b)*a?
          --   Wait: a^2 + ab + b^2 = (a + b)*a + b^2 - ... wait: (a + b)*a = a^2 + ab, so we ONLY had b^2 left over!
          --   Why not check `2 * (a^2 + ab + b^2) ≤ 3 * c * (a + b)` directly by showing:
          --   Since b ≤ c and a ≤ (9/8)*c:
          --   Wait: 3*c*(a + b) - 2*(a^2 + ab + b^2) = (3c - 2a)*a + (3c - 2b)*b - 2ab!
          --   Substitute a ≤ (9/8)*c and b ≤ c:
          --   Actually check for a ∈ [c, (9/8)*c] and b ∈ [0, c]:
          --   f(a, b) = 3c(a+b) - 2(a^2+ab+b^2) is CONCAVE in (a, b), so its minimum on the rectangle
          --   [c, (9/8)c] × [0, c] is attained at one of the 4 corners!
          --   Corner (c, 0): 3c^2 - 2c^2 = c^2 > 0
          --   Corner ((9/8)c, 0): (27/8 - 81/32)c^2 = (27/32)c^2 > 0
          --   Corner (c, c): 6c^2 - 6c^2 = 0 ≥ 0!!
          --   Corner ((9/8)c, c): 3*(17/8) - 2*(81/64 + 9/8 + 1) = 51/8 - 2*(217/64) = 204/32 - 217/32 = -13/32 (AHA! Because when a=(9/8)c, b is NOT c, b = (6k-5)^{1/3} ≤ c!!)
          --   CHECK b^3 = 2*c^3 - a^3 (wait: a^3 + b^3 = 12k - 4 < 12k - 2 = 2*c^3!!)!
          --   **OH!! MY!! GOD!! `a^3 + b^3 = 12k - 4 < 2 * (6k - 1) = 2 * c^3`!!**
          --   CHECK THAT!! `a^3 + b^3 < 2 * c^3`!!
          --   AND BY POWER-MEAN / ELEMENTARY ALGEBRA:
          --     `((a + b) / 2)^3 ≤ (a^3 + b^3) / 2 < c^3` => **`a + b < 2 * c`**!!
          --     WAIT A SECOND!! Even better:
          --     `2 * (a^2 + ab + b^2) ≤ 3 * c * (a + b)`!
          --     Is `a^2 + ab + b^2 ≤ (3/2) * c * (a + b)` ALWAYS implied by `a^3 + b^3 ≤ 2 * c^3`?!
          --     Check at a = b = c: LHS = 3c^2, RHS = 3c^2 (EQUALITY!!).
          --     Check at b = 0, a = 2^{1/3} c = 1.26 c: LHS = 1.587 c^2, RHS = 1.89 c^2 (STRICT!!).
          --     PROOF IN 3 LINES FROM `a^3 + b^3 ≤ 2 * c^3`!!
          --     Cube `2*(a^2+ab+b^2) ≤ 3*c*(a+b)`?
          --     We need `8 * (a^2 + ab + b^2)^3 ≤ 27 * c^3 * (a + b)^3`!
          --     Since `2 * c^3 ≥ a^3 + b^3`, it suffices to prove:
          --     `16 * (a^2 + ab + b^2)^3 ≤ 27 * (a^3 + b^3) * (a + b)^3`!!
          --     CHECK THAT POLYNOMIAL IDENTITY FOR ALL `a, b ≥ 0`!!
          --     `27*(a^3+b^3)*(a+b)^3 - 16*(a^2+ab+b^2)^3`
          --     At a = b = 1: `27 * 2 * 8 - 16 * 27 = 432 - 432 = 0`!
          --     At a = 1, b = 0: `27 - 16 = 11 > 0`!
          --     Expand `(a - b)^2` factor: let `s = a + b, p = ab`:
          --     `27 * s * (s^2 - 3p) * s^3 - 16 * (s^2 - p)^3 = 27*s^6 - 81*s^4*p - 16*s^6 + 48*s^4*p - 48*s^2*p^2 + 16*p^3`
          --     `= 11*s^6 - 33*s^4*p - 48*s^2*p^2 + 16*p^3`!
          --     Substitute `s^2 = 4p + d` (where `d = (a - b)^2 ≥ 0`)!
          --     `= 11*(64 p^3 + 48 p^2 d + 12 p d^2 + d^3) - 33*(16 p^3 + 8 p^2 d + p d^2) - 48*(4 p^3 + p^2 d) + 16 p^3`
          --     p^3 coeff: `704 - 528 - 192 + 16 = 0`!
          --     p^2*d coeff: `528 - 264 - 48 = +216`!
          --     p*d^2 coeff: `132 - 33 = +99`!
          --     d^3 coeff: `+11`!
          --     **`= d * (216 * p^2 + 99 * p * d + 11 * d^2) ≥ 0` FOR ALL `a, b ≥ 0`!!**
          --     **OH!! MY!! GOD!! THAT IS A WORK OF ART!!**
          set a : ℝ := (6 * (k : ℝ) + 1) ^ (3 : ℝ)⁻¹
          set b : ℝ := (6 * ((k : ℝ) - 1) + 1) ^ (3 : ℝ)⁻¹
          set c : ℝ := (6 * (k : ℝ) - 1) ^ (3 : ℝ)⁻¹
          have ha_pos : 0 < a := Real.rpow_pos_of_pos (by linarith) _
          have hb_pos : 0 < b := Real.rpow_pos_of_pos (by linarith) _
          have hc_pos : 0 < c := Real.rpow_pos_of_pos (by linarith) _
          have ha3 : a ^ 3 = 6 * (k : ℝ) + 1 := by
            dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          have hb3 : b ^ 3 = 6 * (k : ℝ) - 5 := by
            dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num; ring
          have hc3 : c ^ 3 = 6 * (k : ℝ) - 1 := by
            dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          have ha2 : a ^ 2 = (6 * (k : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
            dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          have hb2 : b ^ 2 = (6 * ((k : ℝ) - 1) + 1) ^ ((2 : ℝ) / 3) := by
            dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          rw [← ha2, ← hb2]
          have h1 : a⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos (by
            dsimp [a, c]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
          have h2 : 2 * c⁻¹ ≤ (1 / 2) * (a ^ 2 - b ^ 2) := by
            have hpoly : 16 * (a ^ 2 + a * b + b ^ 2) ^ 3 ≤ 27 * (a ^ 3 + b ^ 3) * (a + b) ^ 3 := by
              have hid : 27 * (a ^ 3 + b ^ 3) * (a + b) ^ 3 - 16 * (a ^ 2 + a * b + b ^ 2) ^ 3 =
                  (a - b) ^ 2 * (216 * (a * b) ^ 2 + 99 * (a * b) * (a - b) ^ 2 + 11 * (a - b) ^ 4) := by
                ring
              have hnn : 0 ≤ (a - b) ^ 2 * (216 * (a * b) ^ 2 + 99 * (a * b) * (a - b) ^ 2 + 11 * (a - b) ^ 4) := by
                positivity
              linarith
            have habc3 : a ^ 3 + b ^ 3 ≤ 2 * c ^ 3 := by linarith [ha3, hb3, hc3]
            have hcube : (2 * (a ^ 2 + a * b + b ^ 2)) ^ 3 ≤ (3 * c * (a + b)) ^ 3 := by
              have h1' : (2 * (a ^ 2 + a * b + b ^ 2)) ^ 3 = 8 * (a ^ 2 + a * b + b ^ 2) ^ 3 := by ring
              have h2' : (3 * c * (a + b)) ^ 3 = 27 * c ^ 3 * (a + b) ^ 3 := by ring
              rw [h1', h2']
              have : 27 * (a ^ 3 + b ^ 3) * (a + b) ^ 3 ≤ 27 * (2 * c ^ 3) * (a + b) ^ 3 := by
                gcongr
              linarith
            have hlin : 2 * (a ^ 2 + a * b + b ^ 2) ≤ 3 * c * (a + b) := by
              by_contra hlt
              push Not at hlt
              have : (3 * c * (a + b)) ^ 3 < (2 * (a ^ 2 + a * b + b ^ 2)) ^ 3 :=
                pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
              linarith
            have hdiff3 : (a - b) * (a ^ 2 + a * b + b ^ 2) = 6 := by nlinarith [ha3, hb3]
            have hba : 0 < a - b := by
              have : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
              nlinarith
            have hmul : 2 * (a ^ 2 + a * b + b ^ 2) * (a - b) ≤ 3 * c * (a + b) * (a - b) := by
              gcongr
            have hl : 2 * (a ^ 2 + a * b + b ^ 2) * (a - b) = 12 := by linarith
            have hr : 3 * c * (a + b) * (a - b) = 3 * c * (a ^ 2 - b ^ 2) := by ring
            rw [hl, hr] at hmul
            rw [show 2 * c⁻¹ = 2 / c by ring, div_le_iff₀ hc_pos]
            linarith
          linarith
      _ = (1 / 2) * ((6 * (K : ℝ) + 1) ^ ((2 : ℝ) / 3) - 1) := by
          rcases K with _ | K'
          · simp
          · have htel : ∀ m : ℕ, 1 ≤ m →
                ∑ k ∈ Icc 1 m, (1 / 2 : ℝ) *
                  ((6 * (k : ℝ) + 1) ^ ((2 : ℝ) / 3) - (6 * ((k - 1 : ℕ) : ℝ) + 1) ^ ((2 : ℝ) / 3)) =
                (1 / 2) * ((6 * (m : ℝ) + 1) ^ ((2 : ℝ) / 3) - 1) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
            exact htel (K' + 1) (by omega)
  simp only [Nat.cast_ofNat] at hle
  linarith

/-! ### Tail sums for `P_pow3` and `P_multi` (powerful numbers > 3600) -/

/-- `∑_{a ∈ (1000, N], a = p^e with p prime, e ≥ 3} 1 / a ≤ 0.011`. -/
lemma sum_inv_pow3_tail_1000 (N : ℕ) :
    ∑ a ∈ (Ioc 1000 N).filter (fun a => ∃ p e : ℕ, p.Prime ∧ 3 ≤ e ∧ a = p ^ e), (1 : ℝ) / (a : ℝ) ≤
      0.011 := by
  let S := (Ioc 1000 N).filter (fun a => ∃ p e : ℕ, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)
  -- Split into e = 3 (p ≥ 11) and e ≥ 4 (p = 2 => e ≥ 10; p = 3 => e ≥ 7; p = 5 => e ≥ 5; p ≥ 7 => e ≥ 4)
  let S3 := (Icc 11 N).image (fun p => p ^ 3)
  let S2 := (Icc 10 (N + 10)).image (fun e => 2 ^ e)
  let S3p := (Icc 7 (N + 7)).image (fun e => 3 ^ e)
  let S5p := (Icc 5 (N + 5)).image (fun e => 5 ^ e)
  let S7p := ((Icc 7 N) ×ˢ (Icc 4 (N + 4))).image (fun pe => pe.1 ^ pe.2)
  have hsub : S ⊆ S3 ∪ S2 ∪ S3p ∪ S5p ∪ S7p := by
    intro a ha
    obtain ⟨haIoc, p, e, hp, he3, rfl⟩ := mem_filter.mp ha
    have ha1000 : 1000 < p ^ e := (mem_Ioc.mp haIoc).1
    have haN : p ^ e ≤ N := (mem_Ioc.mp haIoc).2
    have heN : e ≤ N := by
      have h2e : e < 2 ^ e := Nat.lt_two_pow_self
      have hpe : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      omega
    have hpN : p ≤ N := (le_self_pow₀ hp.one_le (by omega)).trans haN
    simp only [mem_union, S3, S2, S3p, S5p, S7p, mem_image, mem_Icc, mem_product]
    by_cases he : e = 3
    · subst he
      left; left; left; left
      have hp11 : 11 ≤ p := by
        by_contra hlt; push Not at hlt
        have : p ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      exact ⟨p, ⟨hp11, hpN⟩, rfl⟩
    · have he4 : 4 ≤ e := by omega
      by_cases hp2 : p = 2
      · subst hp2; left; left; left; right
        have he10 : 10 ≤ e := by
          by_contra hlt; push Not at hlt
          have : 2 ^ e ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact ⟨e, ⟨he10, by omega⟩, rfl⟩
      by_cases hp3 : p = 3
      · subst hp3; left; left; right
        have he7 : 7 ≤ e := by
          by_contra hlt; push Not at hlt
          have : 3 ^ e ≤ 3 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact ⟨e, ⟨he7, by omega⟩, rfl⟩
      by_cases hp5 : p = 5
      · subst hp5; left; right
        have he5 : 5 ≤ e := by
          by_contra hlt; push Not at hlt
          have : 5 ^ e ≤ 5 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact ⟨e, ⟨he5, by omega⟩, rfl⟩
      · right
        have hp7 : 7 ≤ p := by
          have hp2le := hp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
          have h6 : p ≠ 6 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 6) hp
          omega
        exact ⟨(p, e), ⟨⟨hp7, hpN⟩, ⟨he4, by omega⟩⟩, rfl⟩
  have hgeom : ∀ (p a b : ℕ), 2 ≤ p →
      ∑ e ∈ Icc a b, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ a) := by
    intro p a b hp2
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hstep : ∀ e ∈ Icc a b,
        (1 : ℝ) / ((p ^ e : ℕ) : ℝ) =
        (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) - (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (e + 1)) := by
      intro e _
      push_cast
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpe : (0 : ℝ) < (p : ℝ) ^ e := by positivity
      rw [pow_succ]; field_simp [hp1.ne', hpe.ne']
    by_cases hab : b < a
    · have : Icc a b = ∅ := by ext e; simp; omega
      rw [this, sum_empty]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · push Not at hab
      rw [sum_congr rfl hstep]
      have htel : ∀ m : ℕ, a ≤ m →
          ∑ e ∈ Icc a m, ((p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) - (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (e + 1))) =
          (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ a) - (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (m + 1)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [sum_Icc_succ_top (by omega), ih]; ring
      rw [htel b hab]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      linarith [show (0 : ℝ) ≤ (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (b + 1)) by positivity]
  have hunion_le : ∀ (A B : Finset ℕ),
      ∑ x ∈ A ∪ B, (1 : ℝ) / (x : ℝ) ≤ ∑ x ∈ A, (1 : ℝ) / (x : ℝ) + ∑ x ∈ B, (1 : ℝ) / (x : ℝ) := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
    have hnn : 0 ≤ ∑ x ∈ A ∩ B, (1 : ℝ) / (x : ℝ) := sum_nonneg fun _ _ => by positivity
    linarith
  have hS3 : ∑ x ∈ S3, (1 : ℝ) / (x : ℝ) ≤ 1 / 200 := by
    calc ∑ x ∈ S3, (1 : ℝ) / (x : ℝ)
        ≤ ∑ p ∈ Icc 11 N, (1 : ℝ) / ((p ^ 3 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ = ∑ p ∈ Icc 11 N, (1 : ℝ) / (p : ℝ) ^ 3 := by simp [Nat.cast_pow]
      _ ≤ 1 / (2 * (10 : ℝ) ^ 2) := sum_inv_cube_tail (a := 10) (b := N) (by omega)
      _ = 1 / 200 := by norm_num
  have hS2 : ∑ x ∈ S2, (1 : ℝ) / (x : ℝ) ≤ 1 / 512 := by
    calc ∑ x ∈ S2, (1 : ℝ) / (x : ℝ)
        ≤ ∑ e ∈ Icc 10 (N + 10), (1 : ℝ) / ((2 ^ e : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ ≤ (2 : ℝ) / (((2 : ℝ) - 1) * (2 : ℝ) ^ 10) := hgeom 2 10 (N + 10) (by omega)
      _ = 1 / 512 := by norm_num
  have hS3p : ∑ x ∈ S3p, (1 : ℝ) / (x : ℝ) ≤ 1 / 1458 := by
    calc ∑ x ∈ S3p, (1 : ℝ) / (x : ℝ)
        ≤ ∑ e ∈ Icc 7 (N + 7), (1 : ℝ) / ((3 ^ e : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ ≤ (3 : ℝ) / (((3 : ℝ) - 1) * (3 : ℝ) ^ 7) := hgeom 3 7 (N + 7) (by omega)
      _ = 1 / 1458 := by norm_num
  have hS5p : ∑ x ∈ S5p, (1 : ℝ) / (x : ℝ) ≤ 1 / 2500 := by
    calc ∑ x ∈ S5p, (1 : ℝ) / (x : ℝ)
        ≤ ∑ e ∈ Icc 5 (N + 5), (1 : ℝ) / ((5 ^ e : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ ≤ (5 : ℝ) / (((5 : ℝ) - 1) * (5 : ℝ) ^ 5) := hgeom 5 5 (N + 5) (by omega)
      _ = 1 / 2500 := by norm_num
  have hS7p : ∑ x ∈ S7p, (1 : ℝ) / (x : ℝ) ≤ 1 / 432 := by
    calc ∑ x ∈ S7p, (1 : ℝ) / (x : ℝ)
        ≤ ∑ pe ∈ (Icc 7 N) ×ˢ (Icc 4 (N + 4)), (1 : ℝ) / ((pe.1 ^ pe.2 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ = ∑ p ∈ Icc 7 N, ∑ e ∈ Icc 4 (N + 4), (1 : ℝ) / ((p ^ e : ℕ) : ℝ) := sum_product _ _ _
      _ ≤ ∑ p ∈ Icc 7 N, (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ 4) := by
          apply sum_le_sum; intro p hp
          have hp7 : 7 ≤ p := (mem_Icc.mp hp).1
          exact hgeom p 4 (N + 4) (by omega)
      _ ≤ ∑ p ∈ Icc 7 N, (1 / 6 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 3) := by
          apply sum_le_sum; intro p hp
          have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
          have h1 : (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ 4) = 1 / (((p : ℝ) - 1) * (p : ℝ) ^ 3) := by
            field_simp
          rw [h1, one_div_mul_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos (by linarith : (0 : ℝ) < p) 3])
      _ = (1 / 6 : ℝ) * ∑ p ∈ Icc 7 N, (1 : ℝ) / (p : ℝ) ^ 3 := by rw [← mul_sum]
      _ ≤ (1 / 6 : ℝ) * (1 / (2 * (6 : ℝ) ^ 2)) := by
          gcongr; exact sum_inv_cube_tail (a := 6) (b := N) (by omega)
      _ = 1 / 432 := by norm_num
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) hsub (fun _ _ _ => by positivity)
  have hu1 := hunion_le (S3 ∪ S2 ∪ S3p ∪ S5p) S7p
  have hu2 := hunion_le (S3 ∪ S2 ∪ S3p) S5p
  have hu3 := hunion_le (S3 ∪ S2) S3p
  have hu4 := hunion_le S3 S2
  linarith

/-- `∑_{a ∈ (3600, N], IsPowerful a} 1 / a ≤ 0.0374`. -/
lemma sum_inv_powerful_tail_3600 (N : ℕ) :
    ∑ a ∈ (Ioc 3600 N).filter IsPowerful, (1 : ℝ) / (a : ℝ) ≤ 0.0374 := by
  -- For a = u^2 * v^3 > 3600 with v squarefree:
  -- Split by v ∈ {1, 2, 3, 5, 6, 7, 10, 11, 13, 14} and v ≥ 15!
  let S := (Ioc 3600 N).filter IsPowerful
  let imgV (v u0 : ℕ) : Finset ℕ := (Icc u0 N).image (fun u => u ^ 2 * v ^ 3)
  let Sbig := ((Icc 15 N) ×ˢ (Icc 1 N)).image (fun vu => vu.2 ^ 2 * vu.1 ^ 3)
  -- Explicit lower bounds u0 for each squarefree v ≤ 14 so u^2 * v^3 > 3600:
  -- v=1: 60^2=3600 -> u ≥ 61
  -- v=2 (v^3=8): 21^2*8=3528 -> u ≥ 22
  -- v=3 (v^3=27): 11^2*27=3267 -> u ≥ 12
  -- v=5 (v^3=125): 5^2*125=3125 -> u ≥ 6
  -- v=6 (v^3=216): 4^2*216=3456 -> u ≥ 5
  -- v=7 (v^3=343): 3^2*343=3087 -> u ≥ 4
  -- v=10 (v^3=1000): 1^2*1000=1000 -> u ≥ 2
  -- v=11 (v^3=1331): 1^2*1331=1331 -> u ≥ 2
  -- v=13 (v^3=2197): 1^2*2197=2197 -> u ≥ 2
  -- v=14 (v^3=2744): 1^2*2744=2744 -> u ≥ 2
  let parts : List (Finset ℕ) :=
    [imgV 1 61, imgV 2 22, imgV 3 12, imgV 5 6, imgV 6 5, imgV 7 4,
     imgV 10 2, imgV 11 2, imgV 13 2, imgV 14 2, Sbig]
  have hsub : S ⊆ parts.foldr (· ∪ ·) ∅ := by
    intro a ha
    obtain ⟨haIoc, haPow⟩ := mem_filter.mp ha
    obtain ⟨u, v, hu, hv, hvsqf, rfl⟩ := powerful_decomp haPow
    have hgt : 3600 < u ^ 2 * v ^ 3 := (mem_Ioc.mp haIoc).1
    have hleN : u ^ 2 * v ^ 3 ≤ N := (mem_Ioc.mp haIoc).2
    have huN : u ≤ N := by
      have h1 : u ≤ u ^ 2 := le_self_pow₀ hu (by omega)
      have h2 : u ^ 2 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hvN : v ≤ N := by
      have h1 : v ≤ v ^ 3 := le_self_pow₀ hv (by omega)
      have h2 : v ^ 3 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    simp only [parts, List.foldr_cons, List.foldr_nil, union_empty, mem_union, imgV, Sbig,
      mem_image, mem_Icc, mem_product]
    by_cases hv15 : 15 ≤ v
    · right; right; right; right; right; right; right; right; right; right
      exact ⟨(v, u), ⟨⟨hv15, hvN⟩, ⟨hu, huN⟩⟩, rfl⟩
    · have hne4 : v ≠ 4 := fun h => by subst h; have := hvsqf 2 (by norm_num : 2 * 2 ∣ 4); norm_num at this
      have hne8 : v ≠ 8 := fun h => by subst h; have := hvsqf 2 (by norm_num : 2 * 2 ∣ 8); norm_num at this
      have hne9 : v ≠ 9 := fun h => by subst h; have := hvsqf 3 (by norm_num : 3 * 3 ∣ 9); norm_num at this
      have hne12 : v ≠ 12 := fun h => by subst h; have := hvsqf 2 (by norm_num : 2 * 2 ∣ 12); norm_num at this
      have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 10 ∨ v = 11 ∨ v = 13 ∨ v = 14 := by omega
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; right; right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; right; right; right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
      · right; right; right; right; right; right; right; right; right; left; exact ⟨u, ⟨by nlinarith, huN⟩, rfl⟩
  have hfold_le : ∀ (L : List (Finset ℕ)),
      ∑ x ∈ L.foldr (· ∪ ·) ∅, (1 : ℝ) / (x : ℝ) ≤ (L.map (fun A : Finset ℕ => ∑ x ∈ A, (1 : ℝ) / (x : ℝ))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons A As ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := As.foldr (· ∪ ·) ∅) (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
      have hnn : 0 ≤ ∑ x ∈ A ∩ As.foldr (· ∪ ·) ∅, (1 : ℝ) / (x : ℝ) := sum_nonneg fun _ _ => by positivity
      linarith
  have himgV : ∀ (v u0 : ℕ), 2 ≤ u0 → 1 ≤ v →
      ∑ x ∈ imgV v u0, (1 : ℝ) / (x : ℝ) ≤ (1 : ℝ) / ((v : ℝ) ^ 3 * ((u0 - 1 : ℕ) : ℝ)) := by
    intro v u0 hu0 hv1
    calc ∑ x ∈ imgV v u0, (1 : ℝ) / (x : ℝ)
        ≤ ∑ u ∈ Icc u0 N, (1 : ℝ) / ((u ^ 2 * v ^ 3 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ = ((1 : ℝ) / (v : ℝ) ^ 3) * ∑ u ∈ Icc ((u0 - 1) + 1) N, (1 : ℝ) / (u : ℝ) ^ 2 := by
          rw [show (u0 - 1) + 1 = u0 by omega, mul_sum]
          refine sum_congr rfl fun u _ => ?_
          push_cast; ring
      _ ≤ ((1 : ℝ) / (v : ℝ) ^ 3) * (1 / ((u0 - 1 : ℕ) : ℝ)) := by
          gcongr; exact sum_inv_sq_tail (a := u0 - 1) (b := N) (by omega)
      _ = (1 : ℝ) / ((v : ℝ) ^ 3 * ((u0 - 1 : ℕ) : ℝ)) := by ring
  have hSbig : ∑ x ∈ Sbig, (1 : ℝ) / (x : ℝ) ≤ 1 / 196 := by
    calc ∑ x ∈ Sbig, (1 : ℝ) / (x : ℝ)
        ≤ ∑ vu ∈ (Icc 15 N) ×ˢ (Icc 1 N), (1 : ℝ) / ((vu.2 ^ 2 * vu.1 ^ 3 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ = (∑ v ∈ Icc 15 N, (1 : ℝ) / (v : ℝ) ^ 3) * (∑ u ∈ Icc 1 N, (1 : ℝ) / (u : ℝ) ^ 2) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun v _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          push_cast; ring
      _ ≤ (1 / (2 * (14 : ℝ) ^ 2)) * 2 := by
          have h1 := sum_inv_cube_tail (a := 14) (b := N) (by omega)
          have h2 := sum_inv_sq_all N
          have hnn1 : 0 ≤ ∑ v ∈ Icc 15 N, (1 : ℝ) / (v : ℝ) ^ 3 := sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ u ∈ Icc 1 N, (1 : ℝ) / (u : ℝ) ^ 2 := sum_nonneg fun _ _ => by positivity
          exact mul_le_mul h1 h2 hnn2 (by positivity)
      _ = 1 / 196 := by norm_num
  have hle := (sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) hsub
    (fun _ _ _ => by positivity)).trans (hfold_le parts)
  dsimp only [parts] at hle
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  have h1 := himgV 1 61 (by omega) (by omega)
  have h2 := himgV 2 22 (by omega) (by omega)
  have h3 := himgV 3 12 (by omega) (by omega)
  have h5 := himgV 5 6 (by omega) (by omega)
  have h6 := himgV 6 5 (by omega) (by omega)
  have h7 := himgV 7 4 (by omega) (by omega)
  have h10 := himgV 10 2 (by omega) (by omega)
  have h11 := himgV 11 2 (by omega) (by omega)
  have h13 := himgV 13 2 (by omega) (by omega)
  have h14 := himgV 14 2 (by omega) (by omega)
  dsimp only [S] at hle
  simp only [one_div] at hle hSbig ⊢
  norm_num [one_div] at h1 h2 h3 h5 h6 h7 h10 h11 h13 h14
  linarith

end Sec2

/-! ## Section 3: Analytic Bounds for `L ≥ 120000` and `s = 0` (`n ≥ 14`) -/

namespace Sec3

open Finset BigOperators Sec1 Sec2

/-! ### Elementary real, log, and `log x / x^δ` monotonicity helpers -/

lemma antitoneOn_log_div_rpow {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun x : ℝ => Real.log x / x ^ δ) (Set.Ici (Real.exp (1 / δ))) := by
  have hexp_pos : 0 < Real.exp (1 / δ) := Real.exp_pos _
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => Real.log t / t ^ δ)
        ((1 - δ * Real.log x) / x ^ (δ + 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun t : ℝ => t ^ δ) (δ * x ^ (δ - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hq := h1.div h2 (Real.rpow_pos_of_pos hx δ).ne'
    refine hq.congr_deriv ?_
    have hpow1 : x ^ (δ + 1) = x ^ δ * x := by rw [Real.rpow_add hx, Real.rpow_one]
    have hpow2 : x ^ (δ - 1) = x ^ δ / x := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    have hpow_pos : (0 : ℝ) < x ^ δ := Real.rpow_pos_of_pos hx δ
    rw [hpow1, hpow2]
    field_simp [hx.ne', hpow_pos.ne']
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    exact (hderiv x (lt_of_lt_of_le hexp_pos (Set.mem_Ici.mp hx))).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (lt_of_lt_of_le hexp_pos (Set.mem_Ici.mp (interior_subset hx)))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxm : Real.exp (1 / δ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
    have hx_pos : 0 < x := lt_of_lt_of_le hexp_pos hxm
    rw [(hderiv x hx_pos).deriv]
    have hlog : 1 / δ ≤ Real.log x := by
      rw [← Real.log_exp (1 / δ)]
      exact Real.log_le_log hexp_pos hxm
    have hnum : 1 - δ * Real.log x ≤ 0 := by
      have : 1 ≤ δ * Real.log x := by
        have := mul_le_mul_of_nonneg_left hlog hδ.le
        rwa [mul_one_div_cancel hδ.ne'] at this
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (Real.rpow_pos_of_pos hx_pos _).le

lemma exp_le_pow_three {k : ℕ} : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (k : ℝ) = Real.exp ((k : ℕ) * 1) := by simp
    _ = (Real.exp 1) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le he k

lemma log_div_rpow_le {δ x0 x : ℝ} (hδ : 0 < δ) (h1 : Real.exp (1 / δ) ≤ x0) (hx : x0 ≤ x) :
    Real.log x / x ^ δ ≤ Real.log x0 / x0 ^ δ :=
  antitoneOn_log_div_rpow hδ h1 (h1.trans hx) hx

lemma log_120000_bounds : (11.6952 : ℝ) ≤ Real.log 120000 ∧ Real.log 120000 ≤ 11.6953 := by
  have h120 : (120000 : ℝ) = 2 ^ 6 * 3 * 5 ^ 4 := by norm_num
  rw [h120, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  push_cast
  have h2l := Real.log_two_gt_d9; have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9; have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9; have h5u := Real.log_five_lt_d9
  constructor <;> linarith

lemma log_240000_bounds : (12.3883 : ℝ) ≤ Real.log 240000 ∧ Real.log 240000 ≤ 12.3885 := by
  have h : (240000 : ℝ) = 2 * 120000 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]
  have ⟨hl, hu⟩ := log_120000_bounds
  have h2l := Real.log_two_gt_d9; have h2u := Real.log_two_lt_d9
  constructor <;> linarith

lemma log_250000_bounds : (12.4292 : ℝ) ≤ Real.log 250000 ∧ Real.log 250000 ≤ 12.4293 := by
  have h250 : (250000 : ℝ) = 2 ^ 4 * 5 ^ 6 := by norm_num
  rw [h250, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  have h2l := Real.log_two_gt_d9; have h2u := Real.log_two_lt_d9
  have h5l := Real.log_five_gt_d9; have h5u := Real.log_five_lt_d9
  constructor <;> linarith

lemma log_500000_bounds : (13.1223 : ℝ) ≤ Real.log 500000 ∧ Real.log 500000 ≤ 13.1225 := by
  have h : (500000 : ℝ) = 2 * 250000 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]
  have ⟨hl, hu⟩ := log_250000_bounds
  have h2l := Real.log_two_gt_d9; have h2u := Real.log_two_lt_d9
  constructor <;> linarith

lemma log_four_bounds : (1.38629 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 1.3863 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]; push_cast
  have h2l := Real.log_two_gt_d9; have h2u := Real.log_two_lt_d9
  constructor <;> linarith

lemma log_two_mul_div_log_sub_le {L0 L c : ℝ} (hL0 : 1 ≤ L0) (hL : L0 ≤ L)
    (hc0 : 0 ≤ c) (hc : c < Real.log L0) :
    Real.log (2 * L) / (Real.log L - c) ≤ Real.log (2 * L0) / (Real.log L0 - c) := by
  have hlogL0 : c < Real.log L0 := hc
  have hlogL : Real.log L0 ≤ Real.log L := Real.log_le_log (by linarith) hL
  have hd0 : 0 < Real.log L0 - c := by linarith
  have hd : 0 < Real.log L - c := by linarith
  have h1 : Real.log (2 * L) = Real.log 2 + Real.log L := Real.log_mul (by norm_num) (by linarith)
  have h2 : Real.log (2 * L0) = Real.log 2 + Real.log L0 := Real.log_mul (by norm_num) (by linarith)
  rw [h1, h2]
  have hEq1 : (Real.log 2 + Real.log L) / (Real.log L - c) = 1 + (Real.log 2 + c) / (Real.log L - c) := by
    field_simp [hd.ne']; ring
  have hEq2 : (Real.log 2 + Real.log L0) / (Real.log L0 - c) = 1 + (Real.log 2 + c) / (Real.log L0 - c) := by
    field_simp [hd0.ne']; ring
  rw [hEq1, hEq2]
  have hnum : 0 ≤ Real.log 2 + c := by linarith [Real.log_two_gt_d9]
  gcongr

/-! ### Uniform lower bound on primes in `(L - 1, 2 * L - 2]` for `L ≥ 120000` -/

lemma analytic_rhs_norm_ge {L : ℕ} (hL : 120000 ≤ L) :
    (0.830 : ℝ) * (L : ℝ) / Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤
      (((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card : ℝ) := by
  set m : ℕ := L - 1
  have hm : 119999 ≤ m := by omega
  have h2m_eq : 2 * m = 2 * L - 2 := by omega
  rw [← h2m_eq]
  have hmilp := primeDiff_ge_milp (m := m) (by omega)
  dsimp only at hmilp
  set x : ℝ := 2 * (m : ℝ)
  have hx_ge : (239998 : ℝ) ≤ x := by
    have : (119999 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hm_r : (m : ℝ) = (L : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
  have hlog24 : Real.log 239998 ≤ 12.3885 := by
    have : Real.log 239998 ≤ Real.log 240000 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [log_240000_bounds.2]
  have hlog_div_x : Real.log x / x ≤ 0.000052 := by
    have he1 : Real.exp (1 / 1) ≤ (239998 : ℝ) := by
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      norm_num; linarith
    have h1 := log_div_rpow_le (δ := 1) (by norm_num) he1 hx_ge
    simp only [Real.rpow_one] at h1
    have h2 : Real.log 239998 / 239998 ≤ 12.3885 / 239998 := by gcongr
    linarith [show (12.3885 : ℝ) / 239998 ≤ 0.000052 by norm_num]
  have hlog_div_sqx : Real.log x / Real.sqrt x ≤ 0.0254 := by
    have he2 : Real.exp (1 / (1 / 2 : ℝ)) ≤ (239998 : ℝ) := by
      have h1 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      norm_num at h1 ⊢; linarith
    have h1 := log_div_rpow_le (δ := 1 / 2) (by norm_num) he2 hx_ge
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
    have hsq : (489.89 : ℝ) ≤ Real.sqrt 239998 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log 239998 / Real.sqrt 239998 ≤ 12.3885 / 489.89 := by
      calc Real.log 239998 / Real.sqrt 239998 ≤ 12.3885 / Real.sqrt 239998 := by gcongr
        _ ≤ 12.3885 / 489.89 := by gcongr
    linarith [show (12.3885 : ℝ) / 489.89 ≤ 0.0254 by norm_num]
  have hsqx_ge : (489.89 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith [show (489.89 : ℝ) ^ 2 ≤ 239998 by norm_num]
  have hsqx_log : Real.sqrt x * Real.log x ≤ 0.0254 * x := by
    have h1 : Real.log x ≤ 0.0254 * Real.sqrt x := (div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)).mp hlog_div_sqx
    have h2 : Real.sqrt x * Real.log x ≤ Real.sqrt x * (0.0254 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
    have hsqmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    linarith [show Real.sqrt x * (0.0254 * Real.sqrt x) = 0.0254 * x by rw [← mul_assoc, mul_comm (Real.sqrt x) 0.0254, mul_assoc, hsqmul]]
  have hx_inv2_eq : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hxhalf : x ^ (2 : ℝ)⁻¹ ≤ 0.00205 * x := by
    rw [hx_inv2_eq]
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have h1 : 489.89 * Real.sqrt x ≤ x := by
      calc 489.89 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x := by gcongr
        _ = x := hmul
    linarith
  have hxthird : x ^ (3 : ℝ)⁻¹ ≤ 0.00027 * x := by
    have h1 : (62 : ℝ) ^ 3 ≤ x := by linarith [show (62 : ℝ) ^ 3 ≤ 239998 by norm_num]
    have h3 : (62 : ℝ) ≤ x ^ (3 : ℝ)⁻¹ := by
      calc (62 : ℝ) = ((62 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ (3 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
    have hmul : (x ^ (3 : ℝ)⁻¹) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have h2 : (62 : ℝ) ^ 2 * x ^ (3 : ℝ)⁻¹ ≤ x := by
      have ha : (62 : ℝ) ^ 2 ≤ (x ^ (3 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
      have hb : (62 : ℝ) ^ 2 * x ^ (3 : ℝ)⁻¹ ≤ (x ^ (3 : ℝ)⁻¹) ^ 2 * x ^ (3 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      have hc : (x ^ (3 : ℝ)⁻¹) ^ 2 * x ^ (3 : ℝ)⁻¹ = x := by rw [← pow_succ, hmul]
      linarith
    linarith
  have hxfifth : x ^ (5 : ℝ)⁻¹ ≤ 0.00007 * x := by
    have h1 : (11 : ℝ) ^ 5 ≤ x := by linarith [show (11 : ℝ) ^ 5 ≤ 239998 by norm_num]
    have h5 : (11 : ℝ) ≤ x ^ (5 : ℝ)⁻¹ := by
      calc (11 : ℝ) = ((11 : ℝ) ^ (5 : ℝ)) ^ (5 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ (5 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
    have hmul : (x ^ (5 : ℝ)⁻¹) ^ 5 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have h4 : (11 : ℝ) ^ 4 ≤ (x ^ (5 : ℝ)⁻¹) ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4
    have hb : (11 : ℝ) ^ 4 * x ^ (5 : ℝ)⁻¹ ≤ (x ^ (5 : ℝ)⁻¹) ^ 4 * x ^ (5 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have hpow5 : (x ^ (5 : ℝ)⁻¹) ^ 4 * x ^ (5 : ℝ)⁻¹ = x := by rw [← pow_succ, hmul]
    linarith
  have hsq2_le : Real.sqrt (x ^ (2 : ℝ)⁻¹) ≤ (0.046 : ℝ) * Real.sqrt x := by
    rw [hx_inv2_eq]
    have hq : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt (Real.sqrt_nonneg x)
    have h4_ge : (22.1 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
      rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)]
      linarith [show (22.1 : ℝ) ^ 2 ≤ 489.89 by norm_num]
    have h1 : 22.1 * Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
      calc 22.1 * Real.sqrt (Real.sqrt x) ≤ Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) := by gcongr
        _ = Real.sqrt x := hq
    linarith
  have hlog4 : Real.log 4 ≤ 1.3863 := log_four_bounds.2
  have hpsi_tail : Real.log 4 * (x / 2521) + 2 * Real.sqrt (x / 2521) * Real.log (x / 2521) ≤ 0.0016 * x := by
    have h1 : Real.log (x / 2521) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.sqrt (x / 2521) = Real.sqrt x / Real.sqrt 2521 := Real.sqrt_div hx_pos.le 2521
    have hsq2521 : (50.2 : ℝ) ≤ Real.sqrt 2521 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h3 : Real.sqrt (x / 2521) * Real.log (x / 2521) ≤ (Real.sqrt x / 50.2) * Real.log x := by
      rw [h2]
      have hdiv : Real.sqrt x / Real.sqrt 2521 ≤ Real.sqrt x / 50.2 := by gcongr
      have hlognn : 0 ≤ Real.log (x / 2521) := Real.log_nonneg (by linarith)
      calc (Real.sqrt x / Real.sqrt 2521) * Real.log (x / 2521)
          ≤ (Real.sqrt x / 50.2) * Real.log (x / 2521) := by gcongr
        _ ≤ (Real.sqrt x / 50.2) * Real.log x := by gcongr
    have ha : Real.log 4 * (x / 2521) ≤ 1.3863 * (x / 2521) := by gcongr
    have hb : (Real.sqrt x / 50.2) * Real.log x = (Real.sqrt x * Real.log x) / 50.2 := by ring
    have hc : 2 * Real.sqrt (x / 2521) * Real.log (x / 2521) ≤ 2 * ((Real.sqrt x * Real.log x) / 50.2) := by
      rw [mul_assoc, ← hb]; linarith only [h3]
    have hd : 2 * ((Real.sqrt x * Real.log x) / 50.2) ≤ 2 * (0.0254 * x / 50.2) := by gcongr
    have hnum : 1.3863 * (x / 2521) + 2 * (0.0254 * x / 50.2) ≤ 0.0016 * x := by
      have hfactor : 1.3863 * (x / 2521) + 2 * (0.0254 * x / 50.2) =
          (1.3863 / 2521 + 2 * 0.0254 / 50.2) * x := by ring
      rw [hfactor]
      have hc0 : (1.3863 / 2521 + 2 * 0.0254 / 50.2 : ℝ) ≤ 0.0016 := by norm_num
      nlinarith
    linarith only [ha, hc, hd, hnum]
  have hpsi_2 : Real.log 4 * (x ^ (2 : ℝ)⁻¹) + 2 * Real.sqrt (x ^ (2 : ℝ)⁻¹) * Real.log (x ^ (2 : ℝ)⁻¹) ≤
      0.00405 * x := by
    have hlog_half : Real.log (x ^ (2 : ℝ)⁻¹) = (1 / 2 : ℝ) * Real.log x := by
      rw [Real.log_rpow hx_pos]; ring
    rw [hlog_half]
    have ha : Real.log 4 * x ^ (2 : ℝ)⁻¹ ≤ 1.3863 * (0.00205 * x) :=
      mul_le_mul hlog4 hxhalf (by positivity) (by norm_num)
    have hb : Real.sqrt (x ^ (2 : ℝ)⁻¹) * ((1 / 2 : ℝ) * Real.log x) ≤
        ((0.046 : ℝ) * Real.sqrt x) * ((1 / 2 : ℝ) * Real.log x) := by gcongr
    have hc : ((0.046 : ℝ) * Real.sqrt x) * ((1 / 2 : ℝ) * Real.log x) = 0.023 * (Real.sqrt x * Real.log x) := by ring
    linarith
  have hpsi_3 : Real.log 4 * (x ^ (3 : ℝ)⁻¹) + 2 * Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹) ≤
      0.0012 * x := by
    have hlog_3 : Real.log (x ^ (3 : ℝ)⁻¹) = (1 / 3 : ℝ) * Real.log x := by
      rw [Real.log_rpow hx_pos]; ring
    have hle2 : x ^ (3 : ℝ)⁻¹ ≤ x ^ (2 : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq3 : Real.sqrt (x ^ (3 : ℝ)⁻¹) ≤ (0.046 : ℝ) * Real.sqrt x :=
      (Real.sqrt_le_sqrt hle2).trans hsq2_le
    rw [hlog_3]
    have ha : Real.log 4 * x ^ (3 : ℝ)⁻¹ ≤ 1.3863 * (0.00027 * x) :=
      mul_le_mul hlog4 hxthird (by positivity) (by norm_num)
    have hb : Real.sqrt (x ^ (3 : ℝ)⁻¹) * ((1 / 3 : ℝ) * Real.log x) ≤
        ((0.046 : ℝ) * Real.sqrt x) * ((1 / 3 : ℝ) * Real.log x) := by gcongr
    have hc : ((0.046 : ℝ) * Real.sqrt x) * ((1 / 3 : ℝ) * Real.log x) = (0.046 / 3) * (Real.sqrt x * Real.log x) := by ring
    linarith
  have hpsi_5 : Real.log 4 * (x ^ (5 : ℝ)⁻¹) + 2 * Real.sqrt (x ^ (5 : ℝ)⁻¹) * Real.log (x ^ (5 : ℝ)⁻¹) ≤
      0.0006 * x := by
    have hlog_5 : Real.log (x ^ (5 : ℝ)⁻¹) = (1 / 5 : ℝ) * Real.log x := by
      rw [Real.log_rpow hx_pos]; ring
    have hle2 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (2 : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq5 : Real.sqrt (x ^ (5 : ℝ)⁻¹) ≤ (0.046 : ℝ) * Real.sqrt x :=
      (Real.sqrt_le_sqrt hle2).trans hsq2_le
    rw [hlog_5]
    have ha : Real.log 4 * x ^ (5 : ℝ)⁻¹ ≤ 1.3863 * (0.00007 * x) :=
      mul_le_mul hlog4 hxfifth (by positivity) (by norm_num)
    have hb : Real.sqrt (x ^ (5 : ℝ)⁻¹) * ((1 / 5 : ℝ) * Real.log x) ≤
        ((0.046 : ℝ) * Real.sqrt x) * ((1 / 5 : ℝ) * Real.log x) := by gcongr
    have hc : ((0.046 : ℝ) * Real.sqrt x) * ((1 / 5 : ℝ) * Real.log x) = (0.046 / 5) * (Real.sqrt x * Real.log x) := by ring
    linarith
  have h13log : 13 * Real.log x ≤ 0.00068 * x := by
    have : Real.log x ≤ 0.000052 * x := (div_le_iff₀ hx_pos).mp hlog_div_x
    linarith
  have hnum : (0.830 : ℝ) * (L : ℝ) ≤
      0.8471 * (m : ℝ) - 13 * Real.log x -
        (Real.log 4 * (x / 2521) + 2 * Real.sqrt (x / 2521) * Real.log (x / 2521)) -
        ((Real.log 4 * x ^ (2 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (2 : ℝ)⁻¹) * Real.log (x ^ (2 : ℝ)⁻¹)) +
         (Real.log 4 * x ^ (3 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹)) +
         (Real.log 4 * x ^ (5 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (5 : ℝ)⁻¹) * Real.log (x ^ (5 : ℝ)⁻¹))) := by
    have hL_ge : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hx_eq : x = 2 * (m : ℝ) := rfl
    linarith
  exact (div_le_div_of_nonneg_right hnum hlogx_pos.le).trans hmilp

/-! ### Reusable Zone 1 Bucket Lemmas (for `E_hi` and `log 4`) -/

lemma primeDiff_sub_Ioc_le {L a : ℕ} (ha : 1 ≤ a) (haL : a < L) :
    ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card ≤
      ((Ioc ((L - 1) / a) (2 * ((L - 1) / a) + 1)).filter Nat.Prime).card := by
  apply card_le_card
  apply filter_subset_filter
  apply Ioc_subset_Ioc_right
  have h1 : 2 * L - 1 = 2 * (L - 1) + 1 := by omega
  have h2 := Nat.div_add_mod (L - 1) a
  have hmod : (L - 1) % a < a := Nat.mod_lt _ ha
  have hmul : 2 * L - 1 < (2 * ((L - 1) / a) + 2) * a := by nlinarith
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ha).mpr hmul)

lemma bucket_Ehi_bound {L0 L amax : ℕ} {c r0 : ℝ}
    (hL0 : 120000 ≤ L0) (hL : L0 ≤ L) (hamax_pos : 1 ≤ amax) (hamax_le : amax ≤ 540)
    (hc0 : 0 ≤ c) (hc_log : Real.log (amax : ℝ) ≤ c) (hc_lt : c < Real.log (L0 : ℝ))
    (hr0 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - c) ≤ r0)
    (S : Finset ℕ) (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ amax) :
    (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.1775 * (∑ a ∈ S, (1 : ℝ) / (a : ℝ)) * r0 +
      (S.card : ℝ) * (1 + 7 * r0) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (by omega : 0 < L0)
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  have hlog2m_nn : 0 ≤ Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))
  have hrat_le : Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c) ≤ r0 :=
    (log_two_mul_div_log_sub_le (by exact_mod_cast (by omega : 1 ≤ L0))
      (by exact_mod_cast hL) hc0 hc_lt).trans hr0
  have hdecay : Real.log (2 * (L : ℝ)) / (L : ℝ) ≤ Real.log (2 * (L0 : ℝ)) / (L0 : ℝ) := by
    have he1 : Real.exp (1 / 1) ≤ 2 * (L0 : ℝ) := by
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hL0r : (120000 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
      norm_num; linarith
    have h2le : 2 * (L0 : ℝ) ≤ 2 * (L : ℝ) := by
      have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have h1 := log_div_rpow_le (δ := 1) (by norm_num) he1 h2le
    simp only [Real.rpow_one] at h1
    have h2 : Real.log (2 * (L : ℝ)) / (2 * (L : ℝ)) = (Real.log (2 * (L : ℝ)) / (L : ℝ)) / 2 := by ring
    have h3 : Real.log (2 * (L0 : ℝ)) / (2 * (L0 : ℝ)) = (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) / 2 := by ring
    rw [h2, h3] at h1; linarith
  have hden_pos : 0 < Real.log (L : ℝ) - c := by
    have : Real.log (L0 : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log hL0_pos (by exact_mod_cast hL)
    linarith
  have hterm : ∀ a ∈ S,
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.1775 * ((1 : ℝ) / (a : ℝ)) * r0 + (1 + 7 * r0) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    intro a ha
    have ⟨ha1, ha_le⟩ := hS a ha
    set u : ℕ := (L - 1) / a
    have hu210 : 210 ≤ u := by
      have : 210 * a ≤ L - 1 := by omega
      exact (Nat.le_div_iff_mul_le ha1).mpr this
    have hsub : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast primeDiff_sub_Ioc_le ha1 (by omega)
    have hehi := primeDiff_le_Ehi hu210
    have hcnt : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        1 + (1.1775 * (u : ℝ) + 7 * Real.log (2 * (u : ℝ))) / Real.log ((u : ℝ) + 1) :=
      hsub.trans hehi
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hu_le : (u : ℝ) ≤ (L : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have : u * a ≤ L := (Nat.div_mul_le_self (L - 1) a).trans (by omega)
      exact_mod_cast this
    have h2u_le : 2 * (u : ℝ) ≤ 2 * (L : ℝ) := by
      have : u ≤ L := (Nat.div_le_self _ _).trans (by omega)
      have : (u : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hu1_ge : (L : ℝ) / (amax : ℝ) ≤ (u : ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hamax_pos : (0 : ℝ) < (amax : ℝ))]
      have hdiv : a * u + (L - 1) % a = L - 1 := Nat.div_add_mod (L - 1) a
      have hmod : (L - 1) % a < a := Nat.mod_lt _ ha1
      have hmul_eq : (u + 1) * a = a * u + a := by ring
      have hnat : L ≤ (u + 1) * a := by omega
      have hnat2 : L ≤ (u + 1) * amax := hnat.trans (Nat.mul_le_mul_left _ ha_le)
      exact_mod_cast hnat2
    have hlog_u1_ge : Real.log (L : ℝ) - c ≤ Real.log ((u : ℝ) + 1) := by
      have h1 : Real.log ((L : ℝ) / (amax : ℝ)) ≤ Real.log ((u : ℝ) + 1) :=
        Real.log_le_log (by positivity) hu1_ge
      rw [Real.log_div hL_pos.ne' (by exact_mod_cast hamax_pos : (0 : ℝ) < amax).ne'] at h1
      linarith
    have hlog2u_le : Real.log (2 * (u : ℝ)) ≤ Real.log (2 * (L : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * u)) h2u_le
    have hnum_le : 1.1775 * (u : ℝ) + 7 * Real.log (2 * (u : ℝ)) ≤
        1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left hu_le (by norm_num : (0 : ℝ) ≤ 1.1775),
        mul_le_mul_of_nonneg_left hlog2u_le (by norm_num : (0 : ℝ) ≤ 7)]
    have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_u1_pos : 0 < Real.log ((u : ℝ) + 1) := by linarith
    have hdiv_le : (1.1775 * (u : ℝ) + 7 * Real.log (2 * (u : ℝ))) / Real.log ((u : ℝ) + 1) ≤
        (1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ))) / (Real.log (L : ℝ) - c) := by
      calc _ ≤ (1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ))) / Real.log ((u : ℝ) + 1) := by gcongr
        _ ≤ (1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ))) / (Real.log (L : ℝ) - c) := by
            gcongr
    have hcnt2 : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        1 + (1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ))) / (Real.log (L : ℝ) - c) := by
      linarith
    have hmul_le : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
        (1 + (1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ))) / (Real.log (L : ℝ) - c)) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
      apply mul_le_mul hcnt2 (by gcongr) (by positivity) (by positivity)
    have hsplit : (1 + (1.1775 * ((L : ℝ) / (a : ℝ)) + 7 * Real.log (2 * (L : ℝ))) / (Real.log (L : ℝ) - c)) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        1.1775 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c)) +
        (1 + 7 * (Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c))) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
      field_simp [hL_pos.ne', ha_pos.ne', hden_pos.ne']; ring
    rw [hsplit] at hmul_le
    have hA : 1.1775 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c)) ≤
        1.1775 * ((1 : ℝ) / (a : ℝ)) * r0 := by gcongr
    have hB : (1 + 7 * (Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c))) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) ≤
        (1 + 7 * r0) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
      have hrat_nn : 0 ≤ Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c) := by positivity
      apply mul_le_mul (by linarith) hdecay (by positivity) (by linarith)
    linarith
  rw [sum_mul]
  calc ∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
          (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ))
      ≤ ∑ a ∈ S, (1.1775 * ((1 : ℝ) / (a : ℝ)) * r0 + (1 + 7 * r0) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) :=
        sum_le_sum hterm
    _ = 1.1775 * (∑ a ∈ S, (1 : ℝ) / (a : ℝ)) * r0 +
        (S.card : ℝ) * (1 + 7 * r0) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]; ring

lemma bucket_log4_bound {L0 L amax : ℕ} {c r0 : ℝ}
    (hL0 : 120000 ≤ L0) (hL : L0 ≤ L) (hamax_pos : 1 ≤ amax) (hamax_lt : amax < L0)
    (hc0 : 0 ≤ c) (hc_log : Real.log (amax : ℝ) ≤ c) (hc_lt : c < Real.log (L0 : ℝ))
    (hr0 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - c) ≤ r0)
    (S : Finset ℕ) (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ amax) :
    (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      Real.log 4 * (∑ a ∈ S, (1 : ℝ) / (a : ℝ)) * r0 +
      (S.card : ℝ) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (by omega : 0 < L0)
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  have hlog2m_nn : 0 ≤ Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))
  have hrat_le : Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c) ≤ r0 :=
    (log_two_mul_div_log_sub_le (by exact_mod_cast (by omega : 1 ≤ L0))
      (by exact_mod_cast hL) hc0 hc_lt).trans hr0
  have hdecay : Real.log (2 * (L : ℝ)) / (L : ℝ) ≤ Real.log (2 * (L0 : ℝ)) / (L0 : ℝ) := by
    have he1 : Real.exp (1 / 1) ≤ 2 * (L0 : ℝ) := by
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hL0r : (120000 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
      norm_num; linarith
    have h2le : 2 * (L0 : ℝ) ≤ 2 * (L : ℝ) := by
      have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have h1 := log_div_rpow_le (δ := 1) (by norm_num) he1 h2le
    simp only [Real.rpow_one] at h1
    have h2 : Real.log (2 * (L : ℝ)) / (2 * (L : ℝ)) = (Real.log (2 * (L : ℝ)) / (L : ℝ)) / 2 := by ring
    have h3 : Real.log (2 * (L0 : ℝ)) / (2 * (L0 : ℝ)) = (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) / 2 := by ring
    rw [h2, h3] at h1; linarith
  have hden_pos : 0 < Real.log (L : ℝ) - c := by
    have : Real.log (L0 : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log hL0_pos (by exact_mod_cast hL)
    linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hterm : ∀ a ∈ S,
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      Real.log 4 * ((1 : ℝ) / (a : ℝ)) * r0 + (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    intro a ha
    have ⟨ha1, ha_le⟩ := hS a ha
    set u : ℕ := (L - 1) / a
    have hu1 : 1 ≤ u := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have hsub : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast primeDiff_sub_Ioc_le ha1 (by omega)
    have hcnt := hsub.trans (primeDiff_le_log4_add_one hu1)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hu_le : (u : ℝ) ≤ (L : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have : u * a ≤ L := (Nat.div_mul_le_self (L - 1) a).trans (by omega)
      exact_mod_cast this
    have hu1_ge : (L : ℝ) / (amax : ℝ) ≤ (u : ℝ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hamax_pos : (0 : ℝ) < (amax : ℝ))]
      have hdiv : a * u + (L - 1) % a = L - 1 := Nat.div_add_mod (L - 1) a
      have hmod : (L - 1) % a < a := Nat.mod_lt _ ha1
      have hmul_eq : (u + 1) * a = a * u + a := by ring
      have hnat : L ≤ (u + 1) * amax := (by omega : L ≤ (u + 1) * a).trans (Nat.mul_le_mul_left _ ha_le)
      exact_mod_cast hnat
    have hlog_u1_ge : Real.log (L : ℝ) - c ≤ Real.log ((u : ℝ) + 1) := by
      have h1 : Real.log ((L : ℝ) / (amax : ℝ)) ≤ Real.log ((u : ℝ) + 1) :=
        Real.log_le_log (by positivity) hu1_ge
      rw [Real.log_div hL_pos.ne' (by exact_mod_cast hamax_pos : (0 : ℝ) < amax).ne'] at h1
      linarith
    have hlog_u1_pos : 0 < Real.log ((u : ℝ) + 1) := by linarith
    have hdiv_le : (u : ℝ) * Real.log 4 / Real.log ((u : ℝ) + 1) ≤
        ((L : ℝ) / (a : ℝ)) * Real.log 4 / (Real.log (L : ℝ) - c) := by
      calc _ ≤ ((L : ℝ) / (a : ℝ)) * Real.log 4 / Real.log ((u : ℝ) + 1) := by gcongr
        _ ≤ ((L : ℝ) / (a : ℝ)) * Real.log 4 / (Real.log (L : ℝ) - c) := by gcongr
    have hcnt2 : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        ((L : ℝ) / (a : ℝ)) * Real.log 4 / (Real.log (L : ℝ) - c) + 1 := by linarith
    have hmul_le : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
        (((L : ℝ) / (a : ℝ)) * Real.log 4 / (Real.log (L : ℝ) - c) + 1) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
      apply mul_le_mul hcnt2 (by gcongr) (by positivity) (by positivity)
    have hsplit : (((L : ℝ) / (a : ℝ)) * Real.log 4 / (Real.log (L : ℝ) - c) + 1) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c)) +
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
      field_simp [hL_pos.ne', ha_pos.ne', hden_pos.ne']
    rw [hsplit] at hmul_le
    have hA : Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L : ℝ)) / (Real.log (L : ℝ) - c)) ≤
        Real.log 4 * ((1 : ℝ) / (a : ℝ)) * r0 := by gcongr
    linarith
  rw [sum_mul]
  calc ∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
          (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ))
      ≤ ∑ a ∈ S, (Real.log 4 * ((1 : ℝ) / (a : ℝ)) * r0 + (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) :=
        sum_le_sum hterm
    _ = Real.log 4 * (∑ a ∈ S, (1 : ℝ) / (a : ℝ)) * r0 +
        (S.card : ℝ) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]

/-! ### `s = 0` Analytic Theorem for `n ≥ 14` -/

theorem analytic_s0_lt {n : ℕ} (hn : 14 ≤ n) :
    ((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter IsPowerful).card <
      ((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter Nat.Prime).card := by
  set m : ℕ := 2 ^ (n - 1) - 1
  have h2n1 : 8192 ≤ 2 ^ (n - 1) := by
    calc 8192 = 2 ^ 13 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hm : 8191 ≤ m := by omega
  have hmilp := primeDiff_ge_milp (m := m) (by omega)
  dsimp only at hmilp
  set x : ℝ := 2 * (m : ℝ)
  have hx_ge : (16382 : ℝ) ≤ x := by
    have : (8191 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Crude upper bound on powerful numbers: ≤ 3 * sqrt(2^n) ≤ 3 * sqrt(x + 2) ≤ 3.01 * sqrt(x)
  have hpow_le : (((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter IsPowerful).card : ℝ) ≤ 3.01 * Real.sqrt x := by
    have hsub : (Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter IsPowerful ⊆ (Icc 1 (2 ^ n - 1)).filter IsPowerful :=
      filter_subset_filter _ (Icc_subset_Icc_left (by omega))
    have h1 : (((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter IsPowerful).card : ℝ) ≤
        (((Icc 1 (2 ^ n - 1)).filter IsPowerful).card : ℝ) := by exact_mod_cast card_le_card hsub
    have h2 := card_powerful_Icc_le (2 ^ n - 1)
    have hle_x : ((2 ^ n - 1 : ℕ) : ℝ) ≤ x + 1 := by
      have : 2 ^ n - 1 = 2 * m + 1 := by omega
      rw [this]; push_cast; dsimp [x]; linarith
    have hsq : Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ) ≤ 1.001 * Real.sqrt x := by
      have : Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ) ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt hle_x
      have : Real.sqrt (x + 1) ≤ 1.001 * Real.sqrt x := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hx_pos.le]
        nlinarith
      linarith
    linarith
  -- Show primes in (m, 2*m] ⊆ [2^(n-1), 2^n - 1]
  have hpr_sub : ((Ioc m (2 * m)).filter Nat.Prime).card ≤
      ((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter Nat.Prime).card := by
    apply card_le_card
    apply filter_subset_filter
    intro k hk; simp only [mem_Ioc, mem_Icc] at hk ⊢; omega
  -- Show for x ≥ 16382: num / log x > 3.01 * sqrt x
  -- Since log x / sqrt x ≤ log 16382 / sqrt 16382 ≤ 9.71 / 127.99 ≤ 0.076,
  -- 3.01 * sqrt x * log x ≤ 3.01 * 0.076 * x = 0.229 * x!
  -- Meanwhile num ≥ 0.8471 * (x/2) - error ≥ 0.4235*x - 0.10*x = 0.3235*x > 0.229*x!
  have hlog_16384 : Real.log 16384 ≤ 9.71 := by
    have : (16384 : ℝ) = 2 ^ 14 := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hlog_div_sqx : Real.log x / Real.sqrt x ≤ 0.076 := by
    have he2 : Real.exp (1 / (1 / 2 : ℝ)) ≤ (16382 : ℝ) := by
      have : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      norm_num at this ⊢; linarith
    have h1 := log_div_rpow_le (δ := 1 / 2) (by norm_num) he2 hx_ge
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
    have hlog16 : Real.log 16382 ≤ 9.71 :=
      (Real.log_le_log (by norm_num) (by norm_num : (16382 : ℝ) ≤ 16384)).trans hlog_16384
    have hsq16 : (127.99 : ℝ) ≤ Real.sqrt 16382 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log 16382 / Real.sqrt 16382 ≤ 9.71 / 127.99 := by
      calc Real.log 16382 / Real.sqrt 16382 ≤ 9.71 / Real.sqrt 16382 := by gcongr
        _ ≤ 9.71 / 127.99 := by gcongr
    linarith [show (9.71 : ℝ) / 127.99 ≤ 0.076 by norm_num]
  have hsq_log : Real.sqrt x * Real.log x ≤ 0.076 * x := by
    have : Real.log x ≤ 0.076 * Real.sqrt x := (div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)).mp hlog_div_sqx
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith [Real.sqrt_nonneg x]
  have hsq_ge : (127.99 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith [show (127.99 : ℝ) ^ 2 ≤ 16382 by norm_num]
  have hx_inv2_eq : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hxhalf : x ^ (2 : ℝ)⁻¹ ≤ 0.008 * x := by
    rw [hx_inv2_eq]
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith
  have hx_log : Real.log x ≤ 0.0006 * x := by
    nlinarith
  have hlog4 : Real.log 4 ≤ 1.3863 := log_four_bounds.2
  have hpsi_le_any : ∀ y : ℝ, 1 ≤ y → y ≤ x ^ (2 : ℝ)⁻¹ →
      Real.log 4 * y + 2 * Real.sqrt y * Real.log y ≤ 0.0111 * x + 0.015 * x := by
    intro y hy1 hyx
    have hsqy : Real.sqrt y ≤ 0.1 * Real.sqrt x := by
      have h1 : Real.sqrt y ≤ Real.sqrt (Real.sqrt x) := by rw [← hx_inv2_eq]; exact Real.sqrt_le_sqrt hyx
      have hq : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
        Real.mul_self_sqrt (Real.sqrt_nonneg x)
      have h4_ge : (11 : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg x)]
        linarith [show (11 : ℝ) ^ 2 ≤ 127.99 by norm_num]
      nlinarith
    have hlogy : Real.log y ≤ (1 / 2 : ℝ) * Real.log x := by
      have h1 : Real.log y ≤ Real.log (x ^ (2 : ℝ)⁻¹) := Real.log_le_log (by linarith) hyx
      rw [Real.log_rpow hx_pos] at h1; linarith
    have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hprod : Real.sqrt y * Real.log y ≤ (0.1 * Real.sqrt x) * ((1 / 2 : ℝ) * Real.log x) :=
      mul_le_mul hsqy hlogy hlogy_nn (by positivity)
    have h4y : Real.log 4 * y ≤ 1.3863 * (0.008 * x) :=
      mul_le_mul hlog4 (hyx.trans hxhalf) (by linarith) (by norm_num)
    nlinarith
  have hpsi2 := hpsi_le_any (x ^ (2 : ℝ)⁻¹) (Real.one_le_rpow (by linarith) (by norm_num)) le_rfl
  have hpsi3 := hpsi_le_any (x ^ (3 : ℝ)⁻¹) (Real.one_le_rpow (by linarith) (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hpsi5 := hpsi_le_any (x ^ (5 : ℝ)⁻¹) (Real.one_le_rpow (by linarith) (by norm_num))
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hpsi_tail : Real.log 4 * (x / 2521) + 2 * Real.sqrt (x / 2521) * Real.log (x / 2521) ≤ 0.005 * x := by
    have h1 : Real.log (x / 2521) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.sqrt (x / 2521) ≤ Real.sqrt x / 50 := by
      rw [Real.sqrt_div hx_pos.le 2521]
      have : (50 : ℝ) ≤ Real.sqrt 2521 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      gcongr
    have h3 : Real.sqrt (x / 2521) * Real.log (x / 2521) ≤ (Real.sqrt x / 50) * Real.log x :=
      mul_le_mul h2 h1 (Real.log_nonneg (by linarith)) (by positivity)
    nlinarith
  have hlt_real : (3.01 : ℝ) * Real.sqrt x <
      (((Ioc m (2 * m)).filter Nat.Prime).card : ℝ) := by
    have hnum_gt : (3.01 : ℝ) * Real.sqrt x * Real.log x <
        0.8471 * (m : ℝ) - 13 * Real.log x -
          (Real.log 4 * (x / 2521) + 2 * Real.sqrt (x / 2521) * Real.log (x / 2521)) -
          ((Real.log 4 * x ^ (2 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (2 : ℝ)⁻¹) * Real.log (x ^ (2 : ℝ)⁻¹)) +
           (Real.log 4 * x ^ (3 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹)) +
           (Real.log 4 * x ^ (5 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (5 : ℝ)⁻¹) * Real.log (x ^ (5 : ℝ)⁻¹))) := by
      -- LHS <= 3.01 * 0.076 * x = 0.22876 * x
      -- RHS >= 0.42355*x - 0.0078*x - 0.005*x - 3*(0.0261*x) = 0.33245 * x > 0.22876 * x!
      have hx_eq : (m : ℝ) = x / 2 := by dsimp [x]; ring
      have h301 : (3.01 : ℝ) * Real.sqrt x * Real.log x ≤ 3.01 * (0.076 * x) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq_log (by norm_num)
      linarith only [hx_eq, h301, hx_log, hpsi_tail, hpsi2, hpsi3, hpsi5, hx_pos]
    have hdiv_gt : (3.01 : ℝ) * Real.sqrt x <
        (0.8471 * (m : ℝ) - 13 * Real.log x -
          (Real.log 4 * (x / 2521) + 2 * Real.sqrt (x / 2521) * Real.log (x / 2521)) -
          ((Real.log 4 * x ^ (2 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (2 : ℝ)⁻¹) * Real.log (x ^ (2 : ℝ)⁻¹)) +
           (Real.log 4 * x ^ (3 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (3 : ℝ)⁻¹) * Real.log (x ^ (3 : ℝ)⁻¹)) +
           (Real.log 4 * x ^ (5 : ℝ)⁻¹ + 2 * Real.sqrt (x ^ (5 : ℝ)⁻¹) * Real.log (x ^ (5 : ℝ)⁻¹)))) /
        Real.log x := (lt_div_iff₀ hlogx_pos).mpr hnum_gt
    exact hdiv_gt.trans_le hmilp
  have hfinal_real : (((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter IsPowerful).card : ℝ) <
      (((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter Nat.Prime).card : ℝ) := by
    have hpr_r : (((Ioc m (2 * m)).filter Nat.Prime).card : ℝ) ≤
        (((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hpr_sub
    linarith
  exact_mod_cast hfinal_real

/-! ### Shared Zone 3 Swap-Sum, Coprime-to-6, and Scaled-Sum Helpers -/

lemma sum_pairs_swap {L : ℕ} {X : ℝ} (hL : 1 ≤ L) (hX : 1 ≤ X)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ X < (a : ℝ)) :
    ∑ a ∈ A, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card ≤
      ∑ q ∈ (Icc 2 ⌊2 * (L : ℝ) / X⌋₊).filter Nat.Prime,
        ((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A)).card := by
  let S1 := A.sigma (fun a => (Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime)
  let S2 := ((Icc 2 ⌊2 * (L : ℝ) / X⌋₊).filter Nat.Prime).sigma
    (fun q => (Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A))
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) ?_ ?_
  · intro ⟨a, q⟩ hp
    simp only [Finset.mem_coe, S1, mem_sigma, mem_filter, mem_Ioc] at hp
    obtain ⟨haA, ⟨hlo, hhi⟩, hqprime⟩ := hp
    have ⟨ha1, haX⟩ := hA a haA
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqprime.pos
    have hprod_lo : L ≤ a * q := by
      rw [Nat.div_lt_iff_lt_mul ha1] at hlo; rw [mul_comm] at hlo; omega
    have hprod_hi : a * q ≤ 2 * L - 1 := by
      have := (Nat.le_div_iff_mul_le ha1).mp hhi; rw [mul_comm] at this; exact this
    have hprod_lo_r : (L : ℝ) ≤ (a : ℝ) * (q : ℝ) := by exact_mod_cast hprod_lo
    have hprod_hi_r : (a : ℝ) * (q : ℝ) ≤ 2 * (L : ℝ) := by
      have : a * q ≤ 2 * L := by omega
      exact_mod_cast this
    simp only [Finset.mem_coe, S2, mem_sigma, mem_filter, mem_Icc]
    refine ⟨⟨⟨hqprime.two_le, Nat.le_floor ?_⟩, hqprime⟩, ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, haA⟩
    · rw [le_div_iff₀ (by linarith : (0 : ℝ) < X)]
      nlinarith
    · rw [div_le_iff₀ hq_pos]; linarith
    · rw [show 2 * ((L : ℝ) / (q : ℝ)) = 2 * (L : ℝ) / (q : ℝ) by ring, le_div_iff₀ hq_pos]; linarith
  · intro ⟨a1, q1⟩ _ ⟨a2, q2⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)

lemma card_cop6_Ioc (a b : ℕ) (hab : a ≤ b) :
    3 * ((Ioc a b).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card ≤ (b - a) + 4 := by
  have hblock6 : ∀ n : ℕ, ((Ioc n (n + 6)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card ≤ 2 := by
    intro n
    have hr : n % 6 < 6 := Nat.mod_lt n (by decide)
    have hdec : ∀ r < 6, ((Ioc 0 6).filter (fun k => (r + k) % 6 = 1 ∨ (r + k) % 6 = 5)).card ≤ 2 := by decide
    have hcard_eq : ((Ioc n (n + 6)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card =
        ((Ioc 0 6).filter (fun k => (n % 6 + k) % 6 = 1 ∨ (n % 6 + k) % 6 = 5)).card := by
      refine card_nbij (fun m => m - n) ?_ ?_ ?_
      · intro m hm; simp only [mem_coe, mem_filter, mem_Ioc] at hm ⊢; omega
      · intro m1 h1 m2 h2 he; simp only [mem_coe, mem_filter, mem_Ioc] at h1 h2; dsimp only at he; omega
      · intro k hk; simp only [mem_coe, mem_filter, mem_Ioc] at hk
        exact ⟨n + k, by simp only [mem_coe, mem_filter, mem_Ioc]; omega, by dsimp only; omega⟩
    rw [hcard_eq]; exact hdec (n % 6) hr
  have hstep : ∀ n d : ℕ,
      3 * ((Ioc n (n + d)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card ≤ d + 4 := by
    intro n d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd : d < 6
      · by_cases hd0 : d = 0
        · subst hd0; simp
        by_cases hd1 : d = 1
        · subst hd1
          have := card_filter_le (Ioc n (n + 1)) (fun m => m % 6 = 1 ∨ m % 6 = 5)
          simp only [Nat.card_Ioc, Nat.add_sub_cancel_left] at this; omega
        have hsub : (Ioc n (n + d)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) ⊆
            (Ioc n (n + 6)).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) :=
          filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
        have := (card_le_card hsub).trans (hblock6 n)
        omega
      · push Not at hd
        have hdisj : Ioc n (n + d) = Ioc n (n + (d - 6)) ∪ Ioc (n + (d - 6)) (n + d) := by
          ext m; simp only [mem_Ioc, mem_union]; omega
        rw [hdisj, filter_union, card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Ioc] at h1 h2; omega)]
        have hih := ih (d - 6) (by omega)
        have hb6 := hblock6 (n + (d - 6))
        rw [show n + (d - 6) + 6 = n + d by omega] at hb6
        omega
  simpa [Nat.add_sub_cancel' hab] using hstep a (b - a)

lemma sum_inv_le_of_scaled {S : Finset ℕ} {L : List ℕ} {B : ℕ}
    (hS : ∀ a ∈ S, a ∈ L) (hpos : ∀ a ∈ S, 0 < a)
    (hcheck : (L.map (fun a => (10 ^ 9 + a - 1) / a)).sum ≤ B) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ (B : ℝ) / (10 ^ 9 : ℝ) := by
  have hlist : ∀ M : List ℕ, ∑ x ∈ M.toFinset, (10 ^ 9 + x - 1) / x ≤
      (M.map (fun x => (10 ^ 9 + x - 1) / x)).sum := by
    intro M
    induction M with
    | nil => simp
    | cons x xs ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hx : x ∈ xs.toFinset
      · rw [insert_eq_of_mem hx]
        exact ih.trans (Nat.le_add_left _ _)
      · rw [sum_insert hx]
        exact Nat.add_le_add_left ih _
  have hsum_nat : ∑ a ∈ S, (10 ^ 9 + a - 1) / a ≤ B :=
    (Finset.sum_le_sum_of_subset (fun a ha => List.mem_toFinset.mpr (hS a ha))).trans
      ((hlist L).trans hcheck)
  have hstep : ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤
      ((∑ a ∈ S, (10 ^ 9 + a - 1) / a : ℕ) : ℝ) / (10 ^ 9 : ℝ) := by
    rw [Nat.cast_sum, sum_div]
    apply sum_le_sum; intro a ha
    have ha0 := hpos a ha
    have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    have hceil : 10 ^ 9 ≤ ((10 ^ 9 + a - 1) / a) * a := by
      have h := Nat.div_add_mod (10 ^ 9 + a - 1) a
      have hmod : (10 ^ 9 + a - 1) % a < a := Nat.mod_lt _ ha0
      rw [mul_comm] at h; omega
    have hceil_r : (10 ^ 9 : ℝ) ≤ (((10 ^ 9 + a - 1) / a : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast hceil
    rw [div_le_div_iff₀ har (by positivity)]
    linarith
  calc ∑ a ∈ S, (1 : ℝ) / (a : ℝ)
      ≤ ((∑ a ∈ S, (10 ^ 9 + a - 1) / a : ℕ) : ℝ) / (10 ^ 9 : ℝ) := hstep
    _ ≤ (B : ℝ) / (10 ^ 9 : ℝ) := by gcongr

/-- Reusable Zone 3 bound for powerful subsets `A` with `a > X` (`1 ≤ X`, `2 * L / X ≤ L`). -/
lemma zone3_powerful_bound {L : ℕ} {X Qub : ℝ} (hL : 120000 ≤ L) (hX : 2 ≤ X)
    (hQub : 2 * (L : ℝ) / X + 2 ≤ Qub)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ IsPowerful a ∧ X < (a : ℝ)) :
    (∑ a ∈ A, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
      1.01 * Real.sqrt (L : ℝ) * (1.286 + (2 / 3 : ℝ) * (Real.sqrt Qub - 1)) +
      (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * (1.488 + (1 / 2 : ℝ) * (Qub ^ ((2 : ℝ) / 3) - 1)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set Q : ℕ := ⌊2 * (L : ℝ) / X⌋₊
  have hswap : (∑ a ∈ A, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
      ∑ q ∈ (Icc 2 Q).filter Nat.Prime,
        (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A)).card : ℝ) := by
    have hnat := sum_pairs_swap (L := L) (X := X) (by omega) (by linarith) A (fun a ha => ⟨(hA a ha).1, (hA a ha).2.2⟩)
    have hcast : ((∑ a ∈ A, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℕ) : ℝ) ≤
        ((∑ q ∈ (Icc 2 Q).filter Nat.Prime,
          ((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_sum] using hcast
  have hQ_le_L : (Q : ℝ) ≤ (L : ℝ) := by
    have h1 : (Q : ℝ) ≤ 2 * (L : ℝ) / X := Nat.floor_le (by positivity)
    have h2 : 2 * (L : ℝ) / X ≤ (L : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hinner : ∀ q ∈ (Icc 2 Q).filter Nat.Prime,
      (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A)).card : ℝ) ≤
        1.01 * Real.sqrt (L : ℝ) * (Real.sqrt (q : ℝ))⁻¹ +
        (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ := by
    intro q hq
    have hq_le_Q : q ≤ Q := (mem_Icc.mp (mem_filter.mp hq).1).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.pos
    have hXq : (1 : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
      rw [one_le_div hq_pos]
      have : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq_le_Q
      linarith
    have hsub : (Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A) ⊆
        (Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter IsPowerful :=
      filter_subset_filter _ Subset.rfl |>.trans (fun a ha => by
        simp only [mem_filter] at ha ⊢; exact ⟨ha.1, (hA a ha.2).2.1⟩)
    have hcard : (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A)).card : ℝ) ≤
        (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter IsPowerful).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hpow := card_powerful_interval_le hXq
    have hsq_eq : Real.sqrt ((L : ℝ) / (q : ℝ)) = Real.sqrt (L : ℝ) * (Real.sqrt (q : ℝ))⁻¹ := by
      rw [Real.sqrt_div hL_pos.le, div_eq_mul_inv]
    have hcb_eq : (2 * ((L : ℝ) / (q : ℝ))) ^ (3 : ℝ)⁻¹ =
        (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ := by
      rw [show 2 * ((L : ℝ) / (q : ℝ)) = (2 * (L : ℝ)) / (q : ℝ) by ring,
        Real.div_rpow (by positivity) hq_pos.le, div_eq_mul_inv]
    rw [hsq_eq, hcb_eq] at hpow
    linarith
  have hsum_le := hswap.trans (sum_le_sum hinner)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum_le
  have h6K : (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1 : ℝ) ≤ Qub := by
    have hnat : 6 * ((Q + 1) / 6) + 1 ≤ Q + 2 := by omega
    have h1 : (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1 : ℝ) ≤ (Q : ℝ) + 2 := by exact_mod_cast hnat
    have h2 : (Q : ℝ) ≤ 2 * (L : ℝ) / X := Nat.floor_le (by positivity)
    linarith
  have hS_sq : ∑ q ∈ (Icc 2 Q).filter Nat.Prime, (Real.sqrt (q : ℝ))⁻¹ ≤
      1.286 + (2 / 3 : ℝ) * (Real.sqrt Qub - 1) := by
    have h1 := sum_inv_sqrt_primes_le Q
    have h2 : (Real.sqrt 2)⁻¹ ≤ 0.708 := by
      have : (1.414 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc (Real.sqrt 2)⁻¹ ≤ (1.414 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ ≤ 0.708 := by norm_num
    have h3 : (Real.sqrt 3)⁻¹ ≤ 0.578 := by
      have : (1.732 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc (Real.sqrt 3)⁻¹ ≤ (1.732 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ ≤ 0.578 := by norm_num
    have h4 : Real.sqrt (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1) ≤ Real.sqrt Qub := Real.sqrt_le_sqrt h6K
    simp only [one_div] at h1
    linarith
  have hS_cb : ∑ q ∈ (Icc 2 Q).filter Nat.Prime, ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤
      1.488 + (1 / 2 : ℝ) * (Qub ^ ((2 : ℝ) / 3) - 1) := by
    have h1 := sum_inv_cbrt_primes_le Q
    have h2 : ((2 : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤ 0.794 := by
      have hc : (1.2599 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ)⁻¹ := by
        calc (1.2599 : ℝ) = ((1.2599 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (3 : ℝ)⁻¹ := by gcongr; norm_num
      calc ((2 : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤ (1.2599 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hc
        _ ≤ 0.794 := by norm_num
    have h3 : ((3 : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤ 0.694 := by
      have hc : (1.4422 : ℝ) ≤ (3 : ℝ) ^ (3 : ℝ)⁻¹ := by
        calc (1.4422 : ℝ) = ((1.4422 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (3 : ℝ) ^ (3 : ℝ)⁻¹ := by gcongr; norm_num
      calc ((3 : ℝ) ^ (3 : ℝ)⁻¹)⁻¹ ≤ (1.4422 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hc
        _ ≤ 0.694 := by norm_num
    have h4 : (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ Qub ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h6K (by norm_num)
    linarith
  have hmul1 : 1.01 * Real.sqrt (L : ℝ) * (∑ q ∈ (Icc 2 Q).filter Nat.Prime, (Real.sqrt (q : ℝ))⁻¹) ≤
      1.01 * Real.sqrt (L : ℝ) * (1.286 + (2 / 3 : ℝ) * (Real.sqrt Qub - 1)) := by
    gcongr
  have hmul2 : (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * (∑ q ∈ (Icc 2 Q).filter Nat.Prime, ((q : ℝ) ^ (3 : ℝ)⁻¹)⁻¹) ≤
      (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * (1.488 + (1 / 2 : ℝ) * (Qub ^ ((2 : ℝ) / 3) - 1)) := by
    gcongr
  linarith

/-- Helper: `log(2*L) / L^δ ≤ log(2*L0) / L0^δ` for `0 < δ`, `exp(1/δ) ≤ 2*L0`, `L0 ≤ L`. -/
lemma log_two_mul_div_rpow_le {δ L0 L : ℝ} (hδ : 0 < δ) (hL0 : 1 ≤ L0) (hL : L0 ≤ L)
    (hexp : Real.exp (1 / δ) ≤ 2 * L0) :
    Real.log (2 * L) / L ^ δ ≤ Real.log (2 * L0) / L0 ^ δ := by
  have h1 := log_div_rpow_le hδ hexp (by linarith : 2 * L0 ≤ 2 * L)
  have h2a : (2 * L) ^ δ = 2 ^ δ * L ^ δ := Real.mul_rpow (by norm_num) (by linarith)
  have h2b : (2 * L0) ^ δ = 2 ^ δ * L0 ^ δ := Real.mul_rpow (by norm_num) (by linarith)
  rw [h2a, h2b] at h1
  have h2pos : (0 : ℝ) < 2 ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
  have : Real.log (2 * L) / (2 ^ δ * L ^ δ) = (Real.log (2 * L) / L ^ δ) / 2 ^ δ := by ring
  have : Real.log (2 * L0) / (2 ^ δ * L0 ^ δ) = (Real.log (2 * L0) / L0 ^ δ) / 2 ^ δ := by ring
  rw [‹Real.log (2 * L) / (2 ^ δ * L ^ δ) = _›, ‹Real.log (2 * L0) / (2 ^ δ * L0 ^ δ) = _›] at h1
  exact (div_le_div_iff_of_pos_right h2pos).mp h1

/-- Helper: normalized Zone 2 bound for `A ⊆ Ioc 1 ⌊L^(3/4)⌋₊`. -/
lemma zone2_log4_bound {L0 L : ℕ} {Ssum Ccnt : ℝ}
    (hL0 : 120000 ≤ L0) (hL : L0 ≤ L)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4))
    (hSsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ Ssum)
    (hCcnt : (A.card : ℝ) ≤ Ccnt * (L : ℝ) ^ ((3 : ℝ) / 8)) (hCcnt_nn : 0 ≤ Ccnt) :
    (∑ a ∈ A, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      4 * Real.log 4 * Ssum * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) +
      Ccnt * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ) ^ ((5 : ℝ) / 8)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL0_pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (by omega : 0 < L0)
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  have hlog2m_nn : 0 ≤ Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlogL0_pos : 0 < Real.log (L0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L0))
  have hrat : Real.log (2 * (L : ℝ)) / Real.log (L : ℝ) ≤ Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ) := by
    simpa using log_two_mul_div_log_sub_le (c := 0) (by exact_mod_cast (by omega : 1 ≤ L0))
      (by exact_mod_cast hL) le_rfl hlogL0_pos
  have hterm : ∀ a ∈ A,
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      4 * Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) +
      Real.log (2 * (L : ℝ)) / (L : ℝ) := by
    intro a ha
    have ⟨ha1, ha_le⟩ := hA a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have haL : a < L := by
      have : (L : ℝ) ^ ((3 : ℝ) / 4) < (L : ℝ) := by
        calc (L : ℝ) ^ ((3 : ℝ) / 4) < (L : ℝ) ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < L)) (by norm_num)
          _ = (L : ℝ) := Real.rpow_one _
      exact_mod_cast (ha_le.trans_lt this)
    set u : ℕ := (L - 1) / a
    have hu1 : 1 ≤ u := by
      have : (1 : ℝ) < (L : ℝ) / (a : ℝ) := by
        rw [one_lt_div ha_pos]; exact_mod_cast haL
      -- Actually a < L => a ≤ L - 1 => 1 ≤ (L - 1) / a
      exact (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have hsub : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        (((Ioc u (2 * u + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast primeDiff_sub_Ioc_le ha1 haL
    have hcnt := hsub.trans (primeDiff_le_log4_add_one hu1)
    have hu_le : (u : ℝ) ≤ (L : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have : u * a ≤ L := (Nat.div_mul_le_self (L - 1) a).trans (by omega)
      exact_mod_cast this
    have hu1_ge : (L : ℝ) ^ ((1 : ℝ) / 4) ≤ (u : ℝ) + 1 := by
      have hdiv : a * u + (L - 1) % a = L - 1 := Nat.div_add_mod (L - 1) a
      have hmod : (L - 1) % a < a := Nat.mod_lt _ ha1
      have hmul_eq : (u + 1) * a = a * u + a := by ring
      have hnat : (L : ℝ) ≤ ((u : ℝ) + 1) * (a : ℝ) := by exact_mod_cast (by omega : L ≤ (u + 1) * a)
      have hpow : (L : ℝ) ^ ((1 : ℝ) / 4) * (L : ℝ) ^ ((3 : ℝ) / 4) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have : (L : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ≤ ((u : ℝ) + 1) * (a : ℝ) := by
        calc (L : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ)
            ≤ (L : ℝ) ^ ((1 : ℝ) / 4) * (L : ℝ) ^ ((3 : ℝ) / 4) := by gcongr
          _ = (L : ℝ) := hpow
          _ ≤ ((u : ℝ) + 1) * (a : ℝ) := hnat
      exact le_of_mul_le_mul_right this ha_pos
    have hlog_ge : (1 / 4 : ℝ) * Real.log (L : ℝ) ≤ Real.log ((u : ℝ) + 1) := by
      have h1 := Real.log_le_log (by positivity) hu1_ge
      rwa [Real.log_rpow hL_pos] at h1
    have hlog_u1_pos : 0 < Real.log ((u : ℝ) + 1) := by linarith
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hdiv_le : (u : ℝ) * Real.log 4 / Real.log ((u : ℝ) + 1) ≤
        ((L : ℝ) / (a : ℝ)) * Real.log 4 / ((1 / 4 : ℝ) * Real.log (L : ℝ)) := by
      calc _ ≤ ((L : ℝ) / (a : ℝ)) * Real.log 4 / Real.log ((u : ℝ) + 1) := by gcongr
        _ ≤ ((L : ℝ) / (a : ℝ)) * Real.log 4 / ((1 / 4 : ℝ) * Real.log (L : ℝ)) := by gcongr
    have hcnt2 : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤
        ((L : ℝ) / (a : ℝ)) * Real.log 4 / ((1 / 4 : ℝ) * Real.log (L : ℝ)) + 1 := by linarith
    have hmul_le : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
        (((L : ℝ) / (a : ℝ)) * Real.log 4 / ((1 / 4 : ℝ) * Real.log (L : ℝ)) + 1) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
      apply mul_le_mul hcnt2 (by gcongr) (by positivity) (by positivity)
    have hsplit : (((L : ℝ) / (a : ℝ)) * Real.log 4 / ((1 / 4 : ℝ) * Real.log (L : ℝ)) + 1) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        4 * Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L : ℝ)) / Real.log (L : ℝ)) +
        Real.log (2 * (L : ℝ)) / (L : ℝ) := by
      field_simp [hL_pos.ne', ha_pos.ne', hlogL_pos.ne']
    rw [hsplit] at hmul_le
    have hA1 : 4 * Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L : ℝ)) / Real.log (L : ℝ)) ≤
        4 * Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) := by
      gcongr
    linarith
  rw [sum_mul]
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hsum_A : ∑ a ∈ A, 4 * Real.log 4 * ((1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) =
      4 * Real.log 4 * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) := by
    rw [← sum_mul, ← mul_sum]
  rw [hsum_A] at hsum
  have hA_term : 4 * Real.log 4 * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) ≤
      4 * Real.log 4 * Ssum * (Real.log (2 * (L0 : ℝ)) / Real.log (L0 : ℝ)) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hL01 : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ L0)
    have hlog2L0_nn : 0 ≤ Real.log (2 * (L0 : ℝ)) := Real.log_nonneg (by linarith)
    gcongr
  have hB_term : (A.card : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) ≤
      Ccnt * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ) ^ ((5 : ℝ) / 8)) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg (by linarith)
    have h1 : (A.card : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) ≤
        (Ccnt * (L : ℝ) ^ ((3 : ℝ) / 8)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by gcongr
    have hpow : (L : ℝ) ^ ((3 : ℝ) / 8) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((5 : ℝ) / 8) := by
      have hp : (L : ℝ) ^ ((3 : ℝ) / 8) * (L : ℝ) ^ ((5 : ℝ) / 8) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      field_simp [hL_pos.ne', (Real.rpow_pos_of_pos hL_pos ((5 : ℝ) / 8)).ne']
      calc (L : ℝ) ^ ((3 : ℝ) / 8) * Real.log (2 * (L : ℝ)) * (L : ℝ) ^ ((5 : ℝ) / 8)
          = ((L : ℝ) ^ ((3 : ℝ) / 8) * (L : ℝ) ^ ((5 : ℝ) / 8)) * Real.log (2 * (L : ℝ)) := by ring
        _ = (L : ℝ) * Real.log (2 * (L : ℝ)) := by rw [hp]
    have he : Real.exp (1 / ((5 : ℝ) / 8)) ≤ 2 * (L0 : ℝ) := by
      have h1 : Real.exp (1 / ((5 : ℝ) / 8)) ≤ Real.exp ((2 : ℕ) : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      have hL0r : (120000 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
      norm_num at h2 ⊢; linarith
    have hdec := log_two_mul_div_rpow_le (δ := (5 : ℝ) / 8) (L0 := (L0 : ℝ)) (L := (L : ℝ)) (by norm_num)
      (by exact_mod_cast (by omega : 1 ≤ L0)) (by exact_mod_cast hL) he
    calc (A.card : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ))
        ≤ Ccnt * ((L : ℝ) ^ ((3 : ℝ) / 8) * (Real.log (2 * (L : ℝ)) / (L : ℝ))) := by linarith
      _ = Ccnt * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((5 : ℝ) / 8)) := by rw [hpow]
      _ ≤ Ccnt * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ) ^ ((5 : ℝ) / 8)) := by gcongr
  linarith

/-! ### Analytic Theorem 1: `P_sq` for `L ≥ 120000` -/

private lemma mul_div_eq_div_of_mul {a b c x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a * b = c) :
    a * (x / c) = x / b := by
  rw [← h]; field_simp [ha, hb]

private lemma Psq_Z1 {L : ℕ} (hL : 120000 ≤ L) :
    (∑ p ∈ ((Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)).filter (fun p : ℕ => p ≤ 47),
      (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.726 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog2m_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (L - 1)))
  have hnorm_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ) := by positivity
  set Sp : Finset ℕ := (Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)
  set S1 : Finset ℕ := Sp.filter (fun p : ℕ => p ≤ 47)
  have hl120 := log_120000_bounds
  have hl240 := log_240000_bounds
  have hl2u := Real.log_two_lt_d9
  have hl3u := Real.log_three_lt_d9
  have hl5u := Real.log_five_lt_d9
  have hl4u := log_four_bounds.2
  let B1 : Finset ℕ := {4}
  let B2 : Finset ℕ := {9}
  let B3 : Finset ℕ := {25}
  let B4 : Finset ℕ := {49}
  let B5 : Finset ℕ := {121, 169, 289, 361, 529}
  let B6 : Finset ℕ := {841, 961, 1369, 1681, 1849, 2209}
  have hsub : S1.image (fun p => p ^ 2) ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    simp only [S1, Sp, mem_filter, mem_Icc] at hp
    obtain ⟨⟨⟨hp2, _⟩, hprime, _⟩, hp47⟩ := hp
    interval_cases p <;> first
      | (simp only [B1, B2, B3, B4, B5, B6, mem_union, mem_insert, mem_singleton]; omega)
      | exact absurd hprime (by decide)
  let fcnt (a : ℕ) : ℝ := (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)
  have hsum_eq : ∑ p ∈ S1, fcnt (p ^ 2) = ∑ a ∈ S1.image (fun p => p ^ 2), fcnt a := by
    rw [sum_image (fun p1 _ p2 _ h => by nlinarith)]
  change (∑ p ∈ S1, fcnt (p ^ 2)) * _ ≤ _
  rw [hsum_eq]
  have hle_union : ∑ a ∈ S1.image (fun p => p ^ 2), fcnt a ≤
      (∑ a ∈ B1, fcnt a) + (∑ a ∈ B2, fcnt a) + (∑ a ∈ B3, fcnt a) + (∑ a ∈ B4, fcnt a) +
      (∑ a ∈ B5, fcnt a) + (∑ a ∈ B6, fcnt a) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fcnt) hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hun : ∀ X Y : Finset ℕ, ∑ a ∈ X ∪ Y, fcnt a ≤ (∑ a ∈ X, fcnt a) + (∑ a ∈ Y, fcnt a) := fun X Y => by
      rw [← sum_union_inter]
      linarith [show (0 : ℝ) ≤ ∑ a ∈ X ∩ Y, fcnt a from sum_nonneg fun _ _ => Nat.cast_nonneg _]
    linarith [hun (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6, hun (B1 ∪ B2 ∪ B3 ∪ B4) B5,
      hun (B1 ∪ B2 ∪ B3) B4, hun (B1 ∪ B2) B3, hun B1 B2]
  have hmul_u := mul_le_mul_of_nonneg_right hle_union hnorm_pos.le
  have hl240_eq : Real.log (2 * ((120000 : ℕ) : ℝ)) = Real.log 240000 := by push_cast; norm_num
  have hl120_eq : Real.log ((120000 : ℕ) : ℝ) = Real.log 120000 := by push_cast; rfl
  have hB1 := bucket_Ehi_bound (L0 := 120000) (amax := 4) (c := 1.3863) (r0 := 1.2018)
    le_rfl hL (by omega) (by omega) (by norm_num) (by push_cast; linarith [hl4u]) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B1 (by intro a ha; simp [B1] at ha; omega)
  have hB2 := bucket_Ehi_bound (L0 := 120000) (amax := 9) (c := 2.1973) (r0 := 1.3044)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B2 (by intro a ha; simp [B2] at ha; omega)
  have hB3 := bucket_Ehi_bound (L0 := 120000) (amax := 25) (c := 3.2189) (r0 := 1.4616)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B3 (by intro a ha; simp [B3] at ha; omega)
  have hB4 := bucket_Ehi_bound (L0 := 120000) (amax := 50) (c := 3.9121) (r0 := 1.5918)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; linarith)
    (by rw [hl120_eq]; linarith) (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B4 (by intro a ha; simp [B4] at ha; omega)
  have hB5 := bucket_Ehi_bound (L0 := 120000) (amax := 540) (c := 6.2916) (r0 := 2.2927)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (540 : ℝ) = 2 ^ 2 * 3 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith)
    (by rw [hl120_eq]; linarith) (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B5
    (by intro a ha; simp [B5] at ha; omega)
  have hB6 := bucket_log4_bound (L0 := 120000) (amax := 2250) (c := 7.7187) (r0 := 3.1155)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (2250 : ℝ) = 2 * 3 ^ 2 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith)
    (by rw [hl120_eq]; linarith) (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B6
    (by intro a ha; simp [B6] at ha; omega)
  have hs1 : ∑ a ∈ B1, (1 : ℝ) / (a : ℝ) = 1 / 4 := by simp [B1]
  have hs2 : ∑ a ∈ B2, (1 : ℝ) / (a : ℝ) = 1 / 9 := by simp [B2]
  have hs3 : ∑ a ∈ B3, (1 : ℝ) / (a : ℝ) = 1 / 25 := by simp [B3]
  have hs4 : ∑ a ∈ B4, (1 : ℝ) / (a : ℝ) = 1 / 49 := by simp [B4]
  have hs5 : ∑ a ∈ B5, (1 : ℝ) / (a : ℝ) ≤ (22302275 : ℝ) / (10 ^ 9 : ℝ) :=
    sum_inv_le_of_scaled (L := [121, 169, 289, 361, 529])
      (by intro a ha; simp [B5] at ha; simp [ha]) (by intro a ha; simp [B5] at ha; omega) (by decide)
  have hs6 : ∑ a ∈ B6, (1 : ℝ) / (a : ℝ) ≤ (4548516 : ℝ) / (10 ^ 9 : ℝ) :=
    sum_inv_le_of_scaled (L := [841, 961, 1369, 1681, 1849, 2209])
      (by intro a ha; simp [B6] at ha; simp [ha]) (by intro a ha; simp [B6] at ha; omega) (by decide)
  have hc1 : (B1.card : ℝ) = 1 := by exact_mod_cast (by decide : B1.card = 1)
  have hc2 : (B2.card : ℝ) = 1 := by exact_mod_cast (by decide : B2.card = 1)
  have hc3 : (B3.card : ℝ) = 1 := by exact_mod_cast (by decide : B3.card = 1)
  have hc4 : (B4.card : ℝ) = 1 := by exact_mod_cast (by decide : B4.card = 1)
  have hc5 : (B5.card : ℝ) = 5 := by exact_mod_cast (by decide : B5.card = 5)
  have hc6 : (B6.card : ℝ) = 6 := by exact_mod_cast (by decide : B6.card = 6)
  rw [hs1, hc1] at hB1; rw [hs2, hc2] at hB2; rw [hs3, hc3] at hB3; rw [hs4, hc4] at hB4
  rw [hc5] at hB5; rw [hc6] at hB6
  have hlog240_div : Real.log (2 * ((120000 : ℕ) : ℝ)) / ((120000 : ℕ) : ℝ) ≤ 12.3885 / 120000 := by
    rw [hl240_eq]; push_cast; gcongr; exact hl240.2
  have hB5_term : 1.1775 * (∑ a ∈ B5, (1 : ℝ) / (a : ℝ)) * 2.2927 ≤ 1.1775 * ((22302275 : ℝ) / 10 ^ 9) * 2.2927 := by gcongr
  have hB6_term : Real.log 4 * (∑ a ∈ B6, (1 : ℝ) / (a : ℝ)) * 3.1155 ≤ 1.3863 * ((4548516 : ℝ) / 10 ^ 9) * 3.1155 := by
    have h1 : Real.log 4 * (∑ a ∈ B6, (1 : ℝ) / (a : ℝ)) ≤ 1.3863 * ((4548516 : ℝ) / 10 ^ 9) :=
      mul_le_mul hl4u hs6 (sum_nonneg fun _ _ => by positivity) (by norm_num)
    linarith
  change (∑ a ∈ S1.image (fun p => p ^ 2), fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.726
  change (∑ a ∈ B1, fcnt a) * _ ≤ _ at hB1; change (∑ a ∈ B2, fcnt a) * _ ≤ _ at hB2
  change (∑ a ∈ B3, fcnt a) * _ ≤ _ at hB3; change (∑ a ∈ B4, fcnt a) * _ ≤ _ at hB4
  change (∑ a ∈ B5, fcnt a) * _ ≤ _ at hB5; change (∑ a ∈ B6, fcnt a) * _ ≤ _ at hB6
  linarith only [hmul_u, hB1, hB2, hB3, hB4, hB5, hB6, hB5_term, hB6_term, hlog240_div]

private lemma Psq_Z2 {L : ℕ} (hL : 120000 ≤ L) :
    (∑ p ∈ ((Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)).filter
        (fun p : ℕ => 47 < p ∧ (p : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8)),
      (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.056 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hl120 := log_120000_bounds
  have hl240 := log_240000_bounds
  have hl4u := log_four_bounds.2
  set Sp : Finset ℕ := (Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)
  set S2 : Finset ℕ := Sp.filter (fun p : ℕ => 47 < p ∧ (p : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8))
  set A2 := S2.image (fun p => p ^ 2)
  have hsum_eq : ∑ p ∈ S2, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ) =
      ∑ a ∈ A2, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) := by
    rw [sum_image (fun p1 _ p2 _ h => by nlinarith)]
  change (∑ p ∈ S2, _) * _ ≤ _
  rw [hsum_eq]
  have hA2_bd : ∀ a ∈ A2, 1 ≤ a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    simp only [S2, Sp, mem_filter] at hp
    refine ⟨by nlinarith [hp.1.2.1.two_le], ?_⟩
    calc ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) ^ (2 : ℕ) := by push_cast; rfl
      _ ≤ ((L : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hp.2.2 2
      _ = (L : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hSsum : ∑ a ∈ A2, (1 : ℝ) / (a : ℝ) ≤ 1 / 126 := by
    rw [sum_image (fun p1 _ p2 _ h => by nlinarith)]
    have hsub2 : S2 ⊆ (Icc 49 L).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) := by
      intro p hp
      simp only [S2, Sp, mem_filter, mem_Icc] at hp ⊢
      have h48 : p ≠ 48 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 48) hp.1.2.1
      have hnd2 : ¬ 2 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp.1.2.1).mp h; omega
      have hnd3 : ¬ 3 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp.1.2.1).mp h; omega
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    calc ∑ p ∈ S2, (1 : ℝ) / ((p ^ 2 : ℕ) : ℝ)
        = ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 := by refine sum_congr rfl fun p _ => by push_cast; rfl
      _ ≤ ∑ p ∈ (Icc 49 L).filter (fun m => m % 6 = 1 ∨ m % 6 = 5), (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      _ ≤ 1 / 126 := sum_inv_sq_cop6_from_49 L
  have hCcnt : (A2.card : ℝ) ≤ 1 * (L : ℝ) ^ ((3 : ℝ) / 8) := by
    have h1 : A2.card ≤ S2.card := card_image_le
    have hsub_Icc : S2 ⊆ Icc 1 ⌊(L : ℝ) ^ ((3 : ℝ) / 8)⌋₊ := by
      intro p hp
      simp only [S2, Sp, mem_filter, mem_Icc] at hp ⊢
      exact ⟨by omega, Nat.le_floor hp.2.2⟩
    have h2 : (S2.card : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8) := by
      have h3 : S2.card ≤ ⌊(L : ℝ) ^ ((3 : ℝ) / 8)⌋₊ := by
        simpa [Nat.card_Icc] using card_le_card hsub_Icc
      exact (Nat.cast_le.mpr h3).trans (Nat.floor_le (by positivity))
    have h1r : (A2.card : ℝ) ≤ (S2.card : ℝ) := by exact_mod_cast h1
    linarith
  have hz2 := zone2_log4_bound (L0 := 120000) (Ssum := 1 / 126) (Ccnt := 1)
    le_rfl hL A2 hA2_bd hSsum hCcnt (by norm_num)
  have hrat : Real.log (2 * (120000 : ℝ)) / Real.log 120000 ≤ 12.3885 / 11.6952 := by
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this]
    calc Real.log 240000 / Real.log 120000 ≤ 12.3885 / Real.log 120000 := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 11.6952 := by gcongr; exact hl120.1
  have h58 : (1493 : ℝ) ≤ (120000 : ℝ) ^ ((5 : ℝ) / 8) := by
    have h1 : (1493 : ℝ) ^ 8 ≤ (120000 : ℝ) ^ 5 := by norm_num
    calc (1493 : ℝ) = ((1493 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((120000 : ℝ) ^ (5 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
      _ = (120000 : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hdec58 : Real.log (2 * (120000 : ℝ)) / (120000 : ℝ) ^ ((5 : ℝ) / 8) ≤ 12.3885 / 1493 := by
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this]
    calc Real.log 240000 / (120000 : ℝ) ^ ((5 : ℝ) / 8) ≤ 12.3885 / (120000 : ℝ) ^ ((5 : ℝ) / 8) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 1493 := by gcongr
  have h1 : 4 * Real.log 4 * (1 / 126 : ℝ) * (Real.log (2 * ((120000 : ℕ) : ℝ)) / Real.log ((120000 : ℕ) : ℝ)) ≤
      4 * 1.3863 * (1 / 126) * (12.3885 / 11.6952) := by
    push_cast
    have hrat_nn : 0 ≤ Real.log (2 * (120000 : ℝ)) / Real.log 120000 := by positivity
    have ha : 4 * Real.log 4 * (1 / 126 : ℝ) ≤ 4 * 1.3863 * (1 / 126) := by linarith
    exact mul_le_mul ha hrat hrat_nn (by norm_num)
  have h2 : 1 * (Real.log (2 * ((120000 : ℕ) : ℝ)) / ((120000 : ℕ) : ℝ) ^ ((5 : ℝ) / 8)) ≤ 12.3885 / 1493 := by
    push_cast; linarith
  linarith

private lemma Psq_Z3 {L : ℕ} (hL : 120000 ≤ L) :
    (∑ p ∈ ((Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)).filter
        (fun p : ℕ => (L : ℝ) ^ ((3 : ℝ) / 8) < (p : ℝ)),
      (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.036 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hl240 := log_240000_bounds
  set Sp : Finset ℕ := (Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)
  set S3 : Finset ℕ := Sp.filter (fun p : ℕ => (L : ℝ) ^ ((3 : ℝ) / 8) < (p : ℝ))
  set A3 := S3.image (fun p => p ^ 2)
  have hsum_eq : ∑ p ∈ S3, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ) =
      ∑ a ∈ A3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) := by
    rw [sum_image (fun p1 _ p2 _ h => by nlinarith)]
  change (∑ p ∈ S3, _) * _ ≤ _
  rw [hsum_eq]
  have hX_ge : (1 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ L)) (by norm_num)
  have hA3_bd : ∀ a ∈ A3, 1 ≤ a ∧ (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    simp only [S3, Sp, mem_filter] at hp
    refine ⟨by nlinarith [hp.1.2.1.two_le], ?_⟩
    calc (L : ℝ) ^ ((3 : ℝ) / 4) = ((L : ℝ) ^ ((3 : ℝ) / 8)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      _ < (p : ℝ) ^ (2 : ℕ) := pow_lt_pow_left₀ hp.2 (by positivity) (by norm_num)
      _ = ((p ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  set Q : ℕ := ⌊2 * (L : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 4)⌋₊
  have h2LQ : 2 * (L : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 4) = 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have : (L : ℝ) ^ ((1 : ℝ) / 4) * (L : ℝ) ^ ((3 : ℝ) / 4) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    field_simp [(Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 4)).ne']; linarith
  have hswap : (∑ a ∈ A3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
      ∑ q ∈ (Icc 2 Q).filter Nat.Prime,
        (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card : ℝ) := by
    have hnat := sum_pairs_swap (L := L) (X := (L : ℝ) ^ ((3 : ℝ) / 4)) (by omega) hX_ge A3 hA3_bd
    have hcast : ((∑ a ∈ A3, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℕ) : ℝ) ≤
        ((∑ q ∈ (Icc 2 Q).filter Nat.Prime,
          ((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_sum] using hcast
  have hinner : ∀ q ∈ (Icc 2 Q).filter Nat.Prime,
      (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card : ℝ) ≤
        0.14 * Real.sqrt (L : ℝ) * (Real.sqrt (q : ℝ))⁻¹ + 2.5 := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.pos
    set a0 : ℕ := ⌈Real.sqrt ((L : ℝ) / (q : ℝ))⌉₊ - 1
    set b0 : ℕ := ⌊Real.sqrt (2 * ((L : ℝ) / (q : ℝ)))⌋₊
    have hcard_le : ((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card ≤
        ((Ioc a0 b0).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).card := by
      have hsub_img : (Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3) ⊆
          ((Ioc a0 b0).filter (fun m => m % 6 = 1 ∨ m % 6 = 5)).image (fun p => p ^ 2) := by
        intro a ha
        simp only [mem_filter, mem_Icc] at ha
        obtain ⟨⟨hlo, hhi⟩, haA3⟩ := ha
        obtain ⟨p, hpS3, rfl⟩ := mem_image.mp haA3
        simp only [S3, Sp, mem_filter] at hpS3
        rw [mem_image]
        refine ⟨p, ?_, rfl⟩
        simp only [mem_filter, mem_Ioc]
        have hp_gt5 : 5 ≤ p := by
          have h80 : (80 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8) := by
            have h1 : (80 : ℝ) ^ 8 ≤ (L : ℝ) ^ 3 := by
              have hL_r : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
              have : (120000 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL_r 3
              linarith [show (80 : ℝ) ^ 8 ≤ (120000 : ℝ) ^ 3 by norm_num]
            calc (80 : ℝ) = ((80 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ ((L : ℝ) ^ (3 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
              _ = (L : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
          have : (80 : ℝ) < (p : ℝ) := h80.trans_lt hpS3.2
          exact_mod_cast (by linarith : (5 : ℝ) ≤ (p : ℝ))
        have hnd2 : ¬ 2 ∣ p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hpS3.1.2.1).mp h; omega
        have hnd3 : ¬ 3 ∣ p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq (by decide) hpS3.1.2.1).mp h; omega
        have hlo_r : (L : ℝ) / (q : ℝ) ≤ (p : ℝ) ^ 2 := by
          have := Nat.ceil_le.mp hlo; exact_mod_cast this
        have hhi_r : (p : ℝ) ^ 2 ≤ 2 * ((L : ℝ) / (q : ℝ)) := by
          have := (Nat.le_floor_iff (by positivity)).mp hhi; exact_mod_cast this
        have hge_ceil : ⌈Real.sqrt ((L : ℝ) / (q : ℝ))⌉₊ ≤ p :=
          Nat.ceil_le.mpr (by rw [Real.sqrt_le_iff]; exact ⟨by positivity, hlo_r⟩)
        have hle_fl : p ≤ b0 := Nat.le_floor (by rw [Real.le_sqrt (by positivity) (by positivity)]; exact hhi_r)
        have hceil_pos : 1 ≤ ⌈Real.sqrt ((L : ℝ) / (q : ℝ))⌉₊ := by
          have : 0 < Real.sqrt ((L : ℝ) / (q : ℝ)) := Real.sqrt_pos.mpr (by positivity)
          exact Nat.pos_of_ne_zero (fun h => by have := Nat.ceil_eq_zero.mp h; linarith)
        exact ⟨⟨by omega, hle_fl⟩, by omega⟩
      exact (card_le_card hsub_img).trans card_image_le
    by_cases hab : b0 < a0
    · have hemp : (Ioc a0 b0).filter (fun m => m % 6 = 1 ∨ m % 6 = 5) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m hm; simp only [mem_Ioc] at hm; omega
      rw [hemp, card_empty] at hcard_le
      have : ((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card = 0 := by omega
      rw [this, Nat.cast_zero]; positivity
    · push Not at hab
      have hcop := card_cop6_Ioc a0 b0 hab
      have h3r : (3 : ℝ) * (((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card : ℝ) ≤
          ((b0 - a0 : ℕ) : ℝ) + 4 := by
        have : 3 * ((Icc ⌈(L : ℝ) / (q : ℝ)⌉₊ ⌊2 * ((L : ℝ) / (q : ℝ))⌋₊).filter (· ∈ A3)).card ≤ (b0 - a0) + 4 :=
          (Nat.mul_le_mul_left 3 hcard_le).trans hcop
        exact_mod_cast this
      have hba : ((b0 - a0 : ℕ) : ℝ) ≤ (Real.sqrt 2 - 1) * Real.sqrt ((L : ℝ) / (q : ℝ)) + 1 := by
        rw [Nat.cast_sub hab]
        have hb_le : (b0 : ℝ) ≤ Real.sqrt (2 * ((L : ℝ) / (q : ℝ))) := Nat.floor_le (Real.sqrt_nonneg _)
        have ha_ge : Real.sqrt ((L : ℝ) / (q : ℝ)) - 1 ≤ (a0 : ℝ) := by
          have hceil_pos : 1 ≤ ⌈Real.sqrt ((L : ℝ) / (q : ℝ))⌉₊ := by
            have : 0 < Real.sqrt ((L : ℝ) / (q : ℝ)) := Real.sqrt_pos.mpr (by positivity)
            exact Nat.pos_of_ne_zero (fun h => by have := Nat.ceil_eq_zero.mp h; linarith)
          dsimp [a0]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
          linarith [Nat.le_ceil (Real.sqrt ((L : ℝ) / (q : ℝ)))]
        have hsq2 : Real.sqrt (2 * ((L : ℝ) / (q : ℝ))) = Real.sqrt 2 * Real.sqrt ((L : ℝ) / (q : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
        linarith
      have hsq2_le : Real.sqrt 2 ≤ 1.42 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hsq_eq : Real.sqrt ((L : ℝ) / (q : ℝ)) = Real.sqrt (L : ℝ) * (Real.sqrt (q : ℝ))⁻¹ := by
        rw [Real.sqrt_div hL_pos.le, div_eq_mul_inv]
      have : (Real.sqrt 2 - 1) * Real.sqrt ((L : ℝ) / (q : ℝ)) ≤ 0.42 * (Real.sqrt (L : ℝ) * (Real.sqrt (q : ℝ))⁻¹) := by
        rw [← hsq_eq]; nlinarith [Real.sqrt_nonneg ((L : ℝ) / (q : ℝ))]
      linarith
  have hsum_le := hswap.trans (sum_le_sum hinner)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum_le
  have hL14_ge : (18.61 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (18.61 : ℝ) ^ 4 ≤ (L : ℝ) := by
      have : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith [show (18.61 : ℝ) ^ 4 ≤ 120000 by norm_num]
    calc (18.61 : ℝ) = ((18.61 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]; gcongr; simpa [Real.rpow_natCast] using h1
  have hQub : (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1 : ℝ) ≤ 2.11 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have hnat : 6 * ((Q + 1) / 6) + 1 ≤ Q + 2 := by omega
    have h1 : (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1 : ℝ) ≤ (Q : ℝ) + 2 := by exact_mod_cast hnat
    have h2 : (Q : ℝ) ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Q : ℝ) ≤ 2 * (L : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
        _ = 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := h2LQ
    linarith
  have hS_sq : ∑ q ∈ (Icc 2 Q).filter Nat.Prime, (Real.sqrt (q : ℝ))⁻¹ ≤ 1.13 * (L : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 := sum_inv_sqrt_primes_le Q
    simp only [one_div] at h1
    have h2 : (Real.sqrt 2)⁻¹ ≤ 0.708 := by
      have : (1.414 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc (Real.sqrt 2)⁻¹ ≤ (1.414 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ ≤ 0.708 := by norm_num
    have h3 : (Real.sqrt 3)⁻¹ ≤ 0.578 := by
      have : (1.732 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc (Real.sqrt 3)⁻¹ ≤ (1.732 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ ≤ 0.578 := by norm_num
    have hsq_ub : Real.sqrt (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1) ≤ 1.453 * (L : ℝ) ^ ((1 : ℝ) / 8) := by
      have ha : Real.sqrt (6 * (((Q + 1) / 6 : ℕ) : ℝ) + 1) ≤ Real.sqrt (2.11 * (L : ℝ) ^ ((1 : ℝ) / 4)) :=
        Real.sqrt_le_sqrt hQub
      have hsqL : Real.sqrt ((L : ℝ) ^ ((1 : ℝ) / 4)) = (L : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
      rw [Real.sqrt_mul (by norm_num), hsqL] at ha
      have hsq211 : Real.sqrt 2.11 ≤ 1.453 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 8)]
    have hL18_ge : (4.31 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 8) := by
      have hsq : Real.sqrt ((L : ℝ) ^ ((1 : ℝ) / 4)) = (L : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
      rw [← hsq, Real.le_sqrt (by norm_num) (by positivity)]
      linarith [show (4.31 : ℝ) ^ 2 ≤ 18.61 by norm_num]
    linarith
  have hcardQ : (((Icc 2 Q).filter Nat.Prime).card : ℝ) ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((Icc 2 Q).filter Nat.Prime).card ≤ Q := by
      have := (card_filter_le (Icc 2 Q) Nat.Prime)
      simp only [Nat.card_Icc] at this; omega
    have h2 : (Q : ℝ) ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (Q : ℝ) ≤ 2 * (L : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
        _ = 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := h2LQ
    exact (Nat.cast_le.mpr h1).trans h2
  have htot : (∑ a ∈ A3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
      0.159 * (L : ℝ) ^ ((5 : ℝ) / 8) + 5 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : 0.14 * Real.sqrt (L : ℝ) * (∑ q ∈ (Icc 2 Q).filter Nat.Prime, (Real.sqrt (q : ℝ))⁻¹) ≤
        0.14 * Real.sqrt (L : ℝ) * (1.13 * (L : ℝ) ^ ((1 : ℝ) / 8)) := by gcongr
    have hpow : Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 8) = (L : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    rw [show 0.14 * Real.sqrt (L : ℝ) * (1.13 * (L : ℝ) ^ ((1 : ℝ) / 8)) =
        0.1582 * (Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 8)) by ring, hpow] at h1
    nlinarith [Real.rpow_nonneg hL_pos.le ((5 : ℝ) / 8)]
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  have hmul : (∑ a ∈ A3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      (0.159 * (L : ℝ) ^ ((5 : ℝ) / 8) + 5 * (L : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
    apply mul_le_mul htot (by gcongr)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))) hL_pos.le)
      (by positivity)
  have hsplit : (0.159 * (L : ℝ) ^ ((5 : ℝ) / 8) + 5 * (L : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
      0.159 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8)) +
      5 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hp1 : (L : ℝ) ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((3 : ℝ) / 8) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hp2 : (L : ℝ) ^ ((1 : ℝ) / 4) * (L : ℝ) ^ ((3 : ℝ) / 4) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have ht1 : (L : ℝ) ^ ((5 : ℝ) / 8) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8) :=
      mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp1
    have ht2 : (L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 4) :=
      mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp2
    linarith
  rw [hsplit] at hmul
  have hdec38 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8) ≤ 12.3885 / 80 := by
    have he : Real.exp (1 / ((3 : ℝ) / 8)) ≤ 2 * (120000 : ℝ) := by
      have h1 : Real.exp (1 / ((3 : ℝ) / 8)) ≤ Real.exp ((3 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((3 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 3 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (3 : ℝ) / 8) (L0 := 120000) (L := (L : ℝ)) (by norm_num)
      (by norm_num) (by exact_mod_cast hL) he
    have h80 : (80 : ℝ) ≤ (120000 : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (80 : ℝ) ^ 8 ≤ (120000 : ℝ) ^ 3 := by norm_num
      calc (80 : ℝ) = ((80 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((120000 : ℝ) ^ (3 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = (120000 : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((3 : ℝ) / 8) := hd
      _ ≤ 12.3885 / (120000 : ℝ) ^ ((3 : ℝ) / 8) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 80 := by gcongr
  have hdec34 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 4) ≤ 12.3885 / 6400 := by
    have he : Real.exp (1 / ((3 : ℝ) / 4)) ≤ 2 * (120000 : ℝ) := by
      have h1 : Real.exp (1 / ((3 : ℝ) / 4)) ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (3 : ℝ) / 4) (L0 := 120000) (L := (L : ℝ)) (by norm_num)
      (by norm_num) (by exact_mod_cast hL) he
    have h64 : (6400 : ℝ) ≤ (120000 : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : (6400 : ℝ) ^ 4 ≤ (120000 : ℝ) ^ 3 := by norm_num
      calc (6400 : ℝ) = ((6400 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((120000 : ℝ) ^ (3 : ℝ)) ^ (4 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = (120000 : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((3 : ℝ) / 4) := hd
      _ ≤ 12.3885 / (120000 : ℝ) ^ ((3 : ℝ) / 4) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 6400 := by gcongr
  linarith

theorem analytic_Psq_lt {L : ℕ} (hL : 120000 ≤ L) :
    ∑ p ∈ (Icc 2 (L - 1)).filter (fun p => p.Prime ∧ p ^ 2 < L),
      ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog2m_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (L - 1)))
  set Sp : Finset ℕ := (Icc 2 (L - 1)).filter (fun p : ℕ => p.Prime ∧ p ^ 2 < L)
  set S1 : Finset ℕ := Sp.filter (fun p : ℕ => p ≤ 47)
  set S2 : Finset ℕ := Sp.filter (fun p : ℕ => 47 < p ∧ (p : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8))
  set S3 : Finset ℕ := Sp.filter (fun p : ℕ => (L : ℝ) ^ ((3 : ℝ) / 8) < (p : ℝ))
  have hpart : Sp = S1 ∪ S2 ∪ S3 := by
    ext p; simp only [S1, S2, S3, mem_union, mem_filter]
    constructor
    · intro hp
      by_cases h1 : p ≤ 47
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : (p : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8)
        · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
        · push Not at h2; exact Or.inr ⟨hp, h2⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [S1, S2, mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2
    have hL80 : (80 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1' : (80 : ℝ) ^ 8 ≤ (L : ℝ) ^ 3 := by
        have hL_r : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have : (120000 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL_r 3
        linarith [show (80 : ℝ) ^ 8 ≤ (120000 : ℝ) ^ 3 by norm_num]
      calc (80 : ℝ) = ((80 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((L : ℝ) ^ (3 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1'
        _ = (L : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
    rcases h1 with ⟨_, h47⟩ | ⟨_, _, hle⟩
    · have : (p : ℝ) ≤ 47 := by exact_mod_cast h47
      linarith
    · linarith
  have hZ1 := Psq_Z1 hL
  have hZ2 := Psq_Z2 hL
  have hZ3 := Psq_Z3 hL
  have hlhs_norm : (∑ p ∈ Sp, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830 := by
    rw [hpart, sum_union hd123, sum_union hd12, add_mul, add_mul]
    linarith only [hZ1, hZ2, hZ3]
  have hrhs := analytic_rhs_norm_ge hL
  have hlt_real : (∑ p ∈ Sp, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) <
      (((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card : ℝ) := by
    have h1 : (∑ p ∈ Sp, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) <
        0.830 * (L : ℝ) / Real.log (2 * ((L - 1 : ℕ) : ℝ)) := by
      rw [lt_div_iff₀ hlog2m_pos]
      have := (mul_lt_mul_iff_of_pos_right hL_pos).mpr hlhs_norm
      have hEq : (∑ p ∈ Sp, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) *
          (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) * (L : ℝ) =
          (∑ p ∈ Sp, (((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card : ℝ)) *
          Real.log (2 * ((L - 1 : ℕ) : ℝ)) := by rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne']
      linarith
    linarith
  exact_mod_cast hlt_real

/-! ### Analytic Theorem 2: `P_pow3` for `L ≥ 120000` -/

section
open scoped Classical

private lemma Ppow3_Z1 {L : ℕ} (hL : 120000 ≤ L) :
    (∑ a ∈ ((Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)).filter (fun a : ℕ => a ≤ 1000),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.566 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog2m_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (L - 1)))
  have hnorm_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ) := by positivity
  set S : Finset ℕ := (Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)
  set S1 : Finset ℕ := S.filter (fun a : ℕ => a ≤ 1000)
  have hl120 := log_120000_bounds
  have hl240 := log_240000_bounds
  have hl2u := Real.log_two_lt_d9
  have hl3u := Real.log_three_lt_d9
  have hl5u := Real.log_five_lt_d9
  have hl4u := log_four_bounds.2
  let B1 : Finset ℕ := {8}
  let B2 : Finset ℕ := {16}
  let B3 : Finset ℕ := {27, 32}
  let B4 : Finset ℕ := {64, 81}
  let B5 : Finset ℕ := {125, 128}
  let B6 : Finset ℕ := {243, 256, 343, 512}
  let B7 : Finset ℕ := {625, 729}
  have hsub : S1 ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
    intro a ha
    simp only [S1, S, mem_filter, mem_Icc] at ha
    obtain ⟨⟨_, p, e, hp, he3, rfl⟩, hle⟩ := ha
    have hp9 : p ≤ 9 := by
      have h3 : p ^ 3 ≤ 1000 := (Nat.pow_le_pow_right hp.pos he3).trans hle
      by_contra hc; push Not at hc
      have hp10 : p ≤ 10 := by
        by_contra hc2; push Not at hc2
        have : 11 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega
      have : p = 10 := by omega
      subst this; exact (by decide : ¬ Nat.Prime 10) hp
    have he9 : e ≤ 9 := by
      have h2e : 2 ^ e ≤ 1000 := (Nat.pow_le_pow_left hp.two_le e).trans hle
      by_contra hc; push Not at hc
      have : 2 ^ 10 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    have hp2 := hp.two_le
    interval_cases p <;> first
      | exact absurd hp (by decide)
      | (interval_cases e <;> first
          | omega
          | (simp only [B1, B2, B3, B4, B5, B6, B7, mem_union, mem_insert, mem_singleton]; omega))
  let fcnt (a : ℕ) : ℝ := (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)
  have hle_union : ∑ a ∈ S1, fcnt a ≤
      (∑ a ∈ B1, fcnt a) + (∑ a ∈ B2, fcnt a) + (∑ a ∈ B3, fcnt a) + (∑ a ∈ B4, fcnt a) +
      (∑ a ∈ B5, fcnt a) + (∑ a ∈ B6, fcnt a) + (∑ a ∈ B7, fcnt a) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fcnt) hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hun : ∀ X Y : Finset ℕ, ∑ a ∈ X ∪ Y, fcnt a ≤ (∑ a ∈ X, fcnt a) + (∑ a ∈ Y, fcnt a) := fun X Y => by
      rw [← sum_union_inter]
      linarith [show (0 : ℝ) ≤ ∑ a ∈ X ∩ Y, fcnt a from sum_nonneg fun _ _ => Nat.cast_nonneg _]
    linarith [hun (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7, hun (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6,
      hun (B1 ∪ B2 ∪ B3 ∪ B4) B5, hun (B1 ∪ B2 ∪ B3) B4, hun (B1 ∪ B2) B3, hun B1 B2]
  have hmul_u := mul_le_mul_of_nonneg_right hle_union hnorm_pos.le
  have hl240_eq : Real.log (2 * ((120000 : ℕ) : ℝ)) = Real.log 240000 := by push_cast; norm_num
  have hl120_eq : Real.log ((120000 : ℕ) : ℝ) = Real.log 120000 := by push_cast; rfl
  have hB1 := bucket_Ehi_bound (L0 := 120000) (amax := 8) (c := 2.0795) (r0 := 1.2884)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B1 (by intro a ha; simp [B1] at ha; omega)
  have hB2 := bucket_Ehi_bound (L0 := 120000) (amax := 16) (c := 2.7726) (r0 := 1.3885)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B2 (by intro a ha; simp [B2] at ha; omega)
  have hB3 := bucket_Ehi_bound (L0 := 120000) (amax := 32) (c := 3.4658) (r0 := 1.5054)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B3 (by intro a ha; simp [B3] at ha; omega)
  have hB4 := bucket_Ehi_bound (L0 := 120000) (amax := 81) (c := 4.3945) (r0 := 1.6969)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B4 (by intro a ha; simp [B4] at ha; omega)
  have hB5 := bucket_Ehi_bound (L0 := 120000) (amax := 128) (c := 4.8521) (r0 := 1.8104)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B5 (by intro a ha; simp [B5] at ha; omega)
  have hB6 := bucket_Ehi_bound (L0 := 120000) (amax := 512) (c := 6.2384) (r0 := 2.2703)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; push_cast; linarith) (by rw [hl120_eq]; linarith)
    (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B6 (by intro a ha; simp [B6] at ha; omega)
  have hB7 := bucket_log4_bound (L0 := 120000) (amax := 750) (c := 6.6201) (r0 := 2.4411)
    le_rfl hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (750 : ℝ) = 2 * 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; linarith)
    (by rw [hl120_eq]; linarith) (by rw [hl240_eq, hl120_eq, div_le_iff₀ (by linarith)]; linarith) B7 (by intro a ha; simp [B7] at ha; omega)
  have hs1 : ∑ a ∈ B1, (1 : ℝ) / (a : ℝ) = 1 / 8 := by simp [B1]
  have hs2 : ∑ a ∈ B2, (1 : ℝ) / (a : ℝ) = 1 / 16 := by simp [B2]
  have hs3 : ∑ a ∈ B3, (1 : ℝ) / (a : ℝ) = 1 / 27 + 1 / 32 := by simp [B3]
  have hs4 : ∑ a ∈ B4, (1 : ℝ) / (a : ℝ) = 1 / 64 + 1 / 81 := by simp [B4]
  have hs5 : ∑ a ∈ B5, (1 : ℝ) / (a : ℝ) = 1 / 125 + 1 / 128 := by simp [B5]
  have hs6 : ∑ a ∈ B6, (1 : ℝ) / (a : ℝ) ≤ (12890054 : ℝ) / (10 ^ 9 : ℝ) :=
    sum_inv_le_of_scaled (L := [243, 256, 343, 512])
      (by intro a ha; simp [B6] at ha; simp [ha]) (by intro a ha; simp [B6] at ha; omega) (by decide)
  have hs7 : ∑ a ∈ B7, (1 : ℝ) / (a : ℝ) = 1 / 625 + 1 / 729 := by simp [B7]
  have hc1 : (B1.card : ℝ) = 1 := by exact_mod_cast (by decide : B1.card = 1)
  have hc2 : (B2.card : ℝ) = 1 := by exact_mod_cast (by decide : B2.card = 1)
  have hc3 : (B3.card : ℝ) = 2 := by exact_mod_cast (by decide : B3.card = 2)
  have hc4 : (B4.card : ℝ) = 2 := by exact_mod_cast (by decide : B4.card = 2)
  have hc5 : (B5.card : ℝ) = 2 := by exact_mod_cast (by decide : B5.card = 2)
  have hc6 : (B6.card : ℝ) = 4 := by exact_mod_cast (by decide : B6.card = 4)
  have hc7 : (B7.card : ℝ) = 2 := by exact_mod_cast (by decide : B7.card = 2)
  rw [hs1, hc1] at hB1; rw [hs2, hc2] at hB2; rw [hs3, hc3] at hB3; rw [hs4, hc4] at hB4
  rw [hs5, hc5] at hB5; rw [hc6] at hB6; rw [hs7, hc7] at hB7
  have hlog240_div' : Real.log (2 * ((120000 : ℕ) : ℝ)) / ((120000 : ℕ) : ℝ) ≤ 12.3885 / 120000 := by
    rw [hl240_eq]; push_cast; gcongr; exact hl240.2
  have hB6_term : 1.1775 * (∑ a ∈ B6, (1 : ℝ) / (a : ℝ)) * 2.2703 ≤ 1.1775 * ((12890054 : ℝ) / 10 ^ 9) * 2.2703 := by gcongr
  have hB7_term : Real.log 4 * (1 / 625 + 1 / 729 : ℝ) * 2.4411 ≤ 1.3863 * (1 / 625 + 1 / 729) * 2.4411 := by
    linarith only [hl4u]
  change (∑ a ∈ S1, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.566
  change (∑ a ∈ B1, fcnt a) * _ ≤ _ at hB1; change (∑ a ∈ B2, fcnt a) * _ ≤ _ at hB2
  change (∑ a ∈ B3, fcnt a) * _ ≤ _ at hB3; change (∑ a ∈ B4, fcnt a) * _ ≤ _ at hB4
  change (∑ a ∈ B5, fcnt a) * _ ≤ _ at hB5; change (∑ a ∈ B6, fcnt a) * _ ≤ _ at hB6
  change (∑ a ∈ B7, fcnt a) * _ ≤ _ at hB7
  linarith only [hmul_u, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB6_term, hB7_term, hlog240_div']

private lemma Ppow3_Z2 {L : ℕ} (hL : 120000 ≤ L) :
    (∑ a ∈ ((Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)).filter
        (fun a : ℕ => 1000 < a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4)),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.091 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hl120 := log_120000_bounds
  have hl240 := log_240000_bounds
  have hl4u := log_four_bounds.2
  set S : Finset ℕ := (Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)
  set S2 : Finset ℕ := S.filter (fun a : ℕ => 1000 < a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4))
  have hS2_bd : ∀ a ∈ S2, 1 ≤ a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := fun a ha => by
    simp only [S2, S, mem_filter, mem_Icc] at ha; exact ⟨by omega, ha.2.2⟩
  have hSsum : ∑ a ∈ S2, (1 : ℝ) / (a : ℝ) ≤ 0.011 := by
    have hsub2 : S2 ⊆ (Ioc 1000 L).filter (fun a => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e) := by
      intro a ha; simp only [S2, S, mem_filter, mem_Icc, mem_Ioc] at ha ⊢
      exact ⟨⟨ha.2.1, by omega⟩, ha.1.2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)).trans (sum_inv_pow3_tail_1000 L)
  have hCcnt : (S2.card : ℝ) ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 8) := by
    have hsub_pow : S2 ⊆ (Icc 1 ⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊).filter IsPowerful := by
      intro a ha
      simp only [S2, S, mem_filter, mem_Icc] at ha ⊢
      obtain ⟨⟨⟨ha2, _⟩, p, e, hp, he3, rfl⟩, _, hale⟩ := ha
      refine ⟨⟨by omega, Nat.le_floor hale⟩, by omega, ?_⟩
      intro q hq
      have hqp : q = p := by
        have hqd : q ∣ p ^ e := Nat.dvd_of_mem_primeFactors hq
        exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
          ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow hqd)
      subst hqp; rw [hp.factorization_pow, Finsupp.single_eq_same]; omega
    have h1 : (S2.card : ℝ) ≤ (((Icc 1 ⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊).filter IsPowerful).card : ℝ) := by
      exact_mod_cast card_le_card hsub_pow
    have h2 := card_powerful_Icc_le ⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊
    have hfl : Real.sqrt (⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) ≤ Real.sqrt ((L : ℝ) ^ ((3 : ℝ) / 4)) :=
      Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    have hsq : Real.sqrt ((L : ℝ) ^ ((3 : ℝ) / 4)) = (L : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    linarith
  have hz2 := zone2_log4_bound (L0 := 120000) (Ssum := 0.011) (Ccnt := 3)
    le_rfl hL S2 hS2_bd hSsum hCcnt (by norm_num)
  have hrat : Real.log (2 * (120000 : ℝ)) / Real.log 120000 ≤ 12.3885 / 11.6952 := by
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this]
    calc Real.log 240000 / Real.log 120000 ≤ 12.3885 / Real.log 120000 := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 11.6952 := by gcongr; exact hl120.1
  have h58 : (1493 : ℝ) ≤ (120000 : ℝ) ^ ((5 : ℝ) / 8) := by
    have h1 : (1493 : ℝ) ^ 8 ≤ (120000 : ℝ) ^ 5 := by norm_num
    calc (1493 : ℝ) = ((1493 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((120000 : ℝ) ^ (5 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
      _ = (120000 : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hdec58 : Real.log (2 * (120000 : ℝ)) / (120000 : ℝ) ^ ((5 : ℝ) / 8) ≤ 12.3885 / 1493 := by
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this]
    calc Real.log 240000 / (120000 : ℝ) ^ ((5 : ℝ) / 8) ≤ 12.3885 / (120000 : ℝ) ^ ((5 : ℝ) / 8) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 1493 := by gcongr
  have h1 : 4 * Real.log 4 * (0.011 : ℝ) * (Real.log (2 * ((120000 : ℕ) : ℝ)) / Real.log ((120000 : ℕ) : ℝ)) ≤
      4 * 1.3863 * 0.011 * (12.3885 / 11.6952) := by
    push_cast
    have hrat_nn : 0 ≤ Real.log (2 * (120000 : ℝ)) / Real.log 120000 := by positivity
    exact mul_le_mul (by linarith [hl4u]) hrat hrat_nn (by norm_num)
  have h2 : 3 * (Real.log (2 * ((120000 : ℕ) : ℝ)) / ((120000 : ℕ) : ℝ) ^ ((5 : ℝ) / 8)) ≤ 3 * (12.3885 / 1493) := by
    push_cast; linarith
  linarith

private lemma Ppow3_Z3 {L : ℕ} (hL : 120000 ≤ L) :
    (∑ a ∈ ((Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)).filter
        (fun a : ℕ => (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ)),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.115 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hl240 := log_240000_bounds
  set S : Finset ℕ := (Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)
  set S3 : Finset ℕ := S.filter (fun a : ℕ => (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ))
  have hterm : ∀ a ∈ S3,
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤ (L : ℝ) / (3 * (a : ℝ)) + 2 := by
    intro a ha
    simp only [S3, S, mem_filter, mem_Icc] at ha
    have ha1 : 1 ≤ a := by omega
    have haL : a < L := by omega
    set u : ℕ := (L - 1) / a
    have hu1 : 1 ≤ u := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have h1 : (((Ioc u ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ) ≤ (u : ℝ) / 3 + 2 :=
      (by exact_mod_cast primeDiff_sub_Ioc_le ha1 haL : _ ≤ _).trans (primeDiff_le_div_three hu1)
    have hu_le : (u : ℝ) ≤ (L : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a)]
      exact_mod_cast ((Nat.div_mul_le_self (L - 1) a).trans (by omega) : u * a ≤ L)
    have : (u : ℝ) / 3 ≤ (L : ℝ) / (3 * (a : ℝ)) := by
      rw [show (L : ℝ) / (3 * (a : ℝ)) = ((L : ℝ) / (a : ℝ)) / 3 by ring]; linarith
    linarith
  have hsum_le := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum_le
  have hrewrite : ∑ a ∈ S3, (L : ℝ) / (3 * (a : ℝ)) = ((L : ℝ) / 3) * ∑ a ∈ S3, (1 : ℝ) / (a : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
  rw [hrewrite] at hsum_le
  set S3_e3 := S3.filter (fun a => ∃ p, p.Prime ∧ a = p ^ 3)
  set S3_e4 := S3.filter (fun a => ∃ p e, p.Prime ∧ 4 ≤ e ∧ a = p ^ e)
  have hS3_sub : S3 ⊆ S3_e3 ∪ S3_e4 := by
    intro a ha
    simp only [S3_e3, S3_e4, mem_union, mem_filter]
    have ha' := ha
    simp only [S3, S, mem_filter, mem_Icc] at ha'
    obtain ⟨⟨_, p, e, hp, he3, rfl⟩, _⟩ := ha'
    by_cases he : e = 3
    · subst he; exact Or.inl ⟨ha, p, hp, rfl⟩
    · exact Or.inr ⟨ha, p, e, hp, by omega, rfl⟩
  have hL14_ge : (18.61 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (18.61 : ℝ) ^ 4 ≤ (L : ℝ) := by linarith [show (18.61 : ℝ) ^ 4 ≤ 120000 by norm_num]
    calc (18.61 : ℝ) = ((18.61 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]; gcongr; simpa [Real.rpow_natCast] using h1
  have hinv_e3 : ∑ a ∈ S3_e3, (1 : ℝ) / (a : ℝ) ≤ 0.57 / Real.sqrt (L : ℝ) := by
    set P : ℕ := ⌊(L : ℝ) ^ ((1 : ℝ) / 4)⌋₊
    have hP18 : 18 ≤ P := Nat.le_floor (by linarith)
    have hsub_img : S3_e3 ⊆ (Icc (P + 1) L).image (fun p => p ^ 3) := by
      intro a ha
      simp only [S3_e3, S3, S, mem_filter, mem_Icc] at ha
      obtain ⟨⟨⟨⟨_, haL⟩, _⟩, ha34⟩, p, hp, rfl⟩ := ha
      rw [mem_image]
      refine ⟨p, mem_Icc.mpr ⟨?_, by have := le_self_pow₀ hp.one_le (by omega : 3 ≠ 0); omega⟩, rfl⟩
      have hp_gt : (L : ℝ) ^ ((1 : ℝ) / 4) < (p : ℝ) := by
        by_contra hc; push Not at hc
        have : ((p ^ 3 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
          calc ((p ^ 3 : ℕ) : ℝ) = (p : ℝ) ^ (3 : ℕ) := by push_cast; rfl
            _ ≤ ((L : ℝ) ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hc 3
            _ = (L : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
        linarith
      have hP_lt : P < p := (Nat.floor_lt (by positivity)).mpr hp_gt
      omega
    calc ∑ a ∈ S3_e3, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Icc (P + 1) L).image (fun p : ℕ => p ^ 3), (1 : ℝ) / (a : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ Icc (P + 1) L, (1 : ℝ) / ((p ^ 3 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
      _ = ∑ p ∈ Icc (P + 1) L, (1 : ℝ) / (p : ℝ) ^ 3 := by refine sum_congr rfl fun p _ => by push_cast; rfl
      _ ≤ 1 / (2 * (P : ℝ) ^ 2) := sum_inv_cube_tail (a := P) (b := L) (by omega)
      _ ≤ 0.57 / Real.sqrt (L : ℝ) := by
          have hP_ge : 0.94 * (L : ℝ) ^ ((1 : ℝ) / 4) ≤ (P : ℝ) := by
            have hfl : (L : ℝ) ^ ((1 : ℝ) / 4) - 1 < (P : ℝ) := Nat.sub_one_lt_floor _
            linarith
          have hP_sq : 0.8836 * Real.sqrt (L : ℝ) ≤ (P : ℝ) ^ 2 := by
            have hsq : ((L : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (L : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
            have : (0.94 * (L : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤ (P : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hP_ge 2
            nlinarith
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hL_pos)]
          nlinarith
  have hinv_e4 : ∑ a ∈ S3_e4, (1 : ℝ) / (a : ℝ) ≤ 2 / Real.sqrt (L : ℝ) := by
    set P4 : ℕ := ⌊(L : ℝ) ^ ((1 : ℝ) / 4)⌋₊
    have hbi : S3_e4 ⊆ (Icc 2 P4).biUnion (fun p => S3_e4.filter (fun a => ∃ e ≥ 4, a = p ^ e)) := by
      intro a ha
      have ha' := ha
      simp only [S3_e4, mem_filter] at ha'
      obtain ⟨haS3, p, e, hp, he4, rfl⟩ := ha'
      simp only [S3, S, mem_filter, mem_Icc] at haS3
      have hp4_le : p ^ 4 ≤ L := (Nat.pow_le_pow_right hp.pos he4).trans (by omega)
      have hp_le : p ≤ P4 := Nat.le_floor (by
        have hp4r : (p : ℝ) ^ (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hp4_le
        calc (p : ℝ) = ((p : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]; gcongr)
      exact mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, hp_le⟩, mem_filter.mpr ⟨ha, e, he4, rfl⟩⟩
    have hgeom_p : ∀ p ∈ Icc 2 P4,
        ∑ a ∈ S3_e4.filter (fun a => ∃ e ≥ 4, a = p ^ e), (1 : ℝ) / (a : ℝ) ≤
          2 / (L : ℝ) ^ ((3 : ℝ) / 4) := by
      intro p hp
      set Fp := S3_e4.filter (fun a => ∃ e ≥ 4, a = p ^ e)
      by_cases hne : Fp.Nonempty
      · have hmin := Finset.min'_mem Fp hne
        set m0 := Fp.min' hne
        obtain ⟨hm0_e4, e0, he04, hm0_eq⟩ := mem_filter.mp hmin
        have hm0_gt : (L : ℝ) ^ ((3 : ℝ) / 4) < (p ^ e0 : ℝ) := by
          have := (mem_filter.mp (mem_filter.mp hm0_e4).1).2
          rw [hm0_eq] at this; exact_mod_cast this
        have hp2 : 2 ≤ p := (mem_Icc.mp hp).1
        have hsub_e : Fp ⊆ (Icc e0 L).image (fun e => p ^ e) := by
          intro a ha
          obtain ⟨ha_e4, e, he4, rfl⟩ := mem_filter.mp ha
          have hge_m0 : p ^ e0 ≤ p ^ e := by rw [← hm0_eq]; exact Finset.min'_le Fp _ ha
          have he0_le : e0 ≤ e := (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp hge_m0
          have he_le : e ≤ L := by
            have h1 : p ^ e ≤ L := by
              have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha_e4).1).1).1).2; omega
            have h2 : e < 2 ^ e := Nat.lt_two_pow_self
            have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
            omega
          exact mem_image.mpr ⟨e, mem_Icc.mpr ⟨he0_le, he_le⟩, rfl⟩
        have hgeom : ∑ e ∈ Icc e0 L, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) ≤ (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e0) := by
          have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hstep : ∀ e ∈ Icc e0 L,
              (1 : ℝ) / ((p ^ e : ℕ) : ℝ) =
              (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) - (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (e + 1)) := by
            intro e _; push_cast
            have hpe : (0 : ℝ) < (p : ℝ) ^ e := by positivity
            rw [pow_succ]; field_simp [hp1.ne', hpe.ne']
          by_cases hle : L < e0
          · have : Icc e0 L = ∅ := by ext e; simp; omega
            rw [this, sum_empty]; positivity
          · push Not at hle
            rw [sum_congr rfl hstep]
            have htel : ∀ m : ℕ, e0 ≤ m →
                ∑ e ∈ Icc e0 m, ((p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e) - (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (e + 1))) =
                (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e0) - (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (m + 1)) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ih => rw [sum_Icc_succ_top (by omega), ih]; ring
            rw [htel L hle]
            linarith [show (0 : ℝ) ≤ (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (L + 1)) by positivity]
        have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        have hfrac : (p : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ e0) ≤ 2 / (L : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          rw [div_mul_eq_div_div]
          calc _ ≤ 2 / (p : ℝ) ^ e0 := by gcongr
            _ ≤ 2 / (L : ℝ) ^ ((3 : ℝ) / 4) := by gcongr
        calc ∑ a ∈ Fp, (1 : ℝ) / (a : ℝ)
            ≤ ∑ a ∈ (Icc e0 L).image (fun e => p ^ e), (1 : ℝ) / (a : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub_e (fun _ _ _ => by positivity)
          _ ≤ ∑ e ∈ Icc e0 L, (1 : ℝ) / ((p ^ e : ℕ) : ℝ) :=
              sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ => by positivity)
          _ ≤ 2 / (L : ℝ) ^ ((3 : ℝ) / 4) := hgeom.trans hfrac
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity
    calc ∑ a ∈ S3_e4, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Icc 2 P4).biUnion (fun p => S3_e4.filter (fun a => ∃ e ≥ 4, a = p ^ e)), (1 : ℝ) / (a : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbi (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ Icc 2 P4, ∑ a ∈ S3_e4.filter (fun a => ∃ e ≥ 4, a = p ^ e), (1 : ℝ) / (a : ℝ) :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ _p ∈ Icc 2 P4, (2 / (L : ℝ) ^ ((3 : ℝ) / 4)) := sum_le_sum hgeom_p
      _ = ((Icc 2 P4).card : ℝ) * (2 / (L : ℝ) ^ ((3 : ℝ) / 4)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) * (2 / (L : ℝ) ^ ((3 : ℝ) / 4)) := by
          have hcard : ((Icc 2 P4).card : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
            have h1 : (Icc 2 P4).card ≤ P4 := by rw [Nat.card_Icc]; omega
            exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
          gcongr
      _ = 2 / Real.sqrt (L : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : (L : ℝ) ^ ((1 : ℝ) / 4) * (L : ℝ) ^ ((1 : ℝ) / 2) = (L : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          rw [← hpow]
          field_simp [(Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 4)).ne',
            (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)).ne']
  have hinv_tot : ∑ a ∈ S3, (1 : ℝ) / (a : ℝ) ≤ 2.57 / Real.sqrt (L : ℝ) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) hS3_sub (fun _ _ _ => by positivity)
    have hun : ∑ a ∈ S3_e3 ∪ S3_e4, (1 : ℝ) / (a : ℝ) ≤
        (∑ a ∈ S3_e3, (1 : ℝ) / (a : ℝ)) + (∑ a ∈ S3_e4, (1 : ℝ) / (a : ℝ)) := by
      rw [← sum_union_inter]
      linarith [show (0 : ℝ) ≤ ∑ a ∈ S3_e3 ∩ S3_e4, (1 : ℝ) / (a : ℝ) from sum_nonneg fun _ _ => by positivity]
    rw [show (2.57 : ℝ) / Real.sqrt (L : ℝ) = 0.57 / Real.sqrt (L : ℝ) + 2 / Real.sqrt (L : ℝ) by ring]
    linarith
  have hcard_S3 : (S3.card : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) + (L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (L : ℝ) / Real.log 2) := by
    have hcard_e3 : (S3_e3.card : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by
      have hsub3 : S3_e3 ⊆ (Icc 1 ⌊(L : ℝ) ^ ((1 : ℝ) / 3)⌋₊).image (fun p => p ^ 3) := by
        intro a ha
        simp only [S3_e3, S3, S, mem_filter, mem_Icc] at ha
        obtain ⟨⟨⟨⟨_, haL⟩, _⟩, _⟩, p, hp, rfl⟩ := ha
        refine mem_image.mpr ⟨p, mem_Icc.mpr ⟨hp.pos, Nat.le_floor ?_⟩, rfl⟩
        have hp3 : (p : ℝ) ^ (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : p ^ 3 ≤ L)
        calc (p : ℝ) = ((p : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := by rw [show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num]; gcongr
      have h1 : S3_e3.card ≤ ⌊(L : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
        have := (card_le_card hsub3).trans card_image_le
        simpa [Nat.card_Icc] using this
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hcard_e4 : (S3_e4.card : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (L : ℝ) / Real.log 2) := by
      set P4 := ⌊(L : ℝ) ^ ((1 : ℝ) / 4)⌋₊
      set Emax := ⌊Real.log (L : ℝ) / Real.log 2⌋₊
      have hsub4 : S3_e4 ⊆ ((Icc 1 P4) ×ˢ (Icc 1 Emax)).image (fun pe => pe.1 ^ pe.2) := by
        intro a ha
        simp only [S3_e4, S3, S, mem_filter, mem_Icc] at ha
        obtain ⟨⟨⟨⟨_, haL⟩, _⟩, _⟩, p, e, hp, he4, rfl⟩ := ha
        refine mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor ?_⟩,
          mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩⟩, rfl⟩
        · have hp4 : (p : ℝ) ^ (4 : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast ((Nat.pow_le_pow_right hp.pos he4).trans (by omega) : p ^ 4 ≤ L)
          calc (p : ℝ) = ((p : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]; gcongr
        · have h2e : (2 : ℝ) ^ e ≤ (L : ℝ) := by
            exact_mod_cast ((Nat.pow_le_pow_left hp.two_le e).trans (by omega) : 2 ^ e ≤ L)
          have hlog : (e : ℝ) * Real.log 2 ≤ Real.log (L : ℝ) := by
            have := Real.log_le_log (by positivity) h2e
            rwa [Real.log_pow] at this
          exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      have h1 : S3_e4.card ≤ P4 * Emax := by
        have := (card_le_card hsub4).trans card_image_le
        simpa [card_product, Nat.card_Icc] using this
      calc (S3_e4.card : ℝ) ≤ (P4 : ℝ) * (Emax : ℝ) := by exact_mod_cast h1
        _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (L : ℝ) / Real.log 2) := by
            apply mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (Nat.cast_nonneg _) (by positivity)
    have hcard_u : S3.card ≤ S3_e3.card + S3_e4.card :=
      (card_le_card hS3_sub).trans (card_union_le _ _)
    have hcard_ur : (S3.card : ℝ) ≤ (S3_e3.card : ℝ) + (S3_e4.card : ℝ) := by exact_mod_cast hcard_u
    linarith
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  have hlogL_le : Real.log (L : ℝ) ≤ Real.log (2 * (L : ℝ)) := Real.log_le_log hL_pos (by linarith)
  have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg (by linarith)
  have hraw : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
      (2.57 / 3 : ℝ) * Real.sqrt (L : ℝ) + 2 * (L : ℝ) ^ ((1 : ℝ) / 3) +
      (2 / 0.693147 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ)) := by
    have h1 : ((L : ℝ) / 3) * (∑ a ∈ S3, (1 : ℝ) / (a : ℝ)) ≤ (2.57 / 3 : ℝ) * Real.sqrt (L : ℝ) := by
      have ha : ((L : ℝ) / 3) * (∑ a ∈ S3, (1 : ℝ) / (a : ℝ)) ≤ ((L : ℝ) / 3) * (2.57 / Real.sqrt (L : ℝ)) := by
        gcongr
      have hsq : (L : ℝ) / Real.sqrt (L : ℝ) = Real.sqrt (L : ℝ) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hL_pos).ne', Real.mul_self_sqrt hL_pos.le]
      calc _ ≤ ((L : ℝ) / 3) * (2.57 / Real.sqrt (L : ℝ)) := ha
        _ = (2.57 / 3 : ℝ) * ((L : ℝ) / Real.sqrt (L : ℝ)) := by ring
        _ = (2.57 / 3 : ℝ) * Real.sqrt (L : ℝ) := by rw [hsq]
    have h2 : Real.log (L : ℝ) / Real.log 2 ≤ Real.log (2 * (L : ℝ)) / 0.693147 := by
      have hl2l : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.log (L : ℝ) / Real.log 2 ≤ Real.log (2 * (L : ℝ)) / Real.log 2 := by gcongr
        _ ≤ Real.log (2 * (L : ℝ)) / 0.693147 := by gcongr
    have h3 : 2 * ((L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (L : ℝ) / Real.log 2)) ≤
        (2 / 0.693147 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (L : ℝ) ^ ((1 : ℝ) / 4))
      calc 2 * ((L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (L : ℝ) / Real.log 2))
          ≤ 2 * ((L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (2 * (L : ℝ)) / 0.693147)) := by linarith
        _ = (2 / 0.693147 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ)) := by ring
    linarith
  have hmul : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      ((2.57 / 3 : ℝ) * Real.sqrt (L : ℝ) + 2 * (L : ℝ) ^ ((1 : ℝ) / 3) +
        (2 / 0.693147 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ))) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
    apply mul_le_mul hraw (by gcongr)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))) hL_pos.le)
      (by positivity)
  have hsplit : ((2.57 / 3 : ℝ) * Real.sqrt (L : ℝ) + 2 * (L : ℝ) ^ ((1 : ℝ) / 3) +
        (2 / 0.693147 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ))) *
        (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
      (2.57 / 3 : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2)) +
      2 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((2 : ℝ) / 3)) +
      (2 / 0.693147 : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
    have hp1 : Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 2) = (L : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    have hp2 : (L : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ ((2 : ℝ) / 3) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hp3 : (L : ℝ) ^ ((1 : ℝ) / 4) * ((L : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
    have ht1 : Real.sqrt (L : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_div_eq_div_of_mul (Real.sqrt_pos.mpr hL_pos).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp1
    have ht2 : (L : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp2
    have ht3 : (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by
      have ha : (L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
          Real.log (2 * (L : ℝ)) / ((L : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 :=
        mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (by positivity) hp3
      have hb : (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (2 * (L : ℝ)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
          Real.log (2 * (L : ℝ)) * ((L : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (2 * (L : ℝ)) / (L : ℝ))) := by ring
      rw [hb, ha, div_pow, sq]; ring
    linarith
  rw [hsplit] at hmul
  have hd12 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2) ≤ 12.3885 / 346 := by
    have he : Real.exp (1 / ((1 : ℝ) / 2)) ≤ 2 * (120000 : ℝ) := by
      have h1 : Real.exp (1 / ((1 : ℝ) / 2)) ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (1 : ℝ) / 2) (L0 := 120000) (by norm_num)
      (by norm_num) hL_ge he
    have hsq : (346 : ℝ) ≤ (120000 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((1 : ℝ) / 2) := hd
      _ ≤ 12.3885 / (120000 : ℝ) ^ ((1 : ℝ) / 2) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 346 := by gcongr
  have hd23 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((2 : ℝ) / 3) ≤ 12.3885 / 2432 := by
    have he : Real.exp (1 / ((2 : ℝ) / 3)) ≤ 2 * (120000 : ℝ) := by
      have h1 : Real.exp (1 / ((2 : ℝ) / 3)) ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (2 : ℝ) / 3) (L0 := 120000) (by norm_num)
      (by norm_num) hL_ge he
    have h23 : (2432 : ℝ) ≤ (120000 : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : (2432 : ℝ) ^ 3 ≤ (120000 : ℝ) ^ 2 := by norm_num
      calc (2432 : ℝ) = ((2432 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((120000 : ℝ) ^ (2 : ℝ)) ^ (3 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = (120000 : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((2 : ℝ) / 3) := hd
      _ ≤ 12.3885 / (120000 : ℝ) ^ ((2 : ℝ) / 3) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 2432 := by gcongr
  have hd38 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8) ≤ 12.3885 / 80 := by
    have he : Real.exp (1 / ((3 : ℝ) / 8)) ≤ 2 * (120000 : ℝ) := by
      have h1 : Real.exp (1 / ((3 : ℝ) / 8)) ≤ Real.exp ((3 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((3 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 3 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (3 : ℝ) / 8) (L0 := 120000) (by norm_num)
      (by norm_num) hL_ge he
    have h80 : (80 : ℝ) ≤ (120000 : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (80 : ℝ) ^ 8 ≤ (120000 : ℝ) ^ 3 := by norm_num
      calc (80 : ℝ) = ((80 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((120000 : ℝ) ^ (3 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = (120000 : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((3 : ℝ) / 8) := hd
      _ ≤ 12.3885 / (120000 : ℝ) ^ ((3 : ℝ) / 8) := by gcongr; exact hl240.2
      _ ≤ 12.3885 / 80 := by gcongr
  have hd38_sq : (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 ≤ (12.3885 / 80) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hlog2L_nn (by positivity)) hd38 2
  linarith

theorem analytic_Ppow3_lt {L : ℕ} (hL : 120000 ≤ L) :
    ∑ a ∈ (Icc 2 (L - 1)).filter (fun a => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e),
      ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog2m_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (L - 1)))
  set S : Finset ℕ := (Icc 2 (L - 1)).filter (fun a : ℕ => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)
  set S1 : Finset ℕ := S.filter (fun a : ℕ => a ≤ 1000)
  set S2 : Finset ℕ := S.filter (fun a : ℕ => 1000 < a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4))
  set S3 : Finset ℕ := S.filter (fun a : ℕ => (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ))
  have hL34_ge : (6400 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (6400 : ℝ) ^ 4 ≤ (L : ℝ) ^ 3 := by
      have : (120000 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL_ge 3
      linarith [show (6400 : ℝ) ^ 4 ≤ (120000 : ℝ) ^ 3 by norm_num]
    calc (6400 : ℝ) = ((6400 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((L : ℝ) ^ (3 : ℝ)) ^ (4 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
      _ = (L : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
  have hpart : S = S1 ∪ S2 ∪ S3 := by
    ext a; simp only [S1, S2, S3, mem_union, mem_filter]
    constructor
    · intro ha
      by_cases h1 : a ≤ 1000
      · exact Or.inl (Or.inl ⟨ha, h1⟩)
      · by_cases h2 : (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4)
        · exact Or.inl (Or.inr ⟨ha, by omega, h2⟩)
        · push Not at h2; exact Or.inr ⟨ha, h2⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [S1, S2, mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h1000⟩ | ⟨_, _, hle⟩
    · have : (a : ℝ) ≤ 1000 := by exact_mod_cast h1000
      linarith
    · linarith
  have hZ1 := Ppow3_Z1 hL
  have hZ2 := Ppow3_Z2 hL
  have hZ3 := Ppow3_Z3 hL
  have hlhs_norm : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830 := by
    rw [hpart, sum_union hd123, sum_union hd12, add_mul, add_mul]
    linarith only [hZ1, hZ2, hZ3]
  have hrhs := analytic_rhs_norm_ge hL
  have hlt_real : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) <
      (((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card : ℝ) := by
    have h1 : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) <
        0.830 * (L : ℝ) / Real.log (2 * ((L - 1 : ℕ) : ℝ)) := by
      rw [lt_div_iff₀ hlog2m_pos]
      have := (mul_lt_mul_iff_of_pos_right hL_pos).mpr hlhs_norm
      have hEq : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
          (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) * (L : ℝ) =
          (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
          Real.log (2 * ((L - 1 : ℕ) : ℝ)) := by rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne']
      linarith
    linarith
  exact_mod_cast hlt_real
end

/-! ### Analytic Theorem 3: `P_multi` for `L ≥ 120000` -/

def listPm3600 : List ℕ :=
  [36, 72, 100, 108,
   144, 196, 200, 216, 225,
   288, 324, 392, 400, 432, 441, 484, 500,
   576, 648, 675, 676, 784, 800, 864, 900, 968, 972, 1000,
   1089, 1125, 1152, 1156, 1225, 1296, 1323, 1352, 1372, 1444, 1521, 1568, 1600, 1728, 1764, 1800, 1936, 1944, 2000,
   2025, 2116, 2304, 2312, 2500, 2592, 2601, 2700, 2704, 2744, 2888, 2916, 3025, 3087, 3136, 3200, 3249, 3267, 3364, 3375, 3456, 3528, 3600]

/-- Reusable Zone 1 bound for `P_multi ∩ [1, 3600]` evaluated at threshold `L0 ∈ {120000, 250000}`. -/
private lemma zone1_Pmulti_bound {L0 L : ℕ} {r1 r2 r3 r4 r5 r6 cap : ℝ}
    (hL0 : 120000 ≤ L0) (hL : L0 ≤ L)
    (hr1 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - 4.6822) ≤ r1)
    (hr2 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - 5.5215) ≤ r2)
    (hr3 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - 6.2384) ≤ r3)
    (hr4 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - 6.9078) ≤ r4)
    (hr5 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - 7.6010) ≤ r5)
    (hr6 : Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - 8.1887) ≤ r6)
    (hl0 : (11.6952 : ℝ) ≤ Real.log (L0 : ℝ))
    (hcap :
      1.1775 * ((60925927 : ℝ) / 10 ^ 9) * r1 + 4 * (1 + 7 * r1) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) +
      (1.1775 * ((26120561 : ℝ) / 10 ^ 9) * r2 + 5 * (1 + 7 * r2) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) +
      (1.1775 * ((20258169 : ℝ) / 10 ^ 9) * r3 + 8 * (1 + 7 * r3) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) +
      (1.3863 * ((14095990 : ℝ) / 10 ^ 9) * r4 + 11 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) +
      (1.3863 * ((13197396 : ℝ) / 10 ^ 9) * r5 + 19 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) +
      (1.3863 * ((8140983 : ℝ) / 10 ^ 9) * r6 + 23 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ))) ≤ cap)
    (S1 : Finset ℕ)
    (hS1_sub : ∀ a ∈ S1, a ∈ listPm3600) :
    (∑ a ∈ S1, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ cap := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog2m_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (L - 1)))
  have hnorm_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ) := by positivity
  let L1 : List ℕ := [36, 72, 100, 108]
  let L2 : List ℕ := [144, 196, 200, 216, 225]
  let L3 : List ℕ := [288, 324, 392, 400, 432, 441, 484, 500]
  let L4 : List ℕ := [576, 648, 675, 676, 784, 800, 864, 900, 968, 972, 1000]
  let L5 : List ℕ := [1089, 1125, 1152, 1156, 1225, 1296, 1323, 1352, 1372, 1444, 1521, 1568, 1600, 1728, 1764, 1800, 1936, 1944, 2000]
  let L6 : List ℕ := [2025, 2116, 2304, 2312, 2500, 2592, 2601, 2700, 2704, 2744, 2888, 2916, 3025, 3087, 3136, 3200, 3249, 3267, 3364, 3375, 3456, 3528, 3600]
  let B1 := L1.toFinset; let B2 := L2.toFinset; let B3 := L3.toFinset
  let B4 := L4.toFinset; let B5 := L5.toFinset; let B6 := L6.toFinset
  have hsub : S1 ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
    intro a ha
    have hmem : a ∈ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 := hS1_sub a ha
    have hcat : ∀ x ∈ (L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6), x ∈ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
      intro x hx
      simp only [List.mem_append, mem_union, B1, B2, B3, B4, B5, B6, List.mem_toFinset] at hx ⊢
      tauto
    exact hcat a hmem
  let fcnt (a : ℕ) : ℝ := (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)
  have hle_union : ∑ a ∈ S1, fcnt a ≤
      (∑ a ∈ B1, fcnt a) + (∑ a ∈ B2, fcnt a) + (∑ a ∈ B3, fcnt a) + (∑ a ∈ B4, fcnt a) +
      (∑ a ∈ B5, fcnt a) + (∑ a ∈ B6, fcnt a) := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fcnt) hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hun : ∀ X Y : Finset ℕ, ∑ a ∈ X ∪ Y, fcnt a ≤ (∑ a ∈ X, fcnt a) + (∑ a ∈ Y, fcnt a) := fun X Y => by
      rw [← sum_union_inter]
      linarith [show (0 : ℝ) ≤ ∑ a ∈ X ∩ Y, fcnt a from sum_nonneg fun _ _ => Nat.cast_nonneg _]
    linarith [hun (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6, hun (B1 ∪ B2 ∪ B3 ∪ B4) B5,
      hun (B1 ∪ B2 ∪ B3) B4, hun (B1 ∪ B2) B3, hun B1 B2]
  have hmul_u := mul_le_mul_of_nonneg_right hle_union hnorm_pos.le
  have hl2u := Real.log_two_lt_d9; have hl3u := Real.log_three_lt_d9; have hl5u := Real.log_five_lt_d9
  have hl4u := log_four_bounds.2
  have hB1 := bucket_Ehi_bound (L0 := L0) (amax := 108) (c := 4.6822) (r0 := r1)
    hL0 hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (108 : ℝ) = 2 ^ 2 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith)
    (by linarith) hr1 B1 (by intro a ha; have := (by decide : L1.all (fun x => decide (1 ≤ x && x ≤ 108)) = true); have := List.all_eq_true.mp this a (List.mem_toFinset.mp ha); simpa using this)
  have hB2 := bucket_Ehi_bound (L0 := L0) (amax := 250) (c := 5.5215) (r0 := r2)
    hL0 hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (250 : ℝ) = 2 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; linarith)
    (by linarith) hr2 B2 (by intro a ha; have := (by decide : L2.all (fun x => decide (1 ≤ x && x ≤ 250)) = true); have := List.all_eq_true.mp this a (List.mem_toFinset.mp ha); simpa using this)
  have hB3 := bucket_Ehi_bound (L0 := L0) (amax := 512) (c := 6.2384) (r0 := r3)
    hL0 hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; push_cast; linarith)
    (by linarith) hr3 B3 (by intro a ha; have := (by decide : L3.all (fun x => decide (1 ≤ x && x ≤ 512)) = true); have := List.all_eq_true.mp this a (List.mem_toFinset.mp ha); simpa using this)
  have hB4 := bucket_log4_bound (L0 := L0) (amax := 1000) (c := 6.9078) (r0 := r4)
    hL0 hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith)
    (by linarith) hr4 B4 (by intro a ha; have := (by decide : L4.all (fun x => decide (1 ≤ x && x ≤ 1000)) = true); have := List.all_eq_true.mp this a (List.mem_toFinset.mp ha); simpa using this)
  have hB5 := bucket_log4_bound (L0 := L0) (amax := 2000) (c := 7.6010) (r0 := r5)
    hL0 hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith)
    (by linarith) hr5 B5 (by intro a ha; have := (by decide : L5.all (fun x => decide (1 ≤ x && x ≤ 2000)) = true); have := List.all_eq_true.mp this a (List.mem_toFinset.mp ha); simpa using this)
  have hB6 := bucket_log4_bound (L0 := L0) (amax := 3600) (c := 8.1887) (r0 := r6)
    hL0 hL (by omega) (by omega) (by norm_num)
    (by push_cast; rw [show (3600 : ℝ) = 2 ^ 4 * 3 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; linarith)
    (by linarith) hr6 B6 (by intro a ha; have := (by decide : L6.all (fun x => decide (1 ≤ x && x ≤ 3600)) = true); have := List.all_eq_true.mp this a (List.mem_toFinset.mp ha); simpa using this)
  have hs1 : ∑ a ∈ B1, (1 : ℝ) / (a : ℝ) ≤ (60925927 : ℝ) / 10 ^ 9 :=
    sum_inv_le_of_scaled (L := L1) (fun a ha => List.mem_toFinset.mp ha)
      (fun a ha => by have := List.all_eq_true.mp (by decide : L1.all (fun x => decide (0 < x)) = true) a (List.mem_toFinset.mp ha); simpa using this) (by decide)
  have hs2 : ∑ a ∈ B2, (1 : ℝ) / (a : ℝ) ≤ (26120561 : ℝ) / 10 ^ 9 :=
    sum_inv_le_of_scaled (L := L2) (fun a ha => List.mem_toFinset.mp ha)
      (fun a ha => by have := List.all_eq_true.mp (by decide : L2.all (fun x => decide (0 < x)) = true) a (List.mem_toFinset.mp ha); simpa using this) (by decide)
  have hs3 : ∑ a ∈ B3, (1 : ℝ) / (a : ℝ) ≤ (20258169 : ℝ) / 10 ^ 9 :=
    sum_inv_le_of_scaled (L := L3) (fun a ha => List.mem_toFinset.mp ha)
      (fun a ha => by have := List.all_eq_true.mp (by decide : L3.all (fun x => decide (0 < x)) = true) a (List.mem_toFinset.mp ha); simpa using this) (by decide)
  have hs4 : ∑ a ∈ B4, (1 : ℝ) / (a : ℝ) ≤ (14095990 : ℝ) / 10 ^ 9 :=
    sum_inv_le_of_scaled (L := L4) (fun a ha => List.mem_toFinset.mp ha)
      (fun a ha => by have := List.all_eq_true.mp (by decide : L4.all (fun x => decide (0 < x)) = true) a (List.mem_toFinset.mp ha); simpa using this) (by decide)
  have hs5 : ∑ a ∈ B5, (1 : ℝ) / (a : ℝ) ≤ (13197396 : ℝ) / 10 ^ 9 :=
    sum_inv_le_of_scaled (L := L5) (fun a ha => List.mem_toFinset.mp ha)
      (fun a ha => by have := List.all_eq_true.mp (by decide : L5.all (fun x => decide (0 < x)) = true) a (List.mem_toFinset.mp ha); simpa using this) (by decide)
  have hs6 : ∑ a ∈ B6, (1 : ℝ) / (a : ℝ) ≤ (8140983 : ℝ) / 10 ^ 9 :=
    sum_inv_le_of_scaled (L := L6) (fun a ha => List.mem_toFinset.mp ha)
      (fun a ha => by have := List.all_eq_true.mp (by decide : L6.all (fun x => decide (0 < x)) = true) a (List.mem_toFinset.mp ha); simpa using this) (by decide)
  have hc1 : B1.card ≤ 4 := (List.toFinset_card_le L1).trans (by decide)
  have hc2 : B2.card ≤ 5 := (List.toFinset_card_le L2).trans (by decide)
  have hc3 : B3.card ≤ 8 := (List.toFinset_card_le L3).trans (by decide)
  have hc4 : B4.card ≤ 11 := (List.toFinset_card_le L4).trans (by decide)
  have hc5 : B5.card ≤ 19 := (List.toFinset_card_le L5).trans (by decide)
  have hc6 : B6.card ≤ 23 := (List.toFinset_card_le L6).trans (by decide)
  have hlog2L0_nn : 0 ≤ Real.log (2 * (L0 : ℝ)) / (L0 : ℝ) := by
    have : (120000 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
    have : 0 ≤ Real.log (2 * (L0 : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hr_nn : ∀ r c : ℝ, c < Real.log (L0 : ℝ) → Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - c) ≤ r → 0 ≤ r := by
    intro r c hc hr
    have : (120000 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
    have h1 : 0 ≤ Real.log (2 * (L0 : ℝ)) / (Real.log (L0 : ℝ) - c) := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  have hr1_nn := hr_nn r1 4.6822 (by linarith) hr1
  have hr2_nn := hr_nn r2 5.5215 (by linarith) hr2
  have hr3_nn := hr_nn r3 6.2384 (by linarith) hr3
  have hr4_nn := hr_nn r4 6.9078 (by linarith) hr4
  have hr5_nn := hr_nn r5 7.6010 (by linarith) hr5
  have hr6_nn := hr_nn r6 8.1887 (by linarith) hr6
  have hB1' : (∑ a ∈ B1, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.1775 * ((60925927 : ℝ) / 10 ^ 9) * r1 + 4 * (1 + 7 * r1) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    have h1 : 1.1775 * (∑ a ∈ B1, (1 : ℝ) / (a : ℝ)) * r1 ≤ 1.1775 * ((60925927 : ℝ) / 10 ^ 9) * r1 := by gcongr
    have h2 : (B1.card : ℝ) * (1 + 7 * r1) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) ≤
        4 * (1 + 7 * r1) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
      have : (B1.card : ℝ) ≤ 4 := by exact_mod_cast hc1
      gcongr
    change (∑ a ∈ B1, fcnt a) * _ ≤ _ at hB1; linarith only [hB1, h1, h2]
  have hB2' : (∑ a ∈ B2, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.1775 * ((26120561 : ℝ) / 10 ^ 9) * r2 + 5 * (1 + 7 * r2) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    have h1 : 1.1775 * (∑ a ∈ B2, (1 : ℝ) / (a : ℝ)) * r2 ≤ 1.1775 * ((26120561 : ℝ) / 10 ^ 9) * r2 := by gcongr
    have h2 : (B2.card : ℝ) * (1 + 7 * r2) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) ≤
        5 * (1 + 7 * r2) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
      have : (B2.card : ℝ) ≤ 5 := by exact_mod_cast hc2
      gcongr
    change (∑ a ∈ B2, fcnt a) * _ ≤ _ at hB2; linarith only [hB2, h1, h2]
  have hB3' : (∑ a ∈ B3, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.1775 * ((20258169 : ℝ) / 10 ^ 9) * r3 + 8 * (1 + 7 * r3) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    have h1 : 1.1775 * (∑ a ∈ B3, (1 : ℝ) / (a : ℝ)) * r3 ≤ 1.1775 * ((20258169 : ℝ) / 10 ^ 9) * r3 := by gcongr
    have h2 : (B3.card : ℝ) * (1 + 7 * r3) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) ≤
        8 * (1 + 7 * r3) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
      have : (B3.card : ℝ) ≤ 8 := by exact_mod_cast hc3
      gcongr
    change (∑ a ∈ B3, fcnt a) * _ ≤ _ at hB3; linarith only [hB3, h1, h2]
  have hB4' : (∑ a ∈ B4, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.3863 * ((14095990 : ℝ) / 10 ^ 9) * r4 + 11 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    have h1 : Real.log 4 * (∑ a ∈ B4, (1 : ℝ) / (a : ℝ)) * r4 ≤ 1.3863 * ((14095990 : ℝ) / 10 ^ 9) * r4 := by
      have : Real.log 4 * (∑ a ∈ B4, (1 : ℝ) / (a : ℝ)) ≤ 1.3863 * ((14095990 : ℝ) / 10 ^ 9) :=
        mul_le_mul hl4u hs4 (sum_nonneg fun _ _ => by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right this hr4_nn
    have h2 : (B4.card : ℝ) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) ≤ 11 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc4) hlog2L0_nn
    change (∑ a ∈ B4, fcnt a) * _ ≤ _ at hB4; linarith only [hB4, h1, h2]
  have hB5' : (∑ a ∈ B5, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.3863 * ((13197396 : ℝ) / 10 ^ 9) * r5 + 19 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    have h1 : Real.log 4 * (∑ a ∈ B5, (1 : ℝ) / (a : ℝ)) * r5 ≤ 1.3863 * ((13197396 : ℝ) / 10 ^ 9) * r5 := by
      have : Real.log 4 * (∑ a ∈ B5, (1 : ℝ) / (a : ℝ)) ≤ 1.3863 * ((13197396 : ℝ) / 10 ^ 9) :=
        mul_le_mul hl4u hs5 (sum_nonneg fun _ _ => by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right this hr5_nn
    have h2 : (B5.card : ℝ) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) ≤ 19 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc5) hlog2L0_nn
    change (∑ a ∈ B5, fcnt a) * _ ≤ _ at hB5; linarith only [hB5, h1, h2]
  have hB6' : (∑ a ∈ B6, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      1.3863 * ((8140983 : ℝ) / 10 ^ 9) * r6 + 23 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) := by
    have h1 : Real.log 4 * (∑ a ∈ B6, (1 : ℝ) / (a : ℝ)) * r6 ≤ 1.3863 * ((8140983 : ℝ) / 10 ^ 9) * r6 := by
      have : Real.log 4 * (∑ a ∈ B6, (1 : ℝ) / (a : ℝ)) ≤ 1.3863 * ((8140983 : ℝ) / 10 ^ 9) :=
        mul_le_mul hl4u hs6 (sum_nonneg fun _ _ => by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right this hr6_nn
    have h2 : (B6.card : ℝ) * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) ≤ 23 * (Real.log (2 * (L0 : ℝ)) / (L0 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc6) hlog2L0_nn
    change (∑ a ∈ B6, fcnt a) * _ ≤ _ at hB6; linarith only [hB6, h1, h2]
  change (∑ a ∈ S1, fcnt a) * (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ cap
  linarith only [hmul_u, hB1', hB2', hB3', hB4', hB5', hB6', hcap]

private lemma Pmulti_norm_caseA {L : ℕ} (hL : 120000 ≤ L) (hL250 : L < 250000)
    (hpm3600 : ∀ a : ℕ, 0 < a → a ≤ 3600 → (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) →
      2 ≤ a.primeFactors.card → a ∈ listPm3600)
    (hpmMid : ∀ S2 : Finset ℕ, (∀ a ∈ S2, 3600 < a ∧ a ≤ 12000 ∧
        (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card) →
      S2.card ≤ 78 ∧ ∑ a ∈ S2, (1 : ℝ) / (a : ℝ) ≤ 0.0116) :
    (∑ a ∈ (Icc 2 (L - 1)).filter
        (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge : (120000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  set S : Finset ℕ := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  have hl120 := log_120000_bounds; have hl240 := log_240000_bounds
  have hl2u := Real.log_two_lt_d9; have hl3u := Real.log_three_lt_d9; have hl5u := Real.log_five_lt_d9
  have hl4u := log_four_bounds.2
  set S1 : Finset ℕ := S.filter (fun a : ℕ => a ≤ 3600)
  set S2 : Finset ℕ := S.filter (fun a : ℕ => 3600 < a ∧ a ≤ 12000)
  set S3 : Finset ℕ := S.filter (fun a : ℕ => 12000 < a)
  have hpart : S = S1 ∪ S2 ∪ S3 := by
    ext a; simp only [S1, S2, S3, mem_union, mem_filter]
    constructor
    · intro ha
      by_cases h1 : a ≤ 3600
      · exact Or.inl (Or.inl ⟨ha, h1⟩)
      · by_cases h2 : a ≤ 12000
        · exact Or.inl (Or.inr ⟨ha, by omega, h2⟩)
        · exact Or.inr ⟨ha, by omega⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [S1, S2, mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2; omega
  have hlog240_div : Real.log (2 * (120000 : ℝ)) / (120000 : ℝ) ≤ 12.3885 / 120000 := by
    have : (2 : ℝ) * 120000 = 240000 := by norm_num
    rw [this]; gcongr; exact hl240.2
  have hZ1 : (∑ a ∈ S1, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.422 := by
    refine zone1_Pmulti_bound (L0 := 120000) (r1 := 1.7666) (r2 := 2.0067) (r3 := 2.2703)
      (r4 := 2.5878) (r5 := 3.0259) (r6 := 3.5331) (cap := 0.422) le_rfl hL
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; exact hl120.1) (by push_cast; linarith only [hlog240_div]) S1
      (fun a ha => by
        simp only [S1, S, mem_filter, mem_Icc] at ha
        exact hpm3600 a (by omega) ha.2 ha.1.2.1 ha.1.2.2)
  have hZ2 : (∑ a ∈ S2, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.096 := by
    have hBmid := bucket_log4_bound (L0 := 120000) (amax := 12000) (c := 9.3927) (r0 := 5.3805)
      le_rfl hL (by omega) (by omega) (by norm_num)
      (by push_cast; rw [show (12000 : ℝ) = 2 ^ 5 * 3 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; linarith)
      (by push_cast; linarith)
      (by push_cast; rw [show (2 : ℝ) * 120000 = 240000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      S2 (fun a ha => by simp only [S2, S, mem_filter, mem_Icc] at ha; exact ⟨by omega, ha.2.2⟩)
    have hS2_mid := hpmMid S2 (fun a ha => by
      simp only [S2, S, mem_filter, mem_Icc] at ha
      exact ⟨ha.2.1, ha.2.2, ha.1.2.1, ha.1.2.2⟩)
    have hcard_le : (S2.card : ℝ) ≤ 78 := by exact_mod_cast hS2_mid.1
    have hsum_le : ∑ a ∈ S2, (1 : ℝ) / (a : ℝ) ≤ 0.0116 := hS2_mid.2
    have h1 : Real.log 4 * (∑ a ∈ S2, (1 : ℝ) / (a : ℝ)) * 5.3805 ≤ 1.3863 * 0.0116 * 5.3805 := by
      have : Real.log 4 * (∑ a ∈ S2, (1 : ℝ) / (a : ℝ)) ≤ 1.3863 * 0.0116 :=
        mul_le_mul hl4u hsum_le (sum_nonneg fun _ _ => by positivity) (by norm_num)
      linarith only [this]
    have h2 : (S2.card : ℝ) * (Real.log (2 * ((120000 : ℕ) : ℝ)) / ((120000 : ℕ) : ℝ)) ≤ 78 * (12.3885 / 120000) := by
      push_cast
      have hnn : 0 ≤ Real.log (2 * (120000 : ℝ)) / 120000 := by
        rw [show (2 : ℝ) * 120000 = 240000 by norm_num]; linarith [hl240.1]
      exact mul_le_mul hcard_le hlog240_div hnn (by norm_num)
    linarith only [hBmid, h1, h2]
  have hZ3 : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.240 := by
    have hQub : 2 * (L : ℝ) / (12000 : ℝ) + 2 ≤ 44 := by
      have : (L : ℝ) ≤ 250000 := by exact_mod_cast hL250.le
      linarith
    have hz := zone3_powerful_bound (X := 12000) (Qub := 44) hL (by norm_num) hQub S3
      (fun a ha => by
        simp only [S3, S, mem_filter, mem_Icc] at ha
        exact ⟨by omega, ⟨by omega, ha.1.2.1⟩, by exact_mod_cast ha.2⟩)
    have hsq44 : Real.sqrt 44 ≤ 6.64 := by rw [Real.sqrt_le_iff]; norm_num
    have h44_23 : (44 : ℝ) ^ ((2 : ℝ) / 3) ≤ 12.5 := by
      have h1 : (44 : ℝ) ^ 2 ≤ (12.5 : ℝ) ^ 3 := by norm_num
      calc (44 : ℝ) ^ ((2 : ℝ) / 3) = ((44 : ℝ) ^ (2 : ℝ)) ^ (3 : ℝ)⁻¹ := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((12.5 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = 12.5 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have h2cb : (2 : ℝ) ^ (3 : ℝ)⁻¹ ≤ 1.26 := by
      calc (2 : ℝ) ^ (3 : ℝ)⁻¹ ≤ ((1.26 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by gcongr; norm_num
        _ = 1.26 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have h2Lcb : (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ ≤ 1.26 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by norm_num) hL_pos.le, show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num]
      gcongr
    have hraw : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
        5.10 * Real.sqrt (L : ℝ) + 9.20 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : 1.01 * Real.sqrt (L : ℝ) * (1.286 + (2 / 3 : ℝ) * (Real.sqrt 44 - 1)) ≤ 5.10 * Real.sqrt (L : ℝ) := by
        have : 1.01 * (1.286 + (2 / 3 : ℝ) * (Real.sqrt 44 - 1)) ≤ 5.10 := by linarith only [hsq44]
        have := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg (L : ℝ))
        linarith only [this]
      have h2 : (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * (1.488 + (1 / 2 : ℝ) * ((44 : ℝ) ^ ((2 : ℝ) / 3) - 1)) ≤
          9.20 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        have ha : 1.488 + (1 / 2 : ℝ) * ((44 : ℝ) ^ ((2 : ℝ) / 3) - 1) ≤ 7.24 := by linarith only [h44_23]
        have hnn : 0 ≤ 1.488 + (1 / 2 : ℝ) * ((44 : ℝ) ^ ((2 : ℝ) / 3) - 1) := by
          have : (1 : ℝ) ≤ (44 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
          linarith
        have hb : (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * (1.488 + (1 / 2 : ℝ) * ((44 : ℝ) ^ ((2 : ℝ) / 3) - 1)) ≤
            (1.26 * (L : ℝ) ^ ((1 : ℝ) / 3)) * 7.24 :=
          mul_le_mul h2Lcb ha hnn (by positivity)
        have hc : (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hL_pos.le _
        linarith only [hb, hc]
      linarith only [hz, h1, h2]
    have hmul : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
        (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
        (5.10 * Real.sqrt (L : ℝ) + 9.20 * (L : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
      apply mul_le_mul hraw (by gcongr)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))) hL_pos.le)
        (by positivity)
    have hsplit : (5.10 * Real.sqrt (L : ℝ) + 9.20 * (L : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        5.10 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2)) +
        9.20 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hp1 : Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 2) = (L : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
      have hp2 : (L : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ ((2 : ℝ) / 3) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have ht1 : Real.sqrt (L : ℝ) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
          Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_div_eq_div_of_mul (Real.sqrt_pos.mpr hL_pos).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp1
      have ht2 : (L : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
          Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((2 : ℝ) / 3) :=
        mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp2
      linarith
    rw [hsplit] at hmul
    have hd12 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2) ≤ 12.3885 / 346 := by
      have he : Real.exp (1 / ((1 : ℝ) / 2)) ≤ 2 * (120000 : ℝ) := by
        have h1 : Real.exp (1 / ((1 : ℝ) / 2)) ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
        norm_num at h2 ⊢; linarith
      have hd := log_two_mul_div_rpow_le (δ := (1 : ℝ) / 2) (L0 := 120000) (L := (L : ℝ)) (by norm_num)
        (by norm_num) hL_ge he
      have hsq : (346 : ℝ) ≤ (120000 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have : (2 : ℝ) * 120000 = 240000 := by norm_num
      rw [this] at hd
      calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((1 : ℝ) / 2) := hd
        _ ≤ 12.3885 / (120000 : ℝ) ^ ((1 : ℝ) / 2) := by gcongr; exact hl240.2
        _ ≤ 12.3885 / 346 := by gcongr
    have hd23 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((2 : ℝ) / 3) ≤ 12.3885 / 2432 := by
      have he : Real.exp (1 / ((2 : ℝ) / 3)) ≤ 2 * (120000 : ℝ) := by
        have h1 : Real.exp (1 / ((2 : ℝ) / 3)) ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
        norm_num at h2 ⊢; linarith
      have hd := log_two_mul_div_rpow_le (δ := (2 : ℝ) / 3) (L0 := 120000) (L := (L : ℝ)) (by norm_num)
        (by norm_num) hL_ge he
      have h23 : (2432 : ℝ) ≤ (120000 : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : (2432 : ℝ) ^ 3 ≤ (120000 : ℝ) ^ 2 := by norm_num
        calc (2432 : ℝ) = ((2432 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ ((120000 : ℝ) ^ (2 : ℝ)) ^ (3 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
          _ = (120000 : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have : (2 : ℝ) * 120000 = 240000 := by norm_num
      rw [this] at hd
      calc _ ≤ Real.log 240000 / (120000 : ℝ) ^ ((2 : ℝ) / 3) := hd
        _ ≤ 12.3885 / (120000 : ℝ) ^ ((2 : ℝ) / 3) := by gcongr; exact hl240.2
        _ ≤ 12.3885 / 2432 := by gcongr
    linarith only [hmul, hd12, hd23]
  change (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
    (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830
  rw [hpart, sum_union hd123, sum_union hd12, add_mul, add_mul]
  linarith only [hZ1, hZ2, hZ3]

private lemma Pmulti_caseB_Z2 {L : ℕ} (hL250 : 250000 ≤ L) :
    (∑ a ∈ ((Icc 2 (L - 1)).filter
        (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)).filter
        (fun a : ℕ => 3600 < a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4)),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.237 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hl250 := log_250000_bounds; have hl500 := log_500000_bounds
  have hl4u := log_four_bounds.2
  set S : Finset ℕ := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  set S2 : Finset ℕ := S.filter (fun a : ℕ => 3600 < a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4))
  have hS2_bd : ∀ a ∈ S2, 1 ≤ a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := fun a ha => by
    simp only [S2, S, mem_filter, mem_Icc] at ha; exact ⟨by omega, ha.2.2⟩
  have hSsum : ∑ a ∈ S2, (1 : ℝ) / (a : ℝ) ≤ 0.0374 := by
    have hsub2 : S2 ⊆ (Ioc 3600 L).filter IsPowerful := by
      intro a ha; simp only [S2, S, mem_filter, mem_Icc, mem_Ioc] at ha ⊢
      exact ⟨⟨ha.2.1, by omega⟩, ⟨by omega, ha.1.2.1⟩⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)).trans (sum_inv_powerful_tail_3600 L)
  have hCcnt : (S2.card : ℝ) ≤ 3 * (L : ℝ) ^ ((3 : ℝ) / 8) := by
    have hsub_pow : S2 ⊆ (Icc 1 ⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊).filter IsPowerful := by
      intro a ha; simp only [S2, S, mem_filter, mem_Icc] at ha ⊢
      exact ⟨⟨by omega, Nat.le_floor ha.2.2⟩, ⟨by omega, ha.1.2.1⟩⟩
    have h1 : (S2.card : ℝ) ≤ (((Icc 1 ⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊).filter IsPowerful).card : ℝ) := by
      exact_mod_cast card_le_card hsub_pow
    have h2 := card_powerful_Icc_le ⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊
    have hfl : Real.sqrt (⌊(L : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) ≤ Real.sqrt ((L : ℝ) ^ ((3 : ℝ) / 4)) :=
      Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    have hsq : Real.sqrt ((L : ℝ) ^ ((3 : ℝ) / 4)) = (L : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    linarith only [h1, h2, hfl, hsq]
  have hz2 := zone2_log4_bound (L0 := 250000) (Ssum := 0.0374) (Ccnt := 3)
    (by omega) hL250 S2 hS2_bd hSsum hCcnt (by norm_num)
  have hrat : Real.log (2 * (250000 : ℝ)) / Real.log 250000 ≤ 13.1225 / 12.4292 := by
    have : (2 : ℝ) * 250000 = 500000 := by norm_num
    rw [this]
    calc Real.log 500000 / Real.log 250000 ≤ 13.1225 / Real.log 250000 := by gcongr; exact hl500.2
      _ ≤ 13.1225 / 12.4292 := by gcongr; exact hl250.1
  have h58 : (2364 : ℝ) ≤ (250000 : ℝ) ^ ((5 : ℝ) / 8) := by
    have h1 : (2364 : ℝ) ^ 8 ≤ (250000 : ℝ) ^ 5 := by norm_num
    calc (2364 : ℝ) = ((2364 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((250000 : ℝ) ^ (5 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
      _ = (250000 : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hdec58 : Real.log (2 * (250000 : ℝ)) / (250000 : ℝ) ^ ((5 : ℝ) / 8) ≤ 13.1225 / 2364 := by
    have : (2 : ℝ) * 250000 = 500000 := by norm_num
    rw [this]
    calc Real.log 500000 / (250000 : ℝ) ^ ((5 : ℝ) / 8) ≤ 13.1225 / (250000 : ℝ) ^ ((5 : ℝ) / 8) := by gcongr; exact hl500.2
      _ ≤ 13.1225 / 2364 := by gcongr
  have h1 : 4 * Real.log 4 * (0.0374 : ℝ) * (Real.log (2 * ((250000 : ℕ) : ℝ)) / Real.log ((250000 : ℕ) : ℝ)) ≤
      4 * 1.3863 * 0.0374 * (13.1225 / 12.4292) := by
    push_cast
    have hrat_nn : 0 ≤ Real.log (2 * (250000 : ℝ)) / Real.log 250000 := by positivity
    exact mul_le_mul (by linarith [hl4u]) hrat hrat_nn (by norm_num)
  have h2 : 3 * (Real.log (2 * ((250000 : ℕ) : ℝ)) / ((250000 : ℕ) : ℝ) ^ ((5 : ℝ) / 8)) ≤ 3 * (13.1225 / 2364) := by
    push_cast; linarith only [hdec58]
  linarith only [hz2, h1, h2]

private lemma Pmulti_caseB_Z3 {L : ℕ} (hL250 : 250000 ≤ L) :
    (∑ a ∈ ((Icc 2 (L - 1)).filter
        (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)).filter
        (fun a : ℕ => (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ)),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.175 := by
  have hL : 120000 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL250_r : (250000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL250
  have hlog2m_le : Real.log (2 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (L : ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (L - 1)))
    have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 1 ≤ L)
    linarith
  have hl500 := log_500000_bounds
  set S : Finset ℕ := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  set S3 : Finset ℕ := S.filter (fun a : ℕ => (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ))
  have hL34_ge : (11000 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (11000 : ℝ) ^ 4 ≤ (L : ℝ) ^ 3 := by
      have : (250000 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL250_r 3
      linarith [show (11000 : ℝ) ^ 4 ≤ (250000 : ℝ) ^ 3 by norm_num]
    calc (11000 : ℝ) = ((11000 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((L : ℝ) ^ (3 : ℝ)) ^ (4 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
      _ = (L : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
  have hL14_ge : (22.36 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (22.36 : ℝ) ^ 4 ≤ (L : ℝ) := by linarith [show (22.36 : ℝ) ^ 4 ≤ 250000 by norm_num]
    calc (22.36 : ℝ) = ((22.36 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by rw [show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]; gcongr; simpa [Real.rpow_natCast] using h1
  have hL18_ge : (4.72 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 8) := by
    have hsq : Real.sqrt ((L : ℝ) ^ ((1 : ℝ) / 4)) = (L : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [← hsq, Real.le_sqrt (by norm_num) (by positivity)]
    linarith [show (4.72 : ℝ) ^ 2 ≤ 22.36 by norm_num]
  have hL16_ge : (7.93 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 : (7.93 : ℝ) ^ 6 ≤ (L : ℝ) := by linarith [show (7.93 : ℝ) ^ 6 ≤ 250000 by norm_num]
    calc (7.93 : ℝ) = ((7.93 : ℝ) ^ (6 : ℝ)) ^ (6 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 6) := by rw [show (1 : ℝ) / 6 = (6 : ℝ)⁻¹ by norm_num]; gcongr; simpa [Real.rpow_natCast] using h1
  have h2LQ : 2 * (L : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 4) = 2 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
    have : (L : ℝ) ^ ((1 : ℝ) / 4) * (L : ℝ) ^ ((3 : ℝ) / 4) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    field_simp [(Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 4)).ne']; linarith
  have hQub : 2 * (L : ℝ) / (L : ℝ) ^ ((3 : ℝ) / 4) + 2 ≤ 2.1 * (L : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [h2LQ]; linarith only [hL14_ge]
  have hz := zone3_powerful_bound (X := (L : ℝ) ^ ((3 : ℝ) / 4)) (Qub := 2.1 * (L : ℝ) ^ ((1 : ℝ) / 4))
    hL (by linarith) hQub S3
    (fun a ha => by
      simp only [S3, S, mem_filter, mem_Icc] at ha
      exact ⟨by omega, ⟨by omega, ha.1.2.1⟩, ha.2⟩)
  have hsq_q : Real.sqrt (2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) ≤ 1.45 * (L : ℝ) ^ ((1 : ℝ) / 8) := by
    have hsqL : Real.sqrt ((L : ℝ) ^ ((1 : ℝ) / 4)) = (L : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
    rw [Real.sqrt_mul (by norm_num), hsqL]
    have h1 : Real.sqrt 2.1 ≤ 1.45 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
  have h23_q : (2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) ≤ 1.64 * (L : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hL_pos.le,
      show (1 : ℝ) / 4 * (2 / 3) = 1 / 6 by norm_num]
    have h21 : (2.1 : ℝ) ^ ((2 : ℝ) / 3) ≤ 1.64 := by
      have h1 : (2.1 : ℝ) ^ 2 ≤ (1.64 : ℝ) ^ 3 := by norm_num
      calc (2.1 : ℝ) ^ ((2 : ℝ) / 3) = ((2.1 : ℝ) ^ (2 : ℝ)) ^ (3 : ℝ)⁻¹ := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((1.64 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = 1.64 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h21 (Real.rpow_nonneg hL_pos.le _)
  have h2cb : (2 : ℝ) ^ (3 : ℝ)⁻¹ ≤ 1.26 := by
    calc (2 : ℝ) ^ (3 : ℝ)⁻¹ ≤ ((1.26 : ℝ) ^ (3 : ℝ)) ^ (3 : ℝ)⁻¹ := by gcongr; norm_num
      _ = 1.26 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hraw : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) ≤
      1.111 * (L : ℝ) ^ ((5 : ℝ) / 8) + 1.20 * (L : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : 1.286 + (2 / 3 : ℝ) * (Real.sqrt (2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) - 1) ≤
        1.10 * (L : ℝ) ^ ((1 : ℝ) / 8) := by linarith only [hsq_q, hL18_ge]
    have h2 : 1.488 + (1 / 2 : ℝ) * ((2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) - 1) ≤
        0.95 * (L : ℝ) ^ ((1 : ℝ) / 6) := by linarith only [h23_q, hL16_ge]
    have hp1 : Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 8) = (L : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    have hp2 : (L : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6) = (L : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have ha : 1.01 * Real.sqrt (L : ℝ) * (1.286 + (2 / 3 : ℝ) * (Real.sqrt (2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) - 1)) ≤
        1.111 * (L : ℝ) ^ ((5 : ℝ) / 8) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1.01 * Real.sqrt (L : ℝ))
      calc _ ≤ 1.01 * Real.sqrt (L : ℝ) * (1.10 * (L : ℝ) ^ ((1 : ℝ) / 8)) := this
        _ = 1.111 * (Real.sqrt (L : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 8)) := by ring
        _ = 1.111 * (L : ℝ) ^ ((5 : ℝ) / 8) := by rw [hp1]
    have hb : (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ * (1.488 + (1 / 2 : ℝ) * ((2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) - 1)) ≤
        1.20 * (L : ℝ) ^ ((1 : ℝ) / 2) := by
      have h2L : (2 * (L : ℝ)) ^ (3 : ℝ)⁻¹ ≤ 1.26 * (L : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by norm_num) hL_pos.le, show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num]; gcongr
      have hnn : 0 ≤ 1.488 + (1 / 2 : ℝ) * ((2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) - 1) := by
        have : 1 ≤ (2.1 * (L : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hm := mul_le_mul h2L h2 hnn (by positivity)
      have hc : (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hL_pos.le _
      calc _ ≤ (1.26 * (L : ℝ) ^ ((1 : ℝ) / 3)) * (0.95 * (L : ℝ) ^ ((1 : ℝ) / 6)) := hm
        _ = 1.197 * ((L : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = 1.197 * (L : ℝ) ^ ((1 : ℝ) / 2) := by rw [hp2]
        _ ≤ 1.20 * (L : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hc]
    linarith only [hz, ha, hb]
  have hmul : (∑ a ∈ S3, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤
      (1.111 * (L : ℝ) ^ ((5 : ℝ) / 8) + 1.20 * (L : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) := by
    apply mul_le_mul hraw (by gcongr)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (L - 1)))) hL_pos.le)
      (by positivity)
  have hsplit : (1.111 * (L : ℝ) ^ ((5 : ℝ) / 8) + 1.20 * (L : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
      1.111 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8)) +
      1.20 * (Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hp1 : (L : ℝ) ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((3 : ℝ) / 8) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hp2 : (L : ℝ) ^ ((1 : ℝ) / 2) * (L : ℝ) ^ ((1 : ℝ) / 2) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have ht1 : (L : ℝ) ^ ((5 : ℝ) / 8) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8) :=
      mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp1
    have ht2 : (L : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (2 * (L : ℝ)) / (L : ℝ)) =
        Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_div_eq_div_of_mul (Real.rpow_pos_of_pos hL_pos _).ne' (Real.rpow_pos_of_pos hL_pos _).ne' hp2
    linarith
  rw [hsplit] at hmul
  have hd38 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((3 : ℝ) / 8) ≤ 13.1225 / 105 := by
    have he : Real.exp (1 / ((3 : ℝ) / 8)) ≤ 2 * (250000 : ℝ) := by
      have h1 : Real.exp (1 / ((3 : ℝ) / 8)) ≤ Real.exp ((3 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((3 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 3 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (3 : ℝ) / 8) (L0 := 250000) (L := (L : ℝ)) (by norm_num)
      (by norm_num) hL250_r he
    have h105 : (105 : ℝ) ≤ (250000 : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (105 : ℝ) ^ 8 ≤ (250000 : ℝ) ^ 3 := by norm_num
      calc (105 : ℝ) = ((105 : ℝ) ^ (8 : ℝ)) ^ (8 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((250000 : ℝ) ^ (3 : ℝ)) ^ (8 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
        _ = (250000 : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have : (2 : ℝ) * 250000 = 500000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 500000 / (250000 : ℝ) ^ ((3 : ℝ) / 8) := hd
      _ ≤ 13.1225 / (250000 : ℝ) ^ ((3 : ℝ) / 8) := by gcongr; exact hl500.2
      _ ≤ 13.1225 / 105 := by gcongr
  have hd12 : Real.log (2 * (L : ℝ)) / (L : ℝ) ^ ((1 : ℝ) / 2) ≤ 13.1225 / 500 := by
    have he : Real.exp (1 / ((1 : ℝ) / 2)) ≤ 2 * (250000 : ℝ) := by
      have h1 : Real.exp (1 / ((1 : ℝ) / 2)) ≤ Real.exp ((2 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp ((2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 2 := exp_le_pow_three
      norm_num at h2 ⊢; linarith
    have hd := log_two_mul_div_rpow_le (δ := (1 : ℝ) / 2) (L0 := 250000) (L := (L : ℝ)) (by norm_num)
      (by norm_num) hL250_r he
    have h500 : (500 : ℝ) ≤ (250000 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have : (2 : ℝ) * 250000 = 500000 := by norm_num
    rw [this] at hd
    calc _ ≤ Real.log 500000 / (250000 : ℝ) ^ ((1 : ℝ) / 2) := hd
      _ ≤ 13.1225 / (250000 : ℝ) ^ ((1 : ℝ) / 2) := by gcongr; exact hl500.2
      _ ≤ 13.1225 / 500 := by gcongr
  linarith only [hmul, hd38, hd12]

private lemma Pmulti_norm_caseB {L : ℕ} (hL250 : 250000 ≤ L)
    (hpm3600 : ∀ a : ℕ, 0 < a → a ≤ 3600 → (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) →
      2 ≤ a.primeFactors.card → a ∈ listPm3600) :
    (∑ a ∈ (Icc 2 (L - 1)).filter
        (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card),
      (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL250_r : (250000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL250
  set S : Finset ℕ := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  have hl250 := log_250000_bounds; have hl500 := log_500000_bounds
  set S1 : Finset ℕ := S.filter (fun a : ℕ => a ≤ 3600)
  set S2 : Finset ℕ := S.filter (fun a : ℕ => 3600 < a ∧ (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4))
  set S3 : Finset ℕ := S.filter (fun a : ℕ => (L : ℝ) ^ ((3 : ℝ) / 4) < (a : ℝ))
  have hL34_ge : (11000 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (11000 : ℝ) ^ 4 ≤ (L : ℝ) ^ 3 := by
      have : (250000 : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL250_r 3
      linarith [show (11000 : ℝ) ^ 4 ≤ (250000 : ℝ) ^ 3 by norm_num]
    calc (11000 : ℝ) = ((11000 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((L : ℝ) ^ (3 : ℝ)) ^ (4 : ℝ)⁻¹ := by gcongr; simpa [Real.rpow_natCast] using h1
      _ = (L : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
  have hpart : S = S1 ∪ S2 ∪ S3 := by
    ext a; simp only [S1, S2, S3, mem_union, mem_filter]
    constructor
    · intro ha
      by_cases h1 : a ≤ 3600
      · exact Or.inl (Or.inl ⟨ha, h1⟩)
      · by_cases h2 : (a : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4)
        · exact Or.inl (Or.inr ⟨ha, by omega, h2⟩)
        · push Not at h2; exact Or.inr ⟨ha, h2⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro a h1 h2; simp only [S1, S2, mem_filter] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro a h1 h2
    simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h36⟩ | ⟨_, _, hle⟩
    · have : (a : ℝ) ≤ 3600 := by exact_mod_cast h36
      linarith
    · linarith
  have hlog500_div : Real.log (2 * (250000 : ℝ)) / (250000 : ℝ) ≤ 13.1225 / 250000 := by
    have : (2 : ℝ) * 250000 = 500000 := by norm_num
    rw [this]; gcongr; exact hl500.2
  have hZ1 : (∑ a ∈ S1, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) ≤ 0.379 := by
    refine zone1_Pmulti_bound (L0 := 250000) (r1 := 1.6939) (r2 := 1.8997) (r3 := 2.1197)
      (r4 := 2.3767) (r5 := 2.7179) (r6 := 3.0946) (cap := 0.379) (by omega) hL250
      (by push_cast; rw [show (2 : ℝ) * 250000 = 500000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 250000 = 500000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 250000 = 500000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 250000 = 500000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 250000 = 500000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; rw [show (2 : ℝ) * 250000 = 500000 by norm_num, div_le_iff₀ (by linarith)]; linarith)
      (by push_cast; linarith [hl250.1]) (by push_cast; linarith only [hlog500_div]) S1
      (fun a ha => by
        simp only [S1, S, mem_filter, mem_Icc] at ha
        exact hpm3600 a (by omega) ha.2 ha.1.2.1 ha.1.2.2)
  have hZ2 := Pmulti_caseB_Z2 hL250
  have hZ3 := Pmulti_caseB_Z3 hL250
  change (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
    (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830
  rw [hpart, sum_union hd123, sum_union hd12, add_mul, add_mul]
  linarith only [hZ1, hZ2, hZ3]

theorem analytic_Pmulti_lt {L : ℕ} (hL : 120000 ≤ L)
    (hpm3600 : ∀ a : ℕ, 0 < a → a ≤ 3600 → (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) →
      2 ≤ a.primeFactors.card → a ∈ listPm3600)
    (hpmMid : ∀ S2 : Finset ℕ, (∀ a ∈ S2, 3600 < a ∧ a ≤ 12000 ∧
        (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card) →
      S2.card ≤ 78 ∧ ∑ a ∈ S2, (1 : ℝ) / (a : ℝ) ≤ 0.0116) :
    ∑ a ∈ (Icc 2 (L - 1)).filter
        (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card),
      ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog2m_pos : 0 < Real.log (2 * ((L - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * (L - 1)))
  set S : Finset ℕ := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  have hlhs_norm : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
      (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) < 0.830 := by
    by_cases hL250 : L < 250000
    · exact Pmulti_norm_caseA hL hL250 hpm3600 hpmMid
    · push Not at hL250; exact Pmulti_norm_caseB hL250 hpm3600
  have hrhs := analytic_rhs_norm_ge hL
  have hlt_real : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) <
      (((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card : ℝ) := by
    have h1 : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) <
        0.830 * (L : ℝ) / Real.log (2 * ((L - 1 : ℕ) : ℝ)) := by
      rw [lt_div_iff₀ hlog2m_pos]
      have := (mul_lt_mul_iff_of_pos_right hL_pos).mpr hlhs_norm
      have hEq : (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
          (Real.log (2 * ((L - 1 : ℕ) : ℝ)) / (L : ℝ)) * (L : ℝ) =
          (∑ a ∈ S, (((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card : ℝ)) *
          Real.log (2 * ((L - 1 : ℕ) : ℝ)) := by rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne']
      linarith
    linarith
  exact_mod_cast hlt_real

end Sec3


namespace Sec4

open Finset

def primes7_487 : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
   409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487]

def primes7_19 : List Nat := [7, 11, 13, 17, 19]

def P19 : Nat := primes7_19.prod

def P487 : Nat := primes7_487.prod

def isPrimeFast (n : Nat) : Bool :=
  if n < 23 then
    n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19
  else if n % 2 == 0 || n % 3 == 0 || n % 5 == 0 then
    false
  else if n < 529 then
    Nat.gcd n P19 == 1
  else
    Nat.gcd n P487 == 1

private lemma primes7_19_prime : ∀ p ∈ primes7_19, p.Prime := by decide +kernel
private lemma primes7_19_complete : ∀ p ∈ List.range' 7 16, p.Prime → p ∈ primes7_19 := by decide +kernel
private lemma primes7_487_prime : ∀ p ∈ primes7_487, p.Prime := by decide +kernel
private lemma primes7_487_complete : ∀ p ∈ List.range' 7 484, p.Prime → p ∈ primes7_487 := by decide +kernel
private lemma isPrimeFast_lt23 : ∀ n ∈ List.range 23, isPrimeFast n = true ↔ n.Prime := by decide +kernel

lemma isPrimeFast_iff {n : Nat} (hn : n ≤ 240000) : isPrimeFast n = true ↔ n.Prime := by
  by_cases h23 : n < 23
  · exact isPrimeFast_lt23 n (List.mem_range.mpr h23)
  · push Not at h23
    unfold isPrimeFast
    rw [if_neg (by omega : ¬ n < 23)]
    by_cases h235 : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0) = true
    · rw [if_pos h235]
      simp only [Bool.false_eq_true, false_iff]
      intro hnp
      simp only [Bool.or_eq_true, beq_iff_eq] at h235
      rcases h235 with (h | h) | h
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hnp).mp (Nat.dvd_of_mod_eq_zero h); omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hnp).mp (Nat.dvd_of_mod_eq_zero h); omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hnp).mp (Nat.dvd_of_mod_eq_zero h); omega
    · rw [if_neg h235]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h235
      have hnd2 : ¬ 2 ∣ n := fun h => h235.1.1 (Nat.mod_eq_zero_of_dvd h)
      have hnd3 : ¬ 3 ∣ n := fun h => h235.1.2 (Nat.mod_eq_zero_of_dvd h)
      have hnd5 : ¬ 5 ∣ n := fun h => h235.2 (Nat.mod_eq_zero_of_dvd h)
      have hcop_prod : ∀ (L : List Nat), (∀ p ∈ L, p.Prime ∧ p < n) → n.Prime → Nat.Coprime n L.prod := by
        intro L hL hnp
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.prod_cons]
          have hx := hL x (by simp)
          exact Nat.Coprime.mul_right ((Nat.coprime_primes hnp hx.1).mpr (by omega))
            (ih fun p hp => hL p (by simp [hp]))
      have hprime_of_cop : ∀ (L : List Nat) (B : Nat),
          (∀ p, 7 ≤ p → p ≤ B → p.Prime → p ∈ L) → n < (B + 1) * (B + 1) →
          Nat.Coprime n L.prod → n.Prime := by
        intro L B hcomp hlt hcop
        by_contra hnp
        have hpPrime : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hpDvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hsq : n.minFac * n.minFac ≤ n := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hpB : n.minFac ≤ B := by by_contra hgt; push Not at hgt; nlinarith
        have hne2 : n.minFac ≠ 2 := fun h => hnd2 (h ▸ hpDvd)
        have hne3 : n.minFac ≠ 3 := fun h => hnd3 (h ▸ hpDvd)
        have hne5 : n.minFac ≠ 5 := fun h => hnd5 (h ▸ hpDvd)
        have hp7 : 7 ≤ n.minFac := by
          have := hpPrime.two_le
          have h4 : n.minFac ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hpPrime)
          have h6 : n.minFac ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hpPrime)
          omega
        have hle1 : n.minFac ∣ Nat.gcd n L.prod := Nat.dvd_gcd hpDvd (List.dvd_prod (hcomp _ hp7 hpB hpPrime))
        rw [hcop] at hle1
        have := Nat.le_of_dvd (by decide) hle1
        have := hpPrime.two_le
        omega
      by_cases h529 : n < 529
      · rw [if_pos h529, beq_iff_eq]
        refine ⟨fun h => hprime_of_cop primes7_19 22 (fun p hp7 hp22 hp =>
          primes7_19_complete p (by rw [List.mem_range']; exact ⟨p - 7, by omega, by omega⟩) hp) (by omega) h,
          fun hnp => hcop_prod primes7_19 (fun p hp => ⟨primes7_19_prime p hp, by
            have : p ≤ 19 := by revert p hp; decide +kernel
            omega⟩) hnp⟩
      · rw [if_neg h529, beq_iff_eq]
        refine ⟨fun h => hprime_of_cop primes7_487 490 (fun p hp7 hp490 hp =>
          primes7_487_complete p (by rw [List.mem_range']; exact ⟨p - 7, by omega, by omega⟩) hp) (by omega) h,
          fun hnp => hcop_prod primes7_487 (fun p hp => ⟨primes7_487_prime p hp, by
            have : p ≤ 487 := by revert p hp; decide +kernel
            omega⟩) hnp⟩

/-- Balanced binary tree for O(depth) lookups in Lean's kernel. -/
inductive PiTree
  | leaf (v : Nat)
  | node (l r : PiTree)

def PiTree.get : PiTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node _ _, 0, _ => 0
  | .node l r, d + 1, idx =>
    let half := 1 <<< d
    if idx < half then l.get d idx else r.get d (idx - half)

lemma one_shiftLeft (d : Nat) : 1 <<< d = 2 ^ d := by
  simp [Nat.shiftLeft_eq]

/-- Build exact `π(0..2^d - 1)` tree in one linear pass. -/
def buildSmallTree : Nat → Nat → Nat → PiTree × Nat
  | 0, n, acc =>
    let acc' := if isPrimeFast n then acc + 1 else acc
    (.leaf acc', acc')
  | d + 1, n, acc =>
    let (l, acc1) := buildSmallTree d n acc
    let (r, acc2) := buildSmallTree d (n + (1 <<< d)) acc1
    (.node l r, acc2)

lemma buildSmallTree_spec (d n acc : Nat) :
    let res := buildSmallTree d n acc
    res.2 = acc + ((Ico n (n + 2 ^ d)).filter (fun m => isPrimeFast m = true)).card ∧
    ∀ i < 2 ^ d, res.1.get d i = acc + ((Icc n (n + i)).filter (fun m => isPrimeFast m = true)).card := by
  induction d generalizing n acc with
  | zero =>
    simp only [buildSmallTree, PiTree.get, pow_zero]
    constructor
    · have hIco : Ico n (n + 1) = {n} := by ext m; simp only [mem_Ico, mem_singleton]; omega
      rw [hIco]
      by_cases hp : isPrimeFast n = true
      · simp only [hp, filter_singleton, ↓reduceIte, card_singleton]
      · simp only [hp, filter_singleton, Bool.false_eq_true, ↓reduceIte, card_empty]; omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have hIcc : Icc n (n + 0) = {n} := by ext m; simp only [mem_Icc, mem_singleton]; omega
      rw [hIcc]
      by_cases hp : isPrimeFast n = true
      · simp only [hp, filter_singleton, ↓reduceIte, card_singleton]
      · simp only [hp, filter_singleton, Bool.false_eq_true, ↓reduceIte, card_empty]; omega
  | succ d ih =>
    simp only [buildSmallTree, one_shiftLeft]
    have h1 := ih n acc
    have h2 := ih (n + 2 ^ d) (buildSmallTree d n acc).2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    constructor
    · rw [h2.1, h1.1, add_assoc]
      congr 1
      have hdisj : Ico n (n + 2 ^ (d + 1)) = Ico n (n + 2 ^ d) ∪ Ico (n + 2 ^ d) (n + 2 ^ d + 2 ^ d) := by
        ext m; simp only [mem_Ico, mem_union]; omega
      rw [hdisj, filter_union, card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [mem_filter, mem_Ico] at hm1 hm2; omega)]
    · intro i hi
      simp only [PiTree.get, one_shiftLeft]
      by_cases hlt : i < 2 ^ d
      · rw [if_pos hlt]
        exact h1.2 i hlt
      · rw [if_neg hlt]
        rw [h2.2 (i - 2 ^ d) (by omega), h1.1, add_assoc]
        congr 1
        have hdisj : Icc n (n + i) = Ico n (n + 2 ^ d) ∪ Icc (n + 2 ^ d) (n + 2 ^ d + (i - 2 ^ d)) := by
          ext m; simp only [mem_Icc, mem_Ico, mem_union]; omega
        rw [hdisj, filter_union, card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [mem_filter, mem_Ico, mem_Icc] at hm1 hm2; omega)]

/-- Wheel-30 prime count in `[30*k, 30*k + 29]`. -/
def bit487 (n : Nat) : Nat := if Nat.gcd n P487 == 1 then 1 else 0

def block30Fast (k : Nat) : Nat :=
  if k < 18 then
    let b := 30 * k
    (List.range 30).foldl (fun acc r => if isPrimeFast (b + r) then acc + 1 else acc) 0
  else if k < 8000 then
    let b := 30 * k
    bit487 (b + 1) + bit487 (b + 7) + bit487 (b + 11) + bit487 (b + 13) +
    bit487 (b + 17) + bit487 (b + 19) + bit487 (b + 23) + bit487 (b + 29)
  else 0

private lemma foldl_count_range (b m acc : Nat) :
    (List.range m).foldl (fun a r => if isPrimeFast (b + r) then a + 1 else a) acc =
      acc + ((Ico b (b + m)).filter (fun x => isPrimeFast x = true)).card := by
  induction m generalizing acc with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hdisj : Ico b (b + (m + 1)) = Ico b (b + m) ∪ {b + m} := by
      ext x; simp only [mem_Ico, mem_union, mem_singleton]; omega
    rw [hdisj, filter_union, card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_filter, mem_Ico, mem_singleton] at hx1 hx2; omega)]
    by_cases hp : isPrimeFast (b + m) = true
    · simp only [hp, ↓reduceIte, filter_singleton, card_singleton]; omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, filter_singleton, card_empty]; omega

lemma block30Fast_spec {k : Nat} (hk : k < 8000) :
    block30Fast k = ((Ico (30 * k) (30 * (k + 1))).filter (fun m => isPrimeFast m = true)).card := by
  by_cases hk18 : k < 18
  · unfold block30Fast
    rw [if_pos hk18, foldl_count_range, zero_add]
    have hmul : 30 * k + 30 = 30 * (k + 1) := by omega
    rw [hmul]
  · push Not at hk18
    unfold block30Fast
    rw [if_neg (by omega : ¬ k < 18), if_pos hk]
    set b := 30 * k
    have hb529 : 529 ≤ b := by omega
    have hbit : ∀ r ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset Nat),
        bit487 (b + r) = if isPrimeFast (b + r) = true then 1 else 0 := by
      intro r hr
      have hnot235 : ¬ ((b + r) % 2 == 0 || (b + r) % 3 == 0 || (b + r) % 5 == 0) = true := by
        simp only [mem_insert, mem_singleton] at hr
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      unfold bit487 isPrimeFast
      rw [if_neg (by omega : ¬ b + r < 23), if_neg hnot235, if_neg (by omega : ¬ b + r < 529)]
    have hfilt : (Ico b (30 * (k + 1))).filter (fun m => isPrimeFast m = true) =
        (({1, 7, 11, 13, 17, 19, 23, 29} : Finset Nat).image (b + ·)).filter (fun m => isPrimeFast m = true) := by
      ext m
      simp only [mem_filter, mem_Ico, mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hpf⟩
        refine ⟨⟨m - b, ?_, by omega⟩, hpf⟩
        have hnot235 : ¬ (m % 2 == 0 || m % 3 == 0 || m % 5 == 0) = true := by
          unfold isPrimeFast at hpf
          rw [if_neg (by omega : ¬ m < 23)] at hpf
          intro hc; rw [if_pos hc] at hpf; exact Bool.false_ne_true hpf
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot235
        have hr_lt : m - b < 30 := by omega
        have h2 : (m - b) % 2 ≠ 0 := by
          have : m = 30 * k + (m - b) := by omega
          omega
        have h3 : (m - b) % 3 ≠ 0 := by
          have : m = 30 * k + (m - b) := by omega
          omega
        have h5 : (m - b) % 5 ≠ 0 := by
          have : m = 30 * k + (m - b) := by omega
          omega
        set r := m - b
        interval_cases r <;> simp_all
      · rintro ⟨⟨r, hr, rfl⟩, hpf⟩
        refine ⟨⟨by omega, ?_⟩, hpf⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hfilt, card_filter, sum_image (fun x _ y _ h => by omega)]
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true]
    rw [hbit 1 (by decide), hbit 7 (by decide), hbit 11 (by decide), hbit 13 (by decide),
      hbit 17 (by decide), hbit 19 (by decide), hbit 23 (by decide), hbit 29 (by decide)]
    omega

/-- Build `π(30*k - 1)` tree for `k ∈ [0, 2^d - 1]` in one linear pass (stores `acc` BEFORE adding `block30Fast k`). -/
def build30Tree : Nat → Nat → Nat → PiTree × Nat
  | 0, k, acc =>
    (.leaf acc, acc + block30Fast k)
  | d + 1, k, acc =>
    let (l, acc1) := build30Tree d k acc
    let (r, acc2) := build30Tree d (k + (1 <<< d)) acc1
    (.node l r, acc2)

lemma build30Tree_spec (d k acc : Nat) :
    let res := build30Tree d k acc
    res.2 = acc + (∑ j ∈ Ico k (k + 2 ^ d), block30Fast j) ∧
    ∀ i < 2 ^ d, res.1.get d i = acc + (∑ j ∈ Ico k (k + i), block30Fast j) := by
  induction d generalizing k acc with
  | zero =>
    simp only [build30Tree, PiTree.get, pow_zero]
    constructor
    · have hIco : Ico k (k + 1) = {k} := by ext m; simp only [mem_Ico, mem_singleton]; omega
      rw [hIco, sum_singleton]
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; simp
  | succ d ih =>
    simp only [build30Tree, one_shiftLeft]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have h1 := ih k acc
    have h2 := ih (k + 2 ^ d) (build30Tree d k acc).2
    constructor
    · rw [h2.1, h1.1, add_assoc]
      congr 1
      have hdisj : Ico k (k + 2 ^ (d + 1)) = Ico k (k + 2 ^ d) ∪ Ico (k + 2 ^ d) (k + 2 ^ d + 2 ^ d) := by
        ext m; simp only [mem_Ico, mem_union]; omega
      rw [hdisj, sum_union (by rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [mem_Ico] at hm1 hm2; omega)]
    · intro i hi
      simp only [PiTree.get, one_shiftLeft]
      by_cases hlt : i < 2 ^ d
      · rw [if_pos hlt]; exact h1.2 i hlt
      · rw [if_neg hlt]
        rw [h2.2 (i - 2 ^ d) (by omega), h1.1, add_assoc]
        congr 1
        have hdisj : Ico k (k + i) = Ico k (k + 2 ^ d) ∪ Ico (k + 2 ^ d) (k + 2 ^ d + (i - 2 ^ d)) := by
          ext m; simp only [mem_Ico, mem_union]; omega
        rw [hdisj, sum_union (by rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [mem_Ico] at hm1 hm2; omega)]

lemma sum_block30Fast_eq_card {K : Nat} (hK : K ≤ 8000) :
    (∑ j ∈ Ico 0 K, block30Fast j) = ((Ico 0 (30 * K)).filter (fun m => isPrimeFast m = true)).card := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hdisj1 : Ico 0 (K + 1) = Ico 0 K ∪ {K} := by ext m; simp only [mem_Ico, mem_union, mem_singleton]; omega
    have hdisj2 : Ico 0 (30 * (K + 1)) = Ico 0 (30 * K) ∪ Ico (30 * K) (30 * (K + 1)) := by
      ext m; simp only [mem_Ico, mem_union]; omega
    rw [hdisj1, sum_union (by rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Ico, mem_singleton] at h1 h2; omega),
      sum_singleton, ih (by omega), block30Fast_spec (by omega), hdisj2, filter_union,
      card_union_of_disjoint (by rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega)]

/-- Computable lists of `P_sq`, `P_pow3`, `P_multi` up to `120000`. -/
def primesLe347 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347]

def primesLe47 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def sqfLe49 : List Nat :=
  [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37, 38,
   39, 41, 42, 43, 46, 47]

def listPsq : List Nat := primesLe347.map (fun p => p * p)

def genPows (p cur lim : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 => if cur ≤ lim then cur :: genPows p (cur * p) lim fuel else []

def listPpow3 : List Nat :=
  primesLe47.flatMap (fun p => genPows p (p * p * p) 120000 17)

def divOut (m p : Nat) : Nat → Nat
  | 0 => m
  | k + 1 => if m % p == 0 then divOut (m / p) p k else m

def isPrimePowLe (m : Nat) : Bool :=
  if m ≤ 1 then true
  else match primesLe347.find? (fun p => m % p == 0) with
    | none => true
    | some p => divOut m p 17 == 1

def listPmulti : List Nat :=
  sqfLe49.flatMap fun v =>
    let v3 := v * v * v
    let umax := Nat.sqrt (120000 / v3)
    (List.range' 1 umax).filterMap fun u =>
      if isPrimePowLe (u * v) then none else some (u * u * v3)

/-- Block checkpoints `k_0, k_1, ..., k_41` covering `[540, 120000]`. -/
def blockKs : List Nat :=
  [18, 20, 22, 25, 28, 31, 35, 40, 46, 52, 59, 67, 77, 88, 101, 116, 133, 152, 174, 200,
   229, 263, 302, 347, 399, 458, 526, 604, 694, 798, 917, 1054, 1212, 1393, 1601, 1841,
   2117, 2434, 2799, 3218, 3700, 4000]

/-- Top-level helper functions for finite kernel verification. -/
def piHiFn (tSmall t30 : PiTree) (x : Nat) : Nat :=
  if x < 1080 then tSmall.get 11 x else t30.get 13 (x / 30 + 1)

def piLoFn (tSmall t30 : PiTree) (x : Nat) : Nat :=
  if x < 1080 then tSmall.get 11 x else t30.get 13 ((x + 1) / 30)

def termPsqSmall (tSmall : PiTree) (L : Nat) (skipTwo : Bool) (p : Nat) : Nat :=
  let a := p * p
  if a ≥ L then 0
  else
    let hiQ := (2 * L - 1) / a
    let loQ := (L - 1) / a
    let loQ' := if skipTwo && loQ < 2 then 2 else loQ
    if hiQ ≤ loQ' then 0
    else
      let raw := tSmall.get 11 hiQ - tSmall.get 11 loQ'
      if loQ' < p && p ≤ hiQ then raw - 1 else raw

def termListSmall (tSmall : PiTree) (L : Nat) (a : Nat) : Nat :=
  if a ≥ L then 0
  else
    let hiQ := (2 * L - 1) / a
    let loQ := (L - 1) / a
    if hiQ ≤ loQ then 0 else tSmall.get 11 hiQ - tSmall.get 11 loQ

/-- Explicit 6-bucket cover of `P_multi ∩ [1, 3600]` (70 elements total). -/
def listPm3600All : List Nat :=
  [36, 72, 100, 108,
   144, 196, 200, 216, 225,
   288, 324, 392, 400, 432, 441, 484, 500,
   576, 648, 675, 676, 784, 800, 864, 900, 968, 972, 1000,
   1089, 1125, 1152, 1156, 1225, 1296, 1323, 1352, 1372, 1444, 1521, 1568, 1600, 1728, 1764, 1800, 1936, 1944, 2000,
   2025, 2116, 2304, 2312, 2500, 2592, 2601, 2700, 2704, 2744, 2888, 2916, 3025, 3087, 3136, 3200, 3249, 3267, 3364, 3375, 3456, 3528, 3600]

def checkSmallL (tSmall : PiTree) (pm : List Nat) (L : Nat) : Bool :=
  let rhs := tSmall.get 11 (2 * L - 2) - tSmall.get 11 (L - 1)
  let skip2 := L == 12 || L == 15
  primesLe347.foldl (fun acc p => acc + termPsqSmall tSmall L skip2 p) 0 < rhs &&
  listPpow3.foldl (fun acc a => acc + termListSmall tSmall L a) 0 < rhs &&
  pm.foldl (fun acc a => acc + termListSmall tSmall L a) 0 < rhs

def termBlock (tSmall t30 : PiTree) (B0 B1 a : Nat) : Nat :=
  if a ≥ B1 then 0
  else
    let hiQ := (2 * B1 - 1) / a
    if hiQ < 2 then 0
    else piHiFn tSmall t30 hiQ - piLoFn tSmall t30 ((B0 - 1) / a)

def checkBlocks (tSmall t30 : PiTree) (pm : List Nat) : List Nat → Bool
  | k0 :: k1 :: rest =>
    let rhs := t30.get 13 (2 * k0 - 1) - t30.get 13 k1
    let B0 := 30 * k0
    let B1 := 30 * k1
    listPsq.foldl (fun acc a => acc + termBlock tSmall t30 B0 B1 a) 0 < rhs &&
    listPpow3.foldl (fun acc a => acc + termBlock tSmall t30 B0 B1 a) 0 < rhs &&
    pm.foldl (fun acc a => acc + termBlock tSmall t30 B0 B1 a) 0 < rhs &&
    checkBlocks tSmall t30 pm (k1 :: rest)
  | _ => true

def termS0 (lo hi a : Nat) : Nat :=
  if lo ≤ a && a ≤ hi then 1 else 0

def checkS0 (tSmall t30 : PiTree) (pm : List Nat) (n : Nat) : Bool :=
  let lo := 1 <<< (n - 1)
  let hi := (1 <<< n) - 1
  let rhs := piLoFn tSmall t30 hi - piHiFn tSmall t30 (lo - 1)
  listPsq.foldl (fun acc a => acc + termS0 lo hi a) 0 +
  listPpow3.foldl (fun acc a => acc + termS0 lo hi a) 0 +
  pm.foldl (fun acc a => acc + termS0 lo hi a) 0 < rhs

/-- Single combined kernel verification (computes `tSmall`, `t30`, and `listPmulti` ONCE!):
1) `7 ≤ L < 540`, 2) 41 blocks covering `[540, 120000]`, 3) `s = 0` for `5 ≤ n ≤ 13`,
4) `listPmMid` (`3600 < a ≤ 12000`) card ≤ 78 and scaled inverse sum ≤ 11600000,
5) `listPmulti ∩ [1, 3600] ⊆ listPm3600All`. -/
def runAllFiniteChecks : Bool :=
  let tSmall := (buildSmallTree 11 0 0).1
  let t30 := (build30Tree 13 0 0).1
  let pm := listPmulti
  let pmMid := pm.filter (fun a => 3600 < a && a ≤ 12000)
  (List.range' 7 533).all (checkSmallL tSmall pm) &&
  checkBlocks tSmall t30 pm blockKs &&
  (List.range' 5 9).all (checkS0 tSmall t30 pm) &&
  (pmMid.length == 78) &&
  ((pmMid.map (fun a => (10 ^ 9 + a - 1) / a)).sum ≤ 11600000) &&
  (pm.all (fun a => a > 3600 || listPm3600All.contains a))

theorem allFiniteChecks_true : runAllFiniteChecks = true := by decide +kernel

/-! ### Soundness Bridge Lemmas -/

def piNat (x : Nat) : Nat := ((Icc 1 x).filter Nat.Prime).card

private lemma piNat_mono {a b : Nat} (h : a ≤ b) : piNat a ≤ piNat b :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

private lemma card_primes_Ioc_eq_sub {a b : Nat} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = piNat b - piNat a := by
  have hdisj : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext m; simp only [mem_Icc, mem_Ioc, mem_union]; omega
  unfold piNat
  rw [hdisj, filter_union, card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega)]
  omega

private lemma tSmall_eq_piNat {x : Nat} (hx : x < 2048) :
    (buildSmallTree 11 0 0).1.get 11 x = piNat x := by
  have hspec := (buildSmallTree_spec 11 0 0).2 x hx
  simp only [zero_add] at hspec
  rw [hspec]
  unfold piNat
  congr 1
  ext m
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hm2⟩, hpf⟩
    have hm_lt : m ≤ 240000 := by omega
    have hp := (isPrimeFast_iff hm_lt).mp hpf
    exact ⟨⟨hp.one_le, hm2⟩, hp⟩
  · rintro ⟨⟨_, hm2⟩, hp⟩
    have hm_lt : m ≤ 240000 := by omega
    exact ⟨⟨Nat.zero_le _, hm2⟩, (isPrimeFast_iff hm_lt).mpr hp⟩

private lemma t30_eq_piNat {k : Nat} (hk : k ≤ 8000) :
    (build30Tree 13 0 0).1.get 13 k = piNat (30 * k - 1) := by
  have hspec := (build30Tree_spec 13 0 0).2 k (by omega)
  simp only [zero_add] at hspec
  rw [hspec, sum_block30Fast_eq_card hk]
  unfold piNat
  congr 1
  ext m
  simp only [mem_filter, mem_Ico, mem_Icc]
  constructor
  · rintro ⟨⟨_, hm2⟩, hpf⟩
    have hm_lt : m ≤ 240000 := by omega
    have hp := (isPrimeFast_iff hm_lt).mp hpf
    exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  · rintro ⟨⟨hm1, hm2⟩, hp⟩
    have hm_lt : m ≤ 240000 := by omega
    exact ⟨⟨Nat.zero_le _, by omega⟩, (isPrimeFast_iff hm_lt).mpr hp⟩

private lemma piNat_le_piHiFn {x : Nat} (hx : x ≤ 239969) :
    piNat x ≤ piHiFn (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 x := by
  unfold piHiFn
  split_ifs with h
  · rw [tSmall_eq_piNat (by omega)]
  · rw [t30_eq_piNat (by omega)]
    exact piNat_mono (by omega)

private lemma piLoFn_le_piNat {x : Nat} (hx : x ≤ 239999) :
    piLoFn (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 x ≤ piNat x := by
  unfold piLoFn
  split_ifs with h
  · rw [tSmall_eq_piNat (by omega)]
  · rw [t30_eq_piNat (by omega)]
    exact piNat_mono (by omega)

private lemma foldl_add_eq_sum {α : Type*} (L : List α) (f : α → Nat) (acc : Nat) :
    L.foldl (fun a x => a + f x) acc = acc + (L.map f).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma sum_finset_le_list_map_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (L : List α) (f : α → Nat) (hsub : ∀ x ∈ S, x ∈ L) :
    ∑ x ∈ S, f x ≤ (L.map f).sum := by
  have h1 : S ⊆ L.toFinset := fun x hx => List.mem_toFinset.mpr (hsub x hx)
  have h2 : ∑ x ∈ S, f x ≤ ∑ x ∈ L.toFinset, f x := Finset.sum_le_sum_of_subset h1
  have h3 : ∀ M : List α, ∑ x ∈ M.toFinset, f x ≤ (M.map f).sum := by
    intro M
    induction M with
    | nil => simp
    | cons x xs ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hx : x ∈ xs.toFinset
      · rw [insert_eq_of_mem hx]; omega
      · rw [sum_insert hx]; omega
  exact h2.trans (h3 L)

/-! ### Completeness of `primesLe347`, `listPsq`, `listPpow3`, `listPmulti` -/

private lemma check_primesLe347 :
    (List.range' 0 348).all (fun p => !isPrimeFast p || primesLe347.contains p) = true := by decide +kernel

private lemma check_primesLe47 :
    (List.range' 0 48).all (fun p => !isPrimeFast p || primesLe47.contains p) = true := by decide +kernel

private lemma check_primesLe347_prime :
    primesLe347.all isPrimeFast = true := by decide +kernel

private lemma mem_primesLe347 {p : Nat} (hp : p.Prime) (hle : p ≤ 347) : p ∈ primesLe347 := by
  have hall := List.all_eq_true.mp check_primesLe347 p (List.mem_range'.mpr ⟨p, by omega, by omega⟩)
  have hpf : isPrimeFast p = true := (isPrimeFast_iff (by omega)).mpr hp
  simp only [hpf, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact hall

private lemma mem_primesLe47 {p : Nat} (hp : p.Prime) (hle : p ≤ 47) : p ∈ primesLe47 := by
  have hall := List.all_eq_true.mp check_primesLe47 p (List.mem_range'.mpr ⟨p, by omega, by omega⟩)
  have hpf : isPrimeFast p = true := (isPrimeFast_iff (by omega)).mpr hp
  simp only [hpf, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact hall

private lemma prime_of_mem_primesLe347 {p : Nat} (hp : p ∈ primesLe347) : p.Prime := by
  have hpf := List.all_eq_true.mp check_primesLe347_prime p hp
  have hle : p ≤ 240000 := by
    have hmax : primesLe347.all (fun x => decide (x ≤ 347)) = true := by decide
    have := List.all_eq_true.mp hmax p hp
    simp only [decide_eq_true_eq] at this; omega
  exact (isPrimeFast_iff hle).mp hpf

private lemma mem_listPsq {p : Nat} (hp : p.Prime) (hle : p ^ 2 ≤ 120000) : p ^ 2 ∈ listPsq := by
  have hp347 : p ≤ 347 := by nlinarith
  unfold listPsq
  rw [List.mem_map]
  exact ⟨p, mem_primesLe347 hp hp347, by ring⟩

private lemma mem_genPows {p cur lim fuel k : Nat} (hcur : 0 < cur) (hp : 1 < p)
    (hk : k < fuel) (hle : cur * p ^ k ≤ lim) :
    cur * p ^ k ∈ genPows p cur lim fuel := by
  induction k generalizing cur fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [genPows, pow_zero, mul_one] at hle ⊢
      rw [if_pos hle]; exact List.mem_cons_self
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hcur_le : cur ≤ lim := by
        have h1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        calc cur = cur * 1 := (mul_one cur).symm
          _ ≤ cur * p ^ (k + 1) := Nat.mul_le_mul_left cur h1
          _ ≤ lim := hle
      simp only [genPows]
      rw [if_pos hcur_le]
      apply List.mem_cons_of_mem
      have hmul : cur * p ^ (k + 1) = (cur * p) * p ^ k := by rw [pow_succ']; ring
      rw [hmul]
      exact ih (by positivity) (by omega) (by rw [← hmul]; exact hle)

private lemma mem_listPpow3 {p e : Nat} (hp : p.Prime) (he : 3 ≤ e) (hle : p ^ e ≤ 120000) :
    p ^ e ∈ listPpow3 := by
  have hp47 : p ≤ 47 := by
    have h3 : p ^ 3 ≤ 120000 := (Nat.pow_le_pow_right hp.pos he).trans hle
    have hp49 : p ≤ 49 := by
      by_contra hc; push Not at hc
      have : 50 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have h48 : p ≠ 48 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 48) hp
    have h49 : p ≠ 49 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 49) hp
    omega
  have he19 : e - 3 < 17 := by
    have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    by_contra hc; push Not at hc
    have : 2 ^ 20 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold listPpow3
  rw [List.mem_flatMap]
  refine ⟨p, mem_primesLe47 hp hp47, ?_⟩
  have heq : p ^ e = (p * p * p) * p ^ (e - 3) := by
    rw [show p * p * p = p ^ 3 by ring, ← pow_add, Nat.add_sub_of_le he]
  rw [heq]
  have hpos3 : 0 < p * p * p := by nlinarith [hp.pos]
  exact mem_genPows hpos3 hp.one_lt he19 (by rw [← heq]; exact hle)

private lemma mem_sqfLe49 {v : Nat} (hv1 : 1 ≤ v) (hv49 : v ≤ 49) (hsqf : Squarefree v) :
    v ∈ sqfLe49 := by
  have hd : ∀ d : Nat, 2 ≤ d → ¬ (d * d ∣ v) := fun d hd hdiv => by
    have hu := hsqf d hdiv
    rw [Nat.isUnit_iff] at hu; omega
  interval_cases v <;> first
    | decide
    | exact absurd (by decide : 2 * 2 ∣ _) (hd 2 (by omega))
    | exact absurd (by decide : 3 * 3 ∣ _) (hd 3 (by omega))
    | exact absurd (by decide : 5 * 5 ∣ _) (hd 5 (by omega))
    | exact absurd (by decide : 7 * 7 ∣ _) (hd 7 (by omega))

private lemma dvd_divOut {m p q k : Nat} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) (hdvd : q ∣ m) :
    q ∣ divOut m p k := by
  induction k generalizing m with
  | zero => exact hdvd
  | succ k ih =>
    simp only [divOut]
    split_ifs with h
    · have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      have hqm : q ∣ p * (m / p) := by rwa [Nat.mul_div_cancel' hpm]
      rcases hq.dvd_mul.mp hqm with hqp | hqdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) hne
      · exact ih hqdiv
    · exact hdvd

private lemma isPrimePowLe_eq_false {m p1 p2 : Nat} (hm : 0 < m)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (hd1 : p1 ∣ m) (hd2 : p2 ∣ m) (hp1_le : p1 ≤ 347) :
    isPrimePowLe m = false := by
  have hm2 : 2 ≤ m := (Nat.le_of_dvd hm hd1).trans' hp1.two_le
  unfold isPrimePowLe
  rw [if_neg (by omega : ¬ m ≤ 1)]
  cases hf : primesLe347.find? (fun p => m % p == 0) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf p1 (mem_primesLe347 hp1 hp1_le)
    simp only [beq_iff_eq] at hnone
    exact hnone (Nat.mod_eq_zero_of_dvd hd1)
  | some p =>
    have hp_mem : p ∈ primesLe347 := List.mem_of_find?_eq_some hf
    have hp_prime : p.Prime := prime_of_mem_primesLe347 hp_mem
    have hq_exists : ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ m := by
      by_cases h1 : p1 = p
      · exact ⟨p2, hp2, by omega, hd2⟩
      · exact ⟨p1, hp1, h1, hd1⟩
    obtain ⟨q, hq, hqp, hqm⟩ := hq_exists
    have hqdvd := dvd_divOut (k := 17) hq hp_prime hqp hqm
    have hne1 : divOut m p 17 ≠ 1 := by
      intro h1; rw [h1] at hqdvd
      exact hq.ne_one (Nat.dvd_one.mp hqdvd)
    exact beq_false_of_ne hne1

/-- Every powerful number `a ≤ 120000` with `≥ 2` prime factors lies in `listPmulti`. -/
lemma mem_listPmulti {a : Nat} (ha0 : 0 < a)
    (hpow : ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p)
    (hcard : 2 ≤ a.primeFactors.card) (hle : a ≤ 120000) :
    a ∈ listPmulti := by
  -- Decompose a = u^2 * v^3 with v squarefree, u ≥ 1, v ≥ 1
  let v : Nat := ∏ p ∈ a.primeFactors.filter (fun p => a.factorization p % 2 = 1), p
  let u : Nat := ∏ p ∈ a.primeFactors, p ^ ((a.factorization p - if a.factorization p % 2 = 1 then 3 else 0) / 2)
  have hdeq : a = u ^ 2 * v ^ 3 := by
    have hfa := Nat.factorization_prod_pow_eq_self ha0.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hfa
    conv_lhs => rw [← hfa]
    dsimp only [u, v]
    rw [← prod_pow, ← prod_pow, ← prod_filter_mul_prod_filter_not a.primeFactors (fun p => a.factorization p % 2 = 1)]
    have h1 : ∏ x ∈ a.primeFactors, (x ^ ((a.factorization x - if a.factorization x % 2 = 1 then 3 else 0) / 2)) ^ 2 =
        (∏ x ∈ a.primeFactors.filter (fun p => a.factorization p % 2 = 1), x ^ (a.factorization x - 3)) *
        (∏ x ∈ a.primeFactors.filter (fun p => ¬ a.factorization p % 2 = 1), x ^ (a.factorization x)) := by
      rw [← prod_filter_mul_prod_filter_not a.primeFactors (fun p => a.factorization p % 2 = 1)]
      congr 1
      · refine prod_congr rfl fun p hp => ?_
        have hodd : a.factorization p % 2 = 1 := (mem_filter.mp hp).2
        have hge2 : 2 ≤ a.factorization p := hpow p (mem_filter.mp hp).1
        rw [if_pos hodd, ← pow_mul]; congr 1; omega
      · refine prod_congr rfl fun p hp => ?_
        have heven : ¬ a.factorization p % 2 = 1 := (mem_filter.mp hp).2
        rw [if_neg heven, Nat.sub_zero, ← pow_mul]; congr 1; omega
    rw [h1, mul_assoc, mul_comm (∏ x ∈ a.primeFactors.filter (fun p => ¬ a.factorization p % 2 = 1), x ^ a.factorization x),
      ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have hodd : a.factorization p % 2 = 1 := (mem_filter.mp hp).2
    have hge2 : 2 ≤ a.factorization p := hpow p (mem_filter.mp hp).1
    rw [← pow_add]; congr 1; omega
  have hv_pos : 0 < v := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have hu_pos : 0 < u := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hv_sqf : Squarefree v := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdiv
    have hps : ∀ q ∈ a.primeFactors.filter (fun q => a.factorization q % 2 = 1), q.Prime :=
      fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hv_pf : v.factorization p ≤ 1 := by
      have h1 : ∀ S : Finset Nat, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).factorization p ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert q S hqS ih =>
          intro hS
          have hqp_prime : q.Prime := hS q (mem_insert_self q S)
          rw [prod_insert hqS, Nat.factorization_mul hqp_prime.ne_zero
            (prod_ne_zero_iff.mpr fun r hr => (hS r (mem_insert_of_mem hr)).ne_zero),
            Finsupp.add_apply]
          by_cases hqp : q = p
          · subst hqp
            have hnot : ¬ q ∣ ∏ r ∈ S, r := by
              intro hd
              obtain ⟨r, hrS, hqr⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.mp hp) _).mp hd
              have heq := (Nat.prime_dvd_prime_iff_eq hp (hS r (mem_insert_of_mem hrS))).mp hqr
              subst heq; exact hqS hrS
            have h0 : (∏ r ∈ S, r).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
            rw [hp.factorization_self, h0]
          · have hnot : ¬ p ∣ q := fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hp hqp_prime).mp hd).symm
            rw [Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
            exact ih fun r hr => hS r (mem_insert_of_mem hr)
      exact h1 _ hps
    have hge2 : 2 ≤ v.factorization p := by
      have hsq : p ^ 2 ∣ v := by simpa [sq] using hdiv
      have := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hv_pos.ne').mpr hsq p
      simpa [hp.factorization_pow] using this
    omega
  have hv49 : v ≤ 49 := by
    have hv3 : v ^ 3 ≤ 120000 := by
      have : 1 * v ^ 3 ≤ u ^ 2 * v ^ 3 := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 u hu_pos)
      omega
    by_contra hc; push Not at hc
    have : 50 ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hu_le : u ≤ Nat.sqrt (120000 / (v * v * v)) := by
    rw [Nat.le_sqrt, ← sq]
    have hmul : u ^ 2 * (v * v * v) ≤ 120000 := by
      rw [show v * v * v = v ^ 3 by ring]
      omega
    exact Nat.le_div_iff_mul_le (by positivity) |>.mpr hmul
  -- Show u * v has two distinct prime factors, with the smaller ≤ 347
  obtain ⟨p1, hp1_mem, p2, hp2_mem, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < a.primeFactors.card)
  have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors hp2_mem
  have hd_uv : ∀ p ∈ a.primeFactors, p ∣ u * v := by
    intro p hp_m
    have hp := Nat.prime_of_mem_primeFactors hp_m
    have hpa : p ∣ u ^ 2 * v ^ 3 := by rw [← hdeq]; exact Nat.dvd_of_mem_primeFactors hp_m
    rcases hp.dvd_mul.mp hpa with hpu | hpv
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpu) v
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpv) u
  have hp1_uv : p1 ∣ u * v := hd_uv p1 hp1_mem
  have hp2_uv : p2 ∣ u * v := hd_uv p2 hp2_mem
  have hp1_le : p1 ≤ 347 := by
    have hge2 : 2 ≤ a.factorization p1 := hpow p1 hp1_mem
    have hsq : p1 ^ 2 ∣ a := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp1.ne_zero) ha0.ne').mp (by
      intro q
      rw [hp1.factorization_pow, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact hge2
      · omega)
    have : p1 ^ 2 ≤ 120000 := (Nat.le_of_dvd ha0 hsq).trans hle
    nlinarith
  have hnotpp : isPrimePowLe (u * v) = false :=
    isPrimePowLe_eq_false (by positivity) hp1 hp2 hne hp1_uv hp2_uv hp1_le
  unfold listPmulti
  rw [List.mem_flatMap]
  refine ⟨v, mem_sqfLe49 hv_pos hv49 hv_sqf, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨u, List.mem_range'.mpr ⟨u - 1, by omega, by omega⟩, ?_⟩
  simp only [hnotpp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have : u * u * (v * v * v) = u ^ 2 * v ^ 3 := by ring
  omega

/-! ### Extract the 3 checks from `allFiniteChecks_true` -/

private lemma okSmall_true :
    ∀ L, 7 ≤ L → L < 540 → checkSmallL (buildSmallTree 11 0 0).1 listPmulti L = true := by
  intro L hL7 hL540
  have h := allFiniteChecks_true
  unfold runAllFiniteChecks at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.1.1.1 L (List.mem_range'.mpr ⟨L - 7, by omega, by omega⟩)

private lemma okBlocks_true :
    checkBlocks (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 listPmulti blockKs = true := by
  have h := allFiniteChecks_true
  unfold runAllFiniteChecks at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.2

private lemma okS0_true :
    ∀ n, 5 ≤ n → n ≤ 13 → checkS0 (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 listPmulti n = true := by
  intro n hn5 hn13
  have h := allFiniteChecks_true
  unfold runAllFiniteChecks at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.1.2 n (List.mem_range'.mpr ⟨n - 5, by omega, by omega⟩)

private lemma okPmMid_card :
    (listPmulti.filter (fun a => 3600 < a && a ≤ 12000)).length = 78 := by
  have h := allFiniteChecks_true
  unfold runAllFiniteChecks at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

private lemma okPmMid_inv :
    ((listPmulti.filter (fun a => 3600 < a && a ≤ 12000)).map (fun a => (10 ^ 9 + a - 1) / a)).sum ≤ 11600000 := by
  have h := allFiniteChecks_true
  unfold runAllFiniteChecks at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

lemma mem_listPm3600All {a : Nat} (ha0 : 0 < a) (ha3600 : a ≤ 3600)
    (hpow : ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p)
    (hcard : 2 ≤ a.primeFactors.card) :
    a ∈ listPm3600All := by
  have h := allFiniteChecks_true
  unfold runAllFiniteChecks at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2 a (mem_listPmulti ha0 hpow hcard (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hall
  rcases hall with hgt | hmem
  · omega
  · exact hmem

private lemma find_block {L : Nat} (hL540 : 540 ≤ L) (hL : L < 120000) :
    ∃ k0 k1 : Nat, 18 ≤ k0 ∧ k0 < k1 ∧ k1 ≤ 4000 ∧ 30 * k0 ≤ L ∧ L ≤ 30 * k1 ∧
      (listPsq.foldl (fun acc a => acc + termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1) a) 0 <
        (build30Tree 13 0 0).1.get 13 (2 * k0 - 1) - (build30Tree 13 0 0).1.get 13 k1) ∧
      (listPpow3.foldl (fun acc a => acc + termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1) a) 0 <
        (build30Tree 13 0 0).1.get 13 (2 * k0 - 1) - (build30Tree 13 0 0).1.get 13 k1) ∧
      (listPmulti.foldl (fun acc a => acc + termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1) a) 0 <
        (build30Tree 13 0 0).1.get 13 (2 * k0 - 1) - (build30Tree 13 0 0).1.get 13 k1) := by
  set tSmall := (buildSmallTree 11 0 0).1
  set t30 := (build30Tree 13 0 0).1
  have hwalk : ∀ (ks : List Nat) (kfirst klast : Nat),
      ks.head? = some kfirst → ks.getLast? = some klast →
      (∀ k ∈ ks, 18 ≤ k ∧ k ≤ 4000) →
      ks.Pairwise (· < ·) →
      checkBlocks tSmall t30 listPmulti ks = true →
      30 * kfirst ≤ L → L < 30 * klast →
      ∃ k0 k1 : Nat, 18 ≤ k0 ∧ k0 < k1 ∧ k1 ≤ 4000 ∧ 30 * k0 ≤ L ∧ L ≤ 30 * k1 ∧
        (listPsq.foldl (fun acc a => acc + termBlock tSmall t30 (30 * k0) (30 * k1) a) 0 <
          t30.get 13 (2 * k0 - 1) - t30.get 13 k1) ∧
        (listPpow3.foldl (fun acc a => acc + termBlock tSmall t30 (30 * k0) (30 * k1) a) 0 <
          t30.get 13 (2 * k0 - 1) - t30.get 13 k1) ∧
        (listPmulti.foldl (fun acc a => acc + termBlock tSmall t30 (30 * k0) (30 * k1) a) 0 <
          t30.get 13 (2 * k0 - 1) - t30.get 13 k1) := by
    intro ks
    induction ks with
    | nil => intro _ _ h; simp at h
    | cons k0 rest ih =>
      intro kfirst klast hhead hlast hbd hpwise hchk hlo hhi
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; omega
      | cons k1 tail =>
        unfold checkBlocks at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hk01 : k0 < k1 := (List.pairwise_cons.mp hpwise).1 k1 List.mem_cons_self
        have hk0_bd := hbd k0 List.mem_cons_self
        have hk1_bd := hbd k1 (List.mem_cons_of_mem _ List.mem_cons_self)
        by_cases hL1 : L ≤ 30 * k1
        · exact ⟨k0, k1, hk0_bd.1, hk01, hk1_bd.2, hlo, hL1, hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩
        · push Not at hL1
          exact ih k1 klast rfl (by simpa [List.getLast?_cons] using hlast)
            (fun k hk => hbd k (List.mem_cons_of_mem _ hk))
            (List.pairwise_cons.mp hpwise).2 hchk.2 (by omega) hhi
  have hbd : ∀ k ∈ blockKs, 18 ≤ k ∧ k ≤ 4000 := by
    have hdec : blockKs.all (fun k => decide (18 ≤ k && k ≤ 4000)) = true := by decide
    intro k hk
    have := List.all_eq_true.mp hdec k hk
    simp only [decide_eq_true_eq, Bool.and_eq_true] at this
    exact this
  have hpw : blockKs.Pairwise (· < ·) := by decide
  exact hwalk blockKs 18 4000 rfl rfl hbd hpw okBlocks_true (by omega) (by omega)

/-- Generic block upper bound for any `S ⊆ Llist` when `30 * k0 ≤ L ≤ 30 * k1`. -/
private lemma finite_block_lt {L k0 k1 : Nat} (hk0 : 18 ≤ k0) (hk01 : k0 < k1) (hk1 : k1 ≤ 4000)
    (hlo : 30 * k0 ≤ L) (hhi : L ≤ 30 * k1)
    (S : Finset Nat) (Llist : List Nat)
    (hS_pos : ∀ a ∈ S, 2 ≤ a ∧ a < L)
    (hS_sub : ∀ a ∈ S, a ∈ Llist)
    (hlt : Llist.foldl (fun acc a => acc + termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1) a) 0 <
      (build30Tree 13 0 0).1.get 13 (2 * k0 - 1) - (build30Tree 13 0 0).1.get 13 k1) :
    ∑ a ∈ S, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  rw [foldl_add_eq_sum, zero_add] at hlt
  have hrhs : (build30Tree 13 0 0).1.get 13 (2 * k0 - 1) - (build30Tree 13 0 0).1.get 13 k1 ≤
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
    rw [t30_eq_piNat (by omega), t30_eq_piNat (by omega), card_primes_Ioc_eq_sub (by omega)]
    have h1 : piNat (30 * (2 * k0 - 1) - 1) ≤ piNat (2 * L - 2) := piNat_mono (by omega)
    have h2 : piNat (L - 1) ≤ piNat (30 * k1 - 1) := piNat_mono (by omega)
    omega
  have hlhs : ∑ a ∈ S, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card ≤
      (Llist.map (termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1))).sum := by
    calc ∑ a ∈ S, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card
        ≤ ∑ a ∈ S, termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1) a := by
          apply sum_le_sum
          intro a ha
          have ⟨ha2, haL⟩ := hS_pos a ha
          have haB1 : a < 30 * k1 := by omega
          unfold termBlock
          rw [if_neg (by omega : ¬ a ≥ 30 * k1)]
          set hiQ := (2 * (30 * k1) - 1) / a
          by_cases hhiQ2 : hiQ < 2
          · rw [if_pos hhiQ2]
            have hle1 : (2 * L - 1) / a ≤ 1 := by
              have : (2 * L - 1) / a ≤ hiQ := Nat.div_le_div_right (by omega)
              omega
            have hemp : (Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro q hq hp
              have hqle : q ≤ 1 := (mem_Ioc.mp hq).2.trans hle1
              have := hp.two_le; omega
            rw [hemp, card_empty]
          · rw [if_neg hhiQ2]
            rw [card_primes_Ioc_eq_sub (Nat.div_le_div_right (by omega))]
            have hhi_le : piNat ((2 * L - 1) / a) ≤
                piHiFn (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 hiQ := by
              have h1 : piNat ((2 * L - 1) / a) ≤ piNat hiQ := piNat_mono (Nat.div_le_div_right (by omega))
              have hhiQ_bd : hiQ ≤ 239969 := by
                have : hiQ ≤ (2 * (30 * 4000) - 1) / 2 :=
                  (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left ha2 (by omega))
                omega
              exact h1.trans (piNat_le_piHiFn hhiQ_bd)
            have hlo_ge : piLoFn (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 ((30 * k0 - 1) / a) ≤
                piNat ((L - 1) / a) := by
              have hlo_bd : (30 * k0 - 1) / a ≤ 239999 := by
                have : (30 * k0 - 1) / a ≤ 30 * 4000 := (Nat.div_le_self _ _).trans (by omega)
                omega
              exact (piLoFn_le_piNat hlo_bd).trans (piNat_mono (Nat.div_le_div_right (by omega)))
            omega
      _ ≤ (Llist.map (termBlock (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (30 * k0) (30 * k1))).sum :=
          sum_finset_le_list_map_sum S Llist _ hS_sub
  omega

/-- Generic small-`L` upper bound for `S ⊆ Llist` when `7 ≤ L < 540`. -/
private lemma finite_small_lt {L : Nat} (hL7 : 7 ≤ L) (h540 : L < 540)
    (S : Finset Nat) (Llist : List Nat)
    (hS_pos : ∀ a ∈ S, 2 ≤ a ∧ a < L)
    (hS_sub : ∀ a ∈ S, a ∈ Llist)
    (hlt : Llist.foldl (fun acc a => acc + termListSmall (buildSmallTree 11 0 0).1 L a) 0 <
      (buildSmallTree 11 0 0).1.get 11 (2 * L - 2) - (buildSmallTree 11 0 0).1.get 11 (L - 1)) :
    ∑ a ∈ S, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  rw [foldl_add_eq_sum, zero_add] at hlt
  have hrhs : (buildSmallTree 11 0 0).1.get 11 (2 * L - 2) - (buildSmallTree 11 0 0).1.get 11 (L - 1) =
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
    rw [tSmall_eq_piNat (by omega), tSmall_eq_piNat (by omega), card_primes_Ioc_eq_sub (by omega)]
  rw [hrhs] at hlt
  have hle : ∑ a ∈ S, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card ≤
      (Llist.map (termListSmall (buildSmallTree 11 0 0).1 L)).sum := by
    calc _ ≤ ∑ a ∈ S, termListSmall (buildSmallTree 11 0 0).1 L a := by
          apply sum_le_sum; intro a ha
          have ⟨ha2, haL⟩ := hS_pos a ha
          unfold termListSmall
          rw [if_neg (by omega : ¬ a ≥ L)]
          set hiQ := (2 * L - 1) / a
          set loQ := (L - 1) / a
          have hhi_lt : hiQ < 2048 := (Nat.div_le_self _ _).trans_lt (by omega)
          have hlo_lt : loQ < 2048 := (Nat.div_le_self _ _).trans_lt (by omega)
          by_cases hle' : hiQ ≤ loQ
          · rw [if_pos hle']
            have hemp : (Ioc loQ hiQ).filter Nat.Prime = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro q hq; simp only [mem_Ioc] at hq; omega
            rw [hemp, card_empty]
          · rw [if_neg hle', tSmall_eq_piNat hhi_lt, tSmall_eq_piNat hlo_lt,
              ← card_primes_Ioc_eq_sub (by omega)]
      _ ≤ (Llist.map (termListSmall (buildSmallTree 11 0 0).1 L)).sum :=
          sum_finset_le_list_map_sum S Llist _ hS_sub
  omega

/-- Finite theorem for `P_sq` on `7 ≤ L < 120000` (with `q ≠ p`, and `q ≥ 3` if `L ∈ {12, 15}`). -/
theorem finite_Psq_lt {L : Nat} (hL7 : 7 ≤ L) (hL : L < 120000) :
    let minQ := if L = 12 ∨ L = 15 then 3 else 2
    ∑ p ∈ (Icc 2 (L - 1)).filter (fun p => p.Prime ∧ p ^ 2 < L),
      ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter
        (fun q => q.Prime ∧ q ≠ p ∧ minQ ≤ q)).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  intro minQ
  by_cases h540 : L < 540
  · have hchk := okSmall_true L hL7 h540
    unfold checkSmallL at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hlt := hchk.1.1
    rw [foldl_add_eq_sum, zero_add] at hlt
    have hrhs : (buildSmallTree 11 0 0).1.get 11 (2 * L - 2) - (buildSmallTree 11 0 0).1.get 11 (L - 1) =
        ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
      rw [tSmall_eq_piNat (by omega), tSmall_eq_piNat (by omega), card_primes_Ioc_eq_sub (by omega)]
    rw [hrhs] at hlt
    set S := (Icc 2 (L - 1)).filter (fun p => p.Prime ∧ p ^ 2 < L)
    set skip2 := (L == 12 || L == 15)
    have hsub : ∀ p ∈ S, p ∈ primesLe347 := by
      intro p hp
      have ⟨_, hprime, hsq⟩ := mem_filter.mp hp
      exact mem_primesLe347 hprime (by nlinarith)
    have hle : ∑ p ∈ S, ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter
          (fun q => q.Prime ∧ q ≠ p ∧ minQ ≤ q)).card ≤
        (primesLe347.map (termPsqSmall (buildSmallTree 11 0 0).1 L skip2)).sum := by
      calc _ ≤ ∑ p ∈ S, termPsqSmall (buildSmallTree 11 0 0).1 L skip2 p := by
            apply sum_le_sum; intro p hp
            have ⟨_, hprime, hsq⟩ := mem_filter.mp hp
            have ha_eq : p * p = p ^ 2 := by ring
            unfold termPsqSmall
            dsimp only
            rw [ha_eq, if_neg (by omega : ¬ p ^ 2 ≥ L)]
            set hiQ := (2 * L - 1) / p ^ 2
            set loQ := (L - 1) / p ^ 2
            set loQ' := if skip2 && loQ < 2 then 2 else loQ
            have hhi_lt : hiQ < 2048 := (Nat.div_le_self _ _).trans_lt (by omega)
            have hlo'_lt : loQ' < 2048 := by
              dsimp only [loQ']
              split_ifs
              · omega
              · exact (Nat.div_le_self _ _).trans_lt (by omega)
            have hsubQ : (Ioc loQ hiQ).filter (fun q => q.Prime ∧ q ≠ p ∧ minQ ≤ q) ⊆
                ((Ioc loQ' hiQ).filter Nat.Prime).erase p := by
              intro q hq
              simp only [mem_filter, mem_Ioc, mem_erase] at hq ⊢
              refine ⟨hq.2.2.1, ⟨?_, hq.1.2⟩, hq.2.1⟩
              dsimp only [loQ']
              split_ifs with hs
              · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, skip2] at hs
                have hmin3 : minQ = 3 := by dsimp [minQ]; rw [if_pos hs.1]
                omega
              · exact hq.1.1
            have hcard1 := card_le_card hsubQ
            by_cases hhi_le : hiQ ≤ loQ'
            · rw [if_pos hhi_le]
              have hemp : (Ioc loQ' hiQ).filter Nat.Prime = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro q hq; simp only [mem_Ioc] at hq; omega
              rw [hemp, erase_empty, card_empty] at hcard1
              exact hcard1
            · rw [if_neg hhi_le, tSmall_eq_piNat hhi_lt, tSmall_eq_piNat hlo'_lt,
                ← card_primes_Ioc_eq_sub (by omega)]
              by_cases hpin : loQ' < p ∧ p ≤ hiQ
              · have hb : (decide (loQ' < p) && decide (p ≤ hiQ)) = true := by
                  simp [hpin.1, hpin.2]
                rw [if_pos hb]
                have hp_mem : p ∈ (Ioc loQ' hiQ).filter Nat.Prime :=
                  mem_filter.mpr ⟨mem_Ioc.mpr hpin, hprime⟩
                rw [card_erase_of_mem hp_mem] at hcard1
                exact hcard1
              · have hb : ¬ (decide (loQ' < p) && decide (p ≤ hiQ)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hpin
                rw [if_neg hb]
                exact hcard1.trans (card_erase_le)
        _ ≤ (primesLe347.map (termPsqSmall (buildSmallTree 11 0 0).1 L skip2)).sum :=
            sum_finset_le_list_map_sum S primesLe347 _ hsub
    omega
  · push Not at h540
    obtain ⟨k0, k1, hk0, hk01, hk1, hlo, hhi, hsq, _, _⟩ := find_block h540 hL
    set Sp := (Icc 2 (L - 1)).filter (fun p => p.Prime ∧ p ^ 2 < L)
    set Sa := Sp.image (fun p => p ^ 2)
    have hsum_eq : ∑ p ∈ Sp, ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter
          (fun q => q.Prime ∧ q ≠ p ∧ minQ ≤ q)).card ≤
        ∑ a ∈ Sa, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card := by
      rw [sum_image (fun p1 _ p2 _ h => by nlinarith)]
      apply sum_le_sum; intro p _
      exact card_le_card (fun q hq => by simp only [mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
    refine hsum_eq.trans_lt (finite_block_lt hk0 hk01 hk1 hlo hhi Sa listPsq ?_ ?_ hsq)
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      have ⟨_, hprime, hsq'⟩ := mem_filter.mp hp
      exact ⟨by nlinarith [hprime.two_le], hsq'⟩
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      have ⟨_, hprime, hsq'⟩ := mem_filter.mp hp
      exact mem_listPsq hprime (by omega)

section
open scoped Classical
/-- Finite theorem for `P_pow3` on `7 ≤ L < 120000`. -/
theorem finite_Ppow3_lt {L : Nat} (hL7 : 7 ≤ L) (hL : L < 120000) :
    ∑ a ∈ (Icc 2 (L - 1)).filter (fun a => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e),
      ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  set S := (Icc 2 (L - 1)).filter (fun a => ∃ p e, p.Prime ∧ 3 ≤ e ∧ a = p ^ e)
  have hS_pos : ∀ a ∈ S, 2 ≤ a ∧ a < L := fun a ha => by
    have ⟨hI, _⟩ := mem_filter.mp ha; have := mem_Icc.mp hI; omega
  have hS_sub : ∀ a ∈ S, a ∈ listPpow3 := fun a ha => by
    obtain ⟨hI, p, e, hp, he, rfl⟩ := mem_filter.mp ha
    have := mem_Icc.mp hI
    exact mem_listPpow3 hp he (by omega)
  by_cases h540 : L < 540
  · have hchk := okSmall_true L hL7 h540
    unfold checkSmallL at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact finite_small_lt hL7 h540 S listPpow3 hS_pos hS_sub hchk.1.2
  · push Not at h540
    obtain ⟨k0, k1, hk0, hk01, hk1, hlo, hhi, _, hp3, _⟩ := find_block h540 hL
    exact finite_block_lt hk0 hk01 hk1 hlo hhi S listPpow3 hS_pos hS_sub hp3
end

/-- Finite theorem for `P_multi` on `7 ≤ L < 120000`. -/
theorem finite_Pmulti_lt {L : Nat} (hL7 : 7 ≤ L) (hL : L < 120000) :
    ∑ a ∈ (Icc 2 (L - 1)).filter
        (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card),
      ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card <
      ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  set S := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  have hS_pos : ∀ a ∈ S, 2 ≤ a ∧ a < L := fun a ha => by
    have ⟨hI, _⟩ := mem_filter.mp ha; have := mem_Icc.mp hI; omega
  have hS_sub : ∀ a ∈ S, a ∈ listPmulti := fun a ha => by
    obtain ⟨hI, hpow, hcard⟩ := mem_filter.mp ha
    have := mem_Icc.mp hI
    exact mem_listPmulti (by omega) hpow hcard (by omega)
  by_cases h540 : L < 540
  · have hchk := okSmall_true L hL7 h540
    unfold checkSmallL at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact finite_small_lt hL7 h540 S listPmulti hS_pos hS_sub hchk.2
  · push Not at h540
    obtain ⟨k0, k1, hk0, hk01, hk1, hlo, hhi, _, _, hpm⟩ := find_block h540 hL
    exact finite_block_lt hk0 hk01 hk1 hlo hhi S listPmulti hS_pos hS_sub hpm

/-- Finite theorem for `s = 0` on `5 ≤ n ≤ 13`: powerful numbers in `[2^(n-1), 2^n - 1]` < primes. -/
theorem finite_s0_lt {n : Nat} (hn5 : 5 ≤ n) (hn13 : n ≤ 13) :
    ((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter
      (fun a => 2 ≤ a ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p)).card <
    ((Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter Nat.Prime).card := by
  have hchk := okS0_true n hn5 hn13
  unfold checkS0 at hchk
  simp only [decide_eq_true_eq, one_shiftLeft] at hchk
  rw [foldl_add_eq_sum, foldl_add_eq_sum, foldl_add_eq_sum, zero_add, zero_add, zero_add] at hchk
  set lo := 2 ^ (n - 1)
  set hi := 2 ^ n - 1
  have hlo16 : 16 ≤ lo := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hlo_le_hi : lo ≤ hi := by dsimp [lo, hi]; omega
  have hhi_le : hi ≤ 8191 := by
    have : 2 ^ n ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) hn13
    omega
  have hrhs : piLoFn (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 hi -
      piHiFn (buildSmallTree 11 0 0).1 (build30Tree 13 0 0).1 (lo - 1) ≤
      ((Icc lo hi).filter Nat.Prime).card := by
    have hIcc_Ioc : Icc lo hi = Ioc (lo - 1) hi := by ext m; simp only [mem_Icc, mem_Ioc]; omega
    rw [hIcc_Ioc, card_primes_Ioc_eq_sub (by omega)]
    have h1 := piLoFn_le_piNat (x := hi) (by omega)
    have h2 := piNat_le_piHiFn (x := lo - 1) (by omega)
    omega
  set S := (Icc lo hi).filter (fun a => 2 ≤ a ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p)
  have hsub : ∀ a ∈ S, a ∈ listPsq ++ listPpow3 ++ listPmulti := by
    intro a ha
    obtain ⟨hI, ha2, hpow⟩ := mem_filter.mp ha
    have ha_le : a ≤ 120000 := (mem_Icc.mp hI).2.trans (by omega)
    have ha_pf : 1 ≤ a.primeFactors.card := by
      rw [Finset.one_le_card]
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩⟩
    by_cases hc2 : 2 ≤ a.primeFactors.card
    · exact List.mem_append_right _ (mem_listPmulti (by omega) hpow hc2 ha_le)
    · have hc1 : a.primeFactors.card = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
      have hp_mem : p ∈ a.primeFactors := by rw [hp_eq]; exact mem_singleton_self p
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have ha_eq : a = p ^ a.factorization p := by
        have hfa := Nat.factorization_prod_pow_eq_self (by omega : a ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization, hp_eq, prod_singleton] at hfa
        exact hfa.symm
      have he2 : 2 ≤ a.factorization p := hpow p hp_mem
      by_cases he : a.factorization p = 2
      · rw [ha_eq, he]
        exact List.mem_append_left _ (List.mem_append_left _ (mem_listPsq hp (by rw [← he, ← ha_eq]; exact ha_le)))
      · rw [ha_eq]
        exact List.mem_append_left _ (List.mem_append_right _ (mem_listPpow3 hp (by omega) (by rw [← ha_eq]; exact ha_le)))
  have hcard_le : S.card ≤
      (listPsq.map (termS0 lo hi)).sum + (listPpow3.map (termS0 lo hi)).sum + (listPmulti.map (termS0 lo hi)).sum := by
    have h1 : S.card = ∑ a ∈ S, termS0 lo hi a := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun a ha => ?_
      have hI := mem_Icc.mp (mem_filter.mp ha).1
      unfold termS0; simp [hI.1, hI.2]
    rw [h1]
    have h2 := sum_finset_le_list_map_sum S (listPsq ++ listPpow3 ++ listPmulti) (termS0 lo hi) hsub
    simp only [List.map_append, List.sum_append] at h2
    exact h2
  omega

/-- Helper bound for `P_multi` on `(3600, 12000]` used by Section 3 (`[120000, 250000]`):
`card ≤ 78` and `∑ 1/a ≤ 0.0116`. -/
def listPmMid : List Nat := listPmulti.filter (fun a => 3600 < a && a ≤ 12000)

lemma pmMid_card_and_sum (S : Finset Nat)
    (hS : ∀ a ∈ S, 3600 < a ∧ a ≤ 12000 ∧
      (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card) :
    S.card ≤ 78 ∧ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ 0.0116 := by
  have hsub : ∀ a ∈ S, a ∈ listPmMid := by
    intro a ha
    obtain ⟨hlo, hhi, hpow, hcard⟩ := hS a ha
    unfold listPmMid
    rw [List.mem_filter]
    exact ⟨mem_listPmulti (by omega) hpow hcard (by omega), by simp [hlo, hhi]⟩
  constructor
  · have h1 : S.card ≤ listPmMid.toFinset.card :=
      card_le_card (fun a ha => List.mem_toFinset.mpr (hsub a ha))
    have h2 : listPmMid.toFinset.card ≤ listPmMid.length := List.toFinset_card_le listPmMid
    have h3 : listPmMid.length = 78 := okPmMid_card
    omega
  · have hstep : ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤
        ((∑ a ∈ S, (10 ^ 9 + a - 1) / a : Nat) : ℝ) / (10 ^ 9 : ℝ) := by
      rw [Nat.cast_sum, sum_div]
      apply sum_le_sum
      intro a ha
      have ha_pos : 0 < a := by have := (hS a ha).1; omega
      have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hceil : 10 ^ 9 ≤ ((10 ^ 9 + a - 1) / a) * a := by
        have h := Nat.div_add_mod (10 ^ 9 + a - 1) a
        have hmod : (10 ^ 9 + a - 1) % a < a := Nat.mod_lt _ ha_pos
        rw [mul_comm] at h; omega
      have hceil_r : (10 ^ 9 : ℝ) ≤ (((10 ^ 9 + a - 1) / a : Nat) : ℝ) * (a : ℝ) := by
        exact_mod_cast hceil
      rw [div_le_div_iff₀ har (by positivity)]
      linarith
    have hsum_le : ∑ a ∈ S, (10 ^ 9 + a - 1) / a ≤ 11600000 :=
      (sum_finset_le_list_map_sum S listPmMid (fun a => (10 ^ 9 + a - 1) / a) hsub).trans okPmMid_inv
    have hsum_r : ((∑ a ∈ S, (10 ^ 9 + a - 1) / a : Nat) : ℝ) ≤ 11600000 := by exact_mod_cast hsum_le
    calc ∑ a ∈ S, (1 : ℝ) / (a : ℝ)
        ≤ ((∑ a ∈ S, (10 ^ 9 + a - 1) / a : Nat) : ℝ) / (10 ^ 9 : ℝ) := hstep
      _ ≤ 11600000 / (10 ^ 9 : ℝ) := by gcongr
      _ = 0.0116 := by norm_num

end Sec4

/-! ## Section 5: Fiber Decomposition & Proof of `OMA.R_oeis_a342172_R1.H1` -/

namespace Sec5

open Finset BigOperators OMA.S_oeis_a342172 Sec2 Sec3 Sec4

private lemma prod_primes_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hne : (∏ q ∈ S, q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hS' q hq).ne_zero
    rw [prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors, ih hS']
    ext q; simp

private lemma prod_primes_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p ∈ S) :
    (∏ q ∈ S, q).factorization p = 1 := by
  induction S using Finset.induction_on with
  | empty => simp at hp
  | @insert q S hqS ih =>
    have hqp : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hne : (∏ r ∈ S, r) ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (hS' r hr).ne_zero
    rw [prod_insert hqS, Nat.factorization_mul hqp.ne_zero hne, Finsupp.add_apply]
    rcases mem_insert.mp hp with rfl | hpS
    · have hnot : ¬ p ∣ ∏ r ∈ S, r := by
        intro hd
        obtain ⟨r, hrS, hpr⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hqp) _).mp hd
        have heq := (Nat.prime_dvd_prime_iff_eq hqp (hS' r hrS)).mp hpr
        subst heq; exact hqS hrS
      rw [hqp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot]
    · have hpp : p.Prime := hS' p hpS
      have hne_pq : p ≠ q := fun h => by subst h; exact hqS hpS
      have hnot : ¬ p ∣ q := fun hd => hne_pq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot, zero_add, ih hS' hpS]

private lemma sig_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    sig (∏ p ∈ S, p) = Multiset.replicate S.card 1 := by
  unfold sig
  rw [prod_primes_primeFactors hS]
  apply Multiset.eq_replicate.mpr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
  exact prod_primes_factorization hS hp

private lemma sig_prime {p : ℕ} (hp : p.Prime) : sig p = Multiset.replicate 1 1 := by
  have h := sig_prod_primes (S := {p}) (by intro q hq; simp at hq; subst hq; exact hp)
  simpa using h

private lemma factorization_powPart {m : ℕ} (_hm0 : m ≠ 0) :
    let P := m.primeFactors.filter (fun p => 1 < m.factorization p)
    let a := ∏ p ∈ P, p ^ m.factorization p
    a ≠ 0 ∧ a.primeFactors = P ∧ (∀ p ∈ P, a.factorization p = m.factorization p) ∧ sig a = (sig m).filter (fun e => 1 < e) := by
  intro P a
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have ha0 : a ≠ 0 := prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP_prime p hp).ne_zero
  have hfac_eq : ∀ q : ℕ, a.factorization q = if q ∈ P then m.factorization q else 0 := by
    intro q
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (∏ p ∈ S, p ^ m.factorization p).factorization q = if q ∈ S then m.factorization q else 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p S hpS ih =>
        intro hS
        have hpp : p.Prime := hS p (mem_insert_self p S)
        have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
        have hne1 : p ^ m.factorization p ≠ 0 := pow_ne_zero _ hpp.ne_zero
        have hne2 : (∏ r ∈ S, r ^ m.factorization r) ≠ 0 :=
          prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hS' r hr).ne_zero
        rw [prod_insert hpS, Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
          hpp.factorization_pow, Finsupp.single_apply, ih hS']
        by_cases hqp : p = q
        · subst hqp; simp [hpS]
        · have hqp' : ¬ q = p := fun h => hqp h.symm
          simp [hqp, hqp']
    exact hgen P hP_prime
  have hpf : a.primeFactors = P := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac_eq q]
    by_cases hq : q ∈ P
    · rw [if_pos hq]
      have hgt1 : 1 < m.factorization q := (mem_filter.mp hq).2
      simp [hq, show m.factorization q ≠ 0 by omega]
    · simp [hq]
  have hsig : sig a = (sig m).filter (fun e => 1 < e) := by
    unfold sig
    rw [hpf]
    have hmap_eq : (P.val.map fun p => a.factorization p) = (P.val.map fun p => m.factorization p) :=
      Multiset.map_congr rfl fun p hp => by rw [hfac_eq p, if_pos (show p ∈ P from hp)]
    rw [hmap_eq]
    have hfilt : P.val = m.primeFactors.val.filter (fun p => 1 < m.factorization p) := rfl
    rw [hfilt, Multiset.filter_map]
    rfl
  exact ⟨ha0, hpf, fun p hp => by rw [hfac_eq p, if_pos hp], hsig⟩

private lemma two_mul_L_bounds {n b0 : ℕ} (hn : 1 ≤ n) (hb0 : 0 < b0) :
    2 * ((2 ^ (n - 1) + b0 - 1) / b0) - 2 ≤ (2 ^ n - 1) / b0 ∧
    (2 ^ n - 1) / b0 ≤ 2 * ((2 ^ (n - 1) + b0 - 1) / b0) - 1 := by
  set L := (2 ^ (n - 1) + b0 - 1) / b0
  set R := (2 ^ n - 1) / b0
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  set q0 := 2 ^ (n - 1) / b0
  set r0 := 2 ^ (n - 1) % b0
  have hdiv : b0 * q0 + r0 = 2 ^ (n - 1) := Nat.div_add_mod (2 ^ (n - 1)) b0
  have hrmod : r0 < b0 := Nat.mod_lt _ hb0
  have h2pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  by_cases hr0 : r0 = 0
  · have hq0_pos : 1 ≤ q0 := by nlinarith
    have hL : L = q0 := by
      dsimp [L]
      have h1 : 2 ^ (n - 1) + b0 - 1 = b0 * q0 + (b0 - 1) := by omega
      rw [h1, Nat.mul_add_div hb0, Nat.div_eq_of_lt (by omega : b0 - 1 < b0), add_zero]
    have hR : R = 2 * q0 - 1 := by
      dsimp [R]
      have h1 : 2 ^ n - 1 = b0 * (2 * q0 - 1) + (b0 - 1) := by
        have hmul : b0 * (2 * q0 - 1) + b0 = 2 * (b0 * q0) := by
          have : b0 * (2 * q0 - 1) + b0 * 1 = b0 * (2 * q0 - 1 + 1) := (Nat.mul_add _ _ _).symm
          rw [mul_one, show 2 * q0 - 1 + 1 = 2 * q0 by omega] at this
          linarith
        omega
      rw [h1, Nat.mul_add_div hb0, Nat.div_eq_of_lt (by omega : b0 - 1 < b0), add_zero]
    omega
  · have hL : L = q0 + 1 := by
      dsimp [L]
      have h1 : 2 ^ (n - 1) + b0 - 1 = b0 * (q0 + 1) + (r0 - 1) := by
        have : b0 * (q0 + 1) = b0 * q0 + b0 := by ring
        omega
      rw [h1, Nat.mul_add_div hb0, Nat.div_eq_of_lt (by omega : r0 - 1 < b0), add_zero]
    have hR_lo : 2 * q0 ≤ R := by
      dsimp [R]
      rw [Nat.le_div_iff_mul_le hb0]
      have : 2 * q0 * b0 = 2 * (b0 * q0) := by ring
      omega
    have hR_hi : R ≤ 2 * q0 + 1 := by
      dsimp [R]
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb0).mpr (by
        rw [Nat.succ_eq_add_one]
        have : (2 * q0 + 1 + 1) * b0 = 2 * (b0 * q0) + 2 * b0 := by ring
        omega))
    omega

private lemma main_H1_s0 {n : ℕ} (hn5 : 5 ≤ n) {T : Multiset ℕ}
    (hs0 : T.count 1 = 0) :
    count n T < count n (Multiset.replicate 1 1) := by
  set I := Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)
  set M := I.filter fun m => sig m = T
  have h16 : 16 ≤ 2 ^ (n - 1) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM_sub : M ⊆ I.filter (fun a => 2 ≤ a ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) := by
    intro m hm
    obtain ⟨hmI, hmT⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hmI, ?_, ?_⟩
    · have hlo := (mem_Icc.mp hmI).1; omega
    · intro p hp
      have h1 : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hmem : m.factorization p ∈ T := by
        rw [← hmT]; exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
      have hne1 : m.factorization p ≠ 1 := by
        intro h1eq
        rw [h1eq] at hmem
        have : 0 < T.count 1 := Multiset.count_pos.mpr hmem
        omega
      omega
  have hP_sub : I.filter Nat.Prime ⊆ I.filter (fun m => sig m = Multiset.replicate 1 1) := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpI, sig_prime hpr⟩
  have hcard_M : count n T ≤ (I.filter (fun a => 2 ≤ a ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p)).card :=
    card_le_card hM_sub
  have hcard_P : (I.filter Nat.Prime).card ≤ count n (Multiset.replicate 1 1) :=
    card_le_card hP_sub
  by_cases hn13 : n ≤ 13
  · exact hcard_M.trans_lt ((finite_s0_lt hn5 hn13).trans_le hcard_P)
  · push Not at hn13
    have hpow_eq : I.filter (fun a => 2 ≤ a ∧ ∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) =
        I.filter IsPowerful := by
      ext a; simp only [mem_filter, IsPowerful]
      constructor
      · rintro ⟨hI, h2, hfac⟩; exact ⟨hI, by omega, hfac⟩
      · rintro ⟨hI, _, hfac⟩
        have hlo := (mem_Icc.mp hI).1
        exact ⟨hI, by omega, hfac⟩
    rw [hpow_eq] at hcard_M
    exact hcard_M.trans_lt ((analytic_s0_lt hn13).trans_le hcard_P)

private noncomputable def sqfPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => m.factorization p = 1)

private noncomputable def powPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 1 < m.factorization p), p ^ m.factorization p

private noncomputable def maxSqfP (m : ℕ) : ℕ :=
  if h : (sqfPrimes m).Nonempty then (sqfPrimes m).max' h else 0

private noncomputable def basePart (m : ℕ) : ℕ :=
  ∏ p ∈ (sqfPrimes m).erase (maxSqfP m), p

private def Lfn (n b0 : ℕ) : ℕ := (2 ^ (n - 1) + b0 - 1) / b0
private def Rfn (n b0 : ℕ) : ℕ := (2 ^ n - 1) / b0

private lemma decomp_member {n : ℕ} {T : Multiset ℕ} (hlarge : ∃ e ∈ T, 1 < e)
    (hs1 : 1 ≤ T.count 1) {m : ℕ} (hm : m ∈ (Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter fun m => sig m = T) :
    m = powPart m * basePart m * maxSqfP m ∧
    0 < basePart m ∧
    (maxSqfP m).Prime ∧
    ¬ maxSqfP m ∣ powPart m ∧
    4 ≤ powPart m ∧
    IsPowerful (powPart m) ∧
    sig (powPart m) = T.filter (fun e => 1 < e) ∧
    (basePart m).primeFactors = (sqfPrimes m).erase (maxSqfP m) ∧
    (∀ p ∈ (basePart m).primeFactors, p < maxSqfP m) ∧
    (basePart m).primeFactors.card = T.count 1 - 1 := by
  have hmI := (mem_filter.mp hm).1
  have hmT := (mem_filter.mp hm).2
  have hm0 : m ≠ 0 := by
    have h1 := (mem_Icc.mp hmI).1
    have h2 : 0 < 2 ^ (n - 1) := pow_pos (by norm_num) _
    omega
  have hsqf_card : (sqfPrimes m).card = T.count 1 := by
    have h1 : (sqfPrimes m).card = (sig m).count 1 := by
      unfold sig sqfPrimes
      rw [Finset.card_def, Multiset.count_eq_card_filter_eq]
      have : (m.primeFactors.val.map fun p => m.factorization p).filter (1 = ·) =
          (m.primeFactors.val.filter fun p => m.factorization p = 1).map (fun p => m.factorization p) := by
        rw [Multiset.filter_map]; congr 1; ext p; simp [eq_comm]
      rw [this, Multiset.card_map]; rfl
    rw [h1, hmT]
  have hne : (sqfPrimes m).Nonempty := Finset.card_pos.mp (by omega)
  have hq_eq : maxSqfP m = (sqfPrimes m).max' hne := dif_pos hne
  have hq_mem : maxSqfP m ∈ sqfPrimes m := by rw [hq_eq]; exact Finset.max'_mem _ hne
  have hq_pf : maxSqfP m ∈ m.primeFactors := (mem_filter.mp hq_mem).1
  have hq_fac : m.factorization (maxSqfP m) = 1 := (mem_filter.mp hq_mem).2
  have hq_prime : (maxSqfP m).Prime := Nat.prime_of_mem_primeFactors hq_pf
  obtain ⟨ha0, ha_pf, ha_fac, ha_sig⟩ := factorization_powPart hm0
  change powPart m ≠ 0 at ha0
  change (powPart m).primeFactors = m.primeFactors.filter (fun p => 1 < m.factorization p) at ha_pf
  change ∀ p ∈ m.primeFactors.filter (fun p => 1 < m.factorization p), (powPart m).factorization p = m.factorization p at ha_fac
  change sig (powPart m) = (sig m).filter (fun e => 1 < e) at ha_sig
  have hbase_primes : ∀ p ∈ (sqfPrimes m).erase (maxSqfP m), p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase hp)).1
  have hb0_pf : (basePart m).primeFactors = (sqfPrimes m).erase (maxSqfP m) :=
    prod_primes_primeFactors hbase_primes
  have hb0_pos : 0 < basePart m := prod_pos fun p hp => (hbase_primes p hp).pos
  have hm_eq : m = powPart m * basePart m * maxSqfP m := by
    have hfull := (Nat.prod_factorization_pow_eq_self hm0).symm
    conv_lhs => rw [hfull]
    rw [Finsupp.prod, Nat.support_factorization]
    have hsplit1 : m.primeFactors = m.primeFactors.filter (fun p => 1 < m.factorization p) ∪ sqfPrimes m := by
      ext p; simp only [sqfPrimes, mem_union, mem_filter]
      constructor
      · intro hp
        have h1 : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        by_cases hgt : 1 < m.factorization p
        · exact Or.inl ⟨hp, hgt⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj1 : Disjoint (m.primeFactors.filter (fun p => 1 < m.factorization p)) (sqfPrimes m) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [sqfPrimes, mem_filter] at h1 h2; omega
    rw [hsplit1, prod_union hdisj1]
    have hsqf_prod : ∏ p ∈ sqfPrimes m, p ^ m.factorization p = basePart m * maxSqfP m := by
      have h1 : ∏ p ∈ sqfPrimes m, p ^ m.factorization p = ∏ p ∈ sqfPrimes m, p :=
        prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, pow_one]
      rw [h1, ← Finset.mul_prod_erase (sqfPrimes m) (fun p => p) hq_mem, mul_comm]; rfl
    rw [hsqf_prod, mul_assoc]; rfl
  have hndvd : ¬ maxSqfP m ∣ powPart m := by
    intro hd
    have hmem_pf : maxSqfP m ∈ (powPart m).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hd, ha0⟩
    rw [ha_pf, mem_filter] at hmem_pf
    omega
  have ha_ge4 : 4 ≤ powPart m := by
    obtain ⟨e, heT, he1⟩ := hlarge
    rw [← hmT] at heT
    obtain ⟨p, hp_pf, hp_e⟩ := Multiset.mem_map.mp heT
    have hp_mem : p ∈ m.primeFactors.filter (fun q => 1 < m.factorization q) :=
      mem_filter.mpr ⟨hp_pf, by omega⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have h4 : 4 ≤ p ^ m.factorization p := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hpp.two_le 2
        _ ≤ p ^ m.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
    have hdvd : p ^ m.factorization p ∣ powPart m := Finset.dvd_prod_of_mem _ hp_mem
    exact h4.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd)
  have ha_pow : IsPowerful (powPart m) := by
    refine ⟨by omega, fun p hp => ?_⟩
    rw [ha_pf] at hp
    rw [ha_fac p hp]
    exact (mem_filter.mp hp).2
  have hlt_q : ∀ p ∈ (basePart m).primeFactors, p < maxSqfP m := by
    intro p hp
    rw [hb0_pf] at hp
    have hp_ne : p ≠ maxSqfP m := ne_of_mem_erase hp
    have hp_le : p ≤ maxSqfP m := by rw [hq_eq]; exact Finset.le_max' _ p (mem_of_mem_erase hp)
    omega
  refine ⟨hm_eq, hb0_pos, hq_prime, hndvd, ha_ge4, ha_pow, by rw [ha_sig, hmT], hb0_pf, hlt_q, ?_⟩
  rw [hb0_pf, card_erase_of_mem hq_mem, hsqf_card]

private lemma fiber_rhs_inj {n : ℕ} (hn5 : 5 ≤ n) {T : Multiset ℕ}
    (hlarge : ∃ e ∈ T, 1 < e) (hs1 : 1 ≤ T.count 1) :
    let M := (Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter fun m => sig m = T
    let B0 := M.image basePart
    ∑ b0 ∈ B0, ((Ioc (Lfn n b0 - 1) (2 * Lfn n b0 - 2)).filter Nat.Prime).card ≤
      count n (Multiset.replicate (T.count 1) 1) := by
  intro M B0
  let Ssig := B0.sigma (fun b0 => (Ioc (Lfn n b0 - 1) (2 * Lfn n b0 - 2)).filter Nat.Prime)
  rw [← Finset.card_sigma, count]
  refine Finset.card_le_card_of_injOn (fun p => p.1 * p.2) ?_ ?_
  · intro ⟨b0, r⟩ hp
    simp only [Finset.mem_coe, mem_sigma, mem_filter, mem_Ioc] at hp
    obtain ⟨hb0, ⟨hrlo, hrhi⟩, hr_prime⟩ := hp
    obtain ⟨m0, hm0M, rfl⟩ := mem_image.mp hb0
    obtain ⟨hm0_eq, hb0_pos, _, _, ha0_4, _, _, hb0_pf, hlt_q0, hb0_card⟩ := decomp_member hlarge hs1 hm0M
    have h2L := two_mul_L_bounds (n := n) (b0 := basePart m0) (by omega) hb0_pos
    change 2 * Lfn n (basePart m0) - 2 ≤ Rfn n (basePart m0) ∧ Rfn n (basePart m0) ≤ 2 * Lfn n (basePart m0) - 1 at h2L
    have hm0I := mem_Icc.mp (mem_filter.mp hm0M).1
    have haq0_hi : powPart m0 * maxSqfP m0 ≤ Rfn n (basePart m0) :=
      (Nat.le_div_iff_mul_le hb0_pos).mpr (by nlinarith)
    have hq0_lt_L : maxSqfP m0 < Lfn n (basePart m0) := by
      have : 4 * maxSqfP m0 ≤ powPart m0 * maxSqfP m0 := Nat.mul_le_mul_right _ ha0_4
      omega
    have hr_gt_all : ∀ p ∈ (basePart m0).primeFactors, p < r := fun p hp => by
      have h1 := hlt_q0 p hp; omega
    have hr_mem_I : basePart m0 * r ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1) := by
      rw [mem_Icc]
      have hr_ge_L : Lfn n (basePart m0) ≤ r := by omega
      have hr_le_R : r ≤ Rfn n (basePart m0) := by omega
      constructor
      · have hdiv := Nat.div_add_mod (2 ^ (n - 1) + basePart m0 - 1) (basePart m0)
        have hmod : (2 ^ (n - 1) + basePart m0 - 1) % basePart m0 < basePart m0 := Nat.mod_lt _ hb0_pos
        have h2pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
        have h1 : 2 ^ (n - 1) ≤ basePart m0 * Lfn n (basePart m0) := by dsimp [Lfn]; omega
        exact h1.trans (Nat.mul_le_mul_left _ hr_ge_L)
      · exact ((Nat.le_div_iff_mul_le hb0_pos).mp hr_le_R).trans' (by rw [mul_comm])
    have hsig_br : sig (basePart m0 * r) = Multiset.replicate (T.count 1) 1 := by
      have hnot_mem : r ∉ (basePart m0).primeFactors := fun h => by have := hr_gt_all r h; omega
      have hS_primes : ∀ p ∈ insert r (basePart m0).primeFactors, p.Prime := fun p hp => by
        rcases mem_insert.mp hp with rfl | hp'
        · exact hr_prime
        · exact Nat.prime_of_mem_primeFactors hp'
      have hprod_eq : basePart m0 * r = ∏ p ∈ insert r (basePart m0).primeFactors, p := by
        rw [prod_insert hnot_mem, mul_comm, hb0_pf]; rfl
      rw [hprod_eq, sig_prod_primes hS_primes, card_insert_of_notMem hnot_mem, hb0_card,
        Nat.sub_add_cancel hs1]
    exact mem_filter.mpr ⟨hr_mem_I, hsig_br⟩
  · intro ⟨b1, r1⟩ h1 ⟨b2, r2⟩ h2 heq
    simp only [Finset.mem_coe, mem_sigma, mem_filter, mem_Ioc] at h1 h2
    dsimp only at heq
    have hmax : ∀ b r : ℕ, b ∈ B0 → Lfn n b - 1 < r → r ≤ 2 * Lfn n b - 2 → r.Prime →
        ∃ hne : (b * r).primeFactors.Nonempty, (b * r).primeFactors.max' hne = r := by
      intro b r hb hrlo _ hrp
      obtain ⟨m0, hm0M, rfl⟩ := mem_image.mp hb
      obtain ⟨hm0_eq, hb0_pos, _, _, ha0_4, _, _, _, hlt_q0, _⟩ := decomp_member hlarge hs1 hm0M
      have h2L := two_mul_L_bounds (n := n) (b0 := basePart m0) (by omega) hb0_pos
      change 2 * Lfn n (basePart m0) - 2 ≤ Rfn n (basePart m0) ∧ Rfn n (basePart m0) ≤ 2 * Lfn n (basePart m0) - 1 at h2L
      have hm0I := mem_Icc.mp (mem_filter.mp hm0M).1
      have haq0_hi : powPart m0 * maxSqfP m0 ≤ Rfn n (basePart m0) :=
        (Nat.le_div_iff_mul_le hb0_pos).mpr (by nlinarith)
      have hr_gt_all : ∀ p ∈ (basePart m0).primeFactors, p < r := fun p hp => by
        have h1 := hlt_q0 p hp
        have : 4 * maxSqfP m0 ≤ powPart m0 * maxSqfP m0 := Nat.mul_le_mul_right _ ha0_4
        omega
      have hr_in : r ∈ (basePart m0 * r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, dvd_mul_left r _, mul_ne_zero hb0_pos.ne' hrp.ne_zero⟩
      refine ⟨⟨r, hr_in⟩, le_antisymm ?_ (Finset.le_max' _ r hr_in)⟩
      refine Finset.max'_le _ _ _ fun p hp => ?_
      rw [Nat.primeFactors_mul hb0_pos.ne' hrp.ne_zero, hrp.primeFactors, mem_union, mem_singleton] at hp
      rcases hp with hpb | rfl
      · exact (hr_gt_all p hpb).le
      · exact le_rfl
    obtain ⟨hne1, hmax1⟩ := hmax b1 r1 h1.1 h1.2.1.1 h1.2.1.2 h1.2.2
    obtain ⟨hne2, hmax2⟩ := hmax b2 r2 h2.1 h2.2.1.1 h2.2.1.2 h2.2.2
    have hr_eq : r1 = r2 := by
      rw [← hmax1, ← hmax2]
      congr 1; rw [heq]
    subst hr_eq
    have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_right h1.2.2.pos heq
    subst hb_eq; rfl

private lemma fiber_lt_Pmulti {L : ℕ} (hL7 : 7 ≤ L) {F : Finset ℕ}
    (hF : ∀ m ∈ F, powPart m < L ∧ 4 ≤ powPart m ∧ IsPowerful (powPart m) ∧
      2 ≤ (powPart m).primeFactors.card ∧
      maxSqfP m ∈ Ioc ((L - 1) / powPart m) ((2 * L - 1) / powPart m) ∧ (maxSqfP m).Prime)
    (hinj : ∀ m1 ∈ F, ∀ m2 ∈ F, powPart m1 = powPart m2 → maxSqfP m1 = maxSqfP m2 → m1 = m2) :
    F.card < ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  set Smulti := (Icc 2 (L - 1)).filter
    (fun a => (∀ p ∈ a.primeFactors, 2 ≤ a.factorization p) ∧ 2 ≤ a.primeFactors.card)
  have hF_le : F.card ≤ ∑ a ∈ Smulti, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun m => ⟨powPart m, maxSqfP m⟩) ?_ ?_
    · intro m hm
      obtain ⟨ha_lt, ha_4, ha_pow, hcard, hq_Ioc, hq_pr⟩ := hF m hm
      simp only [Finset.mem_coe, mem_sigma, Smulti, mem_filter, mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ha_pow.2, hcard⟩, hq_Ioc, hq_pr⟩
    · intro m1 h1 m2 h2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact hinj m1 h1 m2 h2 heq.1 heq.2
  by_cases hL120 : L < 120000
  · exact hF_le.trans_lt (finite_Pmulti_lt hL7 hL120)
  · push Not at hL120
    exact hF_le.trans_lt (analytic_Pmulti_lt hL120
      (fun a ha0 ha36 hpow hcard => mem_listPm3600All ha0 ha36 hpow hcard) pmMid_card_and_sum)

private lemma fiber_lt_Psq {L : ℕ} (hL7 : 7 ≤ L) {F : Finset ℕ}
    (hF : ∀ m ∈ F, powPart m < L ∧ 4 ≤ powPart m ∧ sig (powPart m) = {2} ∧
      ¬ maxSqfP m ∣ powPart m ∧
      maxSqfP m ∈ Ioc ((L - 1) / powPart m) ((2 * L - 1) / powPart m) ∧ (maxSqfP m).Prime ∧
      (L = 12 ∨ L = 15 → 3 ≤ maxSqfP m))
    (hinj : ∀ m1 ∈ F, ∀ m2 ∈ F, powPart m1 = powPart m2 → maxSqfP m1 = maxSqfP m2 → m1 = m2) :
    F.card < ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  let minQ := if L = 12 ∨ L = 15 then 3 else 2
  set Sp := (Icc 2 (L - 1)).filter (fun p => p.Prime ∧ p ^ 2 < L)
  have hsq_form : ∀ m ∈ F, ∃ p, p.Prime ∧ powPart m = p ^ 2 := by
    intro m hm
    obtain ⟨_, ha_4, ha_sig, _, _, _, _⟩ := hF m hm
    have hpf1 : (powPart m).primeFactors.card = 1 := by
      have : (sig (powPart m)).card = 1 := by rw [ha_sig]; simp
      simpa [sig] using this
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hpf1
    have hp_mem : p ∈ (powPart m).primeFactors := by rw [hp_eq]; exact mem_singleton_self p
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_fac : (powPart m).factorization p = 2 := by
      have : (powPart m).factorization p ∈ ({2} : Multiset ℕ) := by
        rw [← ha_sig]; exact Multiset.mem_map.mpr ⟨p, hp_mem, rfl⟩
      exact Multiset.mem_singleton.mp this
    have ha_eq_sq : powPart m = p ^ 2 := by
      have hfull := (Nat.prod_factorization_pow_eq_self (by omega : powPart m ≠ 0)).symm
      rw [Finsupp.prod, Nat.support_factorization, hp_eq, prod_singleton, hp_fac] at hfull
      exact hfull
    exact ⟨p, hp_pr, ha_eq_sq⟩
  have hF_le : F.card ≤ ∑ p ∈ Sp,
      ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter
        (fun q => q.Prime ∧ q ≠ p ∧ minQ ≤ q)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun m => ⟨Nat.sqrt (powPart m), maxSqfP m⟩) ?_ ?_
    · intro m hm
      obtain ⟨ha_lt, _, _, hndvd, hq_Ioc, hq_pr, h1215⟩ := hF m hm
      obtain ⟨p, hp_pr, ha_eq_sq⟩ := hsq_form m hm
      have hsqrt : Nat.sqrt (powPart m) = p := by rw [ha_eq_sq, sq, Nat.sqrt_eq]
      have hq_ne_p : maxSqfP m ≠ p := by
        intro hqp; rw [hqp, ha_eq_sq] at hndvd
        exact hndvd (dvd_pow_self p (by norm_num))
      have hminQ : minQ ≤ maxSqfP m := by
        dsimp [minQ]; split_ifs with h12
        · exact h1215 h12
        · exact hq_pr.two_le
      simp only [Finset.mem_coe, mem_sigma, Sp, mem_filter, mem_Icc, hsqrt]
      rw [ha_eq_sq] at ha_lt hq_Ioc
      have hp_le_sq : p ≤ p ^ 2 := by nlinarith [hp_pr.two_le]
      exact ⟨⟨⟨hp_pr.two_le, by omega⟩, hp_pr, ha_lt⟩, hq_Ioc, hq_pr, hq_ne_p, hminQ⟩
    · intro m1 h1 m2 h2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨p1, _, hp1⟩ := hsq_form m1 h1
      obtain ⟨p2, _, hp2⟩ := hsq_form m2 h2
      have h1s : Nat.sqrt (powPart m1) = p1 := by rw [hp1, sq, Nat.sqrt_eq]
      have h2s : Nat.sqrt (powPart m2) = p2 := by rw [hp2, sq, Nat.sqrt_eq]
      have hp_eq : p1 = p2 := by rw [← h1s, ← h2s, heq.1]
      exact hinj m1 h1 m2 h2 (by rw [hp1, hp2, hp_eq]) heq.2
  by_cases hL120 : L < 120000
  · exact hF_le.trans_lt (finite_Psq_lt hL7 hL120)
  · push Not at hL120
    have hdrop : ∑ p ∈ Sp, ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter
          (fun q => q.Prime ∧ q ≠ p ∧ minQ ≤ q)).card ≤
        ∑ p ∈ Sp, ((Ioc ((L - 1) / p ^ 2) ((2 * L - 1) / p ^ 2)).filter Nat.Prime).card :=
      sum_le_sum fun p _ => card_le_card (fun q hq => by simp only [mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
    exact (hF_le.trans hdrop).trans_lt (analytic_Psq_lt hL120)

section
open scoped Classical
private lemma fiber_lt_Ppow3_classical {L e : ℕ} (hL7 : 7 ≤ L) (he3 : 3 ≤ e) {F : Finset ℕ}
    (hF : ∀ m ∈ F, powPart m < L ∧ 4 ≤ powPart m ∧ sig (powPart m) = {e} ∧
      maxSqfP m ∈ Ioc ((L - 1) / powPart m) ((2 * L - 1) / powPart m) ∧ (maxSqfP m).Prime)
    (hinj : ∀ m1 ∈ F, ∀ m2 ∈ F, powPart m1 = powPart m2 → maxSqfP m1 = maxSqfP m2 → m1 = m2) :
    F.card < ((Ioc (L - 1) (2 * L - 2)).filter Nat.Prime).card := by
  set Sp3 := (Icc 2 (L - 1)).filter (fun a => ∃ p e', p.Prime ∧ 3 ≤ e' ∧ a = p ^ e')
  have hF_le : F.card ≤ ∑ a ∈ Sp3, ((Ioc ((L - 1) / a) ((2 * L - 1) / a)).filter Nat.Prime).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun m => ⟨powPart m, maxSqfP m⟩) ?_ ?_
    · intro m hm
      obtain ⟨ha_lt, ha_4, ha_sig, hq_Ioc, hq_pr⟩ := hF m hm
      have hpf1 : (powPart m).primeFactors.card = 1 := by
        have : (sig (powPart m)).card = 1 := by rw [ha_sig]; simp
        simpa [sig] using this
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hpf1
      have hp_mem : p ∈ (powPart m).primeFactors := by rw [hp_eq]; exact mem_singleton_self p
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_fac : (powPart m).factorization p = e := by
        have : (powPart m).factorization p ∈ ({e} : Multiset ℕ) := by
          rw [← ha_sig]; exact Multiset.mem_map.mpr ⟨p, hp_mem, rfl⟩
        exact Multiset.mem_singleton.mp this
      have ha_eq_pe : powPart m = p ^ e := by
        have hfull := (Nat.prod_factorization_pow_eq_self (by omega : powPart m ≠ 0)).symm
        rw [Finsupp.prod, Nat.support_factorization, hp_eq, prod_singleton, hp_fac] at hfull
        exact hfull
      simp only [Finset.mem_coe, mem_sigma, Sp3, mem_filter, mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, p, e, hp_pr, he3, ha_eq_pe⟩, hq_Ioc, hq_pr⟩
    · intro m1 h1 m2 h2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact hinj m1 h1 m2 h2 heq.1 heq.2
  by_cases hL120 : L < 120000
  · exact hF_le.trans_lt (finite_Ppow3_lt hL7 hL120)
  · push Not at hL120
    exact hF_le.trans_lt (analytic_Ppow3_lt hL120)
end

private lemma fiber_lt_single {n : ℕ} (hn5 : 5 ≤ n) {T : Multiset ℕ}
    (hlarge : ∃ e ∈ T, 1 < e) (hs1 : 1 ≤ T.count 1) {b0 : ℕ}
    (hb0 : b0 ∈ ((Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter fun m => sig m = T).image basePart) :
    (((Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter fun m => sig m = T).filter (fun m => basePart m = b0)).card <
      ((Ioc (Lfn n b0 - 1) (2 * Lfn n b0 - 2)).filter Nat.Prime).card := by
  set M := (Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)).filter fun m => sig m = T
  set F := M.filter (fun m => basePart m = b0)
  set U := T.filter (fun e => 1 < e)
  set L := Lfn n b0
  set R := Rfn n b0
  obtain ⟨m0, hm0M, rfl⟩ := mem_image.mp hb0
  obtain ⟨hm0_eq, hb0_pos, hq0_pr, hndvd0, ha0_4, ha0_pow, _, _, _, _⟩ := decomp_member hlarge hs1 hm0M
  have h2L := two_mul_L_bounds (n := n) (b0 := basePart m0) (by omega) hb0_pos
  change 2 * L - 2 ≤ R ∧ R ≤ 2 * L - 1 at h2L
  have hL7 : 7 ≤ L := by
    have hm0I := mem_Icc.mp (mem_filter.mp hm0M).1
    have haq0_hi : powPart m0 * maxSqfP m0 ≤ R :=
      (Nat.le_div_iff_mul_le hb0_pos).mpr (by nlinarith)
    have h12 : 12 ≤ powPart m0 * maxSqfP m0 := by
      by_cases hq2 : maxSqfP m0 = 2
      · have ha0_9 : 9 ≤ powPart m0 := by
          obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : powPart m0 ≠ 1)
          have hp_mem : p ∈ (powPart m0).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
          have hp3 : 3 ≤ p := by
            have hp2 : p ≠ 2 := fun h => by subst h; rw [hq2] at hndvd0; exact hndvd0 hp_dvd
            have := hp_pr.two_le; omega
          have hfac2 : 2 ≤ (powPart m0).factorization p := ha0_pow.2 p hp_mem
          have hsq : p ^ 2 ∣ powPart m0 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_pr.ne_zero) (by omega)).mp (by
            intro q; rw [hp_pr.factorization_pow, Finsupp.single_apply]; split_ifs with h; { subst h; exact hfac2 }; omega)
          have := Nat.le_of_dvd (by omega) hsq
          nlinarith
        nlinarith
      · have hq3 : 3 ≤ maxSqfP m0 := by have := hq0_pr.two_le; omega
        nlinarith
    omega
  have hm_bounds : ∀ m ∈ F,
      powPart m < L ∧
      maxSqfP m ∈ Ioc ((L - 1) / powPart m) ((2 * L - 1) / powPart m) ∧
      (L = 12 ∨ L = 15 → 3 ≤ maxSqfP m) := by
    intro m hm
    have ⟨hmM, hbm⟩ := mem_filter.mp hm
    obtain ⟨hm_eq, _, hq_pr, _, ha_4, _, _, _, hlt_q, _⟩ := decomp_member hlarge hs1 hmM
    have hmI := mem_Icc.mp (mem_filter.mp hmM).1
    rw [hbm] at hm_eq
    have haq_lo : L ≤ powPart m * maxSqfP m := by
      dsimp [L, Lfn]
      have hmul : basePart m0 * (powPart m * maxSqfP m + 1) = m + basePart m0 := by
        calc basePart m0 * (powPart m * maxSqfP m + 1)
            = powPart m * basePart m0 * maxSqfP m + basePart m0 := by ring
          _ = m + basePart m0 := by rw [← hm_eq]
      have h1 : 2 ^ (n - 1) + basePart m0 - 1 < basePart m0 * (powPart m * maxSqfP m + 1) := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb0_pos).mpr (by rw [mul_comm]; exact h1))
    have haq_hi : powPart m * maxSqfP m ≤ 2 * L - 1 := by
      have h1 : powPart m * maxSqfP m ≤ R := (Nat.le_div_iff_mul_le hb0_pos).mpr (by nlinarith)
      omega
    have ha_lt_L : powPart m < L := by
      have : 2 * powPart m ≤ powPart m * maxSqfP m := by nlinarith [hq_pr.two_le]
      omega
    have hq_Ioc : maxSqfP m ∈ Ioc ((L - 1) / powPart m) ((2 * L - 1) / powPart m) := by
      rw [mem_Ioc]
      refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega),
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact haq_hi)⟩
    have h1215 : L = 12 ∨ L = 15 → 3 ≤ maxSqfP m := by
      intro hL12
      by_cases hb1 : basePart m0 = 1
      · exfalso
        have hLpow : L = 2 ^ (n - 1) := by dsimp [L, Lfn]; rw [hb1]; simp
        have h16 : 16 ≤ 2 ^ (n - 1) := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · obtain ⟨p0, hp0_pr, hp0_dvd⟩ := Nat.exists_prime_and_dvd hb1
        have hp0_mem : p0 ∈ (basePart m).primeFactors := by
          rw [hbm]; exact Nat.mem_primeFactors.mpr ⟨hp0_pr, hp0_dvd, hb0_pos.ne'⟩
        have hlt := hlt_q p0 hp0_mem
        have := hp0_pr.two_le; omega
    exact ⟨ha_lt_L, hq_Ioc, h1215⟩
  have hinj : ∀ m1 ∈ F, ∀ m2 ∈ F, powPart m1 = powPart m2 → maxSqfP m1 = maxSqfP m2 → m1 = m2 := by
    intro m1 h1 m2 h2 ha_eq hq_eq
    have ⟨hm1M, hb1⟩ := mem_filter.mp h1
    have ⟨hm2M, hb2⟩ := mem_filter.mp h2
    rw [(decomp_member hlarge hs1 hm1M).1, (decomp_member hlarge hs1 hm2M).1, hb1, hb2, ha_eq, hq_eq]
  have hU_pos : 1 ≤ U.card := by
    obtain ⟨e, heT, he1⟩ := hlarge
    have heU : e ∈ U := Multiset.mem_filter.mpr ⟨heT, he1⟩
    exact Multiset.card_pos.mpr fun h => by rw [h] at heU; exact Multiset.notMem_zero e heU
  by_cases hU2 : 2 ≤ U.card
  · refine fiber_lt_Pmulti hL7 ?_ hinj
    intro m hm
    obtain ⟨ha_lt, hq_Ioc, _⟩ := hm_bounds m hm
    have ⟨hmM, _⟩ := mem_filter.mp hm
    obtain ⟨_, _, hq_pr, _, ha_4, ha_pow, ha_sig, _, _, _⟩ := decomp_member hlarge hs1 hmM
    have hcard_pf : (powPart m).primeFactors.card = U.card := by
      have : (sig (powPart m)).card = U.card := by rw [ha_sig]
      simpa [sig] using this
    exact ⟨ha_lt, ha_4, ha_pow, by omega, hq_Ioc, hq_pr⟩
  · have hU1 : U.card = 1 := by omega
    obtain ⟨e, he_eq⟩ := Multiset.card_eq_one.mp hU1
    have he2 : 2 ≤ e := by
      have : e ∈ U := by rw [he_eq]; exact Multiset.mem_singleton_self e
      exact (Multiset.mem_filter.mp this).2
    by_cases he : e = 2
    · subst he
      refine fiber_lt_Psq hL7 ?_ hinj
      intro m hm
      obtain ⟨ha_lt, hq_Ioc, h1215⟩ := hm_bounds m hm
      have ⟨hmM, _⟩ := mem_filter.mp hm
      obtain ⟨_, _, hq_pr, hndvd, ha_4, _, ha_sig, _, _, _⟩ := decomp_member hlarge hs1 hmM
      exact ⟨ha_lt, ha_4, ha_sig.trans he_eq, hndvd, hq_Ioc, hq_pr, h1215⟩
    · have he3 : 3 ≤ e := by omega
      have hcls := fiber_lt_Ppow3_classical (L := L) (e := e) (F := F) hL7 he3 (by
        intro m hm
        obtain ⟨ha_lt, hq_Ioc, _⟩ := hm_bounds m hm
        have ⟨hmM, _⟩ := mem_filter.mp hm
        obtain ⟨_, _, hq_pr, _, ha_4, _, ha_sig, _, _, _⟩ := decomp_member hlarge hs1 hmM
        exact ⟨ha_lt, ha_4, ha_sig.trans he_eq, hq_Ioc, hq_pr⟩) hinj
      convert hcls using 1

theorem main_H1 : OMA.R_oeis_a342172_R1.H1 := by
  intro n hn5 T hsum hpos hlarge
  set I := Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)
  set M := I.filter fun m => sig m = T
  have hM_ne : M.Nonempty := Finset.card_pos.mp hpos
  have hT_pos : ∀ e ∈ T, 1 ≤ e := by
    obtain ⟨m0, hm0⟩ := hM_ne
    intro e he
    have hm0_sig : sig m0 = T := (mem_filter.mp hm0).2
    rw [← hm0_sig] at he
    exact OMA.R_oeis_a342172_R1.exponent_pos he
  set s : ℕ := T.count 1
  have hs_lt_n : s < n := by
    have h1 : s ≤ T.card := Multiset.count_le_card 1 T
    have h2 : T.card ≤ T.sum := by
      have : ∀ S : Multiset ℕ, (∀ e ∈ S, 1 ≤ e) → S.card ≤ S.sum := by
        intro S
        induction S using Multiset.induction_on with
        | empty => intro _; simp
        | cons x xs ih =>
          intro hx
          simp only [Multiset.card_cons, Multiset.sum_cons]
          have h1 := hx x (Multiset.mem_cons_self x xs)
          have h2 := ih fun y hy => hx y (Multiset.mem_cons_of_mem hy)
          omega
      exact this T hT_pos
    omega
  by_cases hs0 : s = 0
  · exact ⟨1, by omega, main_H1_s0 hn5 hs0⟩
  · have hs1 : 1 ≤ s := by omega
    refine ⟨s, hs_lt_n, ?_⟩
    set B0 := M.image basePart
    have hB0_ne : B0.Nonempty := hM_ne.image basePart
    have hM_sum : count n T = ∑ b0 ∈ B0, (M.filter (fun m => basePart m = b0)).card := by
      rw [count]
      exact (Finset.card_eq_sum_card_fiberwise (f := basePart) (s := M) (t := B0)
        (fun m hm => mem_image_of_mem basePart hm))
    rw [hM_sum]
    have hlt : ∑ b0 ∈ B0, (M.filter (fun m => basePart m = b0)).card <
        ∑ b0 ∈ B0, ((Ioc (Lfn n b0 - 1) (2 * Lfn n b0 - 2)).filter Nat.Prime).card :=
      Finset.sum_lt_sum_of_nonempty hB0_ne fun b0 hb0 => fiber_lt_single hn5 hlarge hs1 hb0
    exact hlt.trans_le (fiber_rhs_inj hn5 hlarge hs1)

end Sec5

end OMA.P_oeis_a342172_R1_H1

theorem OMA.solution : OMA.R_oeis_a342172_R1.H1 := OMA.P_oeis_a342172_R1_H1.Sec5.main_H1
