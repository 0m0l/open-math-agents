import OMAStatements.S_mo_273860
import Mathlib

/-!
# Proof of MathOverflow 273860: Möbius-sieved Dirichlet series and Fourier multisection identities

1. **Möbius-sieved Dirichlet series**: Under `Summable (fun p : ℕ × ℕ ↦ ‖LSeries.term a s (p.1 * p.2)‖)`,
   since `|μ(k)| ≤ 1`, the double series `(k, n) ↦ μ(k) · LSeries.term a s (k * n)` is absolutely
   summable. Its partial sums over `k ∈ Icc 1 N` converge to the total sum (as `μ(0) = 0`), which
   regroups along fibers `k * n = m` (`HasSum.tsum_fiberwise` / `divisorsAntidiagonal`).
   For `m = 0`, `LSeries.term a s 0 = 0`; for `m ≥ 1`, `∑_{k ∣ m} μ(k) = [m = 1]`, leaving
   `LSeries.term a s 1 = a 1`.
2. **Fourier multisection**: For `k ≥ 1` and `m ≥ 1`, summing `exp(2πi m b / k)` over `b ∈ range k`
   gives `k` when `k ∣ m` and `0` otherwise by `geom_sum_eq` and `Complex.exp_eq_one_iff`.
   Commuting the finite sum with the absolutely convergent series and reindexing multiples of `k`
   yields the identity.
-/

namespace OMA.P_mo_273860

private lemma abs_moebius_le_one (k : ℕ) : ‖(ArithmeticFunction.moebius k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have h : ArithmeticFunction.moebius k = 0 ∨ ArithmeticFunction.moebius k = 1 ∨
      ArithmeticFunction.moebius k = -1 := by
    by_cases hsq : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors k) with he | ho
      · right; left; exact he.neg_one_pow
      · right; right; exact ho.neg_one_pow
    · left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  rcases h with h | h | h <;> simp [h]

private lemma sum_moebius_divisors (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℂ) = if m = 1 then 1 else 0 := by
  have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
      (1 : ArithmeticFunction ℤ) m := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  have hsum : ∑ k ∈ m.divisors, ArithmeticFunction.moebius k = if m = 1 then 1 else 0 := by
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
        ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        rw [Nat.mem_divisors]; exact ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
      · intro x hx y hy hxy
        rw [Nat.mem_divisorsAntidiagonal] at hx hy
        have hx1 : x.1 ≠ 0 := fun h0 ↦ hx.2 (by rw [← hx.1, h0, zero_mul])
        exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1)
          (by rw [hx.1, hxy, hy.1]))
      · intro d hd
        rw [Nat.mem_divisors] at hd
        refine ⟨(d, m / d), ?_, rfl⟩
        rw [Nat.mem_divisorsAntidiagonal]; exact ⟨Nat.mul_div_cancel' hd.1, hd.2⟩
      · intro x hx
        rw [Nat.mem_divisorsAntidiagonal] at hx
        have hx2 : x.2 ≠ 0 := fun h0 ↦ hm (by rw [← hx.1, h0, mul_zero])
        simp [ArithmeticFunction.zeta_apply, hx2]
    rw [← hmul, h, ArithmeticFunction.one_apply]
  have hc := congr_arg (fun z : ℤ ↦ (z : ℂ)) hsum
  simpa using hc

private lemma sum_roots_of_unity (k m : ℕ) (hk : 0 < k) :
    ∑ b ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((b : ℂ) / k)) =
      if k ∣ m then (k : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / k)
  have hterm : ∀ b : ℕ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((b : ℂ) / k)) =
      ω ^ b := fun b ↦ by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  have hωk : ω ^ k = 1 := by
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have he : (k : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / k) =
        (m : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hk0]; push_cast; ring
    rw [he]
    exact Complex.exp_int_mul_two_pi_mul_I m
  by_cases hdiv : k ∣ m
  · rw [if_pos hdiv]
    rcases hdiv with ⟨q, rfl⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : 2 * Real.pi * Complex.I * ((k * q : ℕ) : ℂ) / k =
          (q : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hk0]
      rw [he]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω1]
  · rw [if_neg hdiv]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have heq : (m : ℂ) = (n : ℂ) * (k : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * (m : ℂ) =
            (2 * Real.pi * Complex.I) * ((n : ℂ) * (k : ℂ)) := by
          have h1' := congr_arg (fun w : ℂ ↦ w * (k : ℂ)) hn
          rw [div_mul_cancel₀ _ hk0] at h1'
          linear_combination h1'
        exact mul_left_cancel₀ hpi hmul
      have hz : (m : ℤ) = n * (k : ℤ) := by exact_mod_cast heq
      have hkd : (k : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
      exact hdiv (Int.natCast_dvd_natCast.mp hkd)
    rw [geom_sum_eq hωne, hωk, sub_self, zero_div]

private lemma norm_exp_shift (z : ℂ) (m b k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z + (b : ℂ) / k))‖ =
      Real.exp (-2 * Real.pi * (m : ℝ) * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  have him : ((b : ℂ) / (k : ℂ)).im = 0 := by
    rw [show (b : ℂ) / (k : ℂ) = (((b : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_im _
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      show ((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (z + (b : ℂ) / k) =
        ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (Complex.I * (z + (b : ℂ) / k)) by push_cast; ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.add_im, him, add_zero]
  ring

end OMA.P_mo_273860

theorem OMA.solution : type_of% @OMA.S_mo_273860.main := by
  constructor
  · intro a s hs
    let g : ℕ × ℕ → ℂ := fun p ↦
      (ArithmeticFunction.moebius p.1 : ℂ) * LSeries.term a s (p.1 * p.2)
    have hg_norm : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hs
      dsimp only [g]
      rw [norm_mul]
      calc ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ * ‖LSeries.term a s (p.1 * p.2)‖
          ≤ 1 * ‖LSeries.term a s (p.1 * p.2)‖ :=
            mul_le_mul_of_nonneg_right (OMA.P_mo_273860.abs_moebius_le_one p.1) (norm_nonneg _)
        _ = ‖LSeries.term a s (p.1 * p.2)‖ := one_mul _
    have hg : Summable g := hg_norm.of_norm
    have houter : Summable (fun k : ℕ ↦
        (ArithmeticFunction.moebius k : ℂ) * ∑' n : ℕ, LSeries.term a s (n * k)) := by
      have h1 : Summable (fun k : ℕ ↦ ∑' n : ℕ, g (k, n)) := hg.prod
      refine h1.congr fun k ↦ ?_
      dsimp only [g]
      rw [tsum_mul_left]
      exact congr_arg _ (tsum_congr fun n ↦ by rw [mul_comm])
    have htotal : (∑' k : ℕ,
        (ArithmeticFunction.moebius k : ℂ) * ∑' n : ℕ, LSeries.term a s (n * k)) = a 1 := by
      have heq1 : (∑' k : ℕ,
          (ArithmeticFunction.moebius k : ℂ) * ∑' n : ℕ, LSeries.term a s (n * k)) =
          ∑' p : ℕ × ℕ, g p := by
        rw [hg.tsum_prod]
        refine tsum_congr fun k ↦ ?_
        dsimp only [g]
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [mul_comm n k, mul_comm]
      have hfib_sum : (∑' p : ℕ × ℕ, g p) =
          ∑' m : ℕ, ∑' p : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {m}, g p.1 :=
        (hg.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 * p.2)).tsum_eq.symm
      rw [heq1, hfib_sum]
      have hfib : ∀ m : ℕ, (∑' p : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {m}, g p.1) =
          if m = 1 then a 1 else 0 := fun m ↦ by
        by_cases hm : m = 0
        · subst hm
          have : ∀ p : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0}, g p.1 = 0 := fun p ↦ by
            have hp : p.1.1 * p.1.2 = 0 := p.2
            rcases mul_eq_zero.mp hp with h0 | h0 <;> simp [g, h0, LSeries.term]
          simp [this]
        · have hterm : ∀ p : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {m},
              g p.1 = (ArithmeticFunction.moebius p.1.1 : ℂ) * LSeries.term a s m := fun p ↦ by
            have hp : p.1.1 * p.1.2 = m := p.2
            simp [g, hp]
          rw [tsum_congr hterm]
          let e : m.divisorsAntidiagonal ≃ (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {m} :=
            { toFun := fun x ↦ ⟨x.1, (Nat.mem_divisorsAntidiagonal.mp x.2).1⟩
              invFun := fun p ↦ ⟨p.1, Nat.mem_divisorsAntidiagonal.mpr ⟨p.2, hm⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [← Equiv.tsum_eq e (fun p : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {m} ↦
                (ArithmeticFunction.moebius p.1.1 : ℂ) * LSeries.term a s m),
              tsum_fintype, ← Finset.sum_mul]
          have hbij : ∑ x : m.divisorsAntidiagonal, (ArithmeticFunction.moebius (e x).1.1 : ℂ) =
              ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℂ) := by
            rw [Finset.univ_eq_attach]
            change ∑ x ∈ m.divisorsAntidiagonal.attach, (ArithmeticFunction.moebius x.1.1 : ℂ) = _
            rw [Finset.sum_attach m.divisorsAntidiagonal (fun x ↦ (ArithmeticFunction.moebius x.1 : ℂ))]
            refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro x hx
              rw [Nat.mem_divisorsAntidiagonal] at hx
              rw [Nat.mem_divisors]; exact ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
            · intro x hx y hy hxy
              rw [Nat.mem_divisorsAntidiagonal] at hx hy
              have hx1 : x.1 ≠ 0 := fun h0 ↦ hx.2 (by rw [← hx.1, h0, zero_mul])
              exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1)
                (by rw [hx.1, hxy, hy.1]))
            · intro d hd
              rw [Nat.mem_divisors] at hd
              refine ⟨(d, m / d), ?_, rfl⟩
              rw [Nat.mem_divisorsAntidiagonal]; exact ⟨Nat.mul_div_cancel' hd.1, hd.2⟩
          rw [hbij, OMA.P_mo_273860.sum_moebius_divisors m hm]
          by_cases h1 : m = 1
          · subst h1; simp [LSeries.term]
          · simp [h1]
      rw [tsum_congr hfib]
      simp
    have hlim := houter.hasSum.tendsto_sum_nat
    rw [htotal] at hlim
    have hcomp := hlim.comp (Filter.tendsto_add_atTop_nat 1)
    refine hcomp.congr fun N ↦ ?_
    change ∑ k ∈ Finset.range (N + 1),
        (ArithmeticFunction.moebius k : ℂ) * ∑' n : ℕ, LSeries.term a s (n * k) =
      ∑ k ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius k : ℂ) * ∑' n : ℕ, LSeries.term a s (n * k)
    rw [Finset.sum_range_succ']
    have h0 : (ArithmeticFunction.moebius 0 : ℂ) * ∑' n : ℕ, LSeries.term a s (n * 0) = 0 := by
      simp
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i _ j _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a z k hk hsum
    have hsb : ∀ b : ℕ, Summable (fun m : ℕ ↦ a (m + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * (z + (b : ℂ) / k))) := fun b ↦ by
      refine Summable.of_norm_bounded hsum fun m ↦ ?_
      rw [norm_mul, OMA.P_mo_273860.norm_exp_shift z (m + 1) b k]
      simp only [Nat.cast_add, Nat.cast_one, le_refl]
    rw [← Summable.tsum_finsetSum (fun b _ ↦ hsb b)]
    have hinner : ∀ m : ℕ,
        (∑ b ∈ Finset.range k, a (m + 1) *
          Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * (z + (b : ℂ) / k))) =
        if k ∣ (m + 1) then
          (k : ℂ) * (a (m + 1) * Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * z))
        else 0 := fun m ↦ by
      have hfac : ∀ b : ℕ,
          a (m + 1) * Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * (z + (b : ℂ) / k)) =
          (a (m + 1) * Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * z)) *
            Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * ((b : ℂ) / k)) := fun b ↦ by
        rw [mul_assoc (a (m + 1)), ← Complex.exp_add]
        congr 2; ring
      simp_rw [hfac, ← Finset.mul_sum, OMA.P_mo_273860.sum_roots_of_unity k (m + 1) hk]
      by_cases hd : k ∣ (m + 1)
      · rw [if_pos hd, if_pos hd]; ring
      · rw [if_neg hd, if_neg hd, mul_zero]
    rw [tsum_congr hinner, ← tsum_mul_left]
    have hmul : ∀ m : ℕ,
        (k : ℂ)⁻¹ * (if k ∣ (m + 1) then
          (k : ℂ) * (a (m + 1) * Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * z))
        else 0) =
        if k ∣ (m + 1) then
          a (m + 1) * Complex.exp (2 * Real.pi * Complex.I * (m + 1 : ℕ) * z)
        else 0 := fun m ↦ by
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      split_ifs
      · rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
      · simp
    rw [tsum_congr hmul]
    have hsupp : Function.Injective (fun n : ℕ ↦ (n + 1) * k - 1) := by
      intro n1 n2 h
      have h1 : 1 ≤ (n1 + 1) * k := Nat.mul_pos (Nat.succ_pos n1) hk
      have h2 : 1 ≤ (n2 + 1) * k := Nat.mul_pos (Nat.succ_pos n2) hk
      dsimp only at h
      have heq : (n1 + 1) * k = (n2 + 1) * k := by
        calc (n1 + 1) * k = ((n1 + 1) * k - 1) + 1 := (Nat.sub_add_cancel h1).symm
          _ = ((n2 + 1) * k - 1) + 1 := by rw [h]
          _ = (n2 + 1) * k := Nat.sub_add_cancel h2
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hk heq)
    symm
    refine (Function.Injective.tsum_eq hsupp ?_).symm.trans ?_
    · intro m hm
      by_cases hd : k ∣ (m + 1)
      · rcases hd with ⟨q, hq⟩
        have hqpos : 0 < q := by
          by_contra h0; push Not at h0
          have : q = 0 := by omega
          subst this; omega
        refine ⟨q - 1, ?_⟩
        have : (q - 1 + 1) * k = m + 1 := by
          rw [Nat.sub_add_cancel hqpos, mul_comm, ← hq]
        dsimp only; omega
      · simp [hd] at hm
    · refine tsum_congr fun n ↦ ?_
      have h1 : (n + 1) * k - 1 + 1 = (n + 1) * k :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) hk)
      rw [h1, if_pos (dvd_mul_left k (n + 1))]
