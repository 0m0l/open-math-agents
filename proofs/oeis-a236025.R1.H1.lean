import OMAReductions.R_oeis_a236025_R1

/-! Proof of `oeis-a236025.R1.H1`: if two distinct composite integers `1 < m < n` satisfy
`delta m = delta n`, then `√(m+1)`, `√(n+1)`, `σ(m)^(1/τ(m))`, and `σ(n)^(1/τ(n))` lie in a
single `ℚ`-proportionality class, giving `k, r, u, v > 0` with `m + 1 = k * (u + r)^2`,
`n + 1 = k * (v + r)^2`, `σ(m)^2 = (k * u^2)^τ(m)`, and `σ(n)^2 = (k * v^2)^τ(n)`.

The linear independence step is proved directly via the field trace over a finite intermediate
field `K ⊆ ℝ`: any positive real radical `β ∉ ℚ` with `β^N ∈ ℚ` has minimal polynomial
`X^m - β^m` (`m ≥ 2`, shown by comparing complex norms of roots at `0`), hence its left
multiplication matrix in a tower basis `pb.basis.smulTower bK` has zero diagonal and
`Algebra.trace ℚ K β = 0`. -/

namespace OMA.Proof_oeis_a236025_R1_H1

open OMA.S_oeis_a236025 OMA.R_oeis_a236025_R1 Polynomial Finset

-- ### Section 1: Minimal polynomial and zero trace of irrational positive real radicals

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_eq_pow {α : Type*} (s : Multiset α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, f x = c) : (s.map f).prod = c ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
      h a (Multiset.mem_cons_self a s),
      ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]

private lemma isIntegral_of_pow_eq_rat {β : ℝ} {N : ℕ} {q : ℚ}
    (hN : 0 < N) (hpow : β ^ N = (q : ℝ)) : IsIntegral ℚ β := by
  refine ⟨X ^ N - C q, monic_X_pow_sub_C q (by omega), ?_⟩
  simp [hpow]

private lemma minpoly_eq_X_pow_sub_C {β : ℝ} {N : ℕ} {q : ℚ}
    (hβ : 0 < β) (hN : 0 < N) (hpow : β ^ N = (q : ℝ))
    (hirr : ¬ ∃ r : ℚ, (r : ℝ) = β) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ r : ℚ, β ^ m = (r : ℝ) ∧ minpoly ℚ β = X ^ m - C r := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ r : ℚ, β ^ m = (r : ℝ) := ⟨N, hN, q, hpow⟩
  set m := Nat.find hex
  obtain ⟨hm_pos, r, hr⟩ := Nat.find_spec hex
  change 0 < m at hm_pos
  change β ^ m = (r : ℝ) at hr
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m = 1 := by omega
    rw [hm1, pow_one] at hr
    exact hirr ⟨r, hr.symm⟩
  have hint : IsIntegral ℚ β := isIntegral_of_pow_eq_rat hm_pos hr
  set g : ℚ[X] := minpoly ℚ β with hg_def
  have hg_monic : g.Monic := minpoly.monic hint
  have hg_pos : 0 < g.natDegree := minpoly.natDegree_pos hint
  have hP_monic : (X ^ m - C r : ℚ[X]).Monic := monic_X_pow_sub_C r (by omega)
  have hdvd : g ∣ X ^ m - C r := by
    apply minpoly.dvd ℚ β
    simp [hr]
  have hg_le : g.natDegree ≤ m := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
    rwa [natDegree_X_pow_sub_C] at hle
  -- Map `g` to `ℂ[X]` and take norms of the constant term via splitting.
  let gC : ℂ[X] := g.map (algebraMap ℚ ℂ)
  have hgC_monic : gC.Monic := hg_monic.map _
  have hgC_deg : gC.natDegree = g.natDegree := hg_monic.natDegree_map _
  have hsplits : gC.Splits := IsAlgClosed.splits gC
  have hcard : gC.roots.card = g.natDegree := by
    rw [← hgC_deg, hsplits.natDegree_eq_card_roots]
  have hprod : gC = (gC.roots.map fun z => X - C z).prod := by
    have h := hsplits.eq_prod_roots
    rw [hgC_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hroot_norm : ∀ z ∈ gC.roots, ‖z‖ = β := by
    intro z hz
    have hP_dvd : gC ∣ (X ^ m - C (r : ℂ) : ℂ[X]) := by
      have hmap := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
      simpa [gC] using hmap
    have hz_root : gC.IsRoot z := (Polynomial.mem_roots hgC_monic.ne_zero).mp hz
    have hP_root : (X ^ m - C (r : ℂ) : ℂ[X]).IsRoot z := by
      obtain ⟨k, hk⟩ := hP_dvd
      simp [Polynomial.IsRoot, hk, hz_root.eq_zero]
    have hzm : z ^ m = (r : ℂ) := by
      simpa [Polynomial.IsRoot, sub_eq_zero] using hP_root
    have hnorm_pow : ‖z‖ ^ m = β ^ m := by
      calc ‖z‖ ^ m = ‖z ^ m‖ := (norm_pow z m).symm
        _ = ‖(r : ℂ)‖ := by rw [hzm]
        _ = ‖((r : ℝ) : ℂ)‖ := by simp
        _ = |(r : ℝ)| := Complex.norm_real (r : ℝ)
        _ = |β ^ m| := by rw [← hr]
        _ = β ^ m := abs_of_pos (pow_pos hβ m)
    exact (pow_left_inj₀ (norm_nonneg z) (le_of_lt hβ) (by omega : m ≠ 0)).mp hnorm_pow
  have heval0 : gC.eval 0 = (gC.roots.map fun z => -z).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    ext z
    simp
  have hnorm0 : ‖gC.eval 0‖ = β ^ g.natDegree := by
    rw [heval0, norm_multiset_prod_complex, Multiset.map_map, ← hcard]
    exact multiset_prod_eq_pow gC.roots (norm ∘ fun z : ℂ => -z) β (fun z hz => by
      simp only [Function.comp_apply, norm_neg]
      exact hroot_norm z hz)
  have hnorm0_rat : ‖gC.eval 0‖ = ((|g.eval 0| : ℚ) : ℝ) := by
    have hev : gC.eval 0 = ((g.eval 0 : ℚ) : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map, eq_ratCast]
    rw [hev]
    have hcast : ((g.eval 0 : ℚ) : ℂ) = (((g.eval 0 : ℚ) : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]
  have hdeg_pow : β ^ g.natDegree = ((|g.eval 0| : ℚ) : ℝ) := hnorm0.symm.trans hnorm0_rat
  have hge : m ≤ g.natDegree := by
    by_contra hlt
    exact Nat.find_min hex (by omega) ⟨hg_pos, |g.eval 0|, hdeg_pow⟩
  have hdeg_eq : g.natDegree = m := le_antisymm hg_le hge
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact hP_monic.ne_zero hk
  have hk_deg : k.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hg_monic.ne_zero hk_ne
    rw [← hk, natDegree_X_pow_sub_C, hdeg_eq] at hmul
    omega
  have hk_monic : k.Monic := by
    have : (g * k).Monic := hk ▸ hP_monic
    exact Polynomial.Monic.of_mul_monic_left hg_monic this
  have hk_one : k = 1 := Polynomial.eq_one_of_monic_natDegree_zero hk_monic hk_deg
  rw [hk_one, mul_one] at hk
  exact ⟨m, hm2, r, hr, hk.symm⟩

private lemma trace_eq_zero_of_irrational_pos_radical
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (x : K) (hx_pos : 0 < (x : ℝ)) {N : ℕ} {q : ℚ}
    (hN : 0 < N) (hpow : (x : ℝ) ^ N = (q : ℝ))
    (hirr : ¬ ∃ r : ℚ, (r : ℝ) = (x : ℝ)) :
    Algebra.trace ℚ K x = 0 := by
  classical
  obtain ⟨m, hm2, r, hr, hminR⟩ := minpoly_eq_X_pow_sub_C hx_pos hN hpow hirr
  have hminK : minpoly ℚ x = X ^ m - C r := by
    have h1 := minpoly.algHom_eq K.val Subtype.val_injective x
    exact h1.symm.trans hminR
  have hx_int : IsIntegral ℚ x := by
    refine ⟨X ^ m - C r, monic_X_pow_sub_C r (by omega), ?_⟩
    apply Subtype.ext
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr]
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({x} : Set K)
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis hx_int
  have hdim : pb.dim = m := by
    rw [IntermediateField.adjoin.powerBasis_dim hx_int, hminK, natDegree_X_pow_sub_C]
  have : FiniteDimensional L K := Module.Finite.of_restrictScalars_finite ℚ L K
  let bK : Module.Basis (Fin (Module.finrank L K)) L K := Module.finBasis L K
  let B := pb.basis.smulTower bK
  have hgen_val : algebraMap L K pb.gen = x := by
    rw [IntermediateField.adjoin.powerBasis_gen hx_int]
    rfl
  have hgen_pow : pb.gen ^ m = algebraMap ℚ L r := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 : (((pb.gen ^ m : L) : K) : ℝ) = (x : ℝ) ^ m := by
      have hg : ((pb.gen : L) : K) = x := hgen_val
      simp [hg]
    have h2 : (((algebraMap ℚ L r : L) : K) : ℝ) = (r : ℝ) := by simp
    rw [h1, h2, hr]
  rw [Algebra.trace_eq_matrix_trace B x, Matrix.trace]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ _
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have hmul : x * B (i, j) = algebraMap L K (pb.gen ^ (i.1 + 1)) * bK j := by
    rw [show B (i, j) = pb.basis i • bK j from Module.Basis.smulTower_apply pb.basis bK (i, j)]
    rw [Algebra.smul_def, ← mul_assoc, ← hgen_val, PowerBasis.coe_basis,
      ← map_mul, pow_succ']
  by_cases hi : i.1 + 1 < pb.dim
  · let i' : Fin pb.dim := ⟨i.1 + 1, hi⟩
    have hstep : x * B (i, j) = B (i', j) := by
      rw [hmul, show B (i', j) = pb.basis i' • bK j from Module.Basis.smulTower_apply pb.basis bK (i', j)]
      rw [Algebra.smul_def, PowerBasis.coe_basis]
    rw [hstep, Module.Basis.repr_self, Finsupp.single_apply, if_neg]
    intro heq
    have hval := congrArg (fun p : Fin pb.dim × Fin (Module.finrank L K) => p.1.1) heq
    dsimp [i'] at hval
    omega
  · have him : i.1 + 1 = m := by omega
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    have hstep : x * B (i, j) = r • B (i0, j) := by
      rw [hmul, him, hgen_pow,
        show B (i0, j) = pb.basis i0 • bK j from Module.Basis.smulTower_apply pb.basis bK (i0, j)]
      rw [PowerBasis.coe_basis]
      dsimp only
      rw [show i0.1 = 0 from rfl, pow_zero, one_smul,
        ← IsScalarTower.algebraMap_apply ℚ L K, Algebra.smul_def]
    rw [hstep, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, if_neg, smul_zero]
    intro heq
    have hval := congrArg (fun p : Fin pb.dim × Fin (Module.finrank L K) => p.1.1) heq
    dsimp [i0] at hval
    omega

private lemma trace_eq_finrank_mul_ratPart
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (x : K) (hx_pos : 0 < (x : ℝ)) {N : ℕ} {q : ℚ}
    (hN : 0 < N) (hpow : (x : ℝ) ^ N = (q : ℝ)) :
    ∃ c : ℚ, 0 ≤ c ∧
      (c = 0 → ¬ ∃ r : ℚ, (r : ℝ) = (x : ℝ)) ∧
      (c ≠ 0 → (c : ℝ) = (x : ℝ)) ∧
      Algebra.trace ℚ K x = (Module.finrank ℚ K : ℚ) * c := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = (x : ℝ)
  · obtain ⟨r, hr⟩ := hrat
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast this
    have hx_eq : x = algebraMap ℚ K r := by
      apply Subtype.ext
      simpa using hr.symm
    refine ⟨r, le_of_lt hr_pos, fun h0 => absurd h0 (ne_of_gt hr_pos), fun _ => hr, ?_⟩
    rw [hx_eq, Algebra.trace_algebraMap, nsmul_eq_mul]
  · refine ⟨0, le_refl 0, fun _ => hrat, fun h0 => absurd rfl h0, ?_⟩
    rw [mul_zero]
    exact trace_eq_zero_of_irrational_pos_radical K x hx_pos hN hpow hrat

-- ### Section 2: Positivity of `delta n` for composite `n > 1`

private lemma two_mul_sigma_le {n : ℕ} (hn : 1 ≤ n) :
    2 * ArithmeticFunction.sigma 1 n ≤ n.divisors.card * (n + 1) := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsum_div : ∑ d ∈ n.divisors, (n / d) = ∑ d ∈ n.divisors, d := by
    refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
    · intro a ha b hb hab
      have ha' := Nat.dvd_of_mem_divisors ha
      have hb' := Nat.dvd_of_mem_divisors hb
      have hpa : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha') (Nat.pos_of_mem_divisors ha)
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' ha'
      have h2 : b * (n / b) = n := Nat.mul_div_cancel' hb'
      rw [hab] at h1
      exact Nat.eq_of_mul_eq_mul_right (hab ▸ hpa) (h1.trans h2.symm)
    · intro d hd
      refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)
    · intro _ _; rfl
  have hpair : ∑ d ∈ n.divisors, (d + n / d) ≤ ∑ _d ∈ n.divisors, (n + 1) := by
    apply Finset.sum_le_sum
    intro d hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hq_pos : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd_pos
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    nlinarith
  rw [Finset.sum_add_distrib, hsum_div, Finset.sum_const, smul_eq_mul] at hpair
  omega

private lemma sq_lt_four_mul_five_pow {t : ℕ} (ht : 3 ≤ t) : t ^ 2 < 4 * 5 ^ (t - 2) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    have hpow : 5 ^ (k + 1 - 2) = 5 * 5 ^ (k - 2) := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
    rw [hpow]
    nlinarith

private lemma sigma_sq_lt_succ_pow {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    (ArithmeticFunction.sigma 1 n) ^ 2 < (n + 1) ^ n.divisors.card := by
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl
    · exact hnp Nat.prime_two
    · exact hnp Nat.prime_three
  have ht3 : 3 ≤ n.divisors.card := (divisor_bounds n hn hnp).1
  set t := n.divisors.card
  have h2s : 2 * ArithmeticFunction.sigma 1 n ≤ t * (n + 1) := two_mul_sigma_le (by omega)
  have h5 : 5 ^ (t - 2) ≤ (n + 1) ^ (t - 2) := Nat.pow_le_pow_left (by omega) (t - 2)
  have ht5 : t ^ 2 < 4 * (n + 1) ^ (t - 2) := (sq_lt_four_mul_five_pow ht3).trans_le (by omega)
  have hmul : (t * (n + 1)) ^ 2 < 4 * (n + 1) ^ t := by
    have hexp : (n + 1) ^ t = (n + 1) ^ (t - 2) * (n + 1) ^ 2 := by
      rw [← pow_add, show t - 2 + 2 = t by omega]
    rw [hexp, mul_pow]
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    nlinarith
  have hsq : (2 * ArithmeticFunction.sigma 1 n) ^ 2 ≤ (t * (n + 1)) ^ 2 :=
    Nat.pow_le_pow_left h2s 2
  nlinarith

private lemma sigma_pos {n : ℕ} (hn : 0 < n) : 0 < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  exact lt_of_lt_of_le Nat.zero_lt_one
    (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1)

private lemma rpow_div_lt_sqrt {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    (ArithmeticFunction.sigma 1 n : ℝ) ^ ((1 : ℝ) / (n.divisors.card : ℝ)) <
      Real.sqrt ((n : ℝ) + 1) := by
  set t := n.divisors.card
  have ht3 : 3 ≤ t := (divisor_bounds n hn hnp).1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast sigma_pos (by omega : 0 < n)
  set B : ℝ := (ArithmeticFunction.sigma 1 n : ℝ) ^ ((1 : ℝ) / (t : ℝ))
  set A : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hB_pow : B ^ (2 * t) = ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ^ 2 := by
    rw [mul_comm, pow_mul]
    have hBt : B ^ t = (ArithmeticFunction.sigma 1 n : ℝ) := by
      dsimp [B]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs_pos), one_div_mul_cancel ht_pos.ne',
        Real.rpow_one]
    rw [hBt]
  have hA_pow : A ^ (2 * t) = ((n + 1 : ℕ) : ℝ) ^ t := by
    rw [pow_mul]
    have hA2 : A ^ 2 = ((n + 1 : ℕ) : ℝ) := by
      dsimp [A]
      rw [Real.sq_sqrt (by positivity)]
      push_cast; rfl
    rw [hA2]
  have hlt_pow : B ^ (2 * t) < A ^ (2 * t) := by
    rw [hB_pow, hA_pow]
    exact_mod_cast sigma_sq_lt_succ_pow hn hnp
  exact lt_of_pow_lt_pow_left₀ (2 * t) (Real.sqrt_nonneg _) hlt_pow

-- ### Section 3: Integrality and squarefree extraction

private lemma nat_of_rat_pow_eq_nat {a t : ℕ} {q : ℚ}
    (ht : 0 < t) (hq : 0 ≤ q) (h : q ^ t = (a : ℚ)) : ∃ y : ℕ, (y : ℚ) = q := by
  have hnum : (q.num : ℚ) ^ t = (a : ℚ) * (q.den : ℚ) ^ t := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [hq_eq, div_pow] at h
    exact (div_eq_iff (pow_ne_zero t hden_ne)).mp h
  have hnumZ : q.num ^ t = (a : ℤ) * (q.den : ℤ) ^ t := by exact_mod_cast hnum
  have hnumN : q.num.natAbs ^ t = a * q.den ^ t := by
    have := congrArg Int.natAbs hnumZ
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hdvd : q.den ^ t ∣ q.num.natAbs ^ t := ⟨a, by linarith⟩
  have hcop : Nat.Coprime (q.den ^ t) (q.num.natAbs ^ t) :=
    (q.reduced.symm).pow t t
  have hden1 : q.den ^ t = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hden : q.den = 1 := by
    by_contra hne
    have h2 : 2 ≤ q.den := by have := q.den_pos; omega
    have := Nat.one_lt_pow (by omega : t ≠ 0) (by omega : 1 < q.den)
    omega
  have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  refine ⟨q.num.toNat, ?_⟩
  rw [← Rat.num_div_den q, hden]
  simp only [Nat.cast_one, div_one]
  exact_mod_cast Int.toNat_of_nonneg hnn

private lemma exists_squarefree_mul_sq :
    ∀ N : ℕ, 0 < N → ∃ k w : ℕ, 0 < k ∧ 0 < w ∧ Squarefree k ∧ N = k * w ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hsf : Squarefree N
    · exact ⟨N, 1, hN, Nat.zero_lt_one, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hpp⟩ := hsf
      obtain ⟨M, hM⟩ := hpp
      have hM_pos : 0 < M := by
        by_contra h0
        have : M = 0 := by omega
        rw [this, mul_zero] at hM
        omega
      have hM_lt : M < N := by
        have hp2 : 2 ≤ p := hp.two_le
        have : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨k, w, hk, hw, hksf, hMeq⟩ := ih M hM_lt hM_pos
      refine ⟨k, p * w, hk, Nat.mul_pos hp.pos hw, hksf, ?_⟩
      rw [hM, hMeq]
      ring

private lemma eq_mul_sq_of_mul_eq_sq {k w z s : ℕ}
    (hk : 0 < k) (hw : 0 < w) (hsf : Squarefree k) (heq : z * (k * w ^ 2) = s ^ 2) :
    ∃ u : ℕ, z = k * u ^ 2 := by
  have hk_dvd_s : k ∣ s := by
    have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hsf
    rw [← hprod]
    apply Finset.prod_primes_dvd s
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_k : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hp_s2 : p ∣ s ^ 2 := by
        rw [← heq]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp_k _) z
      exact hp_prime.dvd_of_dvd_pow hp_s2
  obtain ⟨s', rfl⟩ := hk_dvd_s
  have h1 : z * w ^ 2 = k * s' ^ 2 := by
    have : k * (z * w ^ 2) = k * (k * s' ^ 2) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hk this
  let g := Nat.gcd s' w
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s' hw
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left s' w
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right s' w
  have hcop : Nat.Coprime a b := by
    have hcop_div := Nat.coprime_div_gcd_div_gcd hg_pos
    have ha' : s' / g = a := by rw [ha, Nat.mul_div_cancel_left a hg_pos]
    have hb' : w / g = b := by rw [hb, Nat.mul_div_cancel_left b hg_pos]
    rwa [ha', hb'] at hcop_div
  have h2 : z * b ^ 2 = k * a ^ 2 := by
    have hg2 : 0 < g ^ 2 := by positivity
    have : g ^ 2 * (z * b ^ 2) = g ^ 2 * (k * a ^ 2) := by
      calc g ^ 2 * (z * b ^ 2) = z * (g * b) ^ 2 := by ring
        _ = z * w ^ 2 := by rw [← hb]
        _ = k * s' ^ 2 := h1
        _ = k * (g * a) ^ 2 := by rw [ha]
        _ = g ^ 2 * (k * a ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2 this
  have hb2_dvd : b ^ 2 ∣ k := by
    have hcop2 : Nat.Coprime (b ^ 2) (a ^ 2) := hcop.symm.pow 2 2
    exact hcop2.dvd_of_dvd_mul_right ⟨z, by linarith⟩
  have hb_unit : IsUnit b := hsf b (by simpa [pow_two] using hb2_dvd)
  have hb1 : b = 1 := Nat.isUnit_iff.mp hb_unit
  rw [hb1, one_pow, mul_one] at h2
  exact ⟨a, h2⟩

end OMA.Proof_oeis_a236025_R1_H1

theorem OMA.solution : OMA.R_oeis_a236025_R1.H1 := by
  intro m n hm hmn hmp hnp hdelta
  open OMA.S_oeis_a236025 OMA.R_oeis_a236025_R1 OMA.Proof_oeis_a236025_R1_H1 in
  classical
  have hn : 1 < n := lt_trans hm hmn
  set tm := m.divisors.card
  set tn := n.divisors.card
  have htm3 : 3 ≤ tm := (divisor_bounds m hm hmp).1
  have htn3 : 3 ≤ tn := (divisor_bounds n hn hnp).1
  set Am : ℝ := Real.sqrt ((m : ℝ) + 1)
  set An : ℝ := Real.sqrt ((n : ℝ) + 1)
  set Bm : ℝ := (ArithmeticFunction.sigma 1 m : ℝ) ^ ((1 : ℝ) / (tm : ℝ))
  set Bn : ℝ := (ArithmeticFunction.sigma 1 n : ℝ) ^ ((1 : ℝ) / (tn : ℝ))
  have hAm_pos : 0 < Am := Real.sqrt_pos.mpr (by positivity)
  have hAn_pos : 0 < An := Real.sqrt_pos.mpr (by positivity)
  have hsm_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 m : ℝ) := by
    exact_mod_cast sigma_pos (by omega : 0 < m)
  have hsn_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast sigma_pos (by omega : 0 < n)
  have hBm_pos : 0 < Bm := Real.rpow_pos_of_pos hsm_pos _
  have hBn_pos : 0 < Bn := Real.rpow_pos_of_pos hsn_pos _
  have hBm_lt : Bm < Am := rpow_div_lt_sqrt hm hmp
  have hBn_lt : Bn < An := rpow_div_lt_sqrt hn hnp
  have hAm_lt : Am < An := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  have hAm_sq : Am ^ 2 = ((m + 1 : ℕ) : ℝ) := by
    dsimp [Am]; rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hAn_sq : An ^ 2 = ((n + 1 : ℕ) : ℝ) := by
    dsimp [An]; rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hBm_pow : Bm ^ tm = (ArithmeticFunction.sigma 1 m : ℝ) := by
    dsimp [Bm]
    have ht0 : (tm : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hsm_pos), one_div_mul_cancel ht0, Real.rpow_one]
  have hBn_pow : Bn ^ tn = (ArithmeticFunction.sigma 1 n : ℝ) := by
    dsimp [Bn]
    have ht0 : (tn : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hsn_pos), one_div_mul_cancel ht0, Real.rpow_one]
  -- Construct the finite extension `K = ℚ(Am, An, Bm, Bn) ⊆ ℝ`.
  let S : Set ℝ := {Am, An, Bm, Bn}
  have : Finite S := Set.toFinite S
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := by
    intro x hx
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact isIntegral_of_pow_eq_rat (N := 2) (q := ((m + 1 : ℕ) : ℚ)) (by decide) (by simpa using hAm_sq)
    · exact isIntegral_of_pow_eq_rat (N := 2) (q := ((n + 1 : ℕ) : ℚ)) (by decide) (by simpa using hAn_sq)
    · exact isIntegral_of_pow_eq_rat (N := tm) (q := (ArithmeticFunction.sigma 1 m : ℚ)) (by omega) (by simpa using hBm_pow)
    · exact isIntegral_of_pow_eq_rat (N := tn) (q := (ArithmeticFunction.sigma 1 n : ℚ)) (by omega) (by simpa using hBn_pow)
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS_int
  have hAm_mem : Am ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hAn_mem : An ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hBm_mem : Bm ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hBn_mem : Bn ∈ K := IntermediateField.subset_adjoin ℚ S (by simp [S])
  let xAm : K := ⟨Am, hAm_mem⟩
  let xAn : K := ⟨An, hAn_mem⟩
  let xBm : K := ⟨Bm, hBm_mem⟩
  let xBn : K := ⟨Bn, hBn_mem⟩
  let β2 : K := xBn / xAm
  let β3 : K := xAn / xAm
  let β4 : K := xBm / xAm
  have hβ2_val : (β2 : ℝ) = Bn / Am := rfl
  have hβ3_val : (β3 : ℝ) = An / Am := rfl
  have hβ4_val : (β4 : ℝ) = Bm / Am := rfl
  have hβ2_pow : (β2 : ℝ) ^ (2 * tn) = (((ArithmeticFunction.sigma 1 n : ℚ) ^ 2 / ((m + 1 : ℕ) : ℚ) ^ tn : ℚ) : ℝ) := by
    rw [hβ2_val, div_pow, mul_comm 2 tn, pow_mul, hBn_pow, mul_comm tn 2, pow_mul, hAm_sq]
    push_cast; rfl
  have hβ3_pow : (β3 : ℝ) ^ 2 = ((((n + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [hβ3_val, div_pow, hAn_sq, hAm_sq]
    push_cast; rfl
  have hβ4_pow : (β4 : ℝ) ^ (2 * tm) = (((ArithmeticFunction.sigma 1 m : ℚ) ^ 2 / ((m + 1 : ℕ) : ℚ) ^ tm : ℚ) : ℝ) := by
    rw [hβ4_val, div_pow, mul_comm 2 tm, pow_mul, hBm_pow, mul_comm tm 2, pow_mul, hAm_sq]
    push_cast; rfl
  obtain ⟨c2, hc2_nn, hc2_zero, hc2_nz, htr2⟩ :=
    trace_eq_finrank_mul_ratPart K β2 (by rw [hβ2_val]; positivity) (by omega) hβ2_pow
  obtain ⟨c3, hc3_nn, hc3_zero, hc3_nz, htr3⟩ :=
    trace_eq_finrank_mul_ratPart K β3 (by rw [hβ3_val]; positivity) (by omega) hβ3_pow
  obtain ⟨c4, hc4_nn, hc4_zero, hc4_nz, htr4⟩ :=
    trace_eq_finrank_mul_ratPart K β4 (by rw [hβ4_val]; positivity) (by omega) hβ4_pow
  -- From `delta m = delta n`, we have `1 + β2 = β3 + β4` in `K`.
  have hlinR : Am + Bn = An + Bm := by
    change Am - Bm = An - Bn at hdelta
    linarith
  have hlinK : (1 : K) + β2 = β3 + β4 := by
    apply Subtype.ext
    have hAm_ne : Am ≠ 0 := hAm_pos.ne'
    change 1 + Bn / Am = An / Am + Bm / Am
    field_simp
    linarith
  have htr_eq : Algebra.trace ℚ K ((1 : K) + β2) = Algebra.trace ℚ K (β3 + β4) :=
    congrArg (Algebra.trace ℚ K) hlinK
  rw [map_add, map_add, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap,
    nsmul_eq_mul, mul_one, htr2, htr3, htr4] at htr_eq
  have hd_pos : (0 : ℚ) < (Module.finrank ℚ K : ℚ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hceq : 1 + c2 = c3 + c4 := by
    have : (Module.finrank ℚ K : ℚ) * (1 + c2) = (Module.finrank ℚ K : ℚ) * (c3 + c4) := by
      linarith
    exact mul_left_cancel₀ hd_pos.ne' this
  -- Deduce that `c3 ≠ 0`, `c4 ≠ 0`, and `c2 ≠ 0`.
  have hc4_lt1 : c4 < 1 := by
    by_cases h0 : c4 = 0
    · rw [h0]; norm_num
    · have hreal : (c4 : ℝ) = Bm / Am := hc4_nz h0
      have hlt : (c4 : ℝ) < (1 : ℚ) := by
        rw [hreal, Rat.cast_one, div_lt_one hAm_pos]
        exact hBm_lt
      exact_mod_cast hlt
  have hc3_ne : c3 ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hceq
    linarith
  have hq3 : (c3 : ℝ) = An / Am := hc3_nz hc3_ne
  have hc3_gt1 : 1 < c3 := by
    have hgt : ((1 : ℚ) : ℝ) < (c3 : ℝ) := by
      rw [hq3, Rat.cast_one, one_lt_div hAm_pos]
      exact hAm_lt
    exact_mod_cast hgt
  have hc4_ne : c4 ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hceq
    have hc2_ne : c2 ≠ 0 := by linarith
    have hq2 : (c2 : ℝ) = Bn / Am := hc2_nz hc2_ne
    have hBm_rat : ((1 + c2 - c3 : ℚ) : ℝ) = Bm / Am := by
      push_cast
      rw [hq2, hq3]
      have hAm_ne : Am ≠ 0 := hAm_pos.ne'
      field_simp
      linarith
    exact hc4_zero h0 ⟨1 + c2 - c3, hBm_rat⟩
  have hq4 : (c4 : ℝ) = Bm / Am := hc4_nz hc4_ne
  have hq2 : ((c3 + c4 - 1 : ℚ) : ℝ) = Bn / Am := by
    push_cast
    rw [hq3, hq4]
    have hAm_ne : Am ≠ 0 := hAm_pos.ne'
    field_simp
    linarith
  set qA : ℚ := c3
  set qm : ℚ := c4
  set qn : ℚ := c3 + c4 - 1
  have hqm_nn : 0 ≤ qm := hc4_nn
  have hqn_nn : 0 ≤ qn := by
    have : (0 : ℝ) < (qn : ℝ) := by rw [hq2]; positivity
    exact le_of_lt (by exact_mod_cast this)
  -- `Bm^2` and `Bn^2` are natural numbers `ym`, `yn`.
  have hAm_sq' : Am ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hAn_sq' : An ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hym_pow : (qm ^ 2 * ((m + 1 : ℕ) : ℚ)) ^ tm = ((ArithmeticFunction.sigma 1 m ^ 2 : ℕ) : ℚ) := by
    have hR : (((qm ^ 2 * ((m + 1 : ℕ) : ℚ)) ^ tm : ℚ) : ℝ) =
        (((ArithmeticFunction.sigma 1 m ^ 2 : ℕ) : ℚ) : ℝ) := by
      push_cast
      rw [hq4, div_pow, hAm_sq', div_mul_cancel₀ _ (by positivity), ← pow_mul, mul_comm 2 tm,
        pow_mul, hBm_pow]
    exact_mod_cast hR
  have hyn_pow : (qn ^ 2 * ((m + 1 : ℕ) : ℚ)) ^ tn = ((ArithmeticFunction.sigma 1 n ^ 2 : ℕ) : ℚ) := by
    have hR : (((qn ^ 2 * ((m + 1 : ℕ) : ℚ)) ^ tn : ℚ) : ℝ) =
        (((ArithmeticFunction.sigma 1 n ^ 2 : ℕ) : ℚ) : ℝ) := by
      push_cast
      rw [hq2, div_pow, hAm_sq', div_mul_cancel₀ _ (by positivity), ← pow_mul, mul_comm 2 tn,
        pow_mul, hBn_pow]
    exact_mod_cast hR
  obtain ⟨ym, hym_eq⟩ := nat_of_rat_pow_eq_nat (by omega : 0 < tm) (by positivity) hym_pow
  obtain ⟨yn, hyn_eq⟩ := nat_of_rat_pow_eq_nat (by omega : 0 < tn) (by positivity) hyn_pow
  have hsig_m : (ArithmeticFunction.sigma 1 m) ^ 2 = ym ^ tm := by
    have : ((ym ^ tm : ℕ) : ℚ) = ((ArithmeticFunction.sigma 1 m ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_pow, hym_eq]; exact hym_pow
    exact (by exact_mod_cast this : ym ^ tm = (ArithmeticFunction.sigma 1 m) ^ 2).symm
  have hsig_n : (ArithmeticFunction.sigma 1 n) ^ 2 = yn ^ tn := by
    have : ((yn ^ tn : ℕ) : ℚ) = ((ArithmeticFunction.sigma 1 n ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_pow, hyn_eq]; exact hyn_pow
    exact (by exact_mod_cast this : yn ^ tn = (ArithmeticFunction.sigma 1 n) ^ 2).symm
  -- Squarefree decomposition `m + 1 = k * wm ^ 2` and extraction of `wn, u, v`.
  obtain ⟨k, wm, hk_pos, hwm_pos, hksf, hm_eq⟩ := exists_squarefree_mul_sq (m + 1) (by omega)
  have hprod_n : (qA * ((m + 1 : ℕ) : ℚ)) ^ 2 = (((n + 1) * (m + 1) : ℕ) : ℚ) := by
    have hR : (((qA * ((m + 1 : ℕ) : ℚ)) ^ 2 : ℚ) : ℝ) =
        ((((n + 1) * (m + 1) : ℕ) : ℚ) : ℝ) := by
      push_cast
      rw [mul_pow, hq3, div_pow, hAn_sq', hAm_sq']
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    exact_mod_cast hR
  obtain ⟨sn, hsn_eq⟩ := nat_of_rat_pow_eq_nat (by omega : 0 < 2)
    (mul_nonneg (le_of_lt (by linarith : (0 : ℚ) < qA)) (by positivity)) hprod_n
  have hsn_sq : (n + 1) * (k * wm ^ 2) = sn ^ 2 := by
    rw [← hm_eq]
    have : (((n + 1) * (m + 1) : ℕ) : ℚ) = ((sn ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_pow, hsn_eq, hprod_n]
    exact_mod_cast this
  obtain ⟨wn, hn_eq⟩ := eq_mul_sq_of_mul_eq_sq hk_pos hwm_pos hksf hsn_sq
  have hprod_ym : (qm * ((m + 1 : ℕ) : ℚ)) ^ 2 = ((ym * (m + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, hym_eq]; ring
  obtain ⟨sym, hsym_eq⟩ := nat_of_rat_pow_eq_nat (by omega : 0 < 2)
    (mul_nonneg hqm_nn (by positivity)) hprod_ym
  have hsym_sq : ym * (k * wm ^ 2) = sym ^ 2 := by
    rw [← hm_eq]
    have : ((ym * (m + 1) : ℕ) : ℚ) = ((sym ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_pow, hsym_eq, hprod_ym]
    exact_mod_cast this
  obtain ⟨u, hym_ku⟩ := eq_mul_sq_of_mul_eq_sq hk_pos hwm_pos hksf hsym_sq
  have hprod_yn : (qn * ((m + 1 : ℕ) : ℚ)) ^ 2 = ((yn * (m + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, hyn_eq]; ring
  obtain ⟨syn, hsyn_eq⟩ := nat_of_rat_pow_eq_nat (by omega : 0 < 2)
    (mul_nonneg hqn_nn (by positivity)) hprod_yn
  have hsyn_sq : yn * (k * wm ^ 2) = syn ^ 2 := by
    rw [← hm_eq]
    have : ((yn * (m + 1) : ℕ) : ℚ) = ((syn ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_pow, hsyn_eq, hprod_yn]
    exact_mod_cast this
  obtain ⟨v, hyn_kv⟩ := eq_mul_sq_of_mul_eq_sq hk_pos hwm_pos hksf hsyn_sq
  -- Identify `Am, An, Bm, Bn` as multiples of `√k` to deduce `wm - u = wn - v > 0`.
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hAm_sk : Am = (wm : ℝ) * Real.sqrt (k : ℝ) := by
    apply (pow_left_inj₀ (le_of_lt hAm_pos) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [hAm_sq, mul_pow, Real.sq_sqrt (by positivity), hm_eq]
    push_cast; ring
  have hAn_sk : An = (wn : ℝ) * Real.sqrt (k : ℝ) := by
    apply (pow_left_inj₀ (le_of_lt hAn_pos) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [hAn_sq, mul_pow, Real.sq_sqrt (by positivity), hn_eq]
    push_cast; ring
  have hBm_sk : Bm = (u : ℝ) * Real.sqrt (k : ℝ) := by
    apply (pow_left_inj₀ (le_of_lt hBm_pos) (by positivity) (by decide : 2 ≠ 0)).mp
    have hBm2 : Bm ^ 2 = (ym : ℝ) := by
      have h1 : (ym : ℝ) = (qm : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hym_eq
      rw [h1, hq4, div_pow, hAm_sq, div_mul_cancel₀ _ (by positivity)]
    rw [hBm2, mul_pow, Real.sq_sqrt (by positivity), hym_ku]
    push_cast; ring
  have hBn_sk : Bn = (v : ℝ) * Real.sqrt (k : ℝ) := by
    apply (pow_left_inj₀ (le_of_lt hBn_pos) (by positivity) (by decide : 2 ≠ 0)).mp
    have hBn2 : Bn ^ 2 = (yn : ℝ) := by
      have h1 : (yn : ℝ) = (qn : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hyn_eq
      rw [h1, hq2, div_pow, hAm_sq, div_mul_cancel₀ _ (by positivity)]
    rw [hBn2, mul_pow, Real.sq_sqrt (by positivity), hyn_kv]
    push_cast; ring
  have hu_lt : u < wm := by
    have : (u : ℝ) * Real.sqrt (k : ℝ) < (wm : ℝ) * Real.sqrt (k : ℝ) := by
      rwa [← hBm_sk, ← hAm_sk]
    have : (u : ℝ) < (wm : ℝ) := lt_of_mul_lt_mul_right this (le_of_lt hsk_pos)
    exact_mod_cast this
  have hv_lt : v < wn := by
    have : (v : ℝ) * Real.sqrt (k : ℝ) < (wn : ℝ) * Real.sqrt (k : ℝ) := by
      rwa [← hBn_sk, ← hAn_sk]
    have : (v : ℝ) < (wn : ℝ) := lt_of_mul_lt_mul_right this (le_of_lt hsk_pos)
    exact_mod_cast this
  have hgapR : ((wm : ℝ) - (u : ℝ)) = ((wn : ℝ) - (v : ℝ)) := by
    have : ((wm : ℝ) - (u : ℝ)) * Real.sqrt (k : ℝ) = ((wn : ℝ) - (v : ℝ)) * Real.sqrt (k : ℝ) := by
      linarith [hlinR, hAm_sk, hAn_sk, hBm_sk, hBn_sk]
    exact mul_right_cancel₀ hsk_pos.ne' this
  have hgapN : wm + v = wn + u := by
    have : ((wm + v : ℕ) : ℝ) = ((wn + u : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨k, wm - u, u, v, hk_pos, by omega, ?_, ?_, ?_, ?_⟩
  · rwa [show u + (wm - u) = wm by omega]
  · rwa [show v + (wm - u) = wn by omega]
  · rwa [← hym_ku]
  · rwa [← hyn_kv]
