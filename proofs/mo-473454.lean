import OMAStatements.S_mo_473454

open Finset MvPolynomial OMA.S_mo_473454

private lemma sum_testBit_two_pow : ∀ (N m : ℕ), m < 2 ^ N →
    (∑ k ∈ range N, if m.testBit k then (2 : ℕ) ^ k else 0) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    simp [hm0]
  | N + 1, m, hm => by
    rw [sum_range_succ']
    have hdiv : m / 2 < 2 ^ N := by
      have : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
      omega
    have ih := sum_testBit_two_pow N (m / 2) hdiv
    have hshift : (∑ k ∈ range N, if m.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (∑ k ∈ range N, if (m / 2).testBit k then 2 ^ k else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hshift, ih, Nat.testBit_zero]
    have hmod : (if decide (m % 2 = 1) then 2 ^ 0 else 0) = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hmod]
    omega

private lemma coeff_X_mul_X_pow (i j k : ℕ) (m : ℕ →₀ ℕ) :
    coeff m ((X i : MvPolynomial ℕ ℂ) * (X j : MvPolynomial ℕ ℂ) ^ k) =
      if m = Finsupp.single i 1 + Finsupp.single j k then 1 else 0 := by
  rw [X, X, monomial_pow, one_pow, monomial_mul, mul_one, coeff_monomial]
  simp [eq_comm]

private lemma coeff_X_pow_mul_X_pow (i a j b : ℕ) (m : ℕ →₀ ℕ) :
    coeff m ((X i : MvPolynomial ℕ ℂ) ^ a * (X j : MvPolynomial ℕ ℂ) ^ b) =
      if m = Finsupp.single i a + Finsupp.single j b then 1 else 0 := by
  rw [X, X, monomial_pow, monomial_pow, one_pow, one_pow, monomial_mul, mul_one, coeff_monomial]
  simp [eq_comm]

private lemma coeff_X_eq (i : ℕ) (m : ℕ →₀ ℕ) :
    coeff m (X i : MvPolynomial ℕ ℂ) = if m = Finsupp.single i 1 then 1 else 0 := by
  rw [X, coeff_monomial]
  simp [eq_comm]

private lemma coeff_X_pow_eq (i k : ℕ) (m : ℕ →₀ ℕ) :
    coeff m ((X i : MvPolynomial ℕ ℂ) ^ k) = if m = Finsupp.single i k then 1 else 0 := by
  rw [X, monomial_pow, one_pow, coeff_monomial]
  simp [eq_comm]

private lemma isHomogeneous_X_pow_mul_X_pow (i a j b : ℕ) :
    ((X i : MvPolynomial ℕ ℂ) ^ a * (X j : MvPolynomial ℕ ℂ) ^ b).IsHomogeneous (a + b) := by
  simpa using (isHomogeneous_X ℂ i |>.pow a).mul (isHomogeneous_X ℂ j |>.pow b)

private lemma single_one_ne {a b : ℕ} (hab : a ≠ b) :
    Finsupp.single a (1 : ℕ) ≠ Finsupp.single b 1 := by
  intro h
  have hh := congrArg (fun f : ℕ →₀ ℕ => f a) h
  simp [hab] at hh

private lemma mem_K_sub_sub_linear (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heval : primePoint a - primePoint b - primePoint c = 0) :
    (X a - X b - X c : MvPolynomial ℕ ℂ) ∈ K := by
  refine ⟨⟨1, le_rfl, ?_⟩, ?_, ?_⟩
  · exact ((isHomogeneous_X ℂ a).sub (isHomogeneous_X ℂ b)).sub (isHomogeneous_X ℂ c)
  · intro m
    rw [coeff_sub, coeff_sub, coeff_X_eq, coeff_X_eq, coeff_X_eq]
    by_cases hma : m = Finsupp.single a 1
    · rw [if_pos hma, if_neg (hma ▸ single_one_ne hab), if_neg (hma ▸ single_one_ne hac)]
      norm_num
    · rw [if_neg hma]
      by_cases hmb : m = Finsupp.single b 1
      · rw [if_pos hmb, if_neg (hmb ▸ single_one_ne hbc)]
        norm_num
      · rw [if_neg hmb]
        by_cases hmc : m = Finsupp.single c 1
        · rw [if_pos hmc]; norm_num
        · rw [if_neg hmc]; norm_num
  · simpa [map_sub, eval_X] using heval

private lemma mem_K_quad :
    ((X 3 : MvPolynomial ℕ ℂ) * X 0 - X 1 ^ 2 - X 0 ^ 2) ∈ K := by
  refine ⟨⟨2, by omega, ?_⟩, ?_, ?_⟩
  · have h1 : ((X 3 : MvPolynomial ℕ ℂ) * X 0).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ 3).mul (isHomogeneous_X ℂ 0)
    exact (h1.sub ((isHomogeneous_X ℂ 1).pow 2)).sub ((isHomogeneous_X ℂ 0).pow 2)
  · intro m
    rw [coeff_sub, coeff_sub,
      show (X 3 : MvPolynomial ℕ ℂ) * X 0 = X 3 * X 0 ^ 1 by simp,
      coeff_X_mul_X_pow, coeff_X_pow_eq, coeff_X_pow_eq]
    have h12 : Finsupp.single 3 1 + Finsupp.single 0 1 ≠ Finsupp.single 1 2 := by
      intro h; have hh := congrArg (fun f : ℕ →₀ ℕ => f 3) h; simp at hh
    have h13 : Finsupp.single 3 1 + Finsupp.single 0 1 ≠ Finsupp.single 0 2 := by
      intro h; have hh := congrArg (fun f : ℕ →₀ ℕ => f 3) h; simp at hh
    have h23 : Finsupp.single 1 2 ≠ Finsupp.single 0 2 := by
      intro h; have hh := congrArg (fun f : ℕ →₀ ℕ => f 1) h; simp at hh
    by_cases h1 : m = Finsupp.single 3 1 + Finsupp.single 0 1
    · rw [if_pos h1, if_neg (h1 ▸ h12), if_neg (h1 ▸ h13)]; norm_num
    · rw [if_neg h1]
      by_cases h2 : m = Finsupp.single 1 2
      · rw [if_pos h2, if_neg (h2 ▸ h23)]; norm_num
      · rw [if_neg h2]
        by_cases h3 : m = Finsupp.single 0 2
        · rw [if_pos h3]; norm_num
        · rw [if_neg h3]; norm_num
  · simp [map_sub, map_mul, map_pow, eval_X, primePoint]
    norm_num

private lemma mem_K_cubic :
    ((X 1 : MvPolynomial ℕ ℂ) ^ 3 - X 4 * X 0 ^ 2 - X 0 ^ 3) ∈ K := by
  refine ⟨⟨3, by omega, ?_⟩, ?_, ?_⟩
  · have h2 : ((X 4 : MvPolynomial ℕ ℂ) * X 0 ^ 2).IsHomogeneous 3 := by
      simpa using (isHomogeneous_X ℂ 4).mul ((isHomogeneous_X ℂ 0).pow 2)
    exact (((isHomogeneous_X ℂ 1).pow 3).sub h2).sub ((isHomogeneous_X ℂ 0).pow 3)
  · intro m
    rw [coeff_sub, coeff_sub, coeff_X_pow_eq, coeff_X_mul_X_pow, coeff_X_pow_eq]
    have h12 : Finsupp.single 1 3 ≠ Finsupp.single 4 1 + Finsupp.single 0 2 := by
      intro h; have hh := congrArg (fun f : ℕ →₀ ℕ => f 1) h; simp at hh
    have h13 : Finsupp.single 1 3 ≠ Finsupp.single 0 3 := by
      intro h; have hh := congrArg (fun f : ℕ →₀ ℕ => f 1) h; simp at hh
    have h23 : Finsupp.single 4 1 + Finsupp.single 0 2 ≠ Finsupp.single 0 3 := by
      intro h; have hh := congrArg (fun f : ℕ →₀ ℕ => f 4) h; simp at hh
    by_cases h1 : m = Finsupp.single 1 3
    · rw [if_pos h1, if_neg (h1 ▸ h12), if_neg (h1 ▸ h13)]; norm_num
    · rw [if_neg h1]
      by_cases h2 : m = Finsupp.single 4 1 + Finsupp.single 0 2
      · rw [if_pos h2, if_neg (h2 ▸ h23)]; norm_num
      · rw [if_neg h2]
        by_cases h3 : m = Finsupp.single 0 3
        · rw [if_pos h3]; norm_num
        · rw [if_neg h3]; norm_num
  · simp [map_sub, map_mul, map_pow, eval_X, primePoint]
    norm_num

private lemma mem_K_binary (i : ℕ) (hi : 2 ≤ i) :
    let n := Nat.nth Nat.Prime (i - 1)
    ((X i : MvPolynomial ℕ ℂ) * X 0 ^ (n - 1) -
      ∑ k ∈ range n,
        if n.testBit k then (X 1 : MvPolynomial ℕ ℂ) ^ k * X 0 ^ (n - k) else 0) ∈ K := by
  intro n
  have hn_prime : n.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 1)
  have hn_ge2 : 2 ≤ n := hn_prime.two_le
  refine ⟨⟨n, by omega, ?_⟩, ?_, ?_⟩
  · have hleft : ((X i : MvPolynomial ℕ ℂ) * X 0 ^ (n - 1)).IsHomogeneous n := by
      have h := (isHomogeneous_X ℂ i).mul ((isHomogeneous_X ℂ 0).pow (n - 1))
      rwa [show 1 + 1 * (n - 1) = n by omega] at h
    have hright : (∑ k ∈ range n,
        if n.testBit k then (X 1 : MvPolynomial ℕ ℂ) ^ k * X 0 ^ (n - k) else 0).IsHomogeneous n := by
      refine IsHomogeneous.sum _ _ _ fun k hk => ?_
      have hkn : k < n := mem_range.mp hk
      split_ifs
      · have h := isHomogeneous_X_pow_mul_X_pow 1 k 0 (n - k)
        rwa [show k + (n - k) = n by omega] at h
      · exact isHomogeneous_zero ℕ ℂ n
    exact hleft.sub hright
  · intro m
    rw [coeff_sub, coeff_X_mul_X_pow, coeff_sum]
    have hzero (k : ℕ) (hk : k ≠ m 1) :
        coeff m (if n.testBit k then (X 1 : MvPolynomial ℕ ℂ) ^ k * X 0 ^ (n - k) else 0) = 0 := by
      split_ifs
      · rw [coeff_X_pow_mul_X_pow, if_neg]
        intro heq
        have hh := congrArg (fun f : ℕ →₀ ℕ => f 1) heq
        simp at hh
        exact hk hh.symm
      · exact coeff_zero m
    by_cases hm : m 1 ∈ range n
    · rw [sum_eq_single_of_mem _ hm (fun k _ hk => hzero k hk)]
      by_cases hb : n.testBit (m 1)
      · rw [if_pos hb, coeff_X_pow_mul_X_pow]
        split_ifs <;> simp
      · rw [if_neg hb, coeff_zero]
        split_ifs <;> simp
    · rw [sum_eq_zero (fun k hk => hzero k (fun h => hm (h ▸ hk)))]
      split_ifs <;> simp
  · have hi0 : i ≠ 0 := by omega
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, map_sum]
    have hsum : (∑ k ∈ range n,
        eval primePoint (if n.testBit k then (X 1 : MvPolynomial ℕ ℂ) ^ k * X 0 ^ (n - k) else 0)) =
        (n : ℂ) := by
      have hcast := congrArg (fun t : ℕ => (t : ℂ)) (sum_testBit_two_pow n n Nat.lt_two_pow_self)
      rw [Nat.cast_sum] at hcast
      rw [← hcast]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [primePoint]
    rw [hsum]
    simp [primePoint, hi0, n]

theorem OMA.solution : type_of% @OMA.S_mo_473454.main := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy0, hyI⟩
    have hyK : ∀ f ∈ K, eval y f = 0 := fun f hf => hyI f (Ideal.subset_span hf)
    have hf1 : (X 2 - X 1 - X 0 : MvPolynomial ℕ ℂ) ∈ K := by
      refine mem_K_sub_sub_linear 2 1 0 (by omega) (by omega) (by omega) ?_
      simp [primePoint]; norm_num
    have hf2 : (X 3 - X 2 - X 1 : MvPolynomial ℕ ℂ) ∈ K := by
      refine mem_K_sub_sub_linear 3 2 1 (by omega) (by omega) (by omega) ?_
      simp [primePoint]; norm_num
    have hf4 : (X 4 - X 3 - X 1 : MvPolynomial ℕ ℂ) ∈ K := by
      refine mem_K_sub_sub_linear 4 3 1 (by omega) (by omega) (by omega) ?_
      simp [primePoint]; norm_num
    have he1 : y 2 - y 1 - y 0 = 0 := by simpa [map_sub, eval_X] using hyK _ hf1
    have he2 : y 3 - y 2 - y 1 = 0 := by simpa [map_sub, eval_X] using hyK _ hf2
    have he3 : y 3 * y 0 - y 1 ^ 2 - y 0 ^ 2 = 0 := by
      simpa [map_sub, map_mul, map_pow, eval_X] using hyK _ mem_K_quad
    have he4 : y 4 - y 3 - y 1 = 0 := by simpa [map_sub, eval_X] using hyK _ hf4
    have he5 : y 1 ^ 3 - y 4 * y 0 ^ 2 - y 0 ^ 3 = 0 := by
      simpa [map_sub, map_mul, map_pow, eval_X] using hyK _ mem_K_cubic
    have hy1 : y 1 = 2 := by
      rw [hy0] at he1 he3 he5
      have h2 : y 2 = y 1 + 1 := by linear_combination he1
      have h3 : y 3 = 2 * y 1 + 1 := by linear_combination he2 + h2
      have h4 : y 4 = 3 * y 1 + 1 := by linear_combination he4 + h3
      have hquad : y 1 * (y 1 - 2) = 0 := by linear_combination -he3 + h3
      rcases mul_eq_zero.mp hquad with hzero | htwo
      · exfalso
        rw [hzero] at h4 he5
        norm_num at h4
        rw [h4] at he5
        norm_num at he5
      · linear_combination htwo
    funext i
    match i with
    | 0 => simpa [primePoint] using hy0
    | 1 => simpa [primePoint] using hy1
    | i + 2 =>
      have hbin := hyK _ (mem_K_binary (i + 2) (by omega))
      set n := Nat.nth Nat.Prime (i + 2 - 1)
      rw [map_sub, map_mul, map_pow, eval_X, eval_X, map_sum, hy0, one_pow, mul_one] at hbin
      have hsum : (∑ k ∈ range n,
          eval y (if n.testBit k then (X 1 : MvPolynomial ℕ ℂ) ^ k * X 0 ^ (n - k) else 0)) =
          (n : ℂ) := by
        have hcast := congrArg (fun t : ℕ => (t : ℂ)) (sum_testBit_two_pow n n Nat.lt_two_pow_self)
        rw [Nat.cast_sum] at hcast
        rw [← hcast]
        refine sum_congr rfl fun k _ => ?_
        split_ifs <;> simp [hy0, hy1]
      rw [hsum, sub_eq_zero] at hbin
      simpa [primePoint, n] using hbin
  · rintro rfl
    refine ⟨by simp [primePoint], ?_⟩
    intro f hf
    have hle : Ideal.span K ≤ RingHom.ker (eval primePoint) := by
      rw [Ideal.span_le]
      intro g hg
      exact hg.2.2
    exact hle hf
