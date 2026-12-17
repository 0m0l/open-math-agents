import OMAStatements.S_mo_322848

namespace OMA.S_mo_322848
open Polynomial Finset

theorem G_closed : ∀ n k, gaussianMinusOne n k =
    if n % 2 = 0 ∧ k % 2 = 1 then 0 else ((n/2).choose (k/2) : ℤ)
  | _, 0 => by simp [gaussianMinusOne]
  | 0, k+1 => by
      rw [gaussianMinusOne]
      split_ifs with h
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | n+1, k+1 => by
      rw [gaussianMinusOne, G_closed n k, G_closed n (k+1)]
      rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
      · have h1 : (2*a+1)/2 = a := by omega
        have h2 : (2*b+1)/2 = b := by omega
        have h3 : (2*b)/2 = b := by omega
        simp only [h1, h2, h3, Nat.add_mod_right, Nat.mul_mod_right, show (2*a) % 2 = 0 by omega, show ¬ ((2*b) % 2 = 1) by omega,
          show (2*b+1) % 2 = 1 by omega, show ¬ ((2*a+1) % 2 = 0) by omega, show 2*a/2 = a by omega]
        simp
      · have h1 : (2*a+1)/2 = a := by omega
        have h2 : (2*b+1+1)/2 = b+1 := by omega
        have h3 : (2*b+1)/2 = b := by omega
        simp only [h1, h2, h3, Nat.add_mod_right, Nat.mul_mod_right, show (2*a) % 2 = 0 by omega, show ¬ ((2*b+1+1) % 2 = 1) by omega,
          show (2*b+1) % 2 = 1 by omega, show ¬ ((2*a+1) % 2 = 0) by omega, show 2*a/2 = a by omega]
        simp [pow_succ]
      · have h1 : (2*a+1+1)/2 = a+1 := by omega
        have h2 : (2*b+1)/2 = b := by omega
        have h3 : (2*b)/2 = b := by omega
        simp only [h1, h2, h3, Nat.add_mod_right, Nat.mul_mod_right, show ¬ ((2*a+1) % 2 = 0) by omega, show ¬ ((2*b) % 2 = 1) by omega,
          show (2*b+1) % 2 = 1 by omega, show (2*a+1+1) % 2 = 0 by omega, show (2*a+1)/2 = a by omega]
        simp [pow_succ, pow_mul]
      · have h1 : (2*a+1+1)/2 = a+1 := by omega
        have h2 : (2*b+1+1)/2 = b+1 := by omega
        have h3 : (2*b+1)/2 = b := by omega
        simp only [h1, h2, h3, Nat.add_mod_right, Nat.mul_mod_right, show ¬ ((2*a+1) % 2 = 0) by omega, show ¬ ((2*b+1+1) % 2 = 1) by omega,
          show (2*b+1) % 2 = 1 by omega, show (2*a+1+1) % 2 = 0 by omega, show (2*a+1)/2 = a by omega]
        simp [pow_succ, pow_mul, Nat.choose_succ_succ]

theorem G_nonneg (n k : ℕ) : 0 ≤ gaussianMinusOne n k := by
  rw [G_closed]; split_ifs <;> positivity

theorem G_self (n : ℕ) : gaussianMinusOne n n = 1 := by
  rw [G_closed]; split_ifs with h
  · omega
  · simp

theorem G_symm (n k : ℕ) (h : k ≤ n) : gaussianMinusOne n (n - k) = gaussianMinusOne n k := by
  rw [G_closed, G_closed]
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩ <;>
  rcases Nat.even_or_odd' k with ⟨b, rfl | rfl⟩
  · rw [if_neg (by omega), if_neg (by omega), show (2*a - 2*b)/2 = a - b by omega,
      show 2*a/2 = a by omega, show 2*b/2 = b by omega, Nat.choose_symm (by omega)]
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), show (2*a+1 - 2*b)/2 = a - b by omega,
      show (2*a+1)/2 = a by omega, show 2*b/2 = b by omega, Nat.choose_symm (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), show (2*a+1 - (2*b+1))/2 = a - b by omega,
      show (2*a+1)/2 = a by omega, show (2*b+1)/2 = b by omega, Nat.choose_symm (by omega)]

theorem B_succ (n : ℕ) : eulerianMinusOne (n+1) = ∑ k ∈ range (n+1),
    C (gaussianMinusOne (n + 1) (k + 1)) *
          (geometricPolynomial (k + 1) * (X ^ (n - k) + X) +
            C ((2 : ℤ) ^ (k + 1)) * X * geometricPolynomial k *
              eulerianMinusOne (n - k)) := by
  rw [eulerianMinusOne]
  exact Fin.sum_univ_eq_sum_range (fun k => C (gaussianMinusOne (n + 1) (k + 1)) *
          (geometricPolynomial (k + 1) * (X ^ (n - k) + X) +
            C ((2 : ℤ) ^ (k + 1)) * X * geometricPolynomial k *
              eulerianMinusOne (n - k))) (n+1)

theorem coeff_S (k i : ℕ) : (geometricPolynomial k).coeff i = if i < k then 1 else 0 := by
  simp [geometricPolynomial, coeff_X_pow]

theorem one_sub_X_mul_S (k : ℕ) : (1 - X) * geometricPolynomial k = 1 - X ^ k :=
  mul_neg_geom_sum X k

theorem coeff_XS (k i : ℕ) : (X * geometricPolynomial k).coeff i = if 1 ≤ i ∧ i ≤ k then 1 else 0 := by
  rcases i with _ | i
  · simp
  · rw [coeff_X_mul, coeff_S]; split_ifs <;> omega

theorem S_deg (k : ℕ) : (geometricPolynomial (k+1)).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro i hi; rw [coeff_S, if_neg (by omega)]

theorem XS_deg (k : ℕ) : (X * geometricPolynomial k).natDegree ≤ k + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro i hi; rw [coeff_XS, if_neg (by omega)]

theorem P_deg (m : ℕ) : ((X : ℤ[X]) ^ m + X).natDegree ≤ m + 1 := by
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_X_pow]; omega
  · rw [natDegree_X]; omega

theorem S_refl (k : ℕ) : reflect k (geometricPolynomial (k+1)) = geometricPolynomial (k+1) := by
  ext i; rw [coeff_reflect, coeff_S, coeff_S]
  by_cases h : i ≤ k
  · rw [revAt_le h, if_pos (by omega), if_pos (by omega)]
  · rw [revAt_eq_self_of_lt (by omega)]

theorem XS_refl (k : ℕ) : reflect (k+1) (X * geometricPolynomial k) = X * geometricPolynomial k := by
  ext i; rw [coeff_reflect, coeff_XS, coeff_XS]
  by_cases h : i ≤ k + 1
  · rw [revAt_le h]; split_ifs <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]

theorem P_refl (m : ℕ) : reflect (m+1) ((X : ℤ[X]) ^ m + X) = X ^ m + X := by
  ext i; rw [coeff_reflect]
  simp only [coeff_add, coeff_X_pow, coeff_X]
  by_cases h : i ≤ m + 1
  · rw [revAt_le h]; split_ifs <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]

theorem reflect_sum' (N : ℕ) (s : Finset ℕ) (f : ℕ → ℤ[X]) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]

theorem invariant : ∀ N, (eulerianMinusOne N).natDegree ≤ N ∧
    reflect N (eulerianMinusOne N) = eulerianMinusOne N
  | 0 => by simp [eulerianMinusOne, reflect_zero]
  | n+1 => by
    have IH : ∀ k ∈ range (n+1), (eulerianMinusOne (n-k)).natDegree ≤ n - k ∧
        reflect (n-k) (eulerianMinusOne (n-k)) = eulerianMinusOne (n-k) := by
      intro k hk
      have := mem_range.1 hk
      exact invariant (n-k)
    rw [B_succ]
    constructor
    · apply natDegree_sum_le_of_forall_le
      intro k hk
      obtain ⟨h1, -⟩ := IH k hk
      have hk' := mem_range.1 hk
      refine (natDegree_C_mul_le _ _).trans ?_
      apply natDegree_add_le_of_degree_le
      · have := natDegree_mul_le_of_le (S_deg k) (P_deg (n-k)); omega
      · rw [mul_assoc, mul_assoc]
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [← mul_assoc]
        have := natDegree_mul_le_of_le (XS_deg k) h1; omega
    · rw [reflect_sum']
      apply sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := IH k hk
      have hk' := mem_range.1 hk
      rw [reflect_C_mul, reflect_add]
      congr 2
      · have e : n + 1 = k + (n - k + 1) := by omega
        rw [e, reflect_mul _ _ (S_deg k) (P_deg (n-k)), S_refl, P_refl]
      · have e : n + 1 = (k + 1) + (n - k) := by omega
        rw [mul_assoc, mul_assoc, reflect_C_mul, ← mul_assoc, e,
          reflect_mul _ _ (XS_deg k) h1, XS_refl, h2]

theorem palin (N j : ℕ) (h : j ≤ N) :
    (eulerianMinusOne N).coeff (N - j) = (eulerianMinusOne N).coeff j := by
  have := congrArg (fun p => p.coeff j) (invariant N).2
  simp only [coeff_reflect, revAt_le h] at this
  exact this

theorem coeff_zero_B (n : ℕ) : (eulerianMinusOne (n+1)).coeff 0 = 1 := by
  rw [B_succ, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_add, mul_coeff_zero, coeff_S, coeff_X_pow, coeff_X_zero, coeff_C_zero,
    mul_zero, zero_mul, add_zero]
  rw [sum_eq_single n]
  · simp [G_self]
  · intro k hk hkn; have := mem_range.1 hk
    rw [if_neg (show ¬ (0 = n - k) by omega)]; simp
  · intro h; exact absurd (mem_range.2 (by omega)) h

def Qp (N : ℕ) : Prop := ∀ a b, a ≤ b → a + b ≤ N →
  (eulerianMinusOne N).coeff a ≤ (eulerianMinusOne N).coeff b

theorem nonneg_of_Q (M : ℕ) (hQ : Qp M) (j : ℕ) : 0 ≤ (eulerianMinusOne M).coeff j := by
  rcases M with _ | m
  · simp [eulerianMinusOne]
  · by_cases hj : j ≤ m + 1
    · have := hQ 0 j (by omega) (by omega); rw [coeff_zero_B] at this; linarith
    · rw [coeff_eq_zero_of_natDegree_lt (by have := (invariant (m+1)).1; omega)]

theorem diff_formula (n j : ℕ) :
    (eulerianMinusOne (n+1)).coeff (j+1) - (eulerianMinusOne (n+1)).coeff j =
    ∑ k ∈ range (n+1), gaussianMinusOne (n+1) (k+1) *
      ((((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) +
        2^(k+1) * ((1 - X^k) * eulerianMinusOne (n-k)).coeff j) := by
  have h : (1 - X) * eulerianMinusOne (n+1) = ∑ k ∈ range (n+1),
      C (gaussianMinusOne (n+1) (k+1)) * ((1 - X^(k+1)) * (X^(n-k) + X) +
        C ((2:ℤ)^(k+1)) * (X * ((1 - X^k) * eulerianMinusOne (n-k)))) := by
    rw [B_succ, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← one_sub_X_mul_S, ← one_sub_X_mul_S]
    ring
  have h2 := congrArg (fun p => p.coeff (j+1)) h
  simp only [coeff_X_mul, finsetSum_coeff, coeff_C_mul, coeff_add] at h2
  have h3 : ((1 - X) * eulerianMinusOne (n+1)).coeff (j+1) =
      (eulerianMinusOne (n+1)).coeff (j+1) - (eulerianMinusOne (n+1)).coeff j := by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_mul]
  rw [← h3, h2]

theorem t1_bound (n j k : ℕ) (hj : j < n) (hk : k ≤ n) :
    -(if k + 1 = j then 1 else 0) ≤ (((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) := by
  have e : ((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X) = X^(n-k) + X^1 - X^(n+1) - X^(k+2) := by
    rw [show n + 1 = (k+1) + (n-k) by omega]; ring
  rw [e]
  simp only [coeff_sub, coeff_add, coeff_X_pow]
  split_ifs <;> omega

theorem t2_eq (k j : ℕ) (p : ℤ[X]) :
    ((1 - X^k) * p).coeff j = p.coeff j - if k ≤ j then p.coeff (j - k) else 0 := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']

theorem t1_bound' (n j k : ℕ) (hj : 2 * j ≤ n) (hk : k ≤ n) :
    -(if k + 1 = j then 1 else 0) ≤ (((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) := by
  have e : ((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X) = X^(n-k) + X^1 - X^(n+1) - X^(k+2) := by
    rw [show n + 1 = (k+1) + (n-k) by omega]; ring
  rw [e]
  simp only [coeff_sub, coeff_add, coeff_X_pow]
  split_ifs <;> omega

theorem t1_zero (n j k : ℕ) (hj : 2 * j + 1 ≤ n) (hk : k = n - j) :
    0 ≤ (((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) := by
  have e : ((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X) = X^(n-k) + X^1 - X^(n+1) - X^(k+2) := by
    rw [show n + 1 = (k+1) + (n-k) by omega]; ring
  rw [e]
  simp only [coeff_sub, coeff_add, coeff_X_pow]
  split_ifs <;> omega

theorem t2_nonneg (n j k : ℕ) (IH : ∀ M ≤ n, Qp M) (hj : 2 * j ≤ n) (hk : k ≤ n) :
    0 ≤ ((1 - X^k) * eulerianMinusOne (n-k)).coeff j := by
  rw [t2_eq]
  split_ifs with h
  · have := IH (n-k) (by omega) (j-k) j (by omega) (by omega); linarith
  · have := nonneg_of_Q (n-k) (IH _ (by omega)) j; linarith

theorem top_one (j : ℕ) (hj : 1 ≤ j) : (eulerianMinusOne j).coeff j = 1 := by
  have := palin j j le_rfl
  rw [Nat.sub_self] at this
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  rw [← this, coeff_zero_B]

theorem t2_one (n j k : ℕ) (hj : 2 * j + 1 ≤ n) (hj1 : 1 ≤ j) (hk : k = n - j) :
    ((1 - X^k) * eulerianMinusOne (n-k)).coeff j = 1 := by
  rw [t2_eq, if_neg (by omega), show n - k = j by omega, top_one j hj1]; simp

theorem termA (n j k : ℕ) (IH : ∀ M ≤ n, Qp M) (hj : 2 * j ≤ n) (hk : k ≤ n) :
    -(if k + 1 = j then gaussianMinusOne (n+1) j else 0) ≤
      gaussianMinusOne (n+1) (k+1) *
      ((((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) +
        2^(k+1) * ((1 - X^k) * eulerianMinusOne (n-k)).coeff j) := by
  have h1 := t1_bound' n j k hj hk
  have h2 := t2_nonneg n j k IH hj hk
  have hG := G_nonneg (n+1) (k+1)
  have hp : (0:ℤ) ≤ 2^(k+1) := by positivity
  have h3 : gaussianMinusOne (n+1) (k+1) * (-(if k + 1 = j then 1 else 0)) ≤
      gaussianMinusOne (n+1) (k+1) *
      ((((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) +
        2^(k+1) * ((1 - X^k) * eulerianMinusOne (n-k)).coeff j) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hG
  split_ifs at h3 ⊢ with h
  · subst h; linarith
  · linarith

theorem termB (n j k : ℕ) (IH : ∀ M ≤ n, Qp M) (hj : 2 * j + 1 ≤ n) (hj1 : 1 ≤ j) (hk : k = n - j) :
    gaussianMinusOne (n+1) j ≤
      gaussianMinusOne (n+1) (k+1) *
      ((((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) +
        2^(k+1) * ((1 - X^k) * eulerianMinusOne (n-k)).coeff j) := by
  have h1 := t1_zero n j k hj hk
  rw [t2_one n j k hj hj1 hk]
  have hG : gaussianMinusOne (n+1) (k+1) = gaussianMinusOne (n+1) j := by
    rw [← G_symm (n+1) j (by omega)]; congr 1; omega
  rw [hG]
  have hG0 := G_nonneg (n+1) j
  have hp : (1:ℤ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  nlinarith

theorem step (n : ℕ) (IH : ∀ M ≤ n, Qp M) (j : ℕ) (hj : 2 * j + 1 ≤ n + 1) :
    (eulerianMinusOne (n+1)).coeff j ≤ (eulerianMinusOne (n+1)).coeff (j+1) := by
  by_cases he : 2 * j + 1 = n + 1
  · have := palin (n+1) (j+1) (by omega)
    rw [show n + 1 - (j+1) = j by omega] at this
    rw [this]
  have hj' : 2 * j + 1 ≤ n := by omega
  have hd := diff_formula n j
  suffices h : 0 ≤ ∑ k ∈ range (n+1), gaussianMinusOne (n+1) (k+1) *
      ((((1:ℤ[X]) - X^(k+1)) * (X^(n-k) + X)).coeff (j+1) +
        2^(k+1) * ((1 - X^k) * eulerianMinusOne (n-k)).coeff j) by linarith
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · apply sum_nonneg
    intro k hk
    have := termA n j k IH (by omega) (by have := mem_range.1 hk; omega)
    rw [if_neg (by omega)] at this; linarith
  · calc (0:ℤ) = ∑ k ∈ range (n+1), ((if k = n - j then gaussianMinusOne (n+1) j else 0) -
          (if k = j - 1 then gaussianMinusOne (n+1) j else 0)) := by
          rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.2 (by omega)),
            if_pos (mem_range.2 (by omega)), sub_self]
      _ ≤ _ := by
          apply sum_le_sum
          intro k hk
          have hk' := mem_range.1 hk
          by_cases hkn : k = n - j
          · rw [if_pos hkn, if_neg (by omega)]
            have := termB n j k IH hj' h0 hkn; linarith
          · rw [if_neg hkn]
            have := termA n j k IH (by omega) (by omega)
            by_cases hkj : k = j - 1
            · rw [if_pos hkj]; rw [if_pos (by omega)] at this; linarith
            · rw [if_neg hkj]; rw [if_neg (by omega)] at this; linarith

theorem chain (N : ℕ) (hs : ∀ j, 2 * j + 1 ≤ N →
    (eulerianMinusOne N).coeff j ≤ (eulerianMinusOne N).coeff (j+1)) :
    ∀ d a, 2 * (a + d) ≤ N → (eulerianMinusOne N).coeff a ≤ (eulerianMinusOne N).coeff (a + d)
  | 0, a, _ => le_rfl
  | d+1, a, h => (chain N hs d a (by omega)).trans (hs (a+d) (by omega))

theorem Q_all : ∀ N, Qp N
  | 0 => by intro a b _ _; simp [eulerianMinusOne]
  | n+1 => by
    have IH : ∀ M ≤ n, Qp M := fun M hM => Q_all M
    have hs := step n IH
    intro a b hab habN
    by_cases hb : 2 * b ≤ n + 1
    · have := chain (n+1) hs (b - a) a (by omega)
      rwa [show a + (b - a) = b by omega] at this
    · have := chain (n+1) hs (n + 1 - b - a) a (by omega)
      rw [show a + (n + 1 - b - a) = n + 1 - b by omega, palin (n+1) b (by omega)] at this
      exact this

end OMA.S_mo_322848

theorem OMA.solution : type_of% @OMA.S_mo_322848.main := by
  intro N hN
  refine ⟨N / 2, by omega, ?_, ?_⟩
  · intro a ha b hb hab
    exact OMA.S_mo_322848.Q_all N a b hab (by simp only [Set.mem_Icc] at ha hb; omega)
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    show (OMA.S_mo_322848.eulerianMinusOne N).coeff b ≤ (OMA.S_mo_322848.eulerianMinusOne N).coeff a
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    rw [← OMA.S_mo_322848.palin N b hb.2, ← OMA.S_mo_322848.palin N a ha.2]
    exact OMA.S_mo_322848.Q_all N _ _ (by omega) (by omega)
