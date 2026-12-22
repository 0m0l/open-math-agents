import OMAStatements.S_arxiv_1905_07032
import Mathlib

open MeasureTheory Set

namespace P1905

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma norm_le_of_inner_six (x : H) (hx : inner ℂ x x = 6) : ‖x‖ ≤ 5 / 2 := by
  have h1 : ‖x‖ ^ 2 = 6 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
    rw [hx] at h
    have h' : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((6 : ℝ) : ℂ) := by push_cast; exact h.symm
    exact Complex.ofReal_injective h'
  nlinarith [sq_nonneg (‖x‖ - 5 / 2)]

lemma coef_bound (x y u : H) (α β : ℂ)
    (hx : inner ℂ x x = 6) (hy : inner ℂ y y = 6) (hxy : ‖inner ℂ x y‖ ≤ 1)
    (hu : u = α • x + β • y) (hn : ‖u‖ = 1) : ‖α‖ + ‖β‖ ≤ 1 := by
  have hyx : ‖inner ℂ y x‖ ≤ 1 := by rw [norm_inner_symm]; exact hxy
  have h1 : inner ℂ x u = α * 6 + β * inner ℂ x y := by
    rw [hu, inner_add_right, inner_smul_right, inner_smul_right, hx]
  have h2 : inner ℂ y u = α * inner ℂ y x + β * 6 := by
    rw [hu, inner_add_right, inner_smul_right, inner_smul_right, hy]
  have c1 : ‖inner ℂ x u‖ ≤ 5 / 2 := by
    have := norm_inner_le_norm (𝕜 := ℂ) x u
    rw [hn, mul_one] at this
    exact this.trans (norm_le_of_inner_six x hx)
  have c2 : ‖inner ℂ y u‖ ≤ 5 / 2 := by
    have := norm_inner_le_norm (𝕜 := ℂ) y u
    rw [hn, mul_one] at this
    exact this.trans (norm_le_of_inner_six y hy)
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  have n1 : 6 * ‖α‖ ≤ 5 / 2 + ‖β‖ := by
    have e : α * 6 = inner ℂ x u - β * inner ℂ x y := by rw [h1]; ring
    have h := norm_sub_le (inner ℂ x u) (β * inner ℂ x y)
    rw [← e, norm_mul, norm_mul, h6] at h
    nlinarith [mul_le_mul_of_nonneg_left hxy (norm_nonneg β)]
  have n2 : 6 * ‖β‖ ≤ 5 / 2 + ‖α‖ := by
    have e : β * 6 = inner ℂ y u - α * inner ℂ y x := by rw [h2]; ring
    have h := norm_sub_le (inner ℂ y u) (α * inner ℂ y x)
    rw [← e, norm_mul, norm_mul, h6] at h
    nlinarith [mul_le_mul_of_nonneg_left hyx (norm_nonneg α)]
  linarith

lemma decay (E : ℤ → H)
    (hG3 : ∀ k l : ℤ, ‖inner ℂ (E k) (E l)‖ * |(l : ℝ) - (k : ℝ)| ≤ 2)
    (u : H) (n : ℕ) (α β : ℂ) (hu : u = α • E n + β • E (-(n : ℤ)))
    (hab : ‖α‖ + ‖β‖ ≤ 1) (K : ℕ) (hK : K < n) (k : ℤ) (hk : |k| ≤ K) :
    ‖inner ℂ (E k) u‖ * ((n : ℝ) - K) ≤ 2 := by
  have hm : (0 : ℝ) < (n : ℝ) - K := by
    have : (K : ℝ) < n := by exact_mod_cast hK
    linarith
  have hkR : |(k : ℝ)| ≤ K := by exact_mod_cast hk
  have hk1 := abs_le.mp hkR
  have a1 : (n : ℝ) - K ≤ |((n : ℤ) : ℝ) - (k : ℝ)| := by
    have := le_abs_self (((n : ℤ) : ℝ) - (k : ℝ))
    push_cast at this ⊢
    linarith [hk1.2]
  have a2 : (n : ℝ) - K ≤ |((-(n : ℤ) : ℤ) : ℝ) - (k : ℝ)| := by
    have := neg_abs_le (((-(n : ℤ) : ℤ) : ℝ) - (k : ℝ))
    push_cast at this ⊢
    linarith [hk1.1]
  have b1 : ‖inner ℂ (E k) (E n)‖ * ((n : ℝ) - K) ≤ 2 :=
    (mul_le_mul_of_nonneg_left a1 (norm_nonneg _)).trans (hG3 k (n : ℤ))
  have b2 : ‖inner ℂ (E k) (E (-(n : ℤ)))‖ * ((n : ℝ) - K) ≤ 2 :=
    (mul_le_mul_of_nonneg_left a2 (norm_nonneg _)).trans (hG3 k (-(n : ℤ)))
  have e : inner ℂ (E k) u = α * inner ℂ (E k) (E n) + β * inner ℂ (E k) (E (-(n : ℤ))) := by
    rw [hu, inner_add_right, inner_smul_right, inner_smul_right]
  have h := norm_add_le (α * inner ℂ (E k) (E n)) (β * inner ℂ (E k) (E (-(n : ℤ))))
  rw [← e, norm_mul, norm_mul] at h
  have t1 := mul_le_mul_of_nonneg_left b1 (norm_nonneg α)
  have t2 := mul_le_mul_of_nonneg_left b2 (norm_nonneg β)
  nlinarith [mul_le_mul_of_nonneg_right h hm.le, t1, t2]

lemma span_pair (x y u v : H) (a c a' c' : ℂ)
    (hu : u = a • x + c • y) (hv : v = a' • x + c' • y)
    (hvv : inner ℂ v v = 1) (hvu : inner ℂ v u = 0) (hu0 : u ≠ 0) :
    ∃ p q r s : ℂ, x = p • u + q • v ∧ y = r • u + s • v := by
  have e1 : c' • u - c • v = (a * c' - a' * c) • x := by rw [hu, hv]; module
  have e2 : a • v - a' • u = (a * c' - a' * c) • y := by rw [hu, hv]; module
  by_cases hd : a * c' - a' * c = 0
  · exfalso
    rw [hd, zero_smul] at e1 e2
    have hc : c = 0 := by
      have h := congrArg (fun w => inner ℂ v w) e1
      simp only [inner_sub_right, inner_smul_right, hvv, hvu, inner_zero_right] at h
      simpa using h
    have ha : a = 0 := by
      have h := congrArg (fun w => inner ℂ v w) e2
      simp only [inner_sub_right, inner_smul_right, hvv, hvu, inner_zero_right] at h
      simpa using h
    apply hu0
    rw [hu, ha, hc]; simp
  · have hx : (a * c' - a' * c)⁻¹ • (c' • u - c • v) = x := by
      rw [e1, smul_smul, inv_mul_cancel₀ hd, one_smul]
    have hy : (a * c' - a' * c)⁻¹ • (a • v - a' • u) = y := by
      rw [e2, smul_smul, inv_mul_cancel₀ hd, one_smul]
    refine ⟨(a * c' - a' * c)⁻¹ * c', -((a * c' - a' * c)⁻¹ * c),
      -((a * c' - a' * c)⁻¹ * a'), (a * c' - a' * c)⁻¹ * a, ?_, ?_⟩
    · rw [← hx]; module
    · rw [← hy]; module

lemma tele (m : ℝ) (hm : 0 < m) : 1 / (m + 1) ^ 2 ≤ 1 / m - 1 / (m + 1) := by
  have hm1 : (0 : ℝ) < m + 1 := by linarith
  have e : 1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
    rw [div_sub_div _ _ hm.ne' hm1.ne']; congr 1; ring
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma tail_sum (K W : ℕ) (hKW : K < W) (N : ℕ) (hN : W ≤ N) :
    ∑ n ∈ Finset.Ioc W N, 1 / ((n : ℝ) - K) ^ 2 ≤ 1 / ((W : ℝ) - K) - 1 / ((N : ℝ) - K) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have h1 : (0 : ℝ) < (N : ℝ) - K := by
      have : (K : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hKW hN
      linarith
    have e : (((N + 1 : ℕ) : ℝ) - K) = ((N : ℝ) - K) + 1 := by push_cast; ring
    rw [e]
    linarith [tele _ h1]

theorem core {ι : Type} (b : HilbertBasis ι ℂ H) (E : ℤ → H)
    (hG1 : ∀ k, inner ℂ (E k) (E k) = 6)
    (hG2 : ∀ k l, inner ℂ (E k) (E l) ≠ 0)
    (hG3 : ∀ k l : ℤ, ‖inner ℂ (E k) (E l)‖ * |(l : ℝ) - (k : ℝ)| ≤ 2)
    (hB : ∀ (x : H) (S : Finset ℤ), ∑ k ∈ S, ‖inner ℂ (E k) x‖ ^ 2 ≤ 2 * Real.pi * ‖x‖ ^ 2)
    (hb : ∀ i, ∃ n : ℕ, ∃ α β : ℂ, b i = α • E n + β • E (-(n : ℤ))) : False := by
  classical
  choose freq α β hb using hb
  have hn : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
  have hn1 : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, hn i]; simp
  have h0 : ∀ i j, i ≠ j → inner ℂ (b i) (b j) = 0 := fun i j h => b.orthonormal.2 h
  have hne0 : ∀ i, b i ≠ 0 := fun i h => by
    have := hn i; rw [h, norm_zero] at this; exact zero_ne_one this
  have hspan : ∀ i i', i ≠ i' → freq i = freq i' →
      ∃ p q r s : ℂ, E (freq i) = p • b i + q • b i' ∧
        E (-(freq i : ℤ)) = r • b i + s • b i' := by
    intro i i' hne he
    have hb' := hb i'
    rw [← he] at hb'
    exact span_pair _ _ _ _ _ _ _ _ (hb i) hb' (hn1 i') (h0 i' i (Ne.symm hne)) (hne0 i)
  have hperp : ∀ i i', i ≠ i' → freq i = freq i' → ∀ j, j ≠ i → j ≠ i' →
      inner ℂ (b j) (E (freq i)) = 0 ∧ inner ℂ (b j) (E (-(freq i : ℤ))) = 0 := by
    intro i i' hne he j hji hji'
    obtain ⟨p, q, r, s, h1, h2⟩ := hspan i i' hne he
    constructor
    · rw [h1, inner_add_right, inner_smul_right, inner_smul_right, h0 j i hji, h0 j i' hji']; simp
    · rw [h2, inner_add_right, inner_smul_right, inner_smul_right, h0 j i hji, h0 j i' hji']; simp
  have hD1 : ∀ i i', i ≠ i' → freq i = freq i' → ∀ j, j ≠ i → j ≠ i' → freq j = freq i →
      False := by
    intro i i' hne he j hji hji' hj
    obtain ⟨h1, h2⟩ := hperp i i' hne he j hji hji'
    have hbj := hb j
    rw [hj] at hbj
    have h3 : inner ℂ (b j) (α j • E (freq i) + β j • E (-(freq i : ℤ))) = 0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2]; simp
    rw [← hbj, hn1 j] at h3
    exact one_ne_zero h3
  have hD2 : ∀ i i', i ≠ i' → freq i = freq i' → ∀ j j', j ≠ j' → freq j = freq j' →
      freq i ≠ freq j → False := by
    intro i i' hne he j j' hne' he' hd
    obtain ⟨p, q, r, s, h1, h2⟩ := hspan j j' hne' he'
    have hji : j ≠ i := fun h => hd (by rw [h])
    have hji' : j ≠ i' := fun h => hd (by rw [he, h])
    have hj'i : j' ≠ i := fun h => hd (by rw [he', h])
    have hj'i' : j' ≠ i' := fun h => hd (by rw [he, he', h])
    have k1 := (hperp i i' hne he j hji hji').1
    have k2 := (hperp i i' hne he j' hj'i hj'i').1
    apply hG2 (freq j) (freq i)
    rw [h1, inner_add_left, inner_smul_left, inner_smul_left, k1, k2]; simp
  have hinj : ∀ i i', i ≠ i' → freq i = freq i' → ∀ j j', j ≠ i' → j' ≠ i' → j ≠ j' →
      freq j = freq j' → False := by
    intro i i' hne he j j' hj hj' hjj hfe
    by_cases hc : freq j = freq i
    · by_cases hji : j = i
      · have hj'i : j' ≠ i := fun h => hjj (by rw [hji, h])
        exact hD1 i i' hne he j' hj'i hj' (by rw [← hfe, hc])
      · exact hD1 i i' hne he j hji hj hc
    · exact hD2 i i' hne he j j' hjj hfe (fun h => hc h.symm)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 100 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 108 := ⟨_, rfl⟩
  have hKW : K < W := by omega
  have hW0 : (0 : ℝ) < (W : ℝ) - K := by
    have : (K : ℝ) < W := by exact_mod_cast hKW
    linarith
  set S : Finset ℤ := Finset.Icc (-(K : ℤ)) K with hS
  have hScard : (S.card : ℝ) = 2 * (K : ℝ) + 1 := by
    have hc : S.card = 2 * K + 1 := by rw [hS, Int.card_Icc]; omega
    rw [hc]; push_cast; ring
  have hT1 : ∀ i, ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤ 2 * Real.pi := fun i => by
    have := hB (b i) S
    rw [hn i] at this
    linarith
  have hT2 : ∀ i, W < freq i → ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤
      (2 * (K : ℝ) + 1) * (4 * (1 / ((freq i : ℝ) - K) ^ 2)) := by
    intro i hi
    have hKf : K < freq i := lt_trans hKW hi
    have hm : (0 : ℝ) < (freq i : ℝ) - K := by
      have : (K : ℝ) < freq i := by exact_mod_cast hKf
      linarith
    have hab : ‖α i‖ + ‖β i‖ ≤ 1 := by
      refine coef_bound (E (freq i)) (E (-(freq i : ℤ))) (b i) (α i) (β i) (hG1 _) (hG1 _) ?_
        (hb i) (hn i)
      have g := hG3 (freq i) (-(freq i : ℤ))
      have h2 : (2 : ℝ) ≤ |((-(freq i : ℤ) : ℤ) : ℝ) - ((freq i : ℤ) : ℝ)| := by
        have := neg_abs_le (((-(freq i : ℤ) : ℤ) : ℝ) - ((freq i : ℤ) : ℝ))
        have h1 : (1 : ℝ) ≤ freq i := by exact_mod_cast (by omega : 1 ≤ freq i)
        push_cast at this ⊢
        linarith
      nlinarith [norm_nonneg (inner ℂ (E (freq i)) (E (-(freq i : ℤ)))),
        mul_le_mul_of_nonneg_left h2 (norm_nonneg (inner ℂ (E (freq i)) (E (-(freq i : ℤ)))))]
    have hterm : ∀ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤ 4 * (1 / ((freq i : ℝ) - K) ^ 2) := by
      intro k hk
      have hk' : |k| ≤ (K : ℤ) := by
        rw [hS, Finset.mem_Icc] at hk
        exact abs_le.mpr hk
      have d := decay E hG3 (b i) (freq i) (α i) (β i) (hb i) hab K hKf k hk'
      have h0' : 0 ≤ ‖inner ℂ (E k) (b i)‖ * ((freq i : ℝ) - K) :=
        mul_nonneg (norm_nonneg _) hm.le
      have hsq : (‖inner ℂ (E k) (b i)‖ * ((freq i : ℝ) - K)) ^ 2 ≤ 2 ^ 2 :=
        pow_le_pow_left₀ h0' d 2
      have hm2 : (0 : ℝ) < ((freq i : ℝ) - K) ^ 2 := pow_pos hm 2
      rw [mul_one_div, le_div_iff₀ hm2]
      nlinarith
    calc ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2
        ≤ ∑ k ∈ S, 4 * (1 / ((freq i : ℝ) - K) ^ 2) := Finset.sum_le_sum hterm
      _ = (2 * (K : ℝ) + 1) * (4 * (1 / ((freq i : ℝ) - K) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hScard]
  have hInjBound : ∀ F : Finset ι, Set.InjOn freq (F : Set ι) →
      ∑ i ∈ F, ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤
        2 * Real.pi * ((W : ℝ) + 1) + (2 * (K : ℝ) + 1) * (4 * (1 / ((W : ℝ) - K))) := by
    intro F hF
    have hsplit := Finset.sum_filter_add_sum_filter_not F (fun i => freq i ≤ W)
      (fun i => ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2)
    beta_reduce at hsplit
    have hlow : ∑ i ∈ F.filter (fun i => freq i ≤ W), ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤
        2 * Real.pi * ((W : ℝ) + 1) := by
      have hinjl : Set.InjOn freq ((F.filter (fun i => freq i ≤ W) : Finset ι) : Set ι) :=
        hF.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have h1 : ((F.filter (fun i => freq i ≤ W)).image freq).card =
          (F.filter (fun i => freq i ≤ W)).card := Finset.card_image_of_injOn hinjl
      have h2 : (F.filter (fun i => freq i ≤ W)).image freq ⊆ Finset.range (W + 1) := by
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
      have h3 := Finset.card_le_card h2
      rw [h1, Finset.card_range] at h3
      have h4 : ((F.filter (fun i => freq i ≤ W)).card : ℝ) ≤ (W : ℝ) + 1 := by exact_mod_cast h3
      calc ∑ i ∈ F.filter (fun i => freq i ≤ W), ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2
          ≤ ∑ i ∈ F.filter (fun i => freq i ≤ W), 2 * Real.pi :=
            Finset.sum_le_sum (fun i _ => hT1 i)
        _ = ((F.filter (fun i => freq i ≤ W)).card : ℝ) * (2 * Real.pi) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((W : ℝ) + 1) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 2 * Real.pi * ((W : ℝ) + 1) := by ring
    have hhigh : ∑ i ∈ F.filter (fun i => ¬ freq i ≤ W), ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤
        (2 * (K : ℝ) + 1) * (4 * (1 / ((W : ℝ) - K))) := by
      have hFhW : ∀ i ∈ F.filter (fun i => ¬ freq i ≤ W), W < freq i :=
        fun i hi => not_le.mp (Finset.mem_filter.mp hi).2
      have hinjh : Set.InjOn freq ((F.filter (fun i => ¬ freq i ≤ W) : Finset ι) : Set ι) :=
        hF.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range ((F.filter (fun i => ¬ freq i ≤ W)).image freq)
      have hsub : (F.filter (fun i => ¬ freq i ≤ W)).image freq ⊆ Finset.Ioc W (N + W) := by
        intro n hn
        have hnN := Finset.mem_range.mp (hN hn)
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_Ioc.mpr ⟨hFhW i hi, by omega⟩
      have ht := tail_sum K W hKW (N + W) (by omega)
      have hNpos : (0 : ℝ) ≤ 1 / (((N + W : ℕ) : ℝ) - K) := by
        apply div_nonneg zero_le_one
        push_cast
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      calc ∑ i ∈ F.filter (fun i => ¬ freq i ≤ W), ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2
          ≤ ∑ i ∈ F.filter (fun i => ¬ freq i ≤ W),
              (2 * (K : ℝ) + 1) * (4 * (1 / ((freq i : ℝ) - K) ^ 2)) :=
            Finset.sum_le_sum (fun i hi => hT2 i (hFhW i hi))
        _ = (2 * (K : ℝ) + 1) * (4 * ∑ i ∈ F.filter (fun i => ¬ freq i ≤ W),
              1 / ((freq i : ℝ) - K) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ = (2 * (K : ℝ) + 1) * (4 * ∑ n ∈ (F.filter (fun i => ¬ freq i ≤ W)).image freq,
              1 / ((n : ℝ) - K) ^ 2) := by
            rw [Finset.sum_image hinjh]
        _ ≤ (2 * (K : ℝ) + 1) * (4 * ∑ n ∈ Finset.Ioc W (N + W), 1 / ((n : ℝ) - K) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
        _ ≤ (2 * (K : ℝ) + 1) * (4 * (1 / ((W : ℝ) - K))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            linarith
    linarith
  have hAll : ∀ F : Finset ι, ∑ i ∈ F, ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2 ≤
      2 * Real.pi + (2 * Real.pi * ((W : ℝ) + 1) +
        (2 * (K : ℝ) + 1) * (4 * (1 / ((W : ℝ) - K)))) := by
    intro F
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    by_cases h : Set.InjOn freq (F : Set ι)
    · linarith [hInjBound F h]
    · unfold Set.InjOn at h
      push_neg at h
      obtain ⟨i, hi, i', hi', he, hne⟩ := h
      have h2 : Set.InjOn freq ((F.erase i' : Finset ι) : Set ι) := by
        intro j hj j' hj' hjj
        by_contra hne'
        exact hinj i i' hne he j j' (Finset.ne_of_mem_erase (Finset.mem_coe.mp hj))
          (Finset.ne_of_mem_erase (Finset.mem_coe.mp hj')) hne' hjj
      rw [← Finset.add_sum_erase F _ (Finset.mem_coe.mp hi')]
      linarith [hInjBound _ h2, hT1 i']
  have hPars : ∀ k, HasSum (fun i => ‖inner ℂ (E k) (b i)‖ ^ 2) 6 := by
    intro k
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (E k) (E k))
    rw [hG1 k] at h
    have e : (fun i => (inner ℂ (E k) (b i) * inner ℂ (b i) (E k)).re) =
        fun i => ‖inner ℂ (E k) (b i)‖ ^ 2 := by
      funext i
      rw [← inner_conj_symm (b i) (E k), Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [e] at h
    have h6 : ((6 : ℂ)).re = 6 := by norm_num
    rw [h6] at h
    exact h
  have hsum : HasSum (fun i => ∑ k ∈ S, ‖inner ℂ (E k) (b i)‖ ^ 2) (∑ k ∈ S, (6 : ℝ)) :=
    hasSum_sum (fun k _ => hPars k)
  have hle := hasSum_le_of_sum_le hsum hAll
  rw [Finset.sum_const, nsmul_eq_mul, hScard] at hle
  have hpi := Real.pi_lt_d2
  have hK' : (K : ℝ) = 100 := by rw [hK]; norm_num
  have hW' : (W : ℝ) = 108 := by rw [hW]; norm_num
  rw [hK', hW'] at hle
  norm_num at hle
  linarith

/-! Concrete part: exponentials in L^2 of the arc (-t, t] -/

lemma normsq_of_inner (v : H) (r : ℝ) (h : inner ℂ v v = (r : ℂ)) : ‖v‖ ^ 2 = r := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [h] at h1
  have h3 : ((‖v‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) := by push_cast; exact h1.symm
  exact Complex.ofReal_injective h3

lemma normsq_sum_orth (E : ℤ → H) (C : ℝ)
    (hE : ∀ k l, inner ℂ (E k) (E l) = if k = l then (C : ℂ) else 0)
    (S : Finset ℤ) (c : ℤ → ℂ) :
    ‖∑ k ∈ S, c k • E k‖ ^ 2 = C * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  apply normsq_of_inner
  rw [sum_inner]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [inner_smul_left, inner_sum]
  have h1 : ∀ l ∈ S, inner ℂ (E k) (c l • E l) = if k = l then c l * (C : ℂ) else 0 := by
    intro l _
    rw [inner_smul_right, hE]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, if_pos hk]
  have h2 : (starRingEnd ℂ) (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← mul_assoc, h2]
  push_cast
  ring

lemma bessel_of_dual (E : ℤ → H) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ (S : Finset ℤ) (c : ℤ → ℂ), ‖∑ k ∈ S, c k • E k‖ ^ 2 ≤ C * ∑ k ∈ S, ‖c k‖ ^ 2)
    (x : H) (S : Finset ℤ) : ∑ k ∈ S, ‖inner ℂ (E k) x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ k ∈ S, ‖inner ℂ (E k) x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : H, v = ∑ k ∈ S, (inner ℂ (E k) x : ℂ) • E k := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have h1 : inner ℂ v x = (T : ℂ) := by
    rw [hv, sum_inner, hT]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h2 : T ≤ ‖v‖ * ‖x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) v x
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hT0] at h
    exact h
  have h3 : ‖v‖ ^ 2 ≤ C * T := by
    rw [hv, hT]
    exact hD S (fun k => inner ℂ (E k) x)
  rw [← hT]
  have ha := norm_nonneg v
  have hb := norm_nonneg x
  by_cases hT1 : T = 0
  · rw [hT1]; positivity
  · have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT1)
    have h4 : T ^ 2 ≤ C * T * ‖x‖ ^ 2 := by
      have h5 : T ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hT0 h2 2
      have h6 : ‖v‖ ^ 2 * ‖x‖ ^ 2 ≤ C * T * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      calc T ^ 2 ≤ (‖v‖ * ‖x‖) ^ 2 := h5
        _ = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ C * T * ‖x‖ ^ 2 := h6
    by_contra hneg
    have hneg' : C * ‖x‖ ^ 2 < T := not_le.mp hneg
    nlinarith [mul_lt_mul_of_pos_left hneg' hTpos]

lemma norm_exp_I (d : ℤ) (s : ℝ) : ‖Complex.exp (Complex.I * (d : ℂ) * (s : ℂ))‖ = 1 := by
  have h : Complex.I * (d : ℂ) * (s : ℂ) = (((d : ℝ) * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The exponential with integer frequency `k`, as a bounded continuous function. -/
noncomputable def ebc (k : ℤ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) 1
    (fun x => (norm_exp_I k x).le)

lemma ebc_apply (k : ℤ) (x : ℝ) : ebc k x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := rfl

/-- The class of the exponential with frequency `k` in the L^2 space of the arc `(-t, t]`. -/
noncomputable def EE (t : ℝ) (k : ℤ) : Lp ℂ 2 (volume.restrict (Ioc (-t) t)) :=
  BoundedContinuousFunction.toLp 2 (volume.restrict (Ioc (-t) t)) ℂ (ebc k)

lemma inner_toLp (t : ℝ) (f g : BoundedContinuousFunction ℝ ℂ) :
    inner ℂ (BoundedContinuousFunction.toLp 2 (volume.restrict (Ioc (-t) t)) ℂ f)
      (BoundedContinuousFunction.toLp 2 (volume.restrict (Ioc (-t) t)) ℂ g)
      = ∫ x in Ioc (-t) t, g x * (starRingEnd ℂ) (f x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Ioc (-t) t)) ℂ f,
    BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Ioc (-t) t)) ℂ g] with x hf hg
  rw [hf, hg, RCLike.inner_apply]

lemma normsq_toLp (t : ℝ) (P : BoundedContinuousFunction ℝ ℂ) :
    ‖BoundedContinuousFunction.toLp 2 (volume.restrict (Ioc (-t) t)) ℂ P‖ ^ 2
      = ∫ x in Ioc (-t) t, ‖P x‖ ^ 2 := by
  apply normsq_of_inner
  rw [inner_toLp]
  refine Eq.trans ?_ integral_complex_ofReal
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun x => ?_)
  show P x * (starRingEnd ℂ) (P x) = ((‖P x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma inner_EE (t : ℝ) (ht : 0 ≤ t) (k l : ℤ) :
    inner ℂ (EE t k) (EE t l)
      = ∫ x in (-t)..t, Complex.exp (Complex.I * ((l - k : ℤ) : ℂ) * (x : ℂ)) := by
  unfold EE
  rw [inner_toLp, intervalIntegral.integral_of_le (by linarith)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun x => ?_)
  show ebc l x * (starRingEnd ℂ) (ebc k x) = Complex.exp (Complex.I * ((l - k : ℤ) : ℂ) * (x : ℂ))
  rw [ebc_apply, ebc_apply, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  push_cast
  ring

lemma inner_EE_self (t : ℝ) (ht : 0 ≤ t) (k : ℤ) :
    inner ℂ (EE t k) (EE t k) = ((2 * t : ℝ) : ℂ) := by
  rw [inner_EE t ht]
  have h : ∀ x : ℝ, Complex.exp (Complex.I * ((k - k : ℤ) : ℂ) * (x : ℂ)) = 1 := by
    intro x; simp
  simp_rw [h]
  rw [intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  ring

lemma inner_EE_ne (t : ℝ) (ht : 0 ≤ t) (k l : ℤ) (h : k ≠ l) :
    inner ℂ (EE t k) (EE t l)
      = (Complex.exp (Complex.I * ((l - k : ℤ) : ℂ) * (t : ℂ))
          - Complex.exp (Complex.I * ((l - k : ℤ) : ℂ) * ((-t : ℝ) : ℂ)))
        / (Complex.I * ((l - k : ℤ) : ℂ)) := by
  have hd : (l - k : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hc : Complex.I * ((l - k : ℤ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
  rw [inner_EE t ht, integral_exp_mul_complex hc]

lemma inner_EE_pi (k l : ℤ) :
    inner ℂ (EE Real.pi k) (EE Real.pi l)
      = if k = l then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases h : k = l
  · subst h
    rw [if_pos rfl]
    exact inner_EE_self Real.pi Real.pi_pos.le k
  · rw [if_neg h, inner_EE_ne Real.pi Real.pi_pos.le k l h]
    have e : Complex.I * ((l - k : ℤ) : ℂ) * (Real.pi : ℂ)
        = Complex.I * ((l - k : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ)
          + ((l - k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

lemma inner_EE_three_self (k : ℤ) : inner ℂ (EE 3 k) (EE 3 k) = 6 := by
  rw [inner_EE_self 3 (by norm_num)]
  norm_num

lemma inner_EE_three_ne_zero (k l : ℤ) : inner ℂ (EE 3 k) (EE 3 l) ≠ 0 := by
  by_cases h : k = l
  · subst h
    rw [inner_EE_three_self]
    norm_num
  · rw [inner_EE_ne 3 (by norm_num) k l h]
    have hd : (l - k : ℤ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hc : Complex.I * ((l - k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
    refine div_ne_zero ?_ hc
    intro h0
    have h1 : Complex.exp (Complex.I * ((l - k : ℤ) : ℂ) * ((3 : ℝ) : ℂ)
        - Complex.I * ((l - k : ℤ) : ℂ) * ((-3 : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_sub, sub_eq_zero.mp h0, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2 : ((3 * (l - k) : ℤ) : ℝ) = Real.pi * (n : ℝ) := by
      have h3 : (((3 * (l - k) : ℤ) : ℝ) : ℂ) * Complex.I
          = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        push_cast at hn
        linear_combination (1 / 2 : ℂ) * hn
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h3)
    by_cases hn0 : n = 0
    · rw [hn0, Int.cast_zero, mul_zero] at h2
      have h4 : (3 * (l - k) : ℤ) = 0 := by exact_mod_cast h2
      omega
    · exact (irrational_pi.mul_intCast hn0).ne_int _ h2.symm

lemma inner_EE_three_bound (k l : ℤ) :
    ‖inner ℂ (EE 3 k) (EE 3 l)‖ * |(l : ℝ) - (k : ℝ)| ≤ 2 := by
  by_cases h : k = l
  · subst h
    simp
  · rw [inner_EE_ne 3 (by norm_num) k l h, norm_div, norm_mul, Complex.norm_I, one_mul]
    have hd : ((l : ℝ) - (k : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (fun e => h (Int.cast_injective e).symm)
    have hn : ‖((l - k : ℤ) : ℂ)‖ = |(l : ℝ) - (k : ℝ)| := by
      rw [Complex.norm_intCast, Int.cast_sub]
    rw [hn, div_mul_cancel₀ _ (abs_ne_zero.mpr hd)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_I, norm_exp_I]
    norm_num

lemma dual_three (S : Finset ℤ) (c : ℤ → ℂ) :
    ‖∑ k ∈ S, c k • EE 3 k‖ ^ 2 ≤ 2 * Real.pi * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have e : ∀ t : ℝ, ∑ k ∈ S, c k • EE t k
      = BoundedContinuousFunction.toLp 2 (volume.restrict (Ioc (-t) t)) ℂ
          (∑ k ∈ S, c k • ebc k) := by
    intro t
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ =>
      (map_smul (BoundedContinuousFunction.toLp 2 (volume.restrict (Ioc (-t) t)) ℂ)
        (c k) (ebc k)).symm)
  rw [← normsq_sum_orth (EE Real.pi) (2 * Real.pi) inner_EE_pi S c, e 3, e Real.pi,
    normsq_toLp, normsq_toLp]
  refine setIntegral_mono_set ?_ ?_ ?_
  · exact ((∑ k ∈ S, c k • ebc k).continuous.norm.pow 2).integrableOn_Ioc
  · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
  · exact LE.le.eventuallyLE
      (Ioc_subset_Ioc (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]))

lemma bessel_three (x : Lp ℂ 2 (volume.restrict (Ioc (-(3 : ℝ)) 3))) (S : Finset ℤ) :
    ∑ k ∈ S, ‖inner ℂ (EE 3 k) x‖ ^ 2 ≤ 2 * Real.pi * ‖x‖ ^ 2 :=
  bessel_of_dual (EE 3) (2 * Real.pi) (by positivity) dual_three x S

lemma bridge (f : Lp ℂ 2 (volume.restrict (Ioc (-(3 : ℝ)) 3))) (n : ℕ) (A B : ℂ)
    (h : f =ᵐ[volume.restrict (Ioc (-(3 : ℝ)) 3)]
      fun x : ℝ => A * Complex.cos ((n : ℂ) * x) + B * Complex.sin ((n : ℂ) * x)) :
    f = ((A - Complex.I * B) / 2) • EE 3 (n : ℤ)
        + ((A + Complex.I * B) / 2) • EE 3 (-(n : ℤ)) := by
  apply Lp.ext
  filter_upwards [h,
    Lp.coeFn_add (((A - Complex.I * B) / 2) • EE 3 (n : ℤ))
      (((A + Complex.I * B) / 2) • EE 3 (-(n : ℤ))),
    Lp.coeFn_smul ((A - Complex.I * B) / 2) (EE 3 (n : ℤ)),
    Lp.coeFn_smul ((A + Complex.I * B) / 2) (EE 3 (-(n : ℤ))),
    BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Ioc (-(3 : ℝ)) 3)) ℂ (ebc (n : ℤ)),
    BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Ioc (-(3 : ℝ)) 3)) ℂ
      (ebc (-(n : ℤ)))] with x h1 h2 h3 h4 h5 h6
  have h5' : (EE 3 (n : ℤ)) x = ebc (n : ℤ) x := h5
  have h6' : (EE 3 (-(n : ℤ))) x = ebc (-(n : ℤ)) x := h6
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5', h6', ebc_apply, ebc_apply,
    smul_eq_mul, smul_eq_mul, Complex.cos, Complex.sin]
  have e1 : Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) = (n : ℂ) * x * Complex.I := by
    push_cast; ring
  have e2 : Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ) = -((n : ℂ) * x) * Complex.I := by
    push_cast; ring
  rw [e1, e2]
  ring

theorem no_basis_three : ¬ OMA.S_arxiv_1905_07032.HasRestrictedEigenbasis 3 := by
  rintro ⟨ι, b, hb⟩
  refine core b (EE 3) inner_EE_three_self inner_EE_three_ne_zero inner_EE_three_bound
    bessel_three ?_
  intro i
  obtain ⟨n, A, B, h⟩ := hb i
  exact ⟨n, _, _, bridge (b i) n A B h⟩

end P1905

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07032.main :=
  ⟨3, by norm_num, Real.pi_gt_three, P1905.no_basis_three⟩
