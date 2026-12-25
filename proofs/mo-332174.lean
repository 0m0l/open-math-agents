import OMAStatements.S_mo_332174
import Mathlib

open OMA.S_mo_332174

namespace OMA.P_mo_332174

lemma tc_add (a b : ℤ) (x : ℝ) : torusChar (a + b) x = torusChar a x * torusChar b x := by
  unfold torusChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma tc_norm (k : ℤ) (x : ℝ) : ‖torusChar k x‖ = 1 := by
  unfold torusChar
  have : (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma tc_one_sub (x : ℝ) : ‖torusChar 1 x - 1‖ = |2 * Real.sin (Real.pi * x)| := by
  unfold torusChar
  have : (2 * Real.pi * Complex.I * ((1:ℤ) : ℂ) * (x : ℂ)) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  congr 2; ring_nf

lemma sbp (m : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b) (x : ℝ) :
    (torusChar 1 x - 1) * ∑ k ∈ Finset.Icc a b, m k * torusChar k x =
      m b * torusChar (b + 1) x - m a * torusChar a x -
        ∑ k ∈ Finset.Icc a (b - 1), fwdDiff1 m k * torusChar (k + 1) x := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [Finset.Icc_self, Finset.sum_singleton]
    have : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty, tc_add]; ring
  | succ n ih =>
    have h1 : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + n)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h2 : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ) - 1) = insert (a + n) (Finset.Icc a (a + n - 1)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add, ih]
    have e1 : a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 := by push_cast; ring
    rw [e1]; unfold fwdDiff1
    rw [tc_add ((a + n) + 1) 1, tc_add (a + n) 1]; ring

lemma part1 (n : ℕ) (m : (Fin n → ℤ) → ℂ) (M : ℝ) (hM : 0 ≤ M) :
      ((∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
          ∑ k ∈ S, ‖m k * u k‖ ^ 2 ≤ M ^ 2 * ∑ k ∈ S, ‖u k‖ ^ 2) ↔
        ∀ k : Fin n → ℤ, ‖m k‖ ≤ M) := by
  constructor
  · intro h k
    have := h {k} (fun _ => 1)
    simp at this
    by_contra hc
    push_neg at hc
    nlinarith [norm_nonneg (m k)]
  · intro h S u
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul, mul_pow]
    gcongr
    exact h k

lemma part2b (M : ℕ) (k : ℤ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (M + 1), dyadicTent j k =
      if k ≤ (2:ℤ) ^ M then 1 else if k ≤ (2:ℤ) ^ (M + 1) then ((2:ℝ) ^ (M + 1) - k) / (2:ℝ) ^ M else 0 := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one]
    unfold dyadicTent
    simp only [if_true]
    split_ifs <;> first | rfl | (exfalso; omega) | (subst_vars; norm_num) | skip
    have : k = 2 := by omega
    subst this; norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dyadicTent
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have hp : (0:ℤ) < 2 ^ M := by positivity
    have hr : ((2:ℤ) ^ M : ℤ) = ((2:ℤ) ^ M : ℤ) := rfl
    have cast : ((2:ℝ) ^ M) = (((2:ℤ) ^ M : ℤ) : ℝ) := by push_cast; rfl
    rw [show (2:ℤ) ^ (M + 1) = 2 ^ M * 2 by ring, show (2:ℤ) ^ (M + 1 + 1) = 2 ^ M * 4 by ring,
      show (2:ℝ) ^ (M + 1) = 2 ^ M * 2 by ring, show (2:ℝ) ^ (M + 1 + 1) = 2 ^ M * 4 by ring, cast]
    generalize (2:ℤ) ^ M = p at hp ⊢
    have hpr : (0:ℝ) < p := by exact_mod_cast hp
    split_ifs <;> first | (exfalso; omega) | skip
    all_goals first
      | (have : k = p := by omega
         subst this; field_simp; ring)
      | (field_simp; ring)
      | simp


lemma dir_formula (N : ℕ) (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) :
    dirichletKernel N x =
      ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ) := by
  have h := sbp (fun _ => (1:ℂ)) (-(N:ℤ)) N (by omega) x
  have hz : ∀ k, fwdDiff1 (fun _ => (1:ℂ)) k = 0 := fun k => by simp [fwdDiff1]
  simp only [hz, zero_mul, Finset.sum_const_zero, sub_zero, one_mul] at h
  -- h : (e1 - 1) * D = e_{N+1} - e_{-N}
  have key : ∀ θ : ℝ, Complex.exp (θ * Complex.I) - Complex.exp (-(θ:ℂ) * Complex.I)
      = 2 * Complex.I * (Real.sin θ : ℂ) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin]; ring_nf
    rw [Complex.I_sq]; ring
  set w := Complex.exp (-(Real.pi * x : ℝ) * Complex.I)
  have hD : dirichletKernel N x = ∑ k ∈ Finset.Icc (-(N:ℤ)) N, torusChar k x := rfl
  have e1 : w * (torusChar 1 x - 1) = 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    rw [← key]; unfold torusChar; rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
  have e2 : w * (torusChar ((N:ℤ) + 1) x - torusChar (-(N:ℤ)) x) =
      2 * Complex.I * (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) : ℂ) := by
    rw [← key]; unfold torusChar; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  have hsC : (Real.sin (Real.pi * x) : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [hD]
  have : 2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) * (∑ k ∈ Finset.Icc (-(N:ℤ)) N, torusChar k x)
      = 2 * Complex.I * (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) : ℂ) := by
    rw [← e1, ← e2, ← h]; ring
  have h2I : (2 * Complex.I) ≠ 0 := by simp
  rw [Complex.ofReal_div, eq_div_iff hsC]
  apply mul_left_cancel₀ h2I
  linear_combination this

lemma part4b (C : ℝ) : ∃ N : ℕ,
        C < (1 / (2 * (N : ℝ) + 1)) *
          ∑ j ∈ Finset.range N,
            ‖dirichletKernel N ((2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1))‖ := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.1 ht (2 * Real.pi * C + 1)).exists
  refine ⟨N, ?_⟩
  have hNpos : (0:ℝ) < 2 * N + 1 := by positivity
  have hterm : ∀ j ∈ Finset.range N,
      (2 * N + 1) * (1 / (2 * Real.pi) * (1 / ((j:ℝ) + 1))) ≤
        ‖dirichletKernel N ((2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1))‖ := by
    intro j hj
    have hjN : (j:ℝ) + 1 ≤ N := by
      have := Finset.mem_range.1 hj; exact_mod_cast this
    set y := (2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1)
    have hy0 : 0 < Real.pi * y := by positivity
    have hy1 : Real.pi * y < Real.pi := by
      have : y < 1 := by rw [div_lt_one hNpos]; linarith
      nlinarith [Real.pi_pos]
    have hsp : 0 < Real.sin (Real.pi * y) := Real.sin_pos_of_pos_of_lt_pi hy0 hy1
    rw [dir_formula N y hsp.ne']
    have hnum : Real.sin ((2 * (N : ℝ) + 1) * Real.pi * y) = 1 := by
      have : (2 * (N : ℝ) + 1) * Real.pi * y = Real.pi / 2 + (j:ℝ) * (2 * Real.pi) := by
        simp only [y]; field_simp; ring
      rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hnum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsl : Real.sin (Real.pi * y) ≤ Real.pi * y := (Real.sin_lt hy0).le
    rw [le_div_iff₀ hsp]
    calc (2 * N + 1) * (1 / (2 * Real.pi) * (1 / ((j:ℝ) + 1))) * Real.sin (Real.pi * y)
        ≤ (2 * N + 1) * (1 / (2 * Real.pi) * (1 / ((j:ℝ) + 1))) * (Real.pi * y) := by
          gcongr
      _ ≤ 1 := by
          simp only [y]; field_simp
          nlinarith [Real.pi_pos]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [one_div_mul_eq_div, lt_div_iff₀ hNpos]
  have : C < 1 / (2 * Real.pi) * ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1) := by
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
  nlinarith

lemma en_sq {n : ℕ} (v : Fin n → ℝ) : euclidNormSqN v = ∑ l, v l ^ 2 := rfl

lemma en_update {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    euclidNormN v - t ≤ euclidNormN (Function.update v i (v i + t)) := by
  unfold euclidNormN
  set S := euclidNormSqN v
  have hS : euclidNormSqN (Function.update v i (v i + t)) = S - v i ^ 2 + (v i + t) ^ 2 := by
    simp only [S, en_sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Function.update_self]
    have : ∑ x ∈ Finset.univ.erase i, Function.update v i (v i + t) x ^ 2 = ∑ x ∈ Finset.univ.erase i, v x ^ 2 := by
      apply Finset.sum_congr rfl; intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [this]; ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun l _ => sq_nonneg (v l))
  have hvi : v i ^ 2 ≤ S := by
    simp only [S, en_sq]
    exact Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg (v l)) (Finset.mem_univ i)
  have hsq := Real.sq_sqrt hS0
  have hs0 := Real.sqrt_nonneg S
  have habs : -v i ≤ Real.sqrt S := by
    have : |v i| ≤ Real.sqrt S := Real.abs_le_sqrt hvi
    linarith [neg_abs_le (v i), neg_le_abs (v i)]
  rw [hS]
  by_cases h : Real.sqrt S - t ≤ 0
  · linarith [Real.sqrt_nonneg (S - v i ^ 2 + (v i + t) ^ 2)]
  · apply Real.le_sqrt_of_sq_le
    nlinarith

lemma part3 (n : ℕ) (m : (Fin n → ℝ) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ (k : Fin n → ℤ) (i : Fin n),
        2 ≤ euclidNormN (intToRealN k) →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          ∃ d : ℝ,
            HasDerivAt (fun s : ℝ => m (Function.update (intToRealN k) i ((k i : ℝ) + s))) d t ∧
            euclidNormN (Function.update (intToRealN k) i ((k i : ℝ) + t)) * |d| ≤ B)
    (k : Fin n → ℤ) (i : Fin n) (hk : 2 ≤ euclidNormN (intToRealN k)) :
    euclidNormN (intToRealN k) * |fwdDiffN i (fun z => m (intToRealN z)) k| ≤ 2 * B := by
  set f := fun s : ℝ => m (Function.update (intToRealN k) i ((k i : ℝ) + s))
  have hc : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    obtain ⟨d, hd, _⟩ := h k i hk t ht.1 ht.2
    exact hd.continuousAt.continuousWithinAt
  have hdf : DifferentiableOn ℝ f (Set.Ioo 0 1) := by
    intro t ht
    obtain ⟨d, hd, _⟩ := h k i hk t ht.1.le ht.2.le
    exact hd.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc01, hcd⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ) < 1) hc hdf
  obtain ⟨d, hd, hdB⟩ := h k i hk c hc01.1.le hc01.2.le
  rw [hd.deriv] at hcd
  have hf1 : f 1 = m (intToRealN (Function.update k i (k i + 1))) := by
    simp only [f]; congr 1; funext l
    by_cases hl : l = i
    · subst hl; simp [intToRealN]
    · simp [intToRealN, Function.update_of_ne hl]
  have hf0 : f 0 = m (intToRealN k) := by
    simp only [f, add_zero]; congr 1; funext l
    by_cases hl : l = i
    · subst hl; simp [intToRealN]
    · simp [Function.update_of_ne hl]
  have hdiff : fwdDiffN i (fun z => m (intToRealN z)) k = d := by
    unfold fwdDiffN
    show m (intToRealN (Function.update k i (k i + 1))) - m (intToRealN k) = d
    rw [← hf1, ← hf0, hcd]; ring
  rw [hdiff]
  have hu := en_update (intToRealN k) i c hc01.1.le
  have hki : intToRealN k i = (k i : ℝ) := rfl
  rw [hki] at hu
  have hd0 := abs_nonneg d
  nlinarith [hc01.2]


noncomputable def T (A : ℤ) (k : ℤ) : ℝ :=
  if A ≤ k ∧ k ≤ A * 2 then ((k:ℝ) - A) / A
  else if A * 2 < k ∧ k ≤ A * 4 then ((A:ℝ) * 4 - k) / ((A:ℝ) * 2) else 0

lemma tent_eq (i : ℕ) (k : ℤ) : dyadicTent (i+1) k = T ((2:ℤ)^i) k := by
  unfold dyadicTent T
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [show (2:ℤ) ^ (i + 1) = 2 ^ i * 2 by ring, show (2:ℤ) ^ (i + 1 + 1) = 2 ^ i * 4 by ring,
      show (2:ℝ) ^ (i + 1) = 2 ^ i * 2 by ring, show (2:ℝ) ^ (i + 1 + 1) = 2 ^ i * 4 by ring]
  push_cast; rfl

lemma T_lo (A k : ℤ) (hA : 0 < A) (h1 : A ≤ k) (h2 : k ≤ A * 2) : T A k = ((k:ℝ) - A) / A := by
  unfold T; rw [if_pos ⟨h1, h2⟩]

lemma T_hi (A k : ℤ) (hA : 0 < A) (h1 : A * 2 ≤ k) (h2 : k ≤ A * 4) :
    T A k = ((A:ℝ) * 4 - k) / ((A:ℝ) * 2) := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  unfold T
  by_cases h : k = A * 2
  · rw [if_pos ⟨by omega, by omega⟩, h]; push_cast; field_simp; ring
  · rw [if_neg (by omega), if_pos ⟨by omega, h2⟩]

lemma T_nonneg_le (A k : ℤ) (hA : 0 < A) : 0 ≤ T A k ∧ T A k ≤ 1 := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  unfold T
  split_ifs with h1 h2
  · have a1 : (A:ℝ) ≤ k := by exact_mod_cast h1.1
    have a2 : (k:ℝ) ≤ A * 2 := by exact_mod_cast h1.2
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one hAr]; linarith
  · have a1 : (A:ℝ) * 2 < k := by exact_mod_cast h2.1
    have a2 : (k:ℝ) ≤ A * 4 := by exact_mod_cast h2.2
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith
  · exact ⟨le_refl _, zero_le_one⟩

lemma T_d1 (A k : ℤ) (hA : 0 < A) (h1 : A ≤ k) (h2 : k ≤ A * 4 - 1) :
    |T A (k + 1) - T A k| ≤ 1 / A := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  by_cases hk : k + 1 ≤ A * 2
  · rw [T_lo A (k+1) hA (by omega) hk, T_lo A k hA h1 (by omega)]
    rw [show (((k + 1 : ℤ) : ℝ) - A) / A - ((k:ℝ) - A) / A = 1 / A by push_cast; field_simp; ring]
    rw [abs_of_pos (by positivity)]
  · rw [T_hi A (k+1) hA (by omega) (by omega), T_hi A k hA (by omega) (by omega)]
    rw [show ((A:ℝ) * 4 - ((k + 1 : ℤ) : ℝ)) / (A * 2) - ((A:ℝ) * 4 - k) / (A * 2) = -(1 / (A * 2)) by
      push_cast; field_simp; ring]
    rw [abs_neg, abs_of_pos (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) hAr (by linarith)

lemma T_d2 (A k : ℤ) (hA : 0 < A) (h1 : A ≤ k) (h2 : k ≤ A * 4 - 2) (h3 : k ≠ A * 2 - 1) :
    T A (k + 1 + 1) - 2 * T A (k + 1) + T A k = 0 := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  by_cases hk : k + 1 + 1 ≤ A * 2
  · rw [T_lo A (k+1+1) hA (by omega) hk, T_lo A (k+1) hA (by omega) (by omega), T_lo A k hA h1 (by omega)]
    push_cast; field_simp; ring
  · rw [T_hi A (k+1+1) hA (by omega) (by omega), T_hi A (k+1) hA (by omega) (by omega),
      T_hi A k hA (by omega) (by omega)]
    push_cast; field_simp; ring

lemma T_kink (A : ℤ) (hA : 0 < A) :
    |T A (A * 2 - 1 + 1 + 1) - 2 * T A (A * 2 - 1 + 1) + T A (A * 2 - 1)| ≤ 3 / ((A:ℝ) * 2) := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  rw [T_hi A _ hA (by omega) (by omega), T_hi A (A*2-1+1) hA (by omega) (by omega),
    T_lo A (A*2-1) hA (by omega) (by omega)]
  rw [show ((A:ℝ) * 4 - ((A * 2 - 1 + 1 + 1 : ℤ) : ℝ)) / (A * 2) - 2 * (((A:ℝ) * 4 - ((A * 2 - 1 + 1 : ℤ) : ℝ)) / (A * 2))
      + (((A * 2 - 1 : ℤ) : ℝ) - A) / A = -(3 / (A * 2)) by push_cast; field_simp; ring]
  rw [abs_neg, abs_of_pos (by positivity)]

lemma leib (T : ℤ → ℝ) (m : ℤ → ℂ) (k : ℤ) :
    fwdDiff2 (fun k => (T k : ℂ) * m k) k =
      ((T (k+1+1) - 2 * T (k+1) + T k : ℝ) : ℂ) * m (k+1+1) +
        2 * ((T (k+1) - T k : ℝ) : ℂ) * fwdDiff1 m (k+1) + (T k : ℂ) * fwdDiff2 m k := by
  simp only [fwdDiff2, fwdDiff1]; push_cast; ring


lemma kernel_eq (m : ℤ → ℂ) (i : ℕ) (x : ℝ) :
    dyadicKernel m (i+1) x = ∑ k ∈ Finset.Icc ((2:ℤ)^i) ((2:ℤ)^i * 4),
      (T ((2:ℤ)^i) k : ℂ) * m k * torusChar k x := by
  unfold dyadicKernel
  rw [Nat.add_sub_cancel, show (2:ℤ) ^ (i + 1 + 1) = 2 ^ i * 4 by ring]
  simp_rw [tent_eq]

lemma kernel_bounds (m : ℤ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hm : IsDiscreteMikhlin1 m B)
    (j : ℕ) (x : ℝ) (hj : 2 ≤ j) :
    ‖dyadicKernel m j x‖ ≤ (2 : ℝ) ^ (j + 1) * B ∧
    (2 * Real.sin (Real.pi * x)) ^ 2 * ‖dyadicKernel m j x‖ ≤ 30 * B / (2 : ℝ) ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : 1 ≤ i := by omega
  rw [kernel_eq]
  have hA2 : (2:ℤ) ≤ (2:ℤ)^i := by
    calc (2:ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have hAc : (((2:ℤ)^i : ℤ) : ℝ) = (2:ℝ)^i := by push_cast; rfl
  rw [show (2:ℝ) ^ (i + 1 + 1) = (2:ℝ)^i * 4 by ring, show (2:ℝ) ^ (i + 1) = (2:ℝ)^i * 2 by ring, ← hAc]
  generalize (2:ℤ)^i = A at hA2 ⊢
  have hA : 0 < A := by omega
  have hAr : (2:ℝ) ≤ A := by exact_mod_cast hA2
  have hAr0 : (0:ℝ) < A := by linarith
  obtain ⟨hm0, hm1, hm2⟩ := hm
  set g : ℤ → ℂ := fun k => (T A k : ℂ) * m k with hg
  have hK : ∑ k ∈ Finset.Icc A (A * 4), (T A k : ℂ) * m k * torusChar k x =
      ∑ k ∈ Finset.Icc A (A * 4), g k * torusChar k x := rfl
  rw [hK]
  constructor
  · -- crude bound
    calc ‖∑ k ∈ Finset.Icc A (A * 4), g k * torusChar k x‖
        ≤ ∑ k ∈ Finset.Icc A (A * 4), ‖g k * torusChar k x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc A (A * 4), B := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul, tc_norm, mul_one, hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          obtain ⟨t0, t1⟩ := T_nonneg_le A k hA
          rw [abs_of_nonneg t0]
          calc T A k * ‖m k‖ ≤ 1 * B := mul_le_mul t1 (hm0 k) (norm_nonneg _) zero_le_one
            _ = B := one_mul B
      _ = ((Finset.Icc A (A * 4)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A:ℝ) * 4 * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          rw [Int.card_Icc]
          have : ((A * 4 + 1 - A).toNat : ℤ) = A * 3 + 1 := by
            rw [Int.toNat_of_nonneg (by omega)]; ring
          have h' : (((A * 4 + 1 - A).toNat : ℕ) : ℝ) = (A:ℝ) * 3 + 1 := by
            rw [← Int.cast_natCast, this]; push_cast; ring
          rw [h']; linarith
  · -- decay bound
    set e := torusChar 1 x
    have hg0 : g A = 0 := by
      simp only [hg]; rw [T_lo A A hA le_rfl (by omega)]; simp
    have hg4 : g (A * 4) = 0 := by
      simp only [hg]; rw [T_hi A (A*4) hA (by omega) le_rfl]; simp
    have s1 := sbp g A (A * 4) (by omega) x
    rw [hg0, hg4, zero_mul, zero_mul, sub_zero, zero_sub] at s1
    have s2 := sbp (fwdDiff1 g) A (A * 4 - 1) (by omega) x
    have hshift : ∀ (h : ℤ → ℂ) (a b : ℤ), ∑ k ∈ Finset.Icc a b, h k * torusChar (k + 1) x =
        (∑ k ∈ Finset.Icc a b, h k * torusChar k x) * e := by
      intro h a b; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
      rw [tc_add]; ring
    rw [hshift] at s1 s2
    set S1 := ∑ k ∈ Finset.Icc A (A * 4 - 1), fwdDiff1 g k * torusChar k x
    set S2 := ∑ k ∈ Finset.Icc A (A * 4 - 1 - 1), fwdDiff1 (fwdDiff1 g) k * torusChar k x
    set K := ∑ k ∈ Finset.Icc A (A * 4), g k * torusChar k x
    have hsq : (e - 1) ^ 2 * K = -((fwdDiff1 g (A * 4 - 1) * torusChar (A * 4 - 1 + 1) x -
        fwdDiff1 g A * torusChar A x - S2 * e) * e) := by
      rw [← s2, pow_two, mul_assoc, s1]; ring
    have hnorm : (2 * Real.sin (Real.pi * x)) ^ 2 * ‖K‖ = ‖(e - 1) ^ 2 * K‖ := by
      rw [norm_mul, norm_pow, tc_one_sub, sq_abs]
    rw [hnorm, hsq, norm_neg, norm_mul, tc_norm, mul_one]
    -- boundary terms
    have hb1 : ‖fwdDiff1 g (A * 4 - 1)‖ ≤ B / ((A:ℝ) * 2) := by
      unfold fwdDiff1; rw [sub_add_cancel, hg4, zero_sub, norm_neg]
      simp only [hg]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        T_hi A (A*4-1) hA (by omega) (by omega)]
      rw [show ((A:ℝ) * 4 - ((A * 4 - 1 : ℤ) : ℝ)) / (A * 2) = 1 / (A * 2) by push_cast; ring]
      rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul]
      gcongr; exact hm0 _
    have hb2 : ‖fwdDiff1 g A‖ ≤ B / (A:ℝ) := by
      unfold fwdDiff1; rw [hg0, sub_zero]
      simp only [hg]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        T_lo A (A+1) hA (by omega) (by omega)]
      rw [show (((A + 1 : ℤ) : ℝ) - A) / A = 1 / A by push_cast; ring]
      rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul]
      gcongr; exact hm0 _
    -- interior terms
    have hint : ∀ k ∈ Finset.Icc A (A * 4 - 1 - 1),
        ‖fwdDiff1 (fwdDiff1 g) k * torusChar k x‖ ≤
          (if k = A * 2 - 1 then 3 / ((A:ℝ) * 2) * B else 0) + 3 * B / (A:ℝ) ^ 2 := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
      rw [norm_mul, tc_norm, mul_one]
      have hl := leib (T A) m k
      simp only [fwdDiff2] at hl
      rw [hl]
      have hkr : (A:ℝ) ≤ k := by exact_mod_cast hk1
      have hdm : ‖fwdDiff1 m (k + 1)‖ ≤ B / A := by
        rw [le_div_iff₀ hAr0]
        have := hm1 (k + 1)
        have hab : (A:ℝ) ≤ 1 + |((k + 1 : ℤ) : ℝ)| := by
          rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; linarith
        nlinarith [norm_nonneg (fwdDiff1 m (k + 1))]
      have hd2m : ‖fwdDiff2 m k‖ ≤ B / (A:ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := hm2 k
        have hab : (A:ℝ) ≤ 1 + |(k : ℝ)| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hab2 : (A:ℝ) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by gcongr
        nlinarith [norm_nonneg (fwdDiff2 m k)]
      have hd1T := T_d1 A k hA hk1 (by omega)
      obtain ⟨t0, t1⟩ := T_nonneg_le A k hA
      have hmk := hm0 (k + 1 + 1)
      have hD2 : |T A (k + 1 + 1) - 2 * T A (k + 1) + T A k| * B ≤
          (if k = A * 2 - 1 then 3 / ((A:ℝ) * 2) * B else 0) := by
        split_ifs with hkk
        · subst hkk; exact mul_le_mul_of_nonneg_right (T_kink A hA) hB
        · rw [T_d2 A k hA hk1 (by omega) hkk]; simp
      calc ‖((T A (k + 1 + 1) - 2 * T A (k + 1) + T A k : ℝ) : ℂ) * m (k + 1 + 1) +
              2 * ((T A (k + 1) - T A k : ℝ) : ℂ) * fwdDiff1 m (k + 1) + (T A k : ℂ) * fwdDiff2 m k‖
          ≤ |T A (k + 1 + 1) - 2 * T A (k + 1) + T A k| * ‖m (k + 1 + 1)‖ +
              2 * |T A (k + 1) - T A k| * ‖fwdDiff1 m (k + 1)‖ + |T A k| * ‖fwdDiff2 m k‖ := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |T A (k + 1 + 1) - 2 * T A (k + 1) + T A k| * B +
              2 * (1 / A) * (B / A) + 1 * (B / (A:ℝ) ^ 2) := by
            rw [abs_of_nonneg t0]
            gcongr
        _ ≤ (if k = A * 2 - 1 then 3 / ((A:ℝ) * 2) * B else 0) + 3 * B / (A:ℝ) ^ 2 := by
            have : 2 * (1 / (A:ℝ)) * (B / A) + 1 * (B / (A:ℝ) ^ 2) = 3 * B / (A:ℝ) ^ 2 := by
              field_simp; ring
            linarith
    have hS2 : ‖S2 * e‖ ≤ 3 / ((A:ℝ) * 2) * B + ((A:ℝ) * 3 - 1) * (3 * B / (A:ℝ) ^ 2) := by
      rw [norm_mul, tc_norm, mul_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hint).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
        Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      have : ((A * 4 - 1 - 1 + 1 - A).toNat : ℤ) = A * 3 - 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      have h' : (((A * 4 - 1 - 1 + 1 - A).toNat : ℕ) : ℝ) = (A:ℝ) * 3 - 1 := by
        rw [← Int.cast_natCast, this]; push_cast; ring
      rw [h']
    calc ‖fwdDiff1 g (A * 4 - 1) * torusChar (A * 4 - 1 + 1) x - fwdDiff1 g A * torusChar A x - S2 * e‖
        ≤ ‖fwdDiff1 g (A * 4 - 1)‖ + ‖fwdDiff1 g A‖ + ‖S2 * e‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
          · rw [norm_mul, tc_norm, mul_one]
          · rw [norm_mul, tc_norm, mul_one]
      _ ≤ B / ((A:ℝ) * 2) + B / A + (3 / ((A:ℝ) * 2) * B + ((A:ℝ) * 3 - 1) * (3 * B / (A:ℝ) ^ 2)) := by
          gcongr
      _ ≤ 30 * B / ((A:ℝ) * 2) := by
          have key : 30 * B / ((A:ℝ) * 2) - (B / ((A:ℝ) * 2) + B / A + (3 / ((A:ℝ) * 2) * B +
              ((A:ℝ) * 3 - 1) * (3 * B / (A:ℝ) ^ 2))) = (3 * (A:ℝ) + 3) * B / (A:ℝ) ^ 2 := by
            field_simp; ring
          have : 0 ≤ (3 * (A:ℝ) + 3) * B / (A:ℝ) ^ 2 := by positivity
          linarith


lemma geom2 (n : ℕ) : ∑ j ∈ Finset.range n, (2:ℝ) ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

lemma cz (m : ℤ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hm : IsDiscreteMikhlin1 m B)
    (M : ℕ) (x : ℝ) (hs : Real.sin (Real.pi * x) ≠ 0) :
    ‖∑ j ∈ Finset.Icc 2 M, dyadicKernel m j x‖ ≤ 19 * B / |Real.sin (Real.pi * x)| := by
  set s := |Real.sin (Real.pi * x)| with hsdef
  have hs0 : 0 < s := abs_pos.2 hs
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have hsq : (2 * Real.sin (Real.pi * x)) ^ 2 = 4 * s ^ 2 := by rw [hsdef, sq_abs]; ring
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (x := 2 / s) (y := (2:ℝ))
    (by rw [le_div_iff₀ hs0]; linarith) (by norm_num)
  set P := (2:ℝ) ^ J with hP
  have hP0 : 0 < P := by positivity
  rw [pow_succ, ← hP] at hJ2
  have hu1 : 1 < s * P := by
    rw [div_lt_iff₀ hs0] at hJ2; linarith
  have hu2 : s * P ≤ 2 := by
    rw [le_div_iff₀ hs0] at hJ1; linarith
  set c := 30 * B / (4 * s ^ 2)
  have hterm : ∀ j ∈ Finset.Icc 2 M, ‖dyadicKernel m j x‖ ≤
      if j ≤ J then (2:ℝ) ^ (j + 1) * B else c * (1 / 2) ^ j := by
    intro j hj
    obtain ⟨b1, b2⟩ := kernel_bounds m B hB hm j x (Finset.mem_Icc.1 hj).1
    split_ifs
    · exact b1
    · rw [hsq] at b2
      simp only [c]
      rw [one_div_pow, mul_one_div, div_div, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at b2
      nlinarith [norm_nonneg (dyadicKernel m j x)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_ite]
  have h1 : ∑ j ∈ (Finset.Icc 2 M).filter (fun j => j ≤ J), (2:ℝ) ^ (j + 1) * B ≤ 4 * P * B := by
    calc ∑ j ∈ (Finset.Icc 2 M).filter (fun j => j ≤ J), (2:ℝ) ^ (j + 1) * B
        ≤ ∑ j ∈ Finset.range (J + 1), (2:ℝ) ^ (j + 1) * B := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
            exact Finset.mem_range.2 (by omega)
          · intro j _ _; positivity
      _ = 2 * B * (2 ^ (J + 1) - 1) := by
          rw [← geom2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ 4 * P * B := by rw [pow_succ, ← hP]; nlinarith
  have h2 : ∑ j ∈ (Finset.Icc 2 M).filter (fun j => ¬ j ≤ J), c * (1 / 2 : ℝ) ^ j ≤ c / P := by
    have hc0 : 0 ≤ c := by positivity
    calc ∑ j ∈ (Finset.Icc 2 M).filter (fun j => ¬ j ≤ J), c * (1 / 2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.Ico (J + 1) (M + 1), c * (1 / 2 : ℝ) ^ j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj
            exact Finset.mem_Ico.2 (by omega)
          · intro j _ _; positivity
      _ = c * (1 / 2) ^ (J + 1) * ∑ k ∈ Finset.range (M + 1 - (J + 1)), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; rw [pow_add]; ring
      _ ≤ c * (1 / 2) ^ (J + 1) * 2 := by
          gcongr; exact sum_geometric_two_le _
      _ = c / P := by
          rw [hP, pow_succ, one_div_pow]; field_simp
  have h3 : c / P ≤ 30 * B / (4 * s) := by
    simp only [c]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hB hs0.le) (sub_nonneg.2 hu1.le)]
  have h4 : 4 * P * B ≤ 8 * B / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have h5 : 19 * B / s - (8 * B / s + 30 * B / (4 * s)) = 7 * B / (2 * s) := by
    field_simp; ring
  have h6 : 0 ≤ 7 * B / (2 * s) := by positivity
  linarith

end OMA.P_mo_332174

theorem OMA.solution : type_of% @OMA.S_mo_332174.main := by
  refine ⟨fun n m M hM => OMA.P_mo_332174.part1 n m M hM,
    ⟨fun m a b hab x => OMA.P_mo_332174.sbp m a b hab x, fun M k hM hk1 hk2 => ?_,
      fun m B hB hm => ⟨fun j x hj => OMA.P_mo_332174.kernel_bounds m B hB hm j x hj,
        fun M x hs => OMA.P_mo_332174.cz m B hB hm M x hs⟩⟩,
    fun n m B hB h k i hk => OMA.P_mo_332174.part3 n m B hB h k i hk,
    fun N x hs => OMA.P_mo_332174.dir_formula N x hs, OMA.P_mo_332174.part4b⟩
  rw [OMA.P_mo_332174.part2b M k hk1, if_pos hk2]
