import OMAStatements.S_mo_158286
import Mathlib

-- Problem: mo-158286
-- Upstream: https://mathoverflow.net/questions/158286
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_158286
namespace OMA.Aux_mo_158286
variable {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℤ

lemma xm (k : Fin n) (d : Fin n →₀ ℕ) :
    X k * monomial d (1 : ℤ) = monomial (d + Finsupp.single k 1) 1 := by
  rw [monomial_add_single, pow_one, mul_comm]

lemma mono (d : Fin n →₀ ℕ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiffMonomial i hi d =
      monomial d 1 - rename (swapAdj i hi) (monomial d 1) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have ne : i ≠ j := by simp [j, Fin.ext_iff]
  let m := fun a b : ℕ => monomial ((d.update i a).update j b) (1 : ℤ)
  have orig : m (d i) (d j) = monomial d 1 := by simp [m]
  have sw : rename (swapAdj i hi) (monomial d (1 : ℤ)) = m (d j) (d i) := by
    rw [rename_monomial]
    unfold m
    congr 2
    ext k
    change Finsupp.mapDomain (Equiv.swap i j) d k = _
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
    by_cases h : k = i
    · simp [h, Finsupp.update_apply, ne]
    by_cases g : k = j
    · simp [g]
    simp [Finsupp.update_apply, h, g, Equiv.swap_apply_def]
  rw [sw, ← orig]
  unfold dividedDiffMonomial
  dsimp only
  generalize hj : (⟨i.val + 1, hi⟩ : Fin n) = t
  have ht : t = j := hj.symm
  rw [ht]
  split
  · rw [Finset.mul_sum]
    refine Eq.trans (b := ∑ r ∈ Finset.range (d i - d j),
      (m (d i - r) (d j + r) - m (d i - (r+1)) (d j + (r+1)))) ?_ ?_
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [sub_mul, xm, xm]
      unfold m
      congr 3 <;> ext k <;> by_cases h : k = i <;> by_cases g : k = j <;>
        simp [Finsupp.update_apply, h, g, ne, ne.symm]
          <;> grind
    · rw [Finset.sum_range_sub' (fun r => m (d i - r) (d j + r))]
      rw [Nat.sub_zero, Nat.add_zero, show d i - (d i - d j) = d j by omega,
        show d j + (d i - d j) = d i by omega]
  split
  · rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Eq.trans (b := ∑ r ∈ Finset.range (d j - d i),
      (m (d i + r) (d j - r) - m (d i + (r+1)) (d j - (r+1)))) ?_ ?_
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [sub_mul, neg_sub, xm, xm]
      unfold m
      congr 3 <;> ext k <;> by_cases h : k = i <;> by_cases g : k = j <;>
        simp [Finsupp.update_apply, h, g, ne, ne.symm]
          <;> grind
    · rw [Finset.sum_range_sub' (fun r => m (d i + r) (d j - r))]
      rw [Nat.sub_zero, Nat.add_zero, show d j - (d j - d i) = d i by omega,
        show d i + (d j - d i) = d j by omega]
  rw [show d i = d j by omega, sub_self, mul_zero]

lemma fund (f : P n) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f =
      f - rename (swapAdj i hi) f := by
  unfold dividedDiff
  rw [Finset.mul_sum]
  conv_rhs => rw [as_sum f, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_left_comm, mono, mul_sub]
  conv_lhs => rhs; lhs; rw [← rename_C (swapAdj i hi) (coeff d f)]
  rw [← map_mul, C_mul_monomial, mul_one]

lemma nz {a b : Fin n} (h : a ≠ b) : (X a - X b : P n) ≠ 0 :=
  sub_ne_zero.mpr (X_injective.ne h)

lemma adjnz : (X i - X ⟨i.val + 1, hi⟩ : P n) ≠ 0 :=
  nz (by simp [Fin.ext_iff])

lemma ker (f : P n) : dividedDiff i hi f = 0 ↔ actAdj i hi f = f := by
  rw [← mul_right_inj' (adjnz i hi), fund, mul_zero, sub_eq_zero, eq_comm]
  rfl

lemma inv (f : P n) : rename (swapAdj i hi) (dividedDiff i hi f) = dividedDiff i hi f := by
  have e := congrArg (rename (swapAdj i hi)) (fund i hi f)
  rw [map_mul, map_sub, rename_X, rename_X, map_sub, rename_rename] at e
  have ss : ⇑(swapAdj i hi) ∘ ⇑(swapAdj i hi) = id := by
    funext x
    simp [swapAdj]
  rw [ss, rename_id] at e
  unfold swapAdj at *
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at e
  apply mul_left_cancel₀ (adjnz i hi)
  rw [fund, ← neg_sub (X ⟨i.val + 1, hi⟩) (X i), neg_mul, e, neg_sub]
  rfl

lemma prodRule (f g : P n) : dividedDiff i hi (f*g) =
    dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g := by
  apply mul_left_cancel₀ (adjnz i hi)
  unfold actAdj
  rw [fund, map_mul, mul_add, ← mul_assoc, fund, mul_left_comm _ (rename _ f), fund]
  ring

lemma twice (a b : P n) (s t : P n →ₐ[ℤ] P n) (D E : P n → P n)
    (hd : ∀ f, a * D f = f - s f) (he : ∀ f, b * E f = f - t f)
    (hs : s b = b) (f : P n) :
    a * b * D (E f) = f - t f - (s f - s (t f)) := by
  rw [mul_comm a, mul_assoc, hd, mul_sub, he, ← hs, ← map_mul, he, map_sub]

lemma thrice (a b : P n) (s t : P n →ₐ[ℤ] P n) (D E : P n → P n)
    (hd : ∀ f, a * D f = f - s f) (he : ∀ f, b * E f = f - t f)
    (hs : s b = a+b) (ht : t a = a+b) (ha : s a = -a)
    (hv : ∀ f, s (D f) = D f) (f : P n) :
    a*b*(a+b)*D (E (D f)) =
      f - s f - t f + t (s f) + s (t f) - s (t (s f)) := by
  have u := congrArg s (he (D f))
  rw [map_mul, hs, map_sub, hv] at u
  have v := congrArg t (hd f)
  rw [map_mul, ht, map_sub] at v
  have w := congrArg s v
  rw [map_mul, map_add, ha, hs, neg_add_cancel_left, map_sub] at w
  linear_combination b*(a+b) * hd (E (D f)) + (a+b) * he (D f) - b * u + hd f - v + w

lemma distant (j : Fin n) (hj : j.val + 1 < n) (h : i.val + 1 < j.val) (f : P n) :
    dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f) := by
  apply mul_left_cancel₀ (mul_ne_zero (adjnz i hi) (adjnz j hj))
  rw [twice _ _ _ _ _ _ (fund i hi) (fund j hj), mul_comm (X i - X _),
    twice _ _ _ _ _ _ (fund j hj) (fund i hi), rename_rename, rename_rename]
  · have eq : ⇑(swapAdj j hj) ∘ ⇑(swapAdj i hi) = ⇑(swapAdj i hi) ∘ ⇑(swapAdj j hj) := by
      funext k
      have ci : (⟨i.val + 1, hi⟩ : Fin n).val = i.val + 1 := rfl
      have cj : (⟨j.val + 1, hj⟩ : Fin n).val = j.val + 1 := rfl
      simp only [Function.comp_apply, swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    rw [eq]
    ring
  all_goals
    simp only [map_sub, rename_X, swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

lemma braid (hh : i.val + 2 < n) (f : P n) :
    dividedDiff i hi (dividedDiff ⟨i.val + 1, hi⟩ hh (dividedDiff i hi f)) =
    dividedDiff ⟨i.val + 1, hi⟩ hh (dividedDiff i hi (dividedDiff ⟨i.val + 1, hi⟩ hh f)) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let k : Fin n := ⟨i.val + 2, hh⟩
  let a : P n := X i - X j
  let b : P n := X j - X k
  have nc : a+b ≠ 0 := by
    unfold a b
    rw [sub_add_sub_cancel]
    exact nz (by simp [k, Fin.ext_iff])
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (adjnz i hi) (adjnz j hh)) nc)
  change a*b*(a+b)*_ = a*b*(a+b)*_
  rw [thrice a b _ _ _ _ (fund i hi) (fund j hh) _ _ _ (inv i hi),
    mul_comm a b, add_comm a b, thrice b a _ _ _ _ (fund j hh) (fund i hi) _ _ _ (inv j hh)]
  · have eq : ⇑(swapAdj i hi) ∘ (⇑(swapAdj j hh) ∘ ⇑(swapAdj i hi)) =
        ⇑(swapAdj j hh) ∘ (⇑(swapAdj i hi) ∘ ⇑(swapAdj j hh)) := by
      have ij : i ≠ j := by simp [j, Fin.ext_iff]
      have ik : i ≠ k := by simp [k, Fin.ext_iff]
      have jk : j ≠ k := by simp [j, k, Fin.ext_iff]
      change ⇑(Equiv.swap i j) ∘ (⇑(Equiv.swap j k) ∘ ⇑(Equiv.swap i j)) =
        ⇑(Equiv.swap j k) ∘ (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap j k))
      funext x
      by_cases xi : x = i
      · simp [xi, Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
      by_cases xj : x = j
      · simp [xj, Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
      by_cases xk : x = k
      · simp [xk, Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm]
      simp [Equiv.swap_apply_of_ne_of_ne xi xj, Equiv.swap_apply_of_ne_of_ne xj xk]
    simp only [rename_rename, eq]
    ring
  all_goals
    simp only [a, b, map_sub, rename_X, swapAdj, Equiv.swap_apply_def, Fin.ext_iff, j, k]
    split_ifs <;> first | omega | ring

lemma calcD (f g : P n) (h : f - rename (swapAdj i hi) f =
    (X i - X ⟨i.val + 1, hi⟩) * g) : dividedDiff i hi f = g := by
  apply mul_left_cancel₀ (adjnz i hi)
  rw [fund, h]

lemma vstaircase4 : staircase4 = X 0 ^ 3 * X 1 ^ 2 * X 2 := rfl

lemma vd4_0_staircase4 : d4_0 (staircase4) = X 0 ^ 2 * X 1 ^ 2 * X 2 := by
  rw [vstaircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_3241 : S4_3241 = X 0 ^ 2 * X 1 * X 2 := by
  unfold S4_3241
  rw [vd4_0_staircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_3412 : S4_3412 = X 0 ^ 2 * X 1 ^ 2 := by
  unfold S4_3412
  rw [vd4_0_staircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vd4_1_staircase4 : d4_1 (staircase4) = X 0 ^ 3 * X 1 * X 2 := by
  rw [vstaircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_4213 : S4_4213 = X 0 ^ 3 * X 1 := by
  unfold S4_4213
  rw [vd4_1_staircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_3214 : S4_3214 = X 0 ^ 2 * X 1 := by
  unfold S4_3214
  rw [vS4_3241]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_2341 : S4_2341 = X 0 * X 1 * X 2 := by
  unfold S4_2341
  rw [vS4_3241]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vd4_0_d4_1_staircase4 : d4_0 ((d4_1 staircase4)) = X 0 * X 1 ^ 2 * X 2 + X 0 ^ 2 * X 1 * X 2 := by
  rw [vd4_1_staircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_2413 : S4_2413 = X 0 * X 1 ^ 2 + X 0 ^ 2 * X 1 := by
  unfold S4_2413
  rw [vd4_0_d4_1_staircase4]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_3142 : S4_3142 = X 0 ^ 2 * X 2 + X 0 ^ 2 * X 1 := by
  unfold S4_3142
  rw [vS4_3412]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_4123 : S4_4123 = X 0 ^ 3 := by
  unfold S4_4123
  rw [vS4_4213]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_2314 : S4_2314 = X 0 * X 1 := by
  unfold S4_2314
  rw [vS4_3214]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_3124 : S4_3124 = X 0 ^ 2 := by
  unfold S4_3124
  rw [vS4_3214]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_1423 : S4_1423 = X 1 ^ 2 + X 0 * X 1 + X 0 ^ 2 := by
  unfold S4_1423
  rw [vS4_4123]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_2143 : S4_2143 = X 0 * X 2 + X 0 * X 1 + X 0 ^ 2 := by
  unfold S4_2143
  rw [vS4_2413]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_1324 : S4_1324 = X 1 + X 0 := by
  unfold S4_1324
  rw [vS4_3124]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS4_2134 : S4_2134 = X 0 := by
  unfold S4_2134
  rw [vS4_2314]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vstaircase3 : staircase3 = X 0 ^ 2 * X 1 := rfl

lemma vS3_321 : S3_321 = X 0 ^ 2 * X 1 := rfl

lemma vS3_231 : S3_231 = X 0 * X 1 := by
  unfold S3_231
  rw [vS3_321]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS3_312 : S3_312 = X 0 ^ 2 := by
  unfold S3_312
  rw [vS3_321]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS3_213 : S3_213 = X 0 := by
  unfold S3_213
  rw [vS3_231]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS3_132 : S3_132 = X 1 + X 0 := by
  unfold S3_132
  rw [vS3_312]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]
  ring!

lemma vS3_123 : S3_123 = 1 := by
  unfold S3_123
  rw [vS3_213]
  apply calcD
  norm_num [swapAdj, Equiv.swap_apply_def, Fin.ext_iff]

end OMA.Aux_mo_158286

open OMA.Aux_mo_158286

theorem OMA.solution : type_of% @OMA.S_mo_158286.main := by
  refine ⟨⟨fun _ => fund, fun _ => ker, ?_, fun _ => prodRule, ?_, ?_, fun _ => braid⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n i hi f
    exact (ker i hi _).mpr (inv i hi f)
  · intro n i hi f g h
    rw [prodRule, (ker i hi f).mpr h, h, zero_mul, zero_add]
  · intro n i j hi hj
    exact distant i hi j hj
  · rw [vS4_2134, vS4_1324, vS4_2314, vS4_3124]
    ring
  · rw [vS4_1324, vS4_1423, vS4_2314]
    ring
  · rw [vS4_1324, vS4_2143, vS4_2341, vS4_2413, vS4_3142, vS4_4123]
    ring
  · rw [vS4_2143, vS4_2314, vS4_3241, vS4_3412, vS4_4213]
    ring
  · intro a b c d e f h
    rw [vS3_123, vS3_213, vS3_132, vS3_231, vS3_312, vS3_321] at h
    have H (x y : ℤ) := congrArg (eval ![x, y, (0 : ℤ)]) h
    simp only [map_add, map_mul, map_pow, map_one, map_zero, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at H
    have h₁ := H 0 0
    have h₂ := H 0 1
    have h₃ := H 1 0
    have h₄ := H (-1) 0
    have h₅ := H 1 1
    have h₆ := H (-1) 1
    norm_num at h₁ h₂ h₃ h₄ h₅ h₆
    clear h H
    omega
