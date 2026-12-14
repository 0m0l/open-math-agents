import OMAStatements.S_mo_400698
import Mathlib

namespace OMA.W211b

open Matrix

lemma mem_spec_of_eigen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) (h : M *ᵥ v = μ • v) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, h, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]

lemma eigen_of_mem_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (h : μ ∈ spectrum ℂ M) : ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

lemma norm_le_of_mem_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (R : ℝ)
    (hR : ∀ i, ∑ j, ‖M i j‖ ≤ R) (μ : ℂ) (h : μ ∈ spectrum ℂ M) : ‖μ‖ ≤ R := by
  obtain ⟨v, hv, hM⟩ := eigen_of_mem_spec M μ h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hc
    apply hv
    funext i
    exact absurd ⟨i, Finset.mem_univ i⟩ hc
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) hne
  have hvi : 0 < ‖v i‖ := by
    by_contra hc
    apply hv
    funext j
    have := hi j (Finset.mem_univ j)
    have : ‖v j‖ = 0 := le_antisymm (by linarith [norm_nonneg (v i)]) (norm_nonneg _)
    simpa using this
  have e := congrFun hM i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  have : ‖μ‖ * ‖v i‖ ≤ R * ‖v i‖ := by
    rw [← norm_mul, ← e]
    calc ‖∑ j, M i j * v j‖ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖M i j‖ * ‖v i‖ := by
          gcongr with j
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j, ‖M i j‖) * ‖v i‖ := by rw [Finset.sum_mul]
      _ ≤ R * ‖v i‖ := mul_le_mul_of_nonneg_right (hR i) hvi.le
  exact le_of_mul_le_mul_right this hvi

lemma sr_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (R : ℝ)
    (hR : ∀ i, ∑ j, ‖M i j‖ ≤ R) : spectralRadius ℂ M ≤ ENNReal.ofReal R := by
  refine iSup₂_le fun μ hμ => ?_
  have := norm_le_of_mem_spec M R hR μ hμ
  calc ((‖μ‖₊ : NNReal) : ENNReal) = ENNReal.ofReal ‖μ‖ := by
        rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal this


lemma iter_val {m : ℕ} (k : ℕ) (i : Fin (m+1)) :
    ((fun x : Fin (m+1) => x + 1)^[k] i).val = (i.val + k) % (m+1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, add_assoc]

lemma path_exists {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hM : ∀ i, 0 < M i (i+1)) :
    ∀ k : ℕ, ∀ i : Fin (m+1),
      ∃ p : @Quiver.Path _ (toQuiver M) i ((fun x : Fin (m+1) => x + 1)^[k] i),
        @Quiver.Path.length _ (toQuiver M) _ _ p = k := by
  intro k
  induction k with
  | zero =>
    intro i
    exact ⟨@Quiver.Path.nil _ (toQuiver M) _, rfl⟩
  | succ k ih =>
    intro i
    obtain ⟨p, hp⟩ := ih i
    rw [Function.iterate_succ_apply']
    exact ⟨@Quiver.Path.cons _ (toQuiver M) _ _ _ p (PLift.up (hM _)), by simp only [Quiver.Path.length_cons, hp]⟩

lemma path_to {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hM : ∀ i, 0 < M i (i+1))
    (k : ℕ) (i j : Fin (m+1)) (hj : (fun x : Fin (m+1) => x + 1)^[k] i = j) :
    ∃ p : @Quiver.Path _ (toQuiver M) i j, @Quiver.Path.length _ (toQuiver M) _ _ p = k := by
  subst hj
  exact path_exists M hM k i

lemma irr {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    (hM : ∀ i, 0 < M i (i+1)) : M.IsIrreducible := by
  refine ⟨h0, ?_⟩
  intro i j
  let k : ℕ := if i.val < j.val then j.val - i.val else j.val + (m+1) - i.val
  have hk : 0 < k := by
    simp only [k]; split_ifs <;> omega
  have hj : (fun x : Fin (m+1) => x + 1)^[k] i = j := by
    apply Fin.ext
    rw [iter_val]
    simp only [k]
    split_ifs with h
    · rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    · rw [show i.val + (j.val + (m + 1) - i.val) = j.val + (m+1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
  obtain ⟨p, hp⟩ := path_to M hM k i j hj
  exact ⟨p, by omega⟩

end OMA.W211b

open Matrix OMA.W211b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro h
  obtain ⟨C, N, hC, hN⟩ := h 1
  set c : ℝ := C + 1 with hc
  have hc0 : 0 < c := by linarith
  set m : ℕ := N + 1 + ⌈c * Real.exp c⌉₊ with hm
  have hm1 : 1 ≤ m := by omega
  have hmc : c * Real.exp c < (m : ℝ) + 1 := by
    have := Nat.le_ceil (c * Real.exp c)
    have h2 : (⌈c * Real.exp c⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    linarith
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun i j => if j = i + 1 then 1 else 0
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
    Matrix.of fun i j => if i = Fin.last m ∧ j = Fin.last m then 1 else 0
  have hlast : Fin.last m + 1 ≠ Fin.last m := by
    rw [Fin.last_add_one]
    intro h0
    have := congrArg Fin.val h0
    simp at this
    omega
  have hbA : OMA.S_mo_400698.binary A := by
    intro i j; simp only [A, of_apply]; split_ifs <;> simp
  have hbB : OMA.S_mo_400698.binary B := by
    intro i j; simp only [B, of_apply]; split_ifs <;> simp
  have hA0 : ∀ i j, 0 ≤ A i j := by
    intro i j; simp only [A, of_apply]; split_ifs <;> norm_num
  have hB0 : ∀ i j, 0 ≤ B i j := by
    intro i j; simp only [B, of_apply]; split_ifs <;> norm_num
  have hiA : A.IsIrreducible := irr A hA0 (fun i => by simp [A])
  have hiAB : (A + B).IsIrreducible := irr (A + B) (fun i j => add_nonneg (hA0 i j) (hB0 i j))
    (fun i => by
      have : A i (i+1) = 1 := by simp [A]
      rw [Matrix.add_apply, this]; linarith [hB0 i (i+1)])
  have hdisj : ∀ i j, B i j = 1 → A i j = 0 := by
    intro i j hB
    simp only [B, of_apply] at hB
    split_ifs at hB with hh
    · obtain ⟨rfl, rfl⟩ := hh
      simp only [A, of_apply]
      rw [if_neg (Ne.symm hlast)]
    · norm_num at hB
  have hcard : Set.ncard {ij : Fin (m+1) × Fin (m+1) | B ij.1 ij.2 = 1} ≤ 1 := by
    have : {ij : Fin (m+1) × Fin (m+1) | B ij.1 ij.2 = 1} = {(Fin.last m, Fin.last m)} := by
      ext ⟨i, j⟩
      simp only [B, of_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      split_ifs with hh <;> simp [hh]
    rw [this, Set.ncard_singleton]
  have key := hN (m+1) (by omega) A B hbA hbB hiA hiAB hdisj hcard
  have hrA : OMA.S_mo_400698.radius A ≤ 1 := by
    unfold OMA.S_mo_400698.radius
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    apply sr_le
    intro i
    simp [A, Matrix.map_apply, apply_ite]
  have hfinAB : spectralRadius ℂ ((A + B).map Complex.ofReal) ≤ ENNReal.ofReal 2 := by
    apply sr_le
    intro i
    calc ∑ j, ‖((A+B).map Complex.ofReal) i j‖ ≤ ∑ j, (A i j + B i j) := by
          gcongr with j
          simp only [Matrix.map_apply, Matrix.add_apply, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_of_nonneg (add_nonneg (hA0 i j) (hB0 i j))).le
      _ = ∑ j, A i j + ∑ j, B i j := Finset.sum_add_distrib
      _ ≤ 1 + 1 := by
          gcongr
          · simp [A]
          · calc ∑ j, B i j ≤ ∑ j : Fin (m+1), (if j = Fin.last m then (1:ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  simp only [B, of_apply]; split_ifs <;> simp_all
              _ = 1 := by simp
      _ = 2 := by norm_num
  set a : ℝ := 1 + c / ((m:ℝ) + 1) with ha
  have hm0 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have ha1 : 1 ≤ a := by
    have : 0 ≤ c / ((m:ℝ) + 1) := by positivity
    linarith
  let f : ℝ → ℝ := fun x => x ^ m * (x - 1) - 1
  have hfa : f a < 0 := by
    have h1 : a ^ m ≤ Real.exp c := by
      calc a ^ m ≤ (Real.exp (c / ((m:ℝ)+1))) ^ m := by
            apply pow_le_pow_left₀ (by linarith)
            rw [ha, add_comm]; exact Real.add_one_le_exp _
        _ = Real.exp ((m:ℝ) * (c / ((m:ℝ)+1))) := by rw [Real.exp_nat_mul]
        _ ≤ Real.exp c := by
            apply Real.exp_le_exp.2
            rw [mul_div_assoc', div_le_iff₀ hm0]; nlinarith
    have h2 : a - 1 = c / ((m:ℝ)+1) := by rw [ha]; ring
    simp only [f]
    rw [h2]
    have : a ^ m * (c / ((m:ℝ)+1)) ≤ Real.exp c * (c / ((m:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : Real.exp c * (c / ((m:ℝ)+1)) < 1 := by
      rw [mul_div_assoc', div_lt_one hm0]; linarith [mul_comm c (Real.exp c)]
    linarith
  have hfb : 0 ≤ f (a + 1) := by
    simp only [f]
    have : 1 ≤ (a+1)^m := one_le_pow₀ (by linarith)
    have : 1 ≤ (a + 1) ^ m * (a + 1 - 1) := one_le_mul_of_one_le_of_one_le this (by linarith)
    linarith
  obtain ⟨l, hl, hfl⟩ : ∃ l ∈ Set.Icc a (a+1), f l = 0 :=
    intermediate_value_Icc (show a ≤ a + 1 by linarith)
      (by fun_prop : ContinuousOn f (Set.Icc a (a+1))) ⟨hfa.le, hfb⟩
  have hl1 : l ^ m * (l - 1) = 1 := by simp only [f] at hfl; linarith
  have hl0 : 0 < l := by linarith [hl.1]
  have hspec : (l : ℂ) ∈ spectrum ℂ ((A + B).map Complex.ofReal) := by
    apply mem_spec_of_eigen _ _ (fun i : Fin (m+1) => (l : ℂ) ^ (i : ℕ))
    · intro h0
      have := congrFun h0 0
      simp at this
    · funext i
      simp [mulVec, dotProduct, A, B, add_mul, Finset.sum_add_distrib]
      simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hl1c : (l : ℂ) ^ m * ((l : ℂ) - 1) = 1 := by exact_mod_cast hl1
      by_cases hi : i = Fin.last m
      · subst hi
        simp [Fin.last_add_one]
        linear_combination (-1 : ℂ) * hl1c
      · simp [hi]
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hi)]
        ring
  have hrAB : l ≤ OMA.S_mo_400698.radius (A + B) := by
    unfold OMA.S_mo_400698.radius
    have hne : spectralRadius ℂ ((A + B).map Complex.ofReal) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfinAB
    rw [← ENNReal.ofReal_le_iff_le_toReal hne]
    have : ((‖(l:ℂ)‖₊ : NNReal) : ENNReal) ≤ spectralRadius ℂ ((A + B).map Complex.ofReal) :=
      le_iSup₂ (f := fun k _ => ((‖k‖₊ : NNReal) : ENNReal)) (l : ℂ) hspec
    refine le_trans (le_of_eq ?_) this
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hl0]
  have hfin : C * ((1:ℕ):ℝ) / (((m+1 : ℕ)) : ℝ) < c / ((m:ℝ)+1) := by
    push_cast
    rw [mul_one]
    exact div_lt_div_of_pos_right (by linarith) hm0
  have := le_abs_self (OMA.S_mo_400698.radius (A + B) - OMA.S_mo_400698.radius A)
  linarith [hl.1]
