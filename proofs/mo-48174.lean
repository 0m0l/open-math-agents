import OMAStatements.S_mo_48174
import Mathlib

namespace OMA_H_S
open Matrix MeasureTheory

lemma fro (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 = (star A * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp

noncomputable def S (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (x i) ^ 2

lemma Spos (x : Fin 3 → ℝ) (h : x ≠ 0) : 0 < S x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_two_pos_of_ne_zero hi⟩

lemma Sup (x : Fin 3 → ℝ) (m : Fin 3) (t : ℝ) :
    S (Function.update x m t) = t ^ 2 + (S x - (x m) ^ 2) := by
  unfold S
  fin_cases m <;> simp [Fin.sum_univ_three, Function.update] <;> ring

lemma ds (x : Fin 3 → ℝ) (m : Fin 3) (h : 0 < S x) :
    HasDerivAt (fun t : ℝ => Real.sqrt (S (Function.update x m t))) (x m / Real.sqrt (S x)) (x m) := by
  simp only [Sup]
  have e : (x m) ^ 2 + (S x - (x m) ^ 2) = S x := by ring
  have := (((hasDerivAt_pow 2 (x m)).add_const (S x - (x m) ^ 2)).sqrt (by rw [e]; exact h.ne'))
  rw [e] at this
  refine this.congr_deriv ?_
  have := (Real.sqrt_pos.2 h).ne'
  field_simp
  ring

lemma dc (x : Fin 3 → ℝ) (m k : Fin 3) :
    HasDerivAt (fun t : ℝ => Function.update x m t k) (if k = m then 1 else 0) (x m) := by
  by_cases hk : k = m
  · subst hk; simp [hasDerivAt_id']
  · simp [hk, hasDerivAt_const]

lemma d1 (x : Fin 3 → ℝ) (m k : Fin 3) (h : 0 < S x) :
    HasDerivAt (fun t : ℝ => Function.update x m t k / Real.sqrt (S (Function.update x m t)))
      ((if k = m then 1 else 0) / Real.sqrt (S x) - x k * x m / Real.sqrt (S x) ^ 3) (x m) := by
  have hs := (Real.sqrt_pos.2 h).ne'
  have := (dc x m k).div (ds x m h) (by simpa using hs)
  simp only [Function.update_eq_self] at this
  refine this.congr_deriv ?_
  field_simp

lemma d2 (x : Fin 3 → ℝ) (m k : Fin 3) (h : 0 < S x) :
    HasDerivAt (fun t : ℝ => (if k = m then 1 else 0) / Real.sqrt (S (Function.update x m t))
        - Function.update x m t k * t / Real.sqrt (S (Function.update x m t)) ^ 3)
      (-(x k) / Real.sqrt (S x) ^ 3 - 2 * (if k = m then 1 else 0) * x k / Real.sqrt (S x) ^ 3
        + 3 * x k * (x m) ^ 2 / Real.sqrt (S x) ^ 5) (x m) := by
  have hs := (Real.sqrt_pos.2 h).ne'
  have a := (hasDerivAt_const (x m) (if k = m then (1:ℝ) else 0)).div (ds x m h) (by simpa using hs)
  have b := ((dc x m k).mul (hasDerivAt_id' (x m))).div ((ds x m h).pow 3) (by simpa using hs)
  have c := a.sub b
  simp only [Function.update_eq_self, Pi.mul_apply, Pi.pow_apply] at c
  refine c.congr_deriv ?_
  by_cases hk : k = m
  · subst hk; simp only [if_true]; field_simp; ring
  · simp only [if_neg hk]; field_simp; ring

end OMA_H_S

open OMA_H_S Matrix MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_48174.main := by
  intro Φ
  have mem : ∀ x : Fin 4 → ℝ,
      Φ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ∑ k : Fin 4, (x k) ^ 2 = 1 := by
    intro x
    have hd : (Φ x).det = ((∑ k : Fin 4, (x k) ^ 2 : ℝ) : ℂ) := by
      simp only [Φ, Matrix.det_fin_two, Fin.sum_univ_four]
      apply Complex.ext <;> simp [pow_two] <;> ring
    rw [Matrix.mem_specialUnitaryGroup_iff, hd]
    constructor
    · intro h; exact_mod_cast h.2
    · intro h
      refine ⟨?_, by rw [h]; simp⟩
      rw [Matrix.mem_unitaryGroup_iff]
      rw [Fin.sum_univ_four] at h
      ext i j
      fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;> simp [Φ, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]
  refine ⟨mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [Φ, Fin.sum_univ_two, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
    ring
  · intro g hg
    have hg' := Matrix.mem_specialUnitaryGroup_iff.1 hg
    have h1 : star g * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg'.1
    have h2 : star g = g.adjugate := by
      have : star g * (g * g.adjugate) = g.adjugate := by rw [← mul_assoc, h1, one_mul]
      rwa [Matrix.mul_adjugate, hg'.2, one_smul, mul_one] at this
    rw [Matrix.adjugate_fin_two] at h2
    have a : star (g 0 0) = g 1 1 := by
      have := congrFun (congrFun h2 0) 0; simpa using this
    have b : star (g 1 0) = -g 0 1 := by
      have := congrFun (congrFun h2 0) 1; simpa using this
    have e : Φ ![(g 0 0).re, (g 0 0).im, (g 1 0).re, (g 1 0).im] = g := by
      have a1 := congrArg Complex.re a
      have a2 := congrArg Complex.im a
      have b1 := congrArg Complex.re b
      have b2 := congrArg Complex.im b
      simp at a1 a2 b1 b2
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Φ] <;> linarith
    exact ⟨_, (mem _).1 (by rw [e]; exact hg), e⟩
  · intro y M
    refine ⟨?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [M, Φ, Matrix.trace_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [M, Φ]
    · rw [mem]; simp [Fin.sum_univ_four, Fin.sum_univ_three]
  · intro k g hg
    have hg' := Matrix.mem_specialUnitaryGroup_iff.1 hg
    have h1 : g * star g = 1 := Matrix.mem_unitaryGroup_iff.1 hg'.1
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by rw [Matrix.det_fromBlocks_zero₂₁, hg'.2, Matrix.det_one, mul_one]⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    rw [Matrix.star_eq_conjTranspose] at h1
    simp [h1]
  · intro N A
    refine ⟨fro N A, fun h => ?_, fun g L R hg hL hR => ?_⟩
    · rw [fro, h, neg_mul, Matrix.trace_neg, Complex.neg_re]
    · have inv : ∀ (U X : Matrix (Fin N) (Fin N) ℂ), U ∈ Matrix.unitaryGroup (Fin N) ℂ →
          (star (U * X) * (U * X)) = star X * X := by
        intro U X hU
        rw [star_mul, mul_assoc, ← mul_assoc (star U), Matrix.mem_unitaryGroup_iff'.1 hU, one_mul]
      have e : star (L * g * R) * (L * A * R) = star R * (star g * A) * R := by
        simp only [star_mul, mul_assoc]
        rw [← mul_assoc (star L) L, Matrix.mem_unitaryGroup_iff'.1 hL, one_mul]
      constructor
      · rw [fro, fro, e]
        congr 1
        rw [mul_assoc (star R), inv _ _ (Unitary.star_mem hR), star_mul, mul_assoc,
          Matrix.trace_mul_comm]
        rw [mul_assoc, mul_assoc, Matrix.mem_unitaryGroup_iff.1 hR, mul_one]
      · rw [fro, fro, inv _ _ (Unitary.star_mem hg)]
  · intro D u lam hl
    have e : ∀ x : Fin D → ℝ, ‖fderiv ℝ (fun y => u (lam • y)) x‖ ^ 2
        = lam ^ 2 * (fun z => ‖fderiv ℝ u z‖ ^ 2) (lam • x) := by
      intro x
      rw [fderiv_comp_smul, norm_smul, mul_pow, Real.norm_of_nonneg hl.le]
    simp_rw [e]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun z => ‖fderiv ℝ u z‖ ^ 2) lam (hR := hl.le), Module.finrank_fin_fun, smul_eq_mul,
      ← mul_assoc, Real.rpow_sub hl, Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv]
  · intro r u pd
    refine ⟨fun x hx => ?_, fun R hR => ?_⟩
    · have h := Spos x hx
      have hs := (Real.sqrt_pos.2 h).ne'
      have hr : r x = Real.sqrt (S x) := rfl
      have sq : Real.sqrt (S x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [Real.sq_sqrt h.le]; simp [S, Fin.sum_univ_three]
      have p1 : ∀ (y : Fin 3 → ℝ), 0 < S y → ∀ m k : Fin 3, pd m (fun z => u z k) y
          = (if k = m then 1 else 0) / Real.sqrt (S y) - y k * y m / Real.sqrt (S y) ^ 3 :=
        fun y hy m k => (d1 y m k hy).deriv
      have grad : ∑ k : Fin 3, ∑ m : Fin 3, (pd m (fun y => u y k) x) ^ 2 = 2 / (r x) ^ 2 := by
        simp only [p1 x h, hr, Fin.sum_univ_three, Fin.reduceEq, if_true, if_false]
        generalize Real.sqrt (S x) = s at sq hs ⊢
        field_simp
        have s4 : s ^ 4 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by rw [← sq]; ring
        ring_nf
        rw [s4, sq]; ring
      refine ⟨?_, grad, fun k => ?_⟩
      · have : ∀ k, u x k = x k / Real.sqrt (S x) := fun _ => rfl
        simp only [this, Fin.sum_univ_three]
        field_simp
        linarith [sq]
      · have p2 : ∀ m : Fin 3, pd m (fun y => pd m (fun z => u z k) y) x
            = -(x k) / Real.sqrt (S x) ^ 3 - 2 * (if k = m then 1 else 0) * x k / Real.sqrt (S x) ^ 3
              + 3 * x k * (x m) ^ 2 / Real.sqrt (S x) ^ 5 := by
          intro m
          refine ((d2 x m k h).congr_of_eventuallyEq ?_).deriv
          have c : ContinuousAt (fun t : ℝ => S (Function.update x m t)) (x m) := by
            simp only [Sup]; fun_prop
          have : ∀ᶠ t in nhds (x m), 0 < S (Function.update x m t) :=
            c.eventually_const_lt (by simpa using h)
          filter_upwards [this] with t ht
          rw [p1 _ ht, Function.update_self]
        rw [grad]
        simp only [p2, hr]
        have : u x k = x k / Real.sqrt (S x) := rfl
        rw [this]
        have e1 : ∑ m : Fin 3, (if k = m then (1:ℝ) else 0) * 2 * x k / Real.sqrt (S x) ^ 3
            = 2 * x k / Real.sqrt (S x) ^ 3 := by
          fin_cases k <;> simp [Fin.sum_univ_three]
        have e2 : ∑ m : Fin 3, 3 * x k * (x m) ^ 2 / Real.sqrt (S x) ^ 5
            = 3 * x k / Real.sqrt (S x) ^ 3 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          have : ∑ i, x i ^ 2 = Real.sqrt (S x) ^ 2 := (Real.sq_sqrt h.le).symm
          rw [this]; field_simp
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e2]
        simp only [mul_comm (2:ℝ) (ite _ _ _)]
        rw [e1, Finset.sum_const]
        simp
        field_simp
        ring
    · have e : Set.EqOn (fun s : ℝ => (2 / s ^ 2) * s ^ 2) (fun _ => 2) (Set.Ioo 0 R) := by
        intro s hs
        have := hs.1.ne'
        simp only; field_simp
      refine ⟨?_, ?_, ?_⟩
      · exact (integrableOn_const (by simp)).congr_fun e.symm measurableSet_Ioo
      · rw [setIntegral_congr_fun measurableSet_Ioo e]
        simp [hR.le, mul_comm]
      · intro hi
        have : IntegrableOn (fun s : ℝ => s ^ (-1:ℝ)) (Set.Ioo 0 R) := by
          refine hi.congr_fun (fun s hs => ?_) measurableSet_Ioo
          have := hs.1.ne'
          simp only [Real.rpow_neg_one]; field_simp
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR] at this
        exact lt_irrefl _ this
