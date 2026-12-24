import OMAStatements.S_mo_259842
import Mathlib

namespace OMA_H_S
open Complex OMA.S_mo_259842
open scoped Matrix

lemma chi_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h : (m*n) % 4 = ((m%4) * (n%4)) % 4 := Nat.mul_mod _ _ _
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize m % 4 = a at *
  generalize n % 4 = b at *
  interval_cases a <;> interval_cases b <;> norm_num

lemma chi_prod (s : Finset ℕ) : chi4 (∏ p ∈ s, p) = ∏ p ∈ s, chi4 p := by
  classical
  induction s using Finset.induction with
  | empty => simp [chi4]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, chi_mul, ih]

lemma expand (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, (1 + (chi4 p : ℝ) / (p:ℝ)) = ∑ d ∈ (∏ p ∈ s, p).divisors, (chi4 d : ℝ) / (d:ℝ) := by
  classical
  let f : ArithmeticFunction ℝ := ⟨fun n => (chi4 n : ℝ) / (n:ℝ), by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · show (chi4 1 : ℝ) / ((1:ℕ):ℝ) = 1
      simp [chi4]
    · intro m n _
      show (chi4 (m*n) : ℝ) / ((m*n : ℕ):ℝ) = (chi4 m : ℝ) / (m:ℝ) * ((chi4 n : ℝ) / (n:ℝ))
      rw [chi_mul]; push_cast; ring
  have hsq : Squarefree (∏ p ∈ s, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs a ha) (hs b hb)).2 hab)
    · intro a ha
      exact (hs a ha).squarefree
  have := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_add_of_squarefree hf hsq
  rw [Nat.primeFactors_prod hs] at this
  exact this

lemma chi_abs (p : ℕ) : -1 ≤ (chi4 p : ℝ) ∧ (chi4 p : ℝ) ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

lemma pos (D : ℕ) : 0 < humbertProd D := by
  unfold humbertProd
  apply Finset.prod_pos
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have : -1 < (chi4 p : ℝ) / p := by
    rw [lt_div_iff₀ (by linarith)]
    linarith [(chi_abs p).1]
  linarith

lemma eval_eq (a : ℤ) (b : ℤ × ℤ) (c : ℤ) (x y : ℂ) :
    hermEval a b c x y = (a:ℝ) * (x.re^2 + x.im^2) +
      2 * ((b.1:ℝ) * (x.re*y.re + x.im*y.im) - (b.2:ℝ) * (x.im*y.re - x.re*y.im))
      + (c:ℝ) * (y.re^2+y.im^2) := by
  unfold hermEval
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

lemma posdef (a : ℤ) (b : ℤ × ℤ) (c : ℤ) :
    (0 < a ∧ 0 < hermDisc a b c) ↔
        ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) → 0 < hermEval a b c x y := by
  have key : ∀ x y : ℂ, (a:ℝ) * hermEval a b c x y =
      ((a:ℝ)*x.re + b.1*y.re + b.2*y.im)^2 + ((a:ℝ)*x.im + b.1*y.im - b.2*y.re)^2
      + (hermDisc a b c : ℝ) * (y.re^2+y.im^2) := by
    intro x y
    rw [eval_eq]; unfold hermDisc; push_cast; ring
  have nz : ∀ z : ℂ, z ≠ 0 → 0 < z.re^2 + z.im^2 := by
    intro z hz
    have := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at this; nlinarith
  constructor
  · rintro ⟨ha, hd⟩ x y hxy
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hd' : (0:ℝ) < hermDisc a b c := by exact_mod_cast hd
    apply pos_of_mul_pos_right _ ha'.le
    rw [key]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rcases hxy with h | h
        · exact h
        · exact absurd hy h
      subst hy
      simp
      have := mul_pos (mul_pos ha' ha') (nz x hx)
      nlinarith
    · have := mul_pos hd' (nz y hy)
      positivity
  · intro h
    have h1 := h 1 0 (Or.inl one_ne_zero)
    rw [eval_eq] at h1
    simp at h1
    have ha' : (0:ℝ) < a := by exact_mod_cast h1
    refine ⟨h1, ?_⟩
    have h2 := h (-((b.1:ℂ) - (b.2:ℂ)*I)) (a:ℂ) (Or.inr (by exact_mod_cast h1.ne'))
    have h3 := mul_pos ha' h2
    rw [key] at h3
    simp at h3
    have h4 : (0:ℝ) < (hermDisc a b c : ℝ) * (a:ℝ)^2 := by
      ring_nf at h3 ⊢; linarith
    have := pos_of_mul_pos_left h4 (sq_nonneg _)
    exact_mod_cast this

end OMA_H_S

open OMA.S_mo_259842 Complex Filter in
open scoped Topology Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_259842.main := by
  refine ⟨?_, ⟨OMA_H_S.chi_mul, ?_, ?_⟩, ⟨OMA_H_S.pos, ?_⟩, ?_⟩
  · intro a b c
    have hH : (hermMat a b c)ᴴ = hermMat a b c := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hermMat, Matrix.conjTranspose_apply, sub_eq_add_neg]
    have hd : (hermMat a b c).det = (hermDisc a b c : ℂ) := by
      simp [hermMat, Matrix.det_fin_two, hermDisc]
      ring_nf
      rw [Complex.I_sq]; ring
    refine ⟨hH, hd, ?_, OMA_H_S.posdef a b c⟩
    intro U hU
    constructor
    · simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hU, hd]
      simp
  · intro D rad
    exact OMA_H_S.expand _ (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
  · intro p hp h2
    have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
    have hsq : (chi4 p : ℝ)^2 = 1 := by
      unfold chi4
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h | h <;> simp [h]
    refine ⟨hsq, ?_⟩
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hinv : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hi0 : 0 < (p:ℝ)⁻¹ := by positivity
    have hne : 1 - (chi4 p : ℝ) * (p : ℝ)⁻¹ ≠ 0 := by
      have := (OMA_H_S.chi_abs p).2
      have := mul_le_mul_of_nonneg_right this hi0.le
      intro h; linarith
    rw [eq_div_iff hne, div_eq_mul_inv]
    linear_combination (-(p:ℝ)⁻¹^2) * hsq
  · have p3 : Nat.primeFactors 3 = {3} := Nat.Prime.primeFactors (by norm_num)
    have p5 : Nat.primeFactors 5 = {5} := Nat.Prime.primeFactors (by norm_num)
    have p2 : Nat.primeFactors 2 = {2} := Nat.Prime.primeFactors (by norm_num)
    have p15 : Nat.primeFactors 15 = {3, 5} := by
      rw [show (15:ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num), p3, p5]
      rfl
    have e3 : ({3} : Finset ℕ).erase 2 = {3} := by decide
    have e5 : ({5} : Finset ℕ).erase 2 = {5} := by decide
    have e15 : ({3,5} : Finset ℕ).erase 2 = {3,5} := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [humbertProd]
    · simp [humbertProd, p2]
    · rw [humbertProd, p3, e3]; norm_num [chi4]
    · rw [humbertProd, p5, e5]; norm_num [chi4]
    · rw [humbertProd, p15, e15, Finset.prod_pair (by norm_num)]; norm_num [chi4]
    · norm_num [hermDisc]
    · norm_num [hermDisc]
    · norm_num [hermDisc]
  · exact Real.tendsto_sum_pi_div_four
