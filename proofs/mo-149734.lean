import OMAStatements.S_mo_149734
import Mathlib

namespace OMA.S_mo_149734

lemma cT (a : L) (k : ℤ) : (LaurentPolynomial.T 1 * a).coeff k = a.coeff (k - 1) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1; ring

lemma cS (n k : ℤ) (r : ℚ) : ((AddMonoidAlgebra.single n r : L)).coeff k = if n = k then r else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma Tsingle (t : ℤ) (r : ℚ) :
    LaurentPolynomial.T 1 * (AddMonoidAlgebra.single (t - 1) r : L) = AddMonoidAlgebra.single t r := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1; ring

noncomputable def zi : Sec 1 →ₗ[L] Sec 2 where
  toFun a := ![LaurentPolynomial.T 1 * a 0, a 0]
  map_add' a b := by
    funext j; fin_cases j <;> simp [mul_add]
  map_smul' c a := by
    funext j; fin_cases j <;> simp [mul_left_comm]

noncomputable def zp : Sec 2 →ₗ[L] Sec 1 where
  toFun b := ![b 0 - LaurentPolynomial.T 1 * b 1]
  map_add' a b := by
    funext j; fin_cases j; simp [mul_add]; ring
  map_smul' c a := by
    funext j; fin_cases j; simp; ring

lemma zi0 (a : Sec 1) : zi a 0 = LaurentPolynomial.T 1 * a 0 := rfl
lemma zi1 (a : Sec 1) : zi a 1 = a 0 := rfl
lemma zp0 (b : Sec 2) : zp b 0 = b 0 - LaurentPolynomial.T 1 * b 1 := rfl

lemma reg_easy {r : ℕ} (d : Fin r → ℤ) (m : ℤ) (h : ∀ j, -1 ≤ d j + (m - 1)) : reg d m := by
  intro a
  refine ⟨fun j => AddMonoidAlgebra.ofCoeff ((a j).coeff.filter (fun k => 0 ≤ k)),
    fun j => AddMonoidAlgebra.ofCoeff ((a j).coeff.filter (fun k => ¬ 0 ≤ k)), ?_, ?_, ?_⟩
  · intro j k hk
    simp only [Bool.false_eq_true, if_false] at hk
    show Finsupp.filter _ _ k = 0
    rw [Finsupp.filter_apply_neg]; omega
  · intro j k hk
    simp only [if_true] at hk
    show Finsupp.filter _ _ k = 0
    have := h j
    rw [Finsupp.filter_apply_neg]; omega
  · funext j
    apply LaurentPolynomial.ext
    intro k
    rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    show _ = Finsupp.filter _ _ k + Finsupp.filter _ _ k
    rw [Finsupp.filter_apply, Finsupp.filter_apply]
    split_ifs <;> simp_all

lemma not_reg : ¬ reg ![(-2 : ℤ)] 1 := by
  intro hreg
  obtain ⟨b, c, hb, hc, habc⟩ := hreg (fun _ => LaurentPolynomial.T (-1))
  have := congrArg (fun x : L => x.coeff (-1)) (congrFun habc 0)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    LaurentPolynomial.T_apply, if_true] at this
  rw [hb 0 (-1) (by simp), hc 0 (-1) (by simp)] at this
  norm_num at this

lemma ses : SES ![(-2 : ℤ)] ![(-1 : ℤ), -1] ![(0 : ℤ)] zi zp := by
  intro t v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha j k hk
    fin_cases j
    · show (zi a 0).coeff k = 0
      rw [zi0, cT]
      cases v
      · simp at hk; exact ha 0 (k - 1) (by simp; omega)
      · simp at hk; exact ha 0 (k - 1) (by simp; omega)
    · show (zi a 1).coeff k = 0
      rw [zi1]
      cases v
      · simp at hk; exact ha 0 k (by simp; omega)
      · simp at hk; exact ha 0 k (by simp; omega)
  · intro b hb j k hk
    fin_cases j
    show (zp b 0).coeff k = 0
    rw [zp0, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, cT]
    cases v
    · simp at hk
      rw [hb 0 k (by simp; omega), hb 1 (k - 1) (by simp; omega), sub_zero]
    · simp at hk
      rw [hb 0 k (by simp; omega), hb 1 (k - 1) (by simp; omega), sub_zero]
  · intro a a' h
    have := congrFun h 1
    rw [zi1, zi1] at this
    funext j; fin_cases j; exact this
  · intro b hb
    constructor
    · intro h0
      have h1 : b 0 = LaurentPolynomial.T 1 * b 1 := by
        have := congrFun h0 0
        rw [zp0] at this
        exact sub_eq_zero.mp this
      refine ⟨![b 1], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        show (b 1).coeff k = 0
        cases v
        · simp at hk; exact hb 1 k (by simp; omega)
        · simp at hk
          have : (b 1).coeff k = (b 0).coeff (k + 1) := by rw [h1, cT]; congr 1; ring
          rw [this]; exact hb 0 (k + 1) (by simp; omega)
      · funext j; fin_cases j
        · show LaurentPolynomial.T 1 * b 1 = b 0
          exact h1.symm
        · rfl
    · rintro ⟨a, _, rfl⟩
      funext j; fin_cases j
      show zp (zi a) 0 = 0
      rw [zp0, zi0, zi1, sub_self]
  · intro c hc
    cases v
    · refine ⟨![c 0, 0], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        · exact hc 0 k hk
        · simp
      · funext j; fin_cases j
        show zp _ 0 = c 0
        rw [zp0]; simp
    · refine ⟨![c 0 - AddMonoidAlgebra.single t ((c 0).coeff t),
        -AddMonoidAlgebra.single (t - 1) ((c 0).coeff t)], ?_, ?_⟩
      · intro j k hk
        fin_cases j
        · simp at hk
          show (c 0 - AddMonoidAlgebra.single t ((c 0).coeff t)).coeff k = 0
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, cS]
          by_cases hkt : t = k
          · subst hkt; simp
          · rw [if_neg hkt, hc 0 k (by simp; omega), sub_zero]
        · simp at hk
          show (-AddMonoidAlgebra.single (t - 1) ((c 0).coeff t) : L).coeff k = 0
          rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, cS, if_neg (by omega), neg_zero]
      · funext j; fin_cases j
        show zp _ 0 = c 0
        rw [zp0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_neg,
          Tsingle]
        ring

end OMA.S_mo_149734

open OMA.S_mo_149734 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149734.main) := by
  intro h
  exact not_reg (@h 1 2 1 ![-2] ![-1, -1] ![0] zi zp 1 ses
    (reg_easy _ _ (fun j => by fin_cases j; simp))
    (reg_easy _ _ (fun j => by fin_cases j <;> simp)))
