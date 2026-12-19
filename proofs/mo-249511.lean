import OMAStatements.S_mo_249511
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

open OMA.S_mo_249511

private lemma two_smul_offdiag_sum {A : Type} [Ring A] [Algebra ℝ A] {n : ℕ}
    (c nabla : Fin n → A)
    (hanti : ∀ i j : Fin n, i ≠ j → c i * c j = -(c j * c i)) :
    (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else c i * c j * (nabla i * nabla j)) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla i) (nabla j) := by
  have htwo : ∀ x : A, (2 : ℝ) • x = x + x := by
    intro x
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [htwo]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else c i * c j * (nabla i * nabla j)) =
        ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else -(c i * c j * (nabla j * nabla i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [hanti j i hji, neg_mul]
  conv_lhs => arg 2; rw [hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hij : i = j
  · subst hij
    simp [OMA.S_mo_249511.comm]
  · simp only [hij, ↓reduceIte, OMA.S_mo_249511.comm]
    rw [mul_sub, sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_249511.main := by
  constructor
  · intro A _ _ n c nabla1 nabla2 hsq hanti hc1 hc2 h12
    let nabla : Fin n → A := fun i => nabla1 i + nabla2 i
    have hcnabla : ∀ i j : Fin n, c i * nabla j = nabla j * c i := by
      intro i j
      simp only [nabla, mul_add, add_mul, hc1, hc2]
    have hD2 :
        (∑ i : Fin n, c i * nabla i) * (∑ j : Fin n, c j * nabla j) =
          (-(∑ i : Fin n, nabla i * nabla i)) +
            (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else c i * c j * (nabla i * nabla j)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hterm : ∀ i j : Fin n,
          (c i * nabla i) * (c j * nabla j) =
            (if i = j then -(nabla i * nabla i) else 0) +
            (if i = j then 0 else c i * c j * (nabla i * nabla j)) := by
        intro i j
        have hrew : (c i * nabla i) * (c j * nabla j) = (c i * c j) * (nabla i * nabla j) := by
          calc
            (c i * nabla i) * (c j * nabla j)
              = c i * (nabla i * c j) * nabla j := by simp only [mul_assoc]
            _ = c i * (c j * nabla i) * nabla j := by rw [hcnabla j i]
            _ = (c i * c j) * (nabla i * nabla j) := by simp only [mul_assoc]
        rw [hrew]
        by_cases hij : i = j
        · subst hij
          simp [hsq]
        · simp [hij]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp
    have hoff :
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : A) else c i * c j * (nabla i * nabla j)) =
          (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla i) (nabla j)) := by
      rw [← two_smul_offdiag_sum c nabla hanti, smul_smul]
      norm_num
    have hrough :
        -(∑ i : Fin n, nabla i * nabla i) =
          (-(∑ i : Fin n, nabla1 i * nabla1 i)) + (-(∑ i : Fin n, nabla2 i * nabla2 i)) -
            (2 : ℝ) • (∑ i : Fin n, nabla1 i * nabla2 i) := by
      have hsq_i : ∀ i : Fin n,
          nabla i * nabla i = nabla1 i * nabla1 i + nabla2 i * nabla2 i +
            (nabla1 i * nabla2 i + nabla1 i * nabla2 i) := by
        intro i
        simp only [nabla, add_mul, mul_add]
        rw [← h12 i i]
        abel
      have h2sum : (2 : ℝ) • (∑ i : Fin n, nabla1 i * nabla2 i) =
          (∑ i : Fin n, nabla1 i * nabla2 i) + (∑ i : Fin n, nabla1 i * nabla2 i) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      simp_rw [hsq_i, Finset.sum_add_distrib]
      rw [h2sum]
      abel
    have hcomm_split : ∀ i j : Fin n,
        OMA.S_mo_249511.comm (nabla i) (nabla j) =
          OMA.S_mo_249511.comm (nabla1 i) (nabla1 j) + OMA.S_mo_249511.comm (nabla2 i) (nabla2 j) := by
      intro i j
      simp only [OMA.S_mo_249511.comm, nabla, add_mul, mul_add]
      rw [h12 i j, h12 j i]
      abel
    have hcurv :
        (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla i) (nabla j)) =
          (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla1 i) (nabla1 j)) +
          (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla2 i) (nabla2 j)) := by
      simp_rw [hcomm_split, mul_add, Finset.sum_add_distrib, smul_add]
    change (∑ i : Fin n, c i * nabla i) * (∑ j : Fin n, c j * nabla j) = _
    rw [hD2, hoff, hrough, hcurv, add_assoc]
  · intro s₁ s₂ hs₁ hs₂
    dsimp only
    have hs₁C : (s₁ : ℂ) ^ 2 = 1 := by exact_mod_cast hs₁
    have hlich : -(1 / 2 : ℂ) * ((s₁ : ℂ) * Complex.I * ((s₁ : ℂ) * Complex.I)) = (2 : ℂ) / 4 := by
      calc
        -(1 / 2 : ℂ) * ((s₁ : ℂ) * Complex.I * ((s₁ : ℂ) * Complex.I))
          = -(1 / 2 : ℂ) * ((s₁ : ℂ) ^ 2 * Complex.I ^ 2) := by ring
        _ = -(1 / 2 : ℂ) * (1 * (-1)) := by rw [hs₁C, Complex.I_sq]
        _ = (2 : ℂ) / 4 := by ring
    have htwist : (s₁ : ℂ) * Complex.I * (-(1 / 2 : ℂ) * ((s₂ : ℂ) * Complex.I)) =
        (s₁ : ℂ) * (s₂ : ℂ) / 2 := by
      calc
        (s₁ : ℂ) * Complex.I * (-(1 / 2 : ℂ) * ((s₂ : ℂ) * Complex.I))
          = -(1 / 2 : ℂ) * ((s₁ : ℂ) * (s₂ : ℂ) * Complex.I ^ 2) := by ring
        _ = -(1 / 2 : ℂ) * ((s₁ : ℂ) * (s₂ : ℂ) * (-1)) := by rw [Complex.I_sq]
        _ = (s₁ : ℂ) * (s₂ : ℂ) / 2 := by ring
    refine ⟨hlich, htwist, ?_⟩
    rintro ⟨rfl, rfl⟩
    rw [hlich, htwist]
    constructor <;> norm_num
