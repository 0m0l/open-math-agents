import OMAStatements.S_mo_249511
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open OMA.S_mo_249511

namespace OMA.P_mo_249511

lemma square_sum {A : Type} [Ring A] [Algebra ℝ A] {n : ℕ}
    (c x : Fin n → A)
    (hsq : ∀ i, c i * c i = -1)
    (hanti : ∀ i j, i ≠ j → c i * c j = -(c j * c i))
    (hcomm : ∀ i j, c i * x j = x j * c i) :
    (∑ i, c i * x i) * (∑ i, c i * x i) =
      -(∑ i, x i * x i) +
        (1 / 2 : ℝ) • (∑ i, ∑ j, c i * c j * OMA.S_mo_249511.comm (x i) (x j)) := by
  let S : A := ∑ i, ∑ j, c i * c j * (x i * x j)
  let T : A := ∑ i, ∑ j, c i * c j * (x j * x i)
  let Q : A := ∑ i, x i * x i
  have hexpand : (∑ i, c i * x i) * (∑ i, c i * x i) = S := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      (c i * x i) * (c j * x j) = c i * (x i * c j) * x j := by simp only [mul_assoc]
      _ = c i * c j * (x i * x j) := by rw [← hcomm j i]; simp only [mul_assoc]
  have hcurv : (∑ i, ∑ j, c i * c j * OMA.S_mo_249511.comm (x i) (x j)) = S - T := by
    simp only [S, T, OMA.S_mo_249511.comm, mul_sub, Finset.sum_sub_distrib]
  have hswap : T = ∑ i, ∑ j, c j * c i * (x i * x j) := Finset.sum_comm
  have hsym : S + T = -Q + -Q := by
    rw [hswap]
    dsimp only [S, Q]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    calc
      (∑ j, (c i * c j * (x i * x j) + c j * c i * (x i * x j))) =
          ∑ j : Fin n, if j = i then -(x i * x i) + -(x i * x i) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [hsq]
        · rw [if_neg h, hanti i j (Ne.symm h), neg_mul, neg_add_cancel]
      _ = _ := by simp
  rw [hexpand, hcurv]
  change S = -Q + (1 / 2 : ℝ) • (S - T)
  calc
    S = (1 / 2 : ℝ) • (S + T) + (1 / 2 : ℝ) • (S - T) := by module
    _ = _ := by rw [hsym]; module

end OMA.P_mo_249511

open OMA.P_mo_249511

theorem OMA.solution : type_of% @OMA.S_mo_249511.main := by
  constructor
  · intro A _ _ n c a b hsq hanti ha hb hab
    let x : Fin n → A := fun i => a i + b i
    have hx (i j : Fin n) : c i * x j = x j * c i := by
      simp only [x, mul_add, add_mul, ha, hb]
    have hdiag : (∑ i, x i * x i) =
        (∑ i, a i * a i) + (∑ i, b i * b i) +
          (2 : ℝ) • (∑ i, a i * b i) := by
      rw [two_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [x, add_mul, mul_add, ← hab i i]
      abel
    have hc (i j : Fin n) : OMA.S_mo_249511.comm (x i) (x j) =
        OMA.S_mo_249511.comm (a i) (a j) + OMA.S_mo_249511.comm (b i) (b j) := by
      simp only [x, OMA.S_mo_249511.comm, add_mul, mul_add, ← hab i j, ← hab j i]
      abel
    dsimp only
    change (∑ i, c i * x i) * (∑ i, c i * x i) = _
    rw [square_sum c x hsq hanti hx, hdiag]
    simp only [hc, mul_add, Finset.sum_add_distrib]
    module
  · intro s₁ s₂ h₁ _
    dsimp only
    have hs : (s₁ : ℂ) ^ 2 = 1 := by exact_mod_cast h₁
    have hlich : -(1 / 2 : ℂ) * ((s₁ * Complex.I) * (s₁ * Complex.I)) = 1 / 2 := by
      calc
        _ = -(1 / 2 : ℂ) * ((s₁ : ℂ) ^ 2 * Complex.I ^ 2) := by ring
        _ = _ := by rw [hs, Complex.I_sq]; norm_num
    have htwist : (s₁ * Complex.I) * (-(1 / 2 : ℂ) * (s₂ * Complex.I)) =
        (s₁ : ℂ) * (s₂ : ℂ) / 2 := by
      calc
        _ = -((s₁ : ℂ) * (s₂ : ℂ) / 2) * Complex.I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    push_cast
    rw [hlich, htwist]
    refine ⟨by norm_num, rfl, ?_⟩
    rintro ⟨rfl, rfl⟩
    norm_num
