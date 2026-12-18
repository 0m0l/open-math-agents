import OMAStatements.S_mo_369601
import Mathlib

open OMA.S_mo_369601

theorem OMA.mo369601_coef {n : ℕ} (a b : Fin n → Fin n) :
    young a b = ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ∀ i, a (g i) = a i),
      ∑ h ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ∀ i, b (g i) = b i),
        MonoidAlgebra.single (g * h) (Equiv.Perm.sign h : ℚ) := by
  unfold young
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  rw [MonoidAlgebra.single_mul_single, one_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369601.main) := by
  intro hmain
  obtain ⟨c, hc⟩ := hmain 4 (by norm_num) ![0, 0, 1, 1] ![0, 1, 0, 2] (by decide)
  have hy : (young (![0, 0, 1, 1] : Fin 4 → Fin 4) ![0, 1, 0, 2]).coeff (finRotate 4) = 0 := by
    rw [OMA.mo369601_coef]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    decide +kernel
  have hyy : (young (![0, 0, 1, 1] : Fin 4 → Fin 4) ![0, 1, 0, 2] *
      young (![0, 0, 1, 1] : Fin 4 → Fin 4) ![0, 1, 0, 2]).coeff (finRotate 4) = -1 := by
    rw [OMA.mo369601_coef, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    decide +kernel
  have h1 := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin 4)) => x.coeff (finRotate 4)) hc
  simp only [MonoidAlgebra.coeff_smul_apply] at h1
  rw [hy, hyy] at h1
  norm_num at h1
