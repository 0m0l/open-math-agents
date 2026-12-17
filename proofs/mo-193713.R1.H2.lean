import OMAReductions.R_mo_193713_R1

namespace BipartiteSwitch
open OMA.S_mo_193713

lemma laplacian {n : ℕ} (L : Fin n → Fin n → ℝ) (D : ℝ) (v : Fin n → ℝ)
    (positive : ∀ i j, 0 ≤ L i j) (sym : ∀ i j, L i j = L j i)
    (rows : ∀ i, ∑ j, L i j ≤ D) :
    (∑ i, ∑ j, L i j * (v i - v j) ^ 2) ≤ 4 * D * ∑ i, (v i) ^ 2 := by
  have point (i j : Fin n) : L i j * (v i-v j)^2 ≤
      2 * (L i j * (v i)^2 + L i j * (v j)^2) := by
    have sq : (v i-v j)^2 ≤ 2 * ((v i)^2 + (v j)^2) := by nlinarith [sq_nonneg (v i+v j)]
    nlinarith [mul_le_mul_of_nonneg_left sq (positive i j)]
  have swap : (∑ i, ∑ j, L i j * (v j)^2) = ∑ i, ∑ j, L i j * (v i)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [sym j i]))
  have row : (∑ i, ∑ j, L i j * (v i)^2) ≤ D * ∑ i, (v i)^2 := by
    simp only [← Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, 2 * (L i j * (v i)^2 + L i j * (v j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j
    _ = 2 * ((∑ i, ∑ j, L i j * (v i)^2) + ∑ i, ∑ j, L i j * (v i)^2) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib,swap]
    _ ≤ _ := by linarith
end BipartiteSwitch

theorem OMA.solution : OMA.R_mo_193713_R1.H2 := by
  intro n L D v positive sym rows
  exact BipartiteSwitch.laplacian L D v positive sym rows
