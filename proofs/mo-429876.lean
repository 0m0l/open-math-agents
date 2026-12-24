import OMAStatements.S_mo_429876

open OMA.S_mo_429876

namespace OMA.P_mo_429876

lemma dist_le_half (a b : AddCircle (1 : ℝ)) : dist a b ≤ 1 / 2 := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period (1 : ℝ) (x := a - b) one_ne_zero
  simpa using h

lemma rho_le {n : ℕ} (a b : Tor n) : rho a b ≤ Real.sqrt ((n : ℝ) * (1 / 4)) := by
  unfold rho
  apply Real.sqrt_le_sqrt
  calc ∑ j, dist (a j) (b j) ^ 2 ≤ ∑ _j : Fin n, (1 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have h0 := dist_nonneg (x := a j) (y := b j)
        have h1 := dist_le_half (a j) (b j)
        nlinarith
    _ = (n : ℝ) * (1 / 4) := by simp

lemma half_norm : ‖(((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
  have h := AddCircle.norm_half_period_eq (1 : ℝ)
  simpa using h

lemma rho_eq (N : ℕ) :
    rho (0 : Tor N) (fun _ => (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)))
      = Real.sqrt ((N : ℝ) * (1 / 4)) := by
  unfold rho
  congr 1
  have h : ∀ j : Fin N, dist ((0 : Tor N) j)
      ((fun _ => (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))) j) ^ 2 = 1 / 4 := by
    intro j
    simp only [Pi.zero_apply]
    rw [dist_zero_left, half_norm]
    norm_num
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  simp

end OMA.P_mo_429876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429876.main) := by
  rintro ⟨C, hC, h⟩
  let K : ℕ := ⌈C * Real.log ((2 : ℕ) : ℝ) / ((1 : ℝ) / 2) ^ 2⌉₊
  let N : ℕ := 4 * K + 1
  let x : Fin 2 → Tor N := ![0, fun _ => (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))]
  obtain ⟨n, hn, f, hf⟩ := h 2 N le_rfl (1 / 2) (by norm_num) (by norm_num) x
  have hnK : n ≤ K := hn
  have h1 := (hf 0 1).1
  have hx : rho (x 0) (x 1) = Real.sqrt ((N : ℝ) * (1 / 4)) := by
    simpa [x] using OMA.P_mo_429876.rho_eq N
  rw [hx] at h1
  have h2 := OMA.P_mo_429876.rho_le (f (x 0)) (f (x 1))
  have hA := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) * (1 / 4) by positivity)
  have hB := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) * (1 / 4) by positivity)
  have hA0 := Real.sqrt_nonneg ((N : ℝ) * (1 / 4))
  have hB0 := Real.sqrt_nonneg ((n : ℝ) * (1 / 4))
  have h3 : (1 - 1 / 2) * Real.sqrt ((N : ℝ) * (1 / 4)) ≤ Real.sqrt ((n : ℝ) * (1 / 4)) :=
    le_trans h1 h2
  have h4 : (N : ℝ) ≤ 4 * n := by nlinarith
  have h5 : (n : ℝ) ≤ K := by exact_mod_cast hnK
  have h6 : (N : ℝ) = 4 * K + 1 := by simp [N]
  linarith
