import OMAStatements.S_oeis_a361087

namespace OMA.R_oeis_a361087_R1

open OMA.S_oeis_a361087

/-- No 6 by 6 sign matrix beats 59 (a finite but large search; exhaustive over the
first-row-normalised 2^30 matrices gives exactly 59). -/
def H1 : Prop := ∀ f : Fin 6 × Fin 6 → Bool, val (matOf f) ≤ 59

/-- No 7 by 7 sign matrix beats 203 (a finite search of 2^49 matrices; only heuristic
evidence is available). -/
def H2 : Prop := ∀ f : Fin 7 × Fin 7 → Bool, val (matOf f) ≤ 203

lemma val_of {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (D : ℚ) (Ds : Fin n → ℚ)
    (hD : M.det = D) (hDs : ∀ i, (withColOnes M i).det = Ds i) (hne : D ≠ 0) :
    val M = ∑ i, (Ds i / D) ^ 2 := by
  unfold val
  rw [if_neg (by rw [hD]; exact hne)]
  simp [hD, hDs]

set_option maxHeartbeats 8000000 in
lemma w6 : ∃ f : Fin 6 × Fin 6 → Bool, val (matOf f) = 59 := by
  refine ⟨fun p => decide ((![![-1, -1, -1, 1, -1, -1], ![1, 1, -1, 1, -1, 1], ![-1, 1, 1, -1, -1, -1], ![1, -1, 1, 1, -1, -1], ![1, -1, -1, -1, 1, 1], ![-1, 1, 1, 1, 1, 1]] : Fin 6 → Fin 6 → ℤ) p.1 p.2 = 1), ?_⟩
  have hM : matOf (fun p : Fin 6 × Fin 6 => decide ((![![-1, -1, -1, 1, -1, -1], ![1, 1, -1, 1, -1, 1], ![-1, 1, 1, -1, -1, -1], ![1, -1, 1, 1, -1, -1], ![1, -1, -1, -1, 1, 1], ![-1, 1, 1, 1, 1, 1]] : Fin 6 → Fin 6 → ℤ) p.1 p.2 = 1))
      = !![(-1:ℚ), -1, -1, 1, -1, -1; 1, 1, -1, 1, -1, 1; -1, 1, 1, -1, -1, -1; 1, -1, 1, 1, -1, -1; 1, -1, -1, -1, 1, 1; -1, 1, 1, 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matOf]
  rw [hM]
  rw [val_of _ 32 ![-64, -96, 64, -32, -128, 160]]
  · simp [Fin.sum_univ_succ]; norm_num
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num
  · intro i
    fin_cases i <;> simp [withColOnes, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> norm_num
  · norm_num

set_option maxHeartbeats 8000000 in
lemma w7 : ∃ f : Fin 7 × Fin 7 → Bool, val (matOf f) = 203 := by
  refine ⟨fun p => decide ((![![1, -1, 1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, 1, 1], ![1, -1, -1, 1, -1, 1, -1], ![1, 1, 1, 1, -1, -1, 1], ![-1, -1, 1, 1, 1, -1, 1], ![-1, 1, -1, 1, 1, -1, -1], ![1, 1, 1, -1, 1, 1, -1]] : Fin 7 → Fin 7 → ℤ) p.1 p.2 = 1), ?_⟩
  have hM : matOf (fun p : Fin 7 × Fin 7 => decide ((![![1, -1, 1, -1, -1, -1, -1], ![-1, -1, -1, -1, -1, 1, 1], ![1, -1, -1, 1, -1, 1, -1], ![1, 1, 1, 1, -1, -1, 1], ![-1, -1, 1, 1, 1, -1, 1], ![-1, 1, -1, 1, 1, -1, -1], ![1, 1, 1, -1, 1, 1, -1]] : Fin 7 → Fin 7 → ℤ) p.1 p.2 = 1))
      = !![(1:ℚ), -1, 1, -1, -1, -1, -1; -1, -1, -1, -1, -1, 1, 1; 1, -1, -1, 1, -1, 1, -1; 1, 1, 1, 1, -1, -1, 1; -1, -1, 1, 1, 1, -1, 1; -1, 1, -1, 1, 1, -1, -1; 1, 1, 1, -1, 1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matOf]
  rw [hM]
  rw [val_of _ 64 ![-512, 128, 448, 192, -384, 256, -320]]
  · simp [Fin.sum_univ_succ]; norm_num
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num
  · intro i
    fin_cases i <;> simp [withColOnes, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] <;> norm_num
  · norm_num

lemma attain {n : ℕ} (f0 : Fin n × Fin n → Bool) (V : ℚ) (hv : val (matOf f0) = V)
    (hle : ∀ f : Fin n × Fin n → Bool, val (matOf f) ≤ V) : a n = V.num := by
  have hmax : Finset.max'
      ((Finset.univ : Finset (Fin n × Fin n → Bool)).image (fun f : Fin n × Fin n → Bool => val (matOf f)))
      (Finset.Nonempty.image Finset.univ_nonempty (fun f : Fin n × Fin n → Bool => val (matOf f))) = V := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hy
      exact hle f
    · rw [← hv]
      exact Finset.le_max' _ (val (matOf f0))
        (Finset.mem_image_of_mem (fun f : Fin n × Fin n → Bool => val (matOf f)) (Finset.mem_univ f0))
  unfold a
  rw [hmax]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361087.main := by
  intro h1 h2
  obtain ⟨f6, hf6⟩ := w6
  obtain ⟨f7, hf7⟩ := w7
  refine ⟨?_, ?_⟩
  · rw [attain f6 59 hf6 h1]; rfl
  · rw [attain f7 203 hf7 h2]; rfl

end OMA.R_oeis_a361087_R1
