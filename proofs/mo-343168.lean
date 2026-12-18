import OMAStatements.S_mo_343168

open OMA.S_mo_343168
open Matrix

namespace OMA.P_mo_343168

def L (k : Fin 3) (t : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  if k = 0 then
    !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0; 0,t,0,1,0,0; 0,0,-t,0,1,0; 0,0,0,0,0,1]
  else if k = 1 then
    !![1,0,0,0,0,0; t,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,-t,1]
  else
    !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,t,1,0,0,0; 0,0,0,1,0,0; 0,0,0,-t,1,0; 0,0,0,0,0,1]

set_option maxHeartbeats 4000000 in
lemma Ldet (k : Fin 3) (t : ℤ) : (L k t).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · fin_cases k <;> simp [L, Fin.prod_univ_succ]
  · intro i j h
    fin_cases k <;> fin_cases i <;> fin_cases j <;> (first | exact False.elim (by revert h; decide) | simp [L])

set_option maxHeartbeats 4000000 in
lemma Lorth (k : Fin 3) (t : ℤ) : (L k t)ᵀ * Jmat ℤ * L k t = Jmat ℤ := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [L, Jmat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

def root (k : Fin 3) (t : ℤ) : SO6Z :=
  ⟨⟨L k t, Ldet k t⟩, Lorth k t⟩

set_option maxHeartbeats 4000000 in
lemma Ladd (k : Fin 3) (t s : ℤ) : L k t * L k s = L k (t+s) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [L, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma root_add (k : Fin 3) (t s : ℤ) : root k t * root k s = root k (t+s) := by
  apply Subtype.ext
  apply Subtype.ext
  exact Ladd k t s

lemma root_zero (k : Fin 3) : root k 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change L k 0 = 1
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [L, Matrix.one_apply]

lemma root_pow (k : Fin 3) (n : ℕ) : root k 1 ^ n = root k (n : ℤ) := by
  induction n with
  | zero => simp [root_zero]
  | succ n ih => rw [pow_succ, ih, root_add, Nat.cast_succ]

noncomputable def B1 (t : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1,1/t,0,1/(t*t),0,0;
     0,1,1/t,1/t,-1/(t*t),0;
     0,0,1,0,-1/t,0;
     0,0,0,1,-1/t,1/(t*t);
     0,0,0,0,1,-1/t;
     0,0,0,0,0,1]

noncomputable def B2 (t : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![t*t,0,-1,0,1/t,0;
     0,-(t*t),-t,0,0,1/t;
     0,0,1/(t*t),0,0,0;
     0,0,0,t*t,-t,1;
     0,0,0,0,-1/(t*t),0;
     0,0,0,0,0,1/(t*t)]

set_option maxHeartbeats 4000000 in
lemma b1ok (t : ℂ) (ht : t ≠ 0) : IsBorel (B1 t) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> (first | exact False.elim (by revert h; decide) | simp [B1])
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B1, Jmat, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

set_option maxHeartbeats 4000000 in
lemma b2ok (t : ℂ) (ht : t ≠ 0) : IsBorel (B2 t) := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> (first | exact False.elim (by revert h; decide) | simp [B2])
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B2, Jmat, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

set_option maxHeartbeats 4000000 in
lemma factor (n : ℕ) (hn : n ≠ 0) :
    (L 0 (n : ℤ) * L 1 (n : ℤ) * L 2 (n : ℤ)).map (Int.castRingHom ℂ) =
      B1 (n : ℂ) * e11 * B2 (n : ℂ) := by
  have ht : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, B1, B2, e11, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

end OMA.P_mo_343168

open OMA.P_mo_343168

theorem OMA.solution : type_of% @OMA.S_mo_343168.main := by
  intro G _ h
  let n := G.index.factorial
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.factorial_pos _)
  have mem (k : Fin 3) : root k (n : ℤ) ∈ G := by
    rw [← root_pow]
    apply G.pow_mem_of_index_ne_zero_of_dvd h
    exact fun m hm hle => Nat.dvd_factorial hm hle
  refine ⟨root 0 (n : ℤ) * root 1 (n : ℤ) * root 2 (n : ℤ),
    G.mul_mem (G.mul_mem (mem 0) (mem 1)) (mem 2),
    B1 (n : ℂ), B2 (n : ℂ), b1ok _ (by exact_mod_cast hn), b2ok _ (by exact_mod_cast hn), ?_⟩
  exact factor n hn
