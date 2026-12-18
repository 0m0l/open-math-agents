import OMAStatements.S_mo_82793

open OMA.S_mo_82793
open Matrix

private def steps {R : Type} [CommRing R]
    (M : ℕ → Matrix (Fin 2) (Fin 2) R) (s : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | l+1 => M (s+l) * steps M s l

private theorem steps_first {R : Type} [CommRing R]
    (M : ℕ → Matrix (Fin 2) (Fin 2) R) (s l : ℕ) :
    steps M s (l+1) = steps M (s+1) l * M s := by
  induction l with
  | zero => simp [steps]
  | succ l ih =>
    rw [steps, ih, steps, mul_assoc]
    congr 2 <;> omega

private theorem steps_period {R : Type} [CommRing R]
    (M : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ)
    (h : ∀ s, M (s+k) = M s) (s l : ℕ) :
    steps M (s+k) l = steps M s l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [steps, ih, show s+k+l = s+l+k by omega, h]

private theorem two_ch {R : Type} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    X * X = X.trace • X + (-X.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.one_apply, smul_eq_mul] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_82793.main := by
  intro R _ a b k hk
  let M : ℕ → Matrix (Fin 2) (Fin 2) R := fun s =>
    !![0, 1; (if (s+2)%k = 1 then b else if (s+2)%k = 2%k then a*b else b),
      (if (s+2)%k = 1 then a else 1)]
  have per : ∀ s, M (s+k) = M s := by
    intro s
    simp [M, show s+k+2 = s+2+k by omega]
  have cyc : ∀ s, (steps M s k).trace = (steps M 0 k).trace ∧
      (steps M s k).det = (steps M 0 k).det := by
    intro s
    induction s with
    | zero => exact ⟨rfl, rfl⟩
    | succ s ih =>
      obtain ⟨t, ht⟩ : ∃ t, k = t+1 := ⟨k-1, by omega⟩
      have h₁ : steps M s k = steps M (s+1) t * M s := by
        rw [ht, steps_first]
      have h₂ : steps M (s+1) k = M s * steps M (s+1) t := by
        nth_rw 1 [ht]
        rw [steps, show s+1+t = s+k by omega, per]
      rw [← ih.1, ← ih.2, h₁, h₂, Matrix.trace_mul_comm, Matrix.det_mul,
        Matrix.det_mul, mul_comm (M s).det]
      exact ⟨rfl, rfl⟩
  have md0 : (M 0).det = -(a*b) := by
    have hn : 2%k ≠ 1 := by
      rcases eq_or_lt_of_le hk with h|h
      · subst k; decide
      · rw [Nat.mod_eq_of_lt h]; decide
    simp [M, Matrix.det_fin_two_of, hn]
  have md : ∀ l, 1 ≤ l → l < k → (M l).det = -b := by
    intro l hp hl
    have hn : (l+2)%k ≠ 2%k := by
      rcases eq_or_lt_of_le hk with h|h
      · have : k = 2 := h.symm
        subst k
        have : l = 1 := by omega
        subst l
        decide
      · rw [Nat.mod_eq_of_lt h]
        by_cases hlt : l+2 < k
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [Nat.mod_eq_sub_mod (by omega : k ≤ l+2),
            Nat.mod_eq_of_lt (by omega : l+2-k < k)]
          omega
    simp only [M, Matrix.det_fin_two_of, hn, if_false]
    split <;> ring
  have dets : ∀ l, 1 ≤ l → l ≤ k → (steps M 0 l).det = (-b)^l * a := by
    intro l
    induction l with
    | zero => omega
    | succ l ih =>
      intro hp hl
      by_cases hz : l = 0
      · subst l
        simp [steps, md0]
        ring
      · rw [steps, Matrix.det_mul, zero_add, md l (by omega) (by omega),
          ih (by omega) (by omega), pow_succ]
        ring
  have db : -(steps M 0 k).det = (-1)^(k+1) * a * b^k := by
    rw [dets k (by omega) le_rfl, ← neg_one_mul b, mul_pow, pow_succ]
    ring
  refine ⟨(steps M 0 k).trace, -(steps M 0 k).det, db, ?_⟩
  intro f hf n hn
  let v : ℕ → Fin 2 → R := fun s => ![f s, f (s+1)]
  have step : ∀ s, v (s+1) = M s *ᵥ v s := by
    intro s
    ext i
    fin_cases i <;> simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hh := hf (s+2) (by omega)
    rw [show s+1+1 = s+2 by omega]
    simpa [show s+2-1 = s+1 by omega, show s+2-2 = s by omega, add_comm] using hh
  have run : ∀ s l, v (s+l) = steps M s l *ᵥ v s := by
    intro s l
    induction l with
    | zero => simp [steps]
    | succ l ih =>
      rw [show s+(l+1) = (s+l)+1 by omega, step, ih, Matrix.mulVec_mulVec, steps]
  let s := n-2*k
  have h₁ : v (s+k) = steps M s k *ᵥ v s := run s k
  have h₂ : v (s+k+k) = steps M s k *ᵥ v (s+k) := by
    rw [run, steps_period M k per]
  have hv : v (s+k+k) = (steps M s k).trace • v (s+k) +
      (-(steps M s k).det) • v s := by
    rw [h₂, h₁, Matrix.mulVec_mulVec, two_ch, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hc := congrFun hv (0 : Fin 2)
  rw [(cyc s).1, (cyc s).2] at hc
  rw [show s+k+k = n by dsimp [s]; omega, show s+k = n-k by dsimp [s]; omega] at hc
  simpa [v, smul_eq_mul, s] using hc
