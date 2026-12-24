import OMAStatements.S_mo_317311

open OMA.S_mo_317311
open scoped Matrix.Norms.Operator

namespace OMA.P_mo_317311

lemma sum_col {m : ℕ} (v : Fin m → ℂ) (P : Prop) [Decidable P]
    (t : ℕ) (c d : ℂ) :
    (∑ j : Fin m, (if P ∧ j.val = t then c else 0) / d * v j) =
      if h : P ∧ t < m then c / d * v ⟨t, h.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨t, h.2⟩ : Fin m)]
    · simp [h.1]
    · intro j hj hne
      have hn : j.val ≠ t := fun e => hne (Fin.ext e)
      simp [hn]
    · simp
  · apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬ (P ∧ j.val = t) := by
      rintro ⟨hp, he⟩
      exact h ⟨hp, he ▸ j.isLt⟩
    simp [hn]

lemma norm_frac (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ‖(a : ℂ) / (d : ℂ)‖ = a / d := by
  rw [norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hd]

end OMA.P_mo_317311

open OMA.P_mo_317311

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_317311.main := by
  classical
  intro p N hp hN
  have hNp : 0 < N := by omega
  have hpp : 0 < p := by omega
  haveI : Nonempty (Fin (p*N)) := ⟨⟨0, Nat.mul_pos hpp hNp⟩⟩
  apply spectrum.spectralRadius_lt_of_forall_lt (H p N) (r := 1)
  intro z hz
  change ‖z‖ < (1 : ℝ)
  have he : Module.End.HasEigenvalue (H p N).toLin' z :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by simpa using hz)
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hvne : v ≠ 0 := hv.2
  have heq : (H p N).mulVec v = z • v := by
    simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin (p*N))) (fun i => ‖v i‖) Finset.univ_nonempty
  let s := (Finset.univ : Finset (Fin (p*N))).filter (fun j => ‖v j‖ = ‖v i‖)
  have hs : s.Nonempty := ⟨i, by simp [s]⟩
  let k := s.max' hs
  have hk : ‖v k‖ = ‖v i‖ := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hle (j : Fin (p*N)) : ‖v j‖ ≤ ‖v k‖ := by
    rw [hk]
    exact hmax j (Finset.mem_univ j)
  have hlt (j : Fin (p*N)) (hj : k < j) : ‖v j‖ < ‖v k‖ := by
    apply lt_of_le_of_ne (hle j)
    intro h
    have hjs : j ∈ s := by simp [s, h, hk]
    exact (not_le_of_gt hj) (s.le_max' j hjs)
  have hm : 0 < ‖v k‖ := by
    by_contra! hh
    apply hvne
    funext j
    have hj := (hle j).trans hh
    simpa using hj
  let a : ℝ := ((k.val % N : ℕ) : ℝ) + 1
  let b : ℝ := N - ((k.val % N : ℕ) : ℝ)
  let d : ℝ := N + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hmod : k.val % N < N := Nat.mod_lt _ hNp
  have hb : 0 ≤ b := by
    dsimp [b]
    exact sub_nonneg.mpr (by exact_mod_cast hmod.le)
  have hd : 0 < d := by dsimp [d]; positivity
  have hab : a + b = d := by dsimp [a,b,d]; ring
  have hnext : k.val < (k.val / N + 1) * N := by
    rw [Nat.add_mul, one_mul]
    have h := Nat.mod_add_div k.val N
    rw [Nat.mul_comm N] at h
    omega
  let x := ∑ j : Fin (p*N),
    (if k.val / N + 1 < p ∧ j.val = (k.val / N + 1) * N then (a : ℂ) else 0) /
      (d : ℂ) * v j
  let y := ∑ j : Fin (p*N),
    (if 0 < k.val / N ∧ j.val = (k.val / N) * N - 1 then (b : ℂ) else 0) /
      (d : ℂ) * v j
  have hx : ‖x‖ < a / d * ‖v k‖ := by
    dsimp only [x]
    rw [sum_col]
    split_ifs with h
    · rw [norm_mul, norm_frac a d ha.le hd.le]
      exact mul_lt_mul_of_pos_left (hlt _ hnext) (div_pos ha hd)
    · simp only [norm_zero]
      exact mul_pos (div_pos ha hd) hm
  have hy : ‖y‖ ≤ b / d * ‖v k‖ := by
    dsimp only [y]
    rw [sum_col]
    split_ifs with h
    · rw [norm_mul, norm_frac b d hb hd.le]
      exact mul_le_mul_of_nonneg_left (hle _) (div_nonneg hb hd.le)
    · simp only [norm_zero]
      exact mul_nonneg (div_nonneg hb hd.le) hm.le
  have hrow : z * v k = x + y := by
    rw [← show ((z • v) k) = z * v k from rfl, ← heq]
    simp only [Matrix.mulVec, dotProduct, H, add_mul, Finset.sum_add_distrib, x, y, a, b, d]
    push_cast <;> rfl
  have hxy : ‖x + y‖ < ‖v k‖ := calc
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ < a / d * ‖v k‖ + b / d * ‖v k‖ := add_lt_add_of_lt_of_le hx hy
    _ = ‖v k‖ := by rw [← add_mul, ← add_div, hab, div_self hd.ne', one_mul]
  rw [← hrow, norm_mul] at hxy
  by_contra! hh
  have hbad := mul_le_mul_of_nonneg_right hh hm.le
  linarith
