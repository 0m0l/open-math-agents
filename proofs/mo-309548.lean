import OMAStatements.S_mo_309548
import Mathlib

namespace OMA_H_S
open OMA.S_mo_309548 Matrix

lemma hs {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    HasSum (fun n => ((n.factorial : ℝ))⁻¹ • X ^ n) (expM X) := by
  letI : NormedRing (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X

lemma form (X : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (h : X * X = (r^2) • 1) :
    expM X = Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (if r = 0 then 1 else Real.sinh r / r) • X := by
  refine (hs X).unique (HasSum.even_add_odd ?_ ?_)
  · have e : ∀ k, X^(2*k) = (r^(2*k)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro k
      rw [pow_mul, sq, h, _root_.smul_pow, one_pow, ← pow_mul]
    have := (Real.hasSum_cosh r).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    refine this.congr_fun (fun k => ?_)
    rw [e, smul_smul, div_eq_inv_mul]
  · have e : ∀ k, X^(2*k+1) = (r^(2*k)) • X := by
      intro k
      rw [pow_succ, pow_mul, sq, h, _root_.smul_pow, one_pow, ← pow_mul, smul_mul_assoc, one_mul]
    have : HasSum (fun k => r^(2*k) / ((2*k+1).factorial : ℝ)) (if r = 0 then 1 else Real.sinh r / r) := by
      split_ifs with hr
      · subst hr
        have := hasSum_single (f := fun k => (0:ℝ)^(2*k) / ((2*k+1).factorial : ℝ)) 0 (fun k hk => by
          simp [zero_pow (show 2*k ≠ 0 by omega)])
        simpa using this
      · refine ((Real.hasSum_sinh r).div_const r).congr_fun (fun k => ?_)
        rw [pow_succ]; field_simp
    refine (this.smul_const X).congr_fun (fun k => ?_)
    rw [e, smul_smul, div_eq_inv_mul]

lemma rot {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : A * A * A = -A) :
    expM ((2 * Real.pi) • A) = 1 := by
  set t := 2 * Real.pi with ht
  have odd : ∀ k, A^(2*k+1) = ((-1:ℝ)^k) • A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 by ring, pow_add, ih, sq, smul_mul_assoc, ← mul_assoc, h, pow_succ]
      simp
  have even : ∀ k, A^(2*k+2) = ((-1:ℝ)^k) • (A*A) := by
    intro k
    rw [pow_succ, odd, smul_mul_assoc]
  have H : HasSum (fun n => ((n.factorial : ℝ))⁻¹ • (t • A) ^ n)
      ((Real.cos t • (-(A*A)) + (1 + A*A)) + Real.sin t • A) := by
    refine HasSum.even_add_odd ?_ ?_
    · have h1 := (Real.hasSum_cos t).smul_const (-(A*A))
      have h2 := hasSum_ite_eq (0:ℕ) (1 + A*A)
      refine (h1.add h2).congr_fun (fun k => ?_)
      cases k with
      | zero => simp
      | succ k =>
        rw [_root_.smul_pow, show 2*(k+1) = 2*k+2 by ring, even, smul_smul, smul_smul]
        simp only [Nat.succ_ne_zero, if_false, add_zero, smul_neg]
        rw [← neg_smul]; congr 1
        rw [pow_succ (-1:ℝ) k]; ring
    · refine ((Real.hasSum_sin t).smul_const A).congr_fun (fun k => ?_)
      rw [_root_.smul_pow, odd, smul_smul, smul_smul]
      congr 1; ring
  have := (hs (t • A)).unique H
  rw [this, ht, Real.cos_two_pi, Real.sin_two_pi]
  simp

lemma sym_form (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    X 1 0 = X 0 1 ∧ X 1 1 = - X 0 0 := by
  obtain ⟨h1, h2⟩ := hX
  constructor
  · have := congrFun (congrFun h2 0) 1
    simpa using this
  · rw [trace_fin_two] at h1; linarith

lemma sq2 (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) (r : ℝ) (hr : r^2 = X 0 0 ^ 2 + X 0 1 ^ 2) :
    X * X = (r^2) • 1 := by
  obtain ⟨a, b⟩ := sym_form X hX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, a, b, hr] <;> ring

lemma formula (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) :
    let r := Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2); expM X = Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (if r = 0 then 1 else Real.sinh r / r) • X := by
  intro r
  exact form X r (sq2 X hX r (Real.sq_sqrt (by positivity)))

lemma add_exp {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) (h : Commute X Y) : expM (X+Y) = expM X * expM Y :=
  Matrix.exp_add_of_commute X Y h

lemma exp0 {m : ℕ} : expM (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := NormedSpace.exp_zero

lemma neg_mul_exp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : expM (-X) * expM X = 1 := by
  rw [← add_exp _ _ ((Commute.refl X).neg_left), neg_add_cancel, exp0]

lemma dbl {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : expM ((2:ℝ) • X) = expM X * expM X := by
  rw [two_smul, add_exp _ _ (Commute.refl X)]

lemma tr {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) : (expM X).transpose = expM X.transpose :=
  (Matrix.exp_transpose X).symm

lemma detsl (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ sym0) : (expM X).det = 1 := by
  rw [formula X hX]
  set r := Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2) with hr
  have hr2 : r^2 = X 0 0 ^ 2 + X 0 1 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨a, b⟩ := sym_form X hX
  set k := (if r = 0 then 1 else Real.sinh r / r) with hk
  have key : k^2 * r^2 = Real.sinh r ^2 := by
    by_cases h : r = 0
    · simp [h]
    · rw [hk, if_neg h]; field_simp
  have c := Real.cosh_sq_sub_sinh_sq r
  rw [det_fin_two]
  simp [a, b]
  linear_combination c - key + k^2 * hr2

lemma inj (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ) (h1 : X₁ ∈ sym0) (h2 : X₂ ∈ sym0)
    (H : ∃ h : Matrix (Fin 2) (Fin 2) ℝ, so2Sub h ∧ expM X₂ = expM X₁ * h) : X₁ = X₂ := by
  obtain ⟨h, ⟨ho, _⟩, he⟩ := H
  have ho' : h * h.transpose = 1 := mul_eq_one_comm.mp ho
  have E : expM ((2:ℝ) • X₂) = expM ((2:ℝ) • X₁) := by
    have : expM X₂ * (expM X₂).transpose = expM X₁ * (expM X₁).transpose := by
      rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h, ho', Matrix.one_mul]
    rwa [tr, tr, h1.2, h2.2, ← dbl, ← dbl] at this
  have F : ∀ X ∈ sym0, ∃ r : ℝ, 0 ≤ r ∧ r^2 = X 0 0 ^ 2 + X 0 1 ^ 2 ∧
      expM ((2:ℝ) • X) = Real.cosh (2*r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (if 2*r = 0 then 1 else Real.sinh (2*r) / (2*r)) • ((2:ℝ) • X) := by
    intro X hX
    have hr2 : (Real.sqrt (X 0 0 ^ 2 + X 0 1 ^ 2))^2 = X 0 0 ^ 2 + X 0 1 ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨_, Real.sqrt_nonneg _, hr2, form _ _ ?_⟩
    rw [smul_mul_smul_comm, sq2 X hX _ hr2, smul_smul]
    congr 1; ring
  obtain ⟨r, r0, rr, e1⟩ := F X₁ h1
  obtain ⟨s, s0, ss, e2⟩ := F X₂ h2
  rw [e1, e2] at E
  have t := congrArg Matrix.trace E
  simp only [trace_add, trace_smul, h1.1, h2.1, smul_zero, add_zero, trace_one, Fintype.card_fin, smul_eq_mul] at t
  have c : Real.cosh (2*s) = Real.cosh (2*r) := by
    push_cast at t; linarith
  have rs : s = r := by
    have a := Real.cosh_le_cosh.mp c.le
    have b := Real.cosh_le_cosh.mp c.ge
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at a b
    linarith
  subst rs
  have E' := add_left_cancel E
  have nz : (if 2*s = 0 then (1:ℝ) else Real.sinh (2*s) / (2*s)) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact div_ne_zero (fun hh => h (Real.sinh_eq_zero.mp hh)) h
  have := smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) nz E'
  exact (smul_right_injective (Matrix (Fin 2) (Fin 2) ℝ) (two_ne_zero' ℝ) this).symm

lemma root (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = 1) :
    ∃ X ∈ sym0, expM ((2:ℝ) • X) = g * g.transpose := by
  set P := g * g.transpose with hP
  have dP : P.det = 1 := by rw [hP, det_mul, det_transpose, hg, one_mul]
  have sym : P 1 0 = P 0 1 := by
    simp [hP, mul_apply, Fin.sum_univ_two]; ring
  have p0 : 0 ≤ P 0 0 := by
    simp [hP, mul_apply, Fin.sum_univ_two]; nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have s0 : 0 ≤ P 1 1 := by
    simp [hP, mul_apply, Fin.sum_univ_two]; nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  rw [det_fin_two, sym] at dP
  set c := (P 0 0 + P 1 1)/2 with hc
  have c1 : 1 ≤ c := by
    have : 4 ≤ (P 0 0 + P 1 1)^2 := by nlinarith [sq_nonneg (P 0 0 - P 1 1), sq_nonneg (P 0 1)]
    have : 2 ≤ P 0 0 + P 1 1 := by nlinarith
    rw [hc]; linarith
  set t := Real.arsinh (Real.sqrt (c^2-1)) with ht
  have st : Real.sinh t ^2 = c^2 - 1 := by
    rw [ht, Real.sinh_arsinh, Real.sq_sqrt (by nlinarith)]
  have ct : Real.cosh t = c := by
    rw [ht, Real.cosh_arsinh, Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]
  have disc : (P 0 0 - P 1 1)^2/4 + P 0 1^2 = Real.sinh t^2 := by
    rw [st, hc]; linear_combination -dP
  by_cases hz : Real.sinh t = 0
  · rw [hz] at disc st
    have q : P 0 1 = 0 := by
      have : P 0 1 ^2 = 0 := by nlinarith [sq_nonneg (P 0 0 - P 1 1), sq_nonneg (P 0 1)]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have d : P 0 0 = P 1 1 := by
      have : (P 0 0 - P 1 1) ^2 = 0 := by nlinarith [sq_nonneg (P 0 0 - P 1 1), sq_nonneg (P 0 1)]
      have := pow_eq_zero_iff two_ne_zero |>.mp this
      linarith
    have c2 : c = 1 := by nlinarith
    have a1 : P 0 0 = 1 := by rw [hc, ← d] at c2; linarith
    refine ⟨0, zero_mem _, ?_⟩
    rw [smul_zero, exp0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, ← d, q, sym]
  · have tz : t ≠ 0 := fun h => hz (by rw [h, Real.sinh_zero])
    set k := t / (2 * Real.sinh t) with hk
    set X : Matrix (Fin 2) (Fin 2) ℝ := k • (P - c • 1) with hX
    have mem : X ∈ sym0 := by
      constructor
      · rw [hX, trace_smul, trace_sub, trace_smul, trace_one, trace_fin_two]
        simp [hc]; try (right; ring)
      · rw [hX, transpose_smul, transpose_sub, transpose_smul, transpose_one, hP, transpose_mul, transpose_transpose]
    refine ⟨X, mem, ?_⟩
    have x00 : X 0 0 = k * ((P 0 0 - P 1 1)/2) := by
      simp [hX, hc]; left; ring
    have x01 : X 0 1 = k * P 0 1 := by simp [hX]
    have rr : (t/2)^2 = X 0 0 ^2 + X 0 1 ^2 := by
      have : k * Real.sinh t = t/2 := by rw [hk]; field_simp
      rw [x00, x01, ← this]; linear_combination -(k^2) * disc
    have sq : ((2:ℝ) • X) * ((2:ℝ) • X) = (t^2) • 1 := by
      rw [smul_mul_smul_comm, sq2 X mem _ rr, smul_smul]
      congr 1; ring
    rw [form _ t sq, if_neg tz, ct, hX, smul_smul, smul_smul]
    have : Real.sinh t / t * 2 * k = 1 := by rw [hk]; field_simp
    rw [this, one_smul]; abel

lemma surj (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : isSL 2 g) : ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ), X ∈ sym0 ∧ so2Sub h ∧ g = expM X * h := by
  obtain ⟨X, hX, e⟩ := root g hg
  have n : -X ∈ sym0 := neg_mem hX
  have inv : expM X * expM (-X) = 1 := by
    have := neg_mul_exp (-X); rwa [neg_neg] at this
  refine ⟨X, expM (-X) * g, hX, ⟨?_, ?_⟩, ?_⟩
  · apply mul_eq_one_comm.mp
    rw [transpose_mul, tr, n.2, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← e, dbl,
      Matrix.mul_assoc (expM X), inv, Matrix.mul_one, neg_mul_exp]
  · rw [det_mul, detsl _ n, one_mul]; exact hg
  · rw [← Matrix.mul_assoc, inv, Matrix.one_mul]

lemma nonsurj : ∃ g : Matrix (Fin 2) (Fin 2) ℝ, isSL 2 g ∧ ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X ∈ sl2R → expM X ≠ g := by
  refine ⟨!![-2, 0; 0, -(1/2)], ?_, ?_⟩
  · unfold isSL; rw [det_fin_two]; norm_num
  intro X _ h
  set Y := expM ((1/2:ℝ) • X) with hY
  have e : Y * Y = !![-2, 0; 0, -(1/2)] := by
    rw [hY, ← dbl, smul_smul]; norm_num; exact h
  have d : Y.det * Y.det = 1 := by
    rw [← det_mul, e, det_fin_two]; norm_num
  have t := congrArg Matrix.trace e
  rw [trace_fin_two, trace_fin_two] at t
  simp [mul_apply, Fin.sum_univ_two] at t
  rw [det_fin_two] at d
  have : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 ≤ 1 := by
    nlinarith [sq_nonneg (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 - 1)]
  nlinarith [sq_nonneg (Y 0 0 + Y 1 1)]

lemma hJ2 : J2 = !![0,-1;1,0] := rfl
lemma hLx : Lx = !![0,0,0;0,0,-1;0,1,0] := rfl

end OMA_H_S

open OMA.S_mo_309548 Matrix OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_309548.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, formula, inj, surj, ?_, nonsurj, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    have := h1.2.symm.trans h2.2
    have h : (2:ℝ) • x = 0 := by
      rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel x
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  · apply le_antisymm
    · exact sup_le (fun x h => h.1) (fun x h => h.1)
    intro x hx
    change x.trace = 0 at hx
    rw [Submodule.mem_sup]
    refine ⟨(1/2:ℝ) • (x - x.transpose), ⟨?_, ?_⟩, (1/2:ℝ) • (x + x.transpose), ⟨?_, ?_⟩, ?_⟩
    · rw [trace_smul, trace_sub, trace_transpose, sub_self, smul_zero]
    · rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
    · rw [trace_smul, trace_add, trace_transpose, hx, add_zero, smul_zero]
    · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
    · module
  · intro g X hg hX
    constructor
    · rw [trace_mul_cycle, hg.1, Matrix.one_mul]; exact hX.1
    · rw [transpose_mul, transpose_mul, transpose_transpose, hX.2, Matrix.mul_assoc]
  · exact fun X hX => detsl X hX
  · have hJ : J2 * J2 * J2 = -J2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hJ2, mul_apply, Fin.sum_univ_two]
    refine ⟨(2 * Real.pi) • J2, 0, ?_, zero_mem _, ?_, ?_⟩
    · change ((2 * Real.pi) • J2).trace = 0
      simp [hJ2, trace_fin_two]
    · intro h
      have := congrFun (congrFun h 1) 0
      simp [hJ2, Real.pi_ne_zero] at this
    · rw [rot J2 hJ, exp0]
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    have s : ∀ i j, x j i = - x i j := fun i j => by
      have := congrFun (congrFun h1.1 i) j; simpa using this
    ext i j
    have a := h1.2.1
    have b := h1.2.2
    have c := h2.2
    fin_cases i <;> fin_cases j <;> simp <;>
      linarith [s 0 0, s 1 1, s 2 2, s 0 1, s 0 2, s 1 2]
  · apply le_antisymm
    · exact sup_le (fun x h => h.1) (fun x h => h.1)
    intro x hx
    change x.transpose = -x at hx
    have s : ∀ i j, x j i = - x i j := fun i j => by
      have := congrFun (congrFun hx i) j; simpa using this
    rw [Submodule.mem_sup]
    have d0 : x 0 0 = 0 := by linarith [s 0 0]
    have d1 : x 1 1 = 0 := by linarith [s 1 1]
    set y : Matrix (Fin 3) (Fin 3) ℝ := !![0, x 0 1, 0; -(x 0 1), 0, 0; 0,0,0] with hy
    have ys : y.transpose = -y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hy]
    refine ⟨y, ⟨ys, by simp [hy], by simp [hy]⟩, x - y, ⟨?_, by simp [hy]⟩, by abel⟩
    rw [transpose_sub, hx, ys]; abel
  · intro g X hg hX
    obtain ⟨_, _, a, b, _, _⟩ := hg
    have s : ∀ i j, X j i = - X i j := fun i j => by
      have := congrFun (congrFun hX.1 i) j; simpa using this
    constructor
    · rw [transpose_mul, transpose_mul, transpose_transpose, hX.1, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · have d0 : X 0 0 = 0 := by linarith [s 0 0]
      have d1 : X 1 1 = 0 := by linarith [s 1 1]
      have x10 : X 1 0 = 0 := by rw [s 0 1, hX.2, neg_zero]
      simp [mul_apply, Fin.sum_univ_three, a, b, d0, d1, x10, hX.2]
  · intro X hX
    have o : (expM X).transpose * expM X = 1 := by
      rw [tr, hX.1, neg_mul_exp]
    refine ⟨o, ?_⟩
    have d2 := congrArg Matrix.det o
    rw [det_mul, det_transpose, det_one] at d2
    have pos : 0 ≤ (expM X).det := by
      have : expM X = expM ((1/2:ℝ) • X) * expM ((1/2:ℝ) • X) := by
        rw [← dbl, smul_smul]; norm_num
      rw [this, det_mul]; exact mul_self_nonneg _
    nlinarith
  · have hL : Lx * Lx * Lx = -Lx := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hLx, mul_apply, Fin.sum_univ_three]
    refine ⟨0, (2 * Real.pi) • Lx, zero_mem _, ⟨?_, ?_⟩, ?_, 1, ?_, ?_⟩
    · rw [transpose_smul, ← smul_neg]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [hLx]
    · simp [hLx]
    · intro h
      have := congrFun (congrFun h 2) 1
      simp [hLx] at this
      try (exact Real.pi_ne_zero (by linarith))
    · exact ⟨⟨by simp, by simp⟩, by simp, by simp, by simp, by simp, by simp⟩
    · rw [rot Lx hL, exp0, Matrix.mul_one]
