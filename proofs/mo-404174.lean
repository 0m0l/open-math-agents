import OMAStatements.S_mo_404174

open OMA.S_mo_404174 Matrix Complex
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def e : M := !![I, 0; 0, -I]
private def f : M := !![0, 1; -1, 0]
private def h : M := !![0, I; I, 0]
private noncomputable def g : M := !![(1+I)/2, (1+I)/2; (-1+I)/2, (1-I)/2]

private theorem es : IsSu2 e := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [e, conjTranspose_apply]
  · simp [e, Matrix.trace, Fin.sum_univ_two]
private theorem fs : IsSu2 f := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [f, conjTranspose_apply]
  · simp [f, Matrix.trace, Fin.sum_univ_two]
private theorem hs : IsSu2 h := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h, conjTranspose_apply]
  · simp [h, Matrix.trace, Fin.sum_univ_two]

private theorem e_mem : e ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply]
  · simp [e, Matrix.det_fin_two]

private theorem gm : g ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [g, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
        Matrix.one_apply, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · apply Complex.ext <;>
    norm_num [g, Matrix.det_fin_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem ee : e * e * star e = e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply]
private theorem ef : e * f * star e = -f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, f, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply]
private theorem eh : e * h * star e = -h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, h, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply]

private theorem ge : g * e * star g = f := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [g, e, f, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
private theorem gf : g * f * star g = h := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [g, f, h, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
private theorem gh : g * h * star g = e := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [g, h, e, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private def a (X : M) := (X 0 0).im
private def b (X : M) := (X 0 1).re
private def d (X : M) := (X 0 1).im

private theorem decomp (X : M) (s : IsSu2 X) : X = a X • e + b X • f + d X • h := by
  have p := congrArg (fun A : M => (A 0 0).re) s.1
  have q := congrArg (fun A : M => (A 0 1).re) s.1
  have r := congrArg (fun A : M => (A 0 1).im) s.1
  have t := congrArg Complex.re s.2
  have u := congrArg Complex.im s.2
  simp [conjTranspose_apply, Matrix.trace, Fin.sum_univ_two] at p q r t u
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [a,b,d,e,f,h,Complex.smul_re,Complex.smul_im] <;> linarith

private noncomputable def T : LinearMap.BilinForm ℝ M :=
  LinearMap.mk₂' ℝ ℝ (fun X Y => -(X*Y).trace.re)
    (by intros; simp [Matrix.add_mul, Matrix.trace_add]; ring)
    (by intros; simp [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re] <;> ring)
    (by intros; simp [Matrix.mul_add, Matrix.trace_add]; ring)
    (by intros; simp [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re] <;> ring)

private theorem tv (X Y : M) (sx : IsSu2 X) (sy : IsSu2 Y) :
    T X Y = 2 * (a X * a Y + b X * b Y + d X * d Y) := by
  change -(X*Y).trace.re = _
  conv_lhs => rw [decomp X sx, decomp Y sy]
  simp [e,f,h,Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
    Complex.mul_re, Complex.mul_im, Complex.smul_re, Complex.smul_im]
  ring

private noncomputable def W : LinearMap.BilinForm ℝ M :=
  LinearMap.mk₂' ℝ ℝ (fun X Y => 2*a X*a Y + b X*b Y + d X*d Y)
    (by intros; simp [a,b,d]; ring)
    (by intros; simp [a,b,d,Complex.smul_re,Complex.smul_im]; ring)
    (by intros; simp [a,b,d]; ring)
    (by intros; simp [a,b,d,Complex.smul_re,Complex.smul_im]; ring)

private theorem nz (X : M) (sx : IsSu2 X) (nx : X ≠ 0) :
    a X ≠ 0 ∨ b X ≠ 0 ∨ d X ≠ 0 := by
  by_contra! k
  apply nx
  rw [decomp X sx, k.1, k.2.1, k.2.2]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_404174.main := by
  refine ⟨⟨W, ⟨?_, ?_⟩, ?_⟩, ⟨T, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro X Y
    change 2*a X*a Y + b X*b Y + d X*d Y = 2*a Y*a X + b Y*b X + d Y*d X
    ring
  · intro X sx nx
    change 0 < 2*a X*a X + b X*b X + d X*d X
    rcases nz X sx nx with k | k | k <;> nlinarith [sq_nonneg (a X), sq_nonneg (b X),
      sq_nonneg (d X), sq_pos_of_ne_zero k]
  · intro inv
    have p := inv g gm e e es es
    rw [ge] at p
    change 2*a f*a f + b f*b f + d f*d f = 2*a e*a e + b e*b e + d e*d e at p
    norm_num [a,b,d,e,f] at p
  · intro X Y
    change -(X*Y).trace.re = -(Y*X).trace.re
    rw [Matrix.trace_mul_comm X Y]
  · intro X sx nx
    rw [tv X X sx sx]
    rcases nz X sx nx with k | k | k <;> nlinarith [sq_nonneg (a X), sq_nonneg (b X),
      sq_nonneg (d X), sq_pos_of_ne_zero k]
  · intro U hu X Y sx sy
    have u := mem_specialUnitaryGroup_iff.mp hu
    have p := mem_unitaryGroup_iff.mp u.1
    have q := mem_unitaryGroup_iff'.mp u.1
    change -((U*X*star U)*(U*Y*star U)).trace.re = -(X*Y).trace.re
    congr 2
    calc
      ((U*X*star U)*(U*Y*star U)).trace = (U*X*(star U*U)*Y*star U).trace := by simp only [Matrix.mul_assoc]
      _ = (U*(X*Y)*star U).trace := by rw [q]; simp [Matrix.mul_assoc]
      _ = (X*Y).trace := by rw [Matrix.trace_mul_comm (U * (X * Y)) (star U), ← Matrix.mul_assoc, q, one_mul]
  · intro B bi inv
    have p := inv e e_mem e f es fs
    rw [ee, ef] at p
    have q := inv e e_mem e h es hs
    rw [ee, eh] at q
    have r := inv g gm e f es fs
    rw [ge, gf] at r
    have s := inv g gm e e es es
    rw [ge] at s
    have t := inv g gm f f fs fs
    rw [gf] at t
    have p0 : B e f = 0 := by simp at p; linarith
    have q0 : B e h = 0 := by simp at q; linarith
    have r0 : B f h = 0 := r.trans p0
    have en : e ≠ 0 := by
      intro k
      have z := congrArg (fun A : M => (A 0 0).im) k
      norm_num [e] at z
    refine ⟨B e e / 2, by linarith [bi.2 e es en], ?_⟩
    intro X Y sx sy
    have v := tv X Y sx sy
    change -(X*Y).trace.re = _ at v
    rw [v]
    conv_lhs => rw [decomp X sx, decomp Y sy]
    simp [p0,q0,r0, ← bi.1 e f, ← bi.1 e h, ← bi.1 f h, ← s, ← t]
    <;> ring
