import OMAReductions.R_mo_328145_R1

/-!
# `mo-328145.R1.H1`: upper unitriangular `2 × 2` matrices

Own argument. Write `g = [[1, b], [0, 1]]`, `h = [[1, c], [0, 1]]`.
* If `b ≠ 0`, the Springer fiber of `g` is the single point `B`: if `x⁻¹ g x = y` is upper
  triangular then `g x = x y`; the `(1,0)` entry gives `x₁₀ = x₁₀ y₀₀` and the `(0,0)` entry gives
  `x₀₀ + b x₁₀ = x₀₀ y₀₀`, so `x₁₀ ≠ 0` would force `y₀₀ = 1` and then `b x₁₀ = 0`. Hence `x₁₀ = 0`,
  i.e. `x ∈ B` and `x B = B`.
* If `b = 0`, then `g = 1` and its Springer fiber is the whole flag variety, which contains the two
  distinct points `B` and `w B` (`w` the swap matrix).
So a homeomorphism (a bijection) forces `b = 0 ↔ c = 0`. Both zero: `g = h = 1`. Both nonzero:
`diag(b, c) · h = g · diag(b, c)`, so `h` and `g` are conjugate.

Reduction `reductions/mo-328145.R1.lean` by @bigdegenenergy (PR #302151).
-/

namespace OMA.W48_mo328145_R1_H1

open Matrix OMA.S_mo_328145

abbrev G2 := GeneralLinearGroup (Fin 2) ℂ

theorem mem_upperB (x : G2) : x ∈ upperB 2 ↔ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  constructor
  · intro hx
    have hx' : BlockTriangular (x : Matrix (Fin 2) (Fin 2) ℂ) id := hx
    exact @hx' 1 0 (by decide)
  · intro hx
    show BlockTriangular (x : Matrix (Fin 2) (Fin 2) ℂ) id
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hx

/-- For `b ≠ 0`, a flag fixed by `[[1, b], [0, 1]]` is the standard flag. -/
theorem fiber_reg (g : G2) (b : ℂ) (hb : b ≠ 0)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, b; 0, 1])
    (x : G2) (hx : x⁻¹ * g * x ∈ upperB 2) : x ∈ upperB 2 := by
  rw [mem_upperB]
  have hy : ((x⁻¹ * g * x : G2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := (mem_upperB _).mp hx
  have hxy : g * x = x * (x⁻¹ * g * x) := by group
  have hM : (g : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ) =
      (x : Matrix (Fin 2) (Fin 2) ℂ) * ((x⁻¹ * g * x : G2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have := congrArg (fun u : G2 => (u : Matrix (Fin 2) (Fin 2) ℂ)) hxy
    simpa only [Units.val_mul] using this
  set y : Matrix (Fin 2) (Fin 2) ℂ := ((x⁻¹ * g * x : G2) : Matrix (Fin 2) (Fin 2) ℂ) with hy_def
  have e10 := congrFun (congrFun hM 1) 0
  have e00 := congrFun (congrFun hM 0) 0
  rw [hg] at e10 e00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const, hy] at e10 e00
  by_contra h10
  have hA : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (y 0 0 - 1) = 0 := by
    first
    | linear_combination e10
    | linear_combination -e10
  have hy00 : y 0 0 = 1 := by
    rcases mul_eq_zero.mp hA with h | h
    · exact absurd h h10
    · linear_combination h
  rw [hy00] at e00
  have hB : b * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    first
    | linear_combination e00
    | linear_combination -e00
  rcases mul_eq_zero.mp hB with h | h
  · exact hb h
  · exact h10 h

theorem fiber_sub (g : G2) (b : ℂ) (hb : b ≠ 0)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, b; 0, 1]) :
    Subsingleton (SpringerFiber 2 g) := by
  have key : ∀ p ∈ SpringerFiber 2 g, p = ((1 : G2) : G2 ⧸ upperB 2) := by
    intro p hp
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have hx := fiber_reg g b hb hg x (hp x rfl)
    rw [QuotientGroup.eq]
    simpa using (upperB 2).inv_mem hx
  constructor
  intro p q
  exact Subtype.ext ((key p.1 p.2).trans (key q.1 q.2).symm)

theorem fiber_one_mem (h : G2) (hh : h = 1) (p : G2 ⧸ upperB 2) : p ∈ SpringerFiber 2 h := by
  intro x _
  rw [hh, mul_one, inv_mul_cancel]
  exact (upperB 2).one_mem

/-- The swap matrix. -/
def w : G2 :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

theorem one_ne_w : ((1 : G2) : G2 ⧸ upperB 2) ≠ (w : G2 ⧸ upperB 2) := by
  intro heq
  rw [QuotientGroup.eq, inv_one, one_mul, mem_upperB] at heq
  have : ((w : G2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := rfl
  rw [this] at heq
  exact one_ne_zero heq

/-- If `g = 1` and the fiber of `h` is a subsingleton, no homeomorphism exists. -/
theorem no_homeo (g h : G2) (g1 : g = 1) (hs : Subsingleton (SpringerFiber 2 h))
    (e : SpringerFiber 2 g ≃ SpringerFiber 2 h) : False := by
  have := e.injective (Subsingleton.elim (e ⟨_, fiber_one_mem g g1 ((1 : G2) : G2 ⧸ upperB 2)⟩)
    (e ⟨_, fiber_one_mem g g1 ((w : G2) : G2 ⧸ upperB 2)⟩))
  exact one_ne_w (congrArg Subtype.val this)

theorem eq_one (g : G2) (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 1]) : g = 1 :=
  Units.ext (by rw [Units.val_one, hg, Matrix.one_fin_two])

theorem main : OMA.R_mo_328145_R1.H1 := by
  intro g h hg hh ⟨e⟩
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 with hb_def
  set c := (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 with hc_def
  by_cases hb : b = 0 <;> by_cases hc : c = 0
  · have g1 : g = 1 := eq_one g (by rw [hg, hb])
    have h1 : h = 1 := eq_one h (by rw [hh, hc])
    rw [g1, h1]
  · exfalso
    exact no_homeo g h (eq_one g (by rw [hg, hb])) (fiber_sub h c hc hh) e.symm.toEquiv
  · exfalso
    exact no_homeo h g (eq_one h (by rw [hh, hc])) (fiber_sub g b hb hg) e.toEquiv
  · let d : G2 :=
      ⟨!![b, 0; 0, c], !![b⁻¹, 0; 0, c⁻¹],
        by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hb, hc],
        by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hb, hc]⟩
    refine isConj_iff.mpr ⟨d, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    simp only [Units.val_mul]
    show !![b, 0; 0, c] * (h : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * !![b, 0; 0, c]
    rw [hg, hh, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

end OMA.W48_mo328145_R1_H1

theorem OMA.solution : OMA.R_mo_328145_R1.H1 := OMA.W48_mo328145_R1_H1.main
