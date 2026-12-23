import OMAStatements.S_mo_232572
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
Take X = ℓ⁴₃ modulo the constant vectors and A = B(X). The matrix
conditions hold for this concrete SQ₄ operator space. Every isometric
representation of B(X) on a Banach space Y embeds X isometrically in Y,
by rank-one operators, even if the representation is degenerate. In L⁴ a
six-term identity follows by integrating a scalar polynomial. Three
coordinate differences in X violate it.
-/

open MeasureTheory Filter OMA.S_mo_232572
open scoped ENNReal

namespace OMA.P_mo_232572
noncomputable section

local instance factFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem fourth_scalar (z : ℂ) : ‖z‖ ^ 4 = (z.re * z.re + z.im * z.im) ^ 2 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  ring

private theorem scalar_four (x y : ℂ) :
    ‖x - y‖ ^ 4 + ‖x + x + y‖ ^ 4 + ‖x + (y + y)‖ ^ 4 =
      9 * (‖x‖ ^ 4 + ‖y‖ ^ 4 + ‖x + y‖ ^ 4) := by
  simp only [fourth_scalar, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem fourth (x : Lp ℂ 4 μ) :
    ‖x‖ ^ 4 = ∫ s, ‖x s‖ ^ 4 ∂μ := by
  have hm := Lp.aestronglyMeasurable x
  rw [Lp.norm_def, toReal_eLpNorm hm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num]
  simp only [Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (by decide)

private theorem fourth_int (x : Lp ℂ 4 μ) : Integrable (fun s => ‖x s‖ ^ 4) μ := by
  have h : MemLp ⇑x (↑(4 : ℕ)) μ := by simpa using Lp.memLp x
  exact h.integrable_norm_pow (by decide)

private theorem lp_four (x y : Lp ℂ 4 μ) :
    ‖x - y‖ ^ 4 + ‖x + x + y‖ ^ 4 + ‖x + (y + y)‖ ^ 4 =
      9 * (‖x‖ ^ 4 + ‖y‖ ^ 4 + ‖x + y‖ ^ 4) := by
  simp only [fourth]
  rw [← integral_add (fourth_int (x-y)) (fourth_int (x+x+y)),
    ← integral_add ((fourth_int (x-y)).fun_add (fourth_int (x+x+y))) (fourth_int (x+(y+y))),
    ← integral_add (fourth_int x) (fourth_int y),
    ← integral_add ((fourth_int x).fun_add (fourth_int y)) (fourth_int (x+y)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x y, Lp.coeFn_add x x, Lp.coeFn_add (x+x) y,
    Lp.coeFn_add x (y+y), Lp.coeFn_add y y, Lp.coeFn_add x y] with s h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.add_apply, Pi.sub_apply]
  exact scalar_four _ _

private abbrev E := PiLp 4 (fun _ : Fin 3 => ℂ)

private theorem coord_four (x : E) : ‖x‖ ^ 4 = ∑ i, ‖x i‖ ^ 4 := by
  rw [PiLp.norm_eq_of_nat 4 (by norm_num), one_div]
  exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => by positivity) (by decide)

private theorem discrete : Nonempty (E →ₗᵢ[ℂ] Lp ℂ 4 (Measure.count : Measure (Fin 3))) := by
  have hm (x : E) : MemLp (fun i => x i) 4 Measure.count :=
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable ‖x‖
      (Eventually.of_forall (PiLp.norm_apply_le x))
  refine ⟨{ toFun := fun x => (hm x).toLp _
            map_add' := fun x y => (hm x).toLp_add (hm y)
            map_smul' := fun c x => MemLp.toLp_const_smul c (hm x)
            norm_map' := ?_ }⟩
  intro x
  have eq : ‖(hm x).toLp _‖ ^ 4 = ‖x‖ ^ 4 := by
    rw [fourth, coord_four, ← integral_count]
    apply integral_congr_ae
    filter_upwards [(hm x).coeFn_toLp] with i hi
    rw [hi]
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) eq.le)
    (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) eq.ge)

private def vec (a b c : ℂ) : E := WithLp.toLp 4 ![a, b, c]
private def d : E := vec 1 1 1
private def u : E := vec 1 (-1) 0
private def v : E := vec 0 1 (-1)
private def S := Submodule.span ℂ ({d} : Set E)
local instance closedS : IsClosed (S : Set E) := S.closed_of_finiteDimensional
private abbrev X := E ⧸ S

private theorem low (a : E) (h : ∀ t : ℂ, 2 ≤ ‖a + t • d‖ ^ 4) :
    2 ≤ ‖S.mkQ a‖ ^ 4 := by
  let r := (2 : ℝ) ^ ((↑(4 : ℕ) : ℝ)⁻¹)
  have hr : r ^ 4 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hle : r ≤ ‖S.mkQ a‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, hm, ht⟩ := Submodule.Quotient.norm_mk_lt (S.mkQ a) hε
    obtain ⟨t, ht'⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq S).mp hm)
    have he : m = a + t • d := by rw [ht', add_sub_cancel]
    refine le_trans ?_ ht.le
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (norm_nonneg _)
    rw [hr, he]
    exact h t
  exact hr.ge.trans (pow_le_pow_left₀ (by unfold r; positivity) hle 4)

private theorem high (a : E) (t : ℂ) (h : ‖a + t • d‖ ^ 4 < 18) :
    ‖S.mkQ a‖ ^ 4 < 18 := by
  have he : S.mkQ a = S.mkQ (a + t • d) := by
    apply (Submodule.Quotient.eq S).mpr
    exact Submodule.mem_span_singleton.mpr ⟨-t, by rw [neg_smul, ← sub_sub, sub_self, zero_sub]⟩
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Submodule.Quotient.norm_mk_le S _) 4).trans_lt h

private theorem two_terms (t : ℂ) :
    2 ≤ ‖1 + t‖ ^ 4 + ‖-1 + t‖ ^ 4 := by
  have he : ‖1 + t‖ ^ 4 + ‖-1 + t‖ ^ 4 =
      2 + 2 * (t.re ^ 2 + t.im ^ 2)^2 + 12 * t.re^2 + 4 * t.im^2 := by
    simp only [fourth_scalar, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]
    ring
  rw [he]
  linarith [sq_nonneg (t.re ^ 2 + t.im ^ 2), sq_nonneg t.re, sq_nonneg t.im]

private theorem low_u : 2 ≤ ‖S.mkQ u‖ ^ 4 := by
  apply low
  intro t
  rw [coord_four, Fin.sum_univ_three]
  simp [u, d, vec]
  linarith [two_terms t, show 0 ≤ ‖t‖ ^ 4 from by positivity]

private theorem low_v : 2 ≤ ‖S.mkQ v‖ ^ 4 := by
  apply low
  intro t
  rw [coord_four, Fin.sum_univ_three]
  simp [v, d, vec]
  linarith [two_terms t, show 0 ≤ ‖t‖ ^ 4 from by positivity]

private theorem low_uv : 2 ≤ ‖S.mkQ (u+v)‖ ^ 4 := by
  apply low
  intro t
  rw [coord_four, Fin.sum_univ_three]
  simp [u, v, d, vec]
  linarith [two_terms t, show 0 ≤ ‖t‖ ^ 4 from by positivity]

private theorem high_three : ‖S.mkQ (u-v)‖ ^ 4 < 18 ∧
    ‖S.mkQ (u+u+v)‖ ^ 4 < 18 ∧ ‖S.mkQ (u+(v+v))‖ ^ 4 < 18 := by
  have h₂ (a b c : ℂ) : ![a, b, c] (2 : Fin 3) = c := rfl
  refine ⟨high _ (1/4) ?_, high _ (-1/4) ?_, high _ (1/4) ?_⟩
  all_goals
    rw [coord_four, Fin.sum_univ_three]
    simp only [fourth_scalar]
    norm_num [vec, u, v, d, h₂, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem noEmbedding (I : X →ₗᵢ[ℂ] Lp ℂ 4 μ) : False := by
  have hi := lp_four (I (S.mkQ u)) (I (S.mkQ v))
  simp only [← map_sub, ← map_add, LinearIsometry.norm_map] at hi
  obtain ⟨h₁, h₂, h₃⟩ := high_three
  linarith [low_u, low_v, low_uv]

section Matrices
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
variable {n : ℕ}

private def act (M : Matrix (Fin n) (Fin n) (Ops Y)) : Block 4 n Y →ₗ[ℂ] Block 4 n Y where
  toFun x := WithLp.toLp 4 fun i => ∑ k, M i k (x k)
  map_add' x y := by
    ext i
    simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [map_smul, Finset.smul_sum]

private def amp : Matrix (Fin n) (Fin n) (Ops Y) →ₗ[ℂ] Ops (Block 4 n Y) where
  toFun M := (act M).toContinuousLinearMap
  map_add' M N := by
    ext x i
    change (∑ k, (M + N) i k (x k)) = (∑ k, M i k (x k)) + (∑ k, N i k (x k))
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext x i
    change (∑ k, (c • M) i k (x k)) = c • ∑ k, M i k (x k)
    simp [Finset.smul_sum]

private theorem amp_apply (M : Matrix (Fin n) (Fin n) (Ops Y)) (x : Block 4 n Y) (i : Fin n) :
    amp M x i = ∑ k, M i k (x k) := rfl

private theorem amp_mul (M N : Matrix (Fin n) (Fin n) (Ops Y)) :
    amp (M * N) = amp M * amp N := by
  ext x i
  simp only [amp_apply, Matrix.mul_apply, sum_apply,
    mul_apply_eq_comp, map_sum]
  exact Finset.sum_comm

private theorem matrices (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y] : matrixTest 4 (LinearIsometry.id (R := ℂ) (E := Ops Y)) := by
  intro n _
  refine ⟨amp, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro M N h
    ext i j y
    have h' := congrArg (fun a : Ops (Block 4 n Y) => a (PiLp.single 4 j y) i) h
    simpa [amp_apply, PiLp.single_apply, apply_ite] using h'
  · exact (LinearMap.range (amp (n := n) (Y := Y))).closed_of_finiteDimensional
  · intro M N
    rw [amp_mul]
    exact norm_mul_le _ _

end Matrices

/-- Evaluation on a vector in the range of a minimal idempotent recovers
an isometric copy of the original space. -/
private theorem recover {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (a : Y) (ha : a ≠ 0)
    (ρ : Ops Y →ₗᵢ[ℂ] Ops Z) (hmul : ∀ A B, ρ (A * B) = ρ A * ρ B) :
    Nonempty (Y →ₗᵢ[ℂ] Z) := by
  let e := (↑‖a‖ : ℂ)⁻¹ • a
  have he : ‖e‖ = 1 := norm_smul_inv_norm ha
  obtain ⟨f, hf, hfe⟩ := exists_dual_vector ℂ e (by rw [he]; exact one_ne_zero)
  rw [he, RCLike.ofReal_one] at hfe
  let P : Ops Y := f.smulRight e
  have hP : ‖P‖ = 1 := by
    rw [show P = f.smulRight e from rfl, ContinuousLinearMap.norm_smulRight_apply, hf, he, one_mul]
  have hid : P * P = P := by
    ext x
    simp [P, mul_apply_eq_comp, hfe]
  obtain ⟨z, hz⟩ : ∃ z : Z, ρ P z ≠ 0 := by
    by_contra! h
    have heq : ρ P = 0 := by ext x; exact h x
    have hf' : ‖ρ P‖ = 1 := (ρ.norm_map _).trans hP
    simp [heq] at hf'
  let w := (↑‖ρ P z‖ : ℂ)⁻¹ • ρ P z
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hz
  have hfix : ρ P w = w := by
    unfold w
    rw [map_smul, ← mul_apply_eq_comp, ← hmul, hid]
  let T : Y →ₗ[ℂ] Z := ((ContinuousLinearMap.apply ℂ Z w).toLinearMap.comp ρ.toLinearMap).comp
    (ContinuousLinearMap.smulRightL ℂ Y Y f).toLinearMap
  refine ⟨{ toLinearMap := T, norm_map' := ?_ }⟩
  intro x
  change ‖ρ (f.smulRight x) w‖ = ‖x‖
  apply le_antisymm
  · refine ((ρ (f.smulRight x)).le_opNorm w).trans ?_
    rw [ρ.norm_map, ContinuousLinearMap.norm_smulRight_apply, hf, hw, one_mul, mul_one]
  · obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ x
    have hprod : g.smulRight e * f.smulRight x = (↑‖x‖ : ℂ) • P := by
      ext u
      change g (f u • x) • e = (↑‖x‖ : ℂ) • (f u • e)
      rw [map_smul g, hgx, smul_eq_mul, mul_comm, mul_smul]
      rfl
    have hbound : ‖ρ (g.smulRight e)‖ ≤ 1 := by
      rw [ρ.norm_map, ContinuousLinearMap.norm_smulRight_apply, he, mul_one]
      exact hg
    have h := ((ρ (g.smulRight e)).le_opNorm (ρ (f.smulRight x) w)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hbound)
    rw [← mul_apply_eq_comp, ← hmul, hprod, map_smul ρ, smul_apply,
      hfix, norm_smul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h


end
end OMA.P_mo_232572

open OMA.P_mo_232572

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232572.main) := by
  intro h
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := factFour
  let : IsClosed (S : Set E) := closedS
  specialize h 4 (by norm_num)
  have hu : S.mkQ u ≠ 0 := by
    intro hz
    have h₁ := low_u
    norm_num [hz] at h₁
  let : Nontrivial X := ⟨⟨S.mkQ u, 0, hu⟩⟩
  have hX : subquotient 4 X :=
    ⟨Fin 3, inferInstance, Measure.count, E, inferInstance, inferInstance, inferInstance,
      discrete, S, closedS, ⟨LinearIsometry.id⟩⟩
  have hunit : approxUnit (Ops X) := by
    intro s ε hε
    exact ⟨1, (norm_one : ‖(1 : Ops X)‖ = 1).le, by simp [hε]⟩
  obtain ⟨α, inst, ν, ρ, hρ⟩ := h (Ops X) hunit X hX LinearIsometry.id (matrices X)
  obtain ⟨I⟩ := recover _ hu ρ hρ
  exact noEmbedding I
