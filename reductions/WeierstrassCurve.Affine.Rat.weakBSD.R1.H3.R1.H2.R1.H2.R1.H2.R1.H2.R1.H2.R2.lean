import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
At a fixed level, residual modularity on finite coefficient windows suffices.
For each window, separate its rational coefficient vectors by rational linear
functionals. Clearing denominators makes a separating functional an integer
relation. Congruences at unbounded primes force every such relation to vanish
on the elliptic coefficients, so each window lifts exactly. Finite Fourier
determinacy then glues the lifts into a single weight-two cusp form.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @kasugano-haluka

open Matrix UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-- Residual modularity in weight two with a fixed level. The approximating form
and prime may vary with the window. Only the indicated coefficients must be integral. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∃ N : ℕ, 0 < N ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
    ∃ (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (b : ℕ → ℤ),
    ∀ n ≤ B, (qExpansion 1 f).coeff n = (b n : ℂ) ∧
      (b n : ZMod p) = (E.LFunction n : ZMod p)

/-- A characteristic-zero Sturm bound in qualitative form. At every positive level
a finite initial segment of the Fourier expansion determines a weight-two cusp form. -/
def H2 : Prop := ∀ N : ℕ, 0 < N → ∃ r : ℕ,
  ∀ f g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
    (∀ i : Fin r, (qExpansion 1 f).coeff (i : ℕ) = (qExpansion 1 g).coeff (i : ℕ)) → f = g

lemma eq_of_unbounded_congruences {x y : ℤ}
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ (x : ZMod p) = (y : ZMod p)) : x = y := by
  by_contra hne
  obtain ⟨p, hp, he⟩ := h (y - x).natAbs
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
  have hd' : p ∣ (y - x).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hd')

/-- Rational subspaces in finite coefficient windows are detected by reductions
of integral vectors modulo unbounded primes. -/
lemma mem_of_residual_windows {k : ℕ} (V : Submodule ℚ (Fin k → ℚ)) (a : Fin k → ℤ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ ∃ b : Fin k → ℤ,
      (fun i ↦ (b i : ℚ)) ∈ V ∧ ∀ i, (b i : ZMod p) = (a i : ZMod p)) :
    (fun i ↦ (a i : ℚ)) ∈ V := by
  classical
  by_contra ha
  obtain ⟨L, hLa, hker⟩ := Submodule.exists_le_ker_of_notMem ha
  let e := Pi.basisFun ℚ (Fin k)
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i ↦ L (e i))
  choose c hc using hD
  have hcoeff (i : Fin k) : (c i : ℚ) = ((D : ℤ) : ℚ) * L (e i) := by
    simpa only [Algebra.smul_def, eq_intCast] using hc i
  let S (x : Fin k → ℤ) : ℤ := ∑ i, x i * c i
  have heval (x : Fin k → ℤ) : (S x : ℚ) = ((D : ℤ) : ℚ) * L (fun i ↦ (x i : ℚ)) := by
    have hL : L (fun i ↦ (x i : ℚ)) = ∑ i, (x i : ℚ) * L (e i) := by
      simpa only [map_sum, map_smul, smul_eq_mul, e, Pi.basisFun_repr] using
        (congrArg L (e.sum_repr (fun i ↦ (x i : ℚ)))).symm
    dsimp only [S]
    push_cast
    rw [hL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff]; ring
  have hS : S a = 0 := by
    apply eq_of_unbounded_congruences
    intro B
    obtain ⟨p, hp, b, hb, hba⟩ := h B
    have hLb : L (fun i ↦ (b i : ℚ)) = 0 := hker hb
    have hb0 := heval b
    rw [hLb, mul_zero] at hb0
    have hSb : S b = 0 := by exact_mod_cast hb0
    refine ⟨p, hp, ?_⟩
    calc
      (S a : ZMod p) = (S b : ZMod p) := by
        dsimp only [S]
        push_cast
        simp_rw [hba]
      _ = ((0 : ℤ) : ZMod p) := by rw [hSb]
  have hd : ((D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp D.property
  have hz := heval a
  rw [hS, Int.cast_zero] at hz
  exact hLa ((mul_eq_zero.mp hz.symm).resolve_left hd)

private lemma period_one (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

/-- Intersect the complex space of coefficient windows with rational vectors
so that the separating linear functional has rational coefficients. -/
private lemma lift_window {N : ℕ} (a : ℕ → ℤ)
    (happrox : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      ∃ (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (b : ℕ → ℤ),
      ∀ n ≤ B, (qExpansion 1 f).coeff n = (b n : ℂ) ∧ (b n : ZMod p) = (a n : ZMod p))
    (k : ℕ) : ∃ f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
      ∀ i : Fin k, (qExpansion 1 f).coeff (i : ℕ) = (a i : ℂ) := by
  let T : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2 →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun f i ↦ (qExpansion 1 f).coeff (i : ℕ)
      map_add' := by
        intro f g
        funext i
        change (qExpansion 1 ((f : ℍ → ℂ) + (g : ℍ → ℂ))).coeff (i : ℕ) = _
        rw [ModularForm.qExpansion_add one_pos (period_one N) f g, map_add]
        rfl
      map_smul' := by
        intro z f
        funext i
        change (qExpansion 1 (z • (f : ℍ → ℂ))).coeff (i : ℕ) = z * _
        rw [ModularForm.qExpansion_smul one_pos (period_one N) z f, PowerSeries.coeff_smul]
        rfl }
  let Q : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℂ) :=
    LinearMap.pi (fun i ↦ (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj i))
  let V := (T.range.restrictScalars ℚ).comap Q
  have hv : (fun i : Fin k ↦ (a i : ℚ)) ∈ V := by
    apply mem_of_residual_windows V (fun i ↦ a i)
    intro B
    obtain ⟨p, hp, _, f, b, hb⟩ := happrox (max B k)
    have hi (i : Fin k) := hb i (i.isLt.le.trans (le_max_right B k))
    refine ⟨p, (le_max_left B k).trans_lt hp, fun i ↦ b i, ?_, fun i ↦ (hi i).2⟩
    change Q (fun i : Fin k ↦ (b i : ℚ)) ∈ T.range
    refine ⟨f, ?_⟩
    funext i
    change (qExpansion 1 f).coeff (i : ℕ) = ((b i : ℚ) : ℂ)
    simpa only [Rat.cast_intCast] using (hi i).1
  obtain ⟨f, hf⟩ : Q (fun i : Fin k ↦ (a i : ℚ)) ∈ T.range := hv
  refine ⟨f, fun i ↦ ?_⟩
  simpa only [T, Q, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Algebra.linearMap_apply, eq_ratCast,
    Rat.cast_intCast] using congrFun hf i

-- The determinant-one lift with these exact representatives is due to
-- @theopavlove in the first reduction of this step.
-- uses note #653465
private lemma cusp_matrix {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ∃ γ : SL(2, ℤ), γ 0 0 = (u.val.val : ℤ) ∧ γ 1 0 = (q : ℤ) ∧
      γ 1 1 = -(((-1 : (ZMod q)ˣ) * u⁻¹).val.val : ℤ) := by
  let a : ℤ := u.val.val
  let d : ℤ := -(((-1 : (ZMod q)ˣ) * u⁻¹).val.val : ℤ)
  have ha : (a : ZMod q) = u.val := by simp [a]
  have hd : (d : ZMod q) = (u⁻¹).val := by simp [d]
  have hdet : ((a * d - 1 : ℤ) : ZMod q) = 0 := by simp [ha, hd]
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hdet
  refine ⟨⟨!![a, b; (q : ℤ), d], ?_⟩, rfl, rfl, rfl⟩
  rw [Matrix.det_fin_two]
  change a * d - b * (q : ℤ) = 1
  linarith [mul_comm b (q : ℤ)]

private lemma kernel_of_cusp_form {N q : ℕ} [NeZero N] [NeZero q] (hNq : N ∣ q)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (a : ℕ → ℂ)
    (hcoeff : ∀ n, (qExpansion 1 f).coeff n = a n) (u : (ZMod q)ˣ) (t : ℝ) (ht : 0 < t) :
    additiveKernel_ex.choose a ((((-1 : (ZMod q)ˣ) * u⁻¹).val.val : ℝ) / q) t =
      reflectKernel_ex.choose ((q : ℝ) ^ 2)
        (additiveKernel_ex.choose a ((u.val.val : ℝ) / q)) t := by
  have hf : qSeries_ex.choose a = (f : ℍ → ℂ) := by
    funext z
    rw [qSeries_ex.choose_spec]
    simpa only [hcoeff] using (ModularForm.hasSum_qExpansion f one_pos (period_one N) z).tsum_eq
  obtain ⟨γ, hA, hC, hD⟩ := cusp_matrix u
  have hc : γ 1 0 ≠ 0 := by rw [hC]; exact_mod_cast NeZero.ne q
  have hγ : γ ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
    rw [hC]
    exact_mod_cast hNq
  have hinv : qSeries_ex.choose a ∣[(2 : ℤ)] γ = qSeries_ex.choose a := by
    rw [hf, ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem
      (SpecialLinearGroup.mapGL ℝ) hγ)
  have he := congrFun hinv (vertical_ex.choose (-((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)) t ht)
  rw [slash_vertical _ γ hc ht, qSeries_vertical, qSeries_vertical] at he
  simp only [hA, hC, hD, Int.cast_natCast, Int.cast_neg, neg_neg] at he
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [reflectKernel_apply (sq_pos_of_pos hq) _ ht]
  push_cast at he ⊢
  simpa only [mul_pow] using he.symm

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hmod hbound E _
  obtain ⟨N, hN, happrox⟩ := hmod E
  obtain ⟨r, hr⟩ := hbound N hN
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨f, hf⟩ := lift_window (fun n ↦ E.LFunction n) happrox r
  have hcoeff (n : ℕ) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
    let k := max r (n + 1)
    obtain ⟨g, hg⟩ := lift_window (fun j ↦ E.LFunction j) happrox k
    have he : f = g := hr f g fun i ↦
      (hf i).trans (hg ⟨i, i.isLt.trans_le (le_max_left r (n + 1))⟩).symm
    rw [he]
    exact hg ⟨n, (Nat.lt_succ_self n).trans_le (le_max_right r (n + 1))⟩
  refine ⟨N, hN, ?_⟩
  intro q _ hq
  dsimp only
  intro u t ht
  exact kernel_of_cusp_form hq f _ hcoeff u t ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
