import OMAStatements.S_mo_426431
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Topology OMA.S_mo_426431
open scoped FourierTransform Real

/-!
# Disproof of MathOverflow 426431

In dimension `n = 2`, let `(q_k)_{k ∈ ℕ}` enumerate a dense subset of `(0, 1)` and let
`χ₀ ∈ C_c^∞(ℝ)` be a smooth nonnegative bump equal to `1` on `[0, 1]` and supported in `(-1, 2)`.
Define the complementary smooth compactly supported profiles
`ψ_k(y) = χ₀(y) ∏_{m ≤ k} (y - q_m)²` and `φ_m(x) = χ₀(x) ∏_{k < m} (x - q_k)²`, so that
`φ_m(q_k) ψ_k(q_m) = 0` for all `k, m ∈ ℕ`. Choosing super-rapidly decaying positive weights
`c_k, d_m > 0`, the compactly supported distributions
`u(α) = ∑_k c_k ∫ ψ_k(y) α(q_k, y) dy` and `v(α) = ∑_m d_m ∫ φ_m(x) α(x, q_m) dx` have orthogonal
wavefront sets `WF(u) ⊆ ℝ² × (ℝ × {0})` and `WF(v) ⊆ ℝ² × ({0} × ℝ)`, satisfy `u v = 0` under
Hörmander's product via one-dimensional Fourier inversion, yet contain `(0, 1)²` in both `supp(u)`
and `supp(v)`, so `supp(u)ᶜ ∪ supp(v)ᶜ` is not dense in `ℝ²`.
-/

namespace OMA.P_mo_426431


/-- Explicit dense sequence in `(0, 1)`. -/
private noncomputable def denseSeq (k : ℕ) : ℝ :=
  let a := (Nat.unpair k).1
  let b := (Nat.unpair k).2
  if 0 < a ∧ a < b then (a : ℝ) / (b : ℝ) else 1 / 2

private lemma denseSeq_mem (k : ℕ) : denseSeq k ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [denseSeq]
  split_ifs with h
  · have ha : (0 : ℝ) < (Nat.unpair k).1 := Nat.cast_pos.mpr h.1
    have hab : ((Nat.unpair k).1 : ℝ) < (Nat.unpair k).2 := Nat.cast_lt.mpr h.2
    exact ⟨div_pos ha (ha.trans hab), (div_lt_one (ha.trans hab)).mpr hab⟩
  · constructor <;> norm_num

private lemma denseSeq_hits {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, denseSeq k ∈ Set.Ioo a b := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (b - a))
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < m := (div_pos one_pos hsub).trans hm
  have hstep : 1 < (b - a) * m := by rw [mul_comm]; exact (div_lt_iff₀ hsub).mp hm
  let r : ℕ := ⌊a * m⌋₊ + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have ham_nn : 0 ≤ a * m := mul_nonneg ha hm_pos.le
  have hr_gt : a * m < (r : ℝ) := by
    simpa [r] using Nat.lt_floor_add_one (a * m)
  have hr_lt : (r : ℝ) < b * m := by
    have hle : (⌊a * m⌋₊ : ℝ) ≤ a * m := Nat.floor_le ham_nn
    push_cast [r]; linarith
  have hrm : r < m := by
    have : (r : ℝ) < (m : ℝ) := hr_lt.trans_le (by nlinarith)
    exact_mod_cast this
  refine ⟨Nat.pair r m, ?_⟩
  simp only [denseSeq, Nat.unpair_pair, hr_pos, hrm, and_self, ↓reduceIte, Set.mem_Ioo]
  exact ⟨(lt_div_iff₀ hm_pos).mpr hr_gt, (div_lt_iff₀ hm_pos).mpr hr_lt⟩

/-- Smooth cutoff `χ₀ : ℝ → ℝ` with `0 ≤ χ₀`, `χ₀ = 1` on `[0, 1]`, and support in `[-1, 2]`. -/
private noncomputable def bumpDef : ContDiffBump (1 / 2 : ℝ) where
  rIn := 3 / 4
  rOut := 5 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def chi0 (t : ℝ) : ℝ := bumpDef t

private lemma chi0_contDiff : ContDiff ℝ (⊤ : ℕ∞) chi0 :=
  bumpDef.contDiff

private lemma chi0_nonneg (t : ℝ) : 0 ≤ chi0 t :=
  bumpDef.nonneg' t

private lemma chi0_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : chi0 t = 1 := by
  refine bumpDef.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  simp only [bumpDef]; constructor <;> linarith [ht.1, ht.2]

private lemma chi0_eq_zero_of_outside {t : ℝ} (ht : t ∉ Set.Ioo (-1 : ℝ) 2) : chi0 t = 0 := by
  have hnot : t ∉ Metric.ball (1 / 2 : ℝ) bumpDef.rOut := by
    intro hm
    refine ht ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm
    simp only [bumpDef] at hm
    exact ⟨by linarith, by linarith⟩
  rw [← Function.notMem_support]
  change t ∉ Function.support bumpDef
  rwa [bumpDef.support_eq]

private lemma chi0_hasCompactSupport : HasCompactSupport chi0 :=
  bumpDef.hasCompactSupport

/-- Complementary polynomial-modulated smooth profiles `ψ_k` and `φ_m` on `ℝ`. -/
private noncomputable def psi (k : ℕ) (y : ℝ) : ℝ :=
  chi0 y * ∏ m ∈ Finset.range (k + 1), (y - denseSeq m) ^ 2

private noncomputable def phi (m : ℕ) (x : ℝ) : ℝ :=
  chi0 x * ∏ k ∈ Finset.range m, (x - denseSeq k) ^ 2

private lemma phi_mul_psi_zero (k m : ℕ) : phi m (denseSeq k) * psi k (denseSeq m) = 0 := by
  by_cases hmk : m ≤ k
  · have h0 : psi k (denseSeq m) = 0 := by
      simp only [psi]
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) (by ring), mul_zero]
    rw [h0, mul_zero]
  · have h0 : phi m (denseSeq k) = 0 := by
      simp only [phi]
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hmk)) (by ring), mul_zero]
    rw [h0, zero_mul]

private lemma contDiff_profile (s : Finset ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => chi0 t * ∏ i ∈ s, (t - denseSeq i) ^ 2) :=
  chi0_contDiff.mul
    (contDiff_prod fun i _ => (contDiff_id.sub (contDiff_const (c := denseSeq i))).pow 2)

private lemma psi_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (psi k) := contDiff_profile _
private lemma phi_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phi m) := contDiff_profile _

private lemma psi_hasCompactSupport (k : ℕ) : HasCompactSupport (psi k) :=
  chi0_hasCompactSupport.mul_right

private lemma phi_hasCompactSupport (m : ℕ) : HasCompactSupport (phi m) :=
  chi0_hasCompactSupport.mul_right

private lemma psi_nonneg (k : ℕ) (y : ℝ) : 0 ≤ psi k y :=
  mul_nonneg (chi0_nonneg y) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

private lemma phi_nonneg (m : ℕ) (x : ℝ) : 0 ≤ phi m x :=
  mul_nonneg (chi0_nonneg x) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

private lemma psi_tsupport (k : ℕ) : tsupport (psi k) ⊆ Set.Icc (-1 : ℝ) 2 := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hnot
  have hnot' : t ∉ Set.Ioo (-1 : ℝ) 2 := fun h => hnot ⟨h.1.le, h.2.le⟩
  exact ht (by simp [psi, chi0_eq_zero_of_outside hnot'])

private lemma phi_tsupport (m : ℕ) : tsupport (phi m) ⊆ Set.Icc (-1 : ℝ) 2 := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hnot
  have hnot' : t ∉ Set.Ioo (-1 : ℝ) 2 := fun h => hnot ⟨h.1.le, h.2.le⟩
  exact ht (by simp [phi, chi0_eq_zero_of_outside hnot'])

private lemma tsupport_iteratedDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (g : ℝ → E), tsupport (iteratedDeriv m g) ⊆ tsupport g
  | 0, g => by simp
  | m + 1, g => by
    rw [iteratedDeriv_succ]
    have h1 : tsupport (deriv (iteratedDeriv m g)) ⊆ tsupport (iteratedDeriv m g) :=
      closure_minimal support_deriv_subset (isClosed_tsupport (iteratedDeriv m g))
    exact h1.trans (tsupport_iteratedDeriv_le m g)

private lemma contDiff_top_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
  contDiff_infty.mpr fun k =>
    ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp (hg.of_le (by exact_mod_cast le_top))).2.2

private lemma contDiff_top_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {g : ℝ → E}, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g)
  | 0, _, hg => by simpa using hg
  | m + 1, _, hg => by
    rw [iteratedDeriv_succ]
    exact contDiff_top_deriv (contDiff_top_iteratedDeriv m hg)

/-- Uniform `C^j` norm of a smooth compactly supported profile `f : ℝ → ℝ`. -/
private noncomputable def derivSup (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  sSup (Set.range fun t : ℝ => ‖iteratedDeriv j f t‖)

private lemma norm_iteratedDeriv_le_derivSup {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j f t‖ ≤ derivSup f j := by
  have hcont : Continuous (iteratedDeriv j f) :=
    (contDiff_top_iteratedDeriv j hf).continuous
  have hcs' : HasCompactSupport (iteratedDeriv j f) :=
    IsCompact.of_isClosed_subset hcs (isClosed_tsupport _) (tsupport_iteratedDeriv_le j f)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs'
  exact le_csSup ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩ ⟨t, rfl⟩

private lemma derivSup_nonneg {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f) (j : ℕ) :
    0 ≤ derivSup f j :=
  (norm_nonneg _).trans (norm_iteratedDeriv_le_derivSup hf hcs j 0)

/-- Rapidly decaying positive weights `w_f k` making `∑_k w_f k * derivSup (f k) j < ∞` for all `j`. -/
private noncomputable def mkWeight (f : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ k) / (1 + ∑ j ∈ Finset.range (k + 1), derivSup (f k) j)

private lemma mkWeight_pos {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k)) (k : ℕ) :
    0 < mkWeight f k := by
  refine div_pos (by positivity) ?_
  have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), derivSup (f k) j :=
    Finset.sum_nonneg fun j _ => derivSup_nonneg (hf k) (hcs k) j
  linarith

private lemma summable_mkWeight_mul_derivSup {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k)) (j : ℕ) :
    Summable (fun k : ℕ => mkWeight f k * derivSup (f k) j) := by
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_ge_atTop j] with k hk
  have hnn1 : 0 ≤ mkWeight f k := (mkWeight_pos hf hcs k).le
  have hnn2 : 0 ≤ derivSup (f k) j := derivSup_nonneg (hf k) (hcs k) j
  rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
  simp only [mkWeight, div_mul_eq_mul_div]
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), derivSup (f k) i :=
    Finset.sum_nonneg fun i _ => derivSup_nonneg (hf k) (hcs k) i
  have hj_le : derivSup (f k) j ≤ ∑ i ∈ Finset.range (k + 1), derivSup (f k) i :=
    Finset.single_le_sum (fun i _ => derivSup_nonneg (hf k) (hcs k) i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hden : 0 < 1 + ∑ i ∈ Finset.range (k + 1), derivSup (f k) i := by linarith
  rw [div_le_iff₀ hden]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  nlinarith

/-! ### General fiber-series distribution builder (covers both `u` and `v` by axis swap.) -/

/-- Coordinate insertion: `axis = false` gives `![q, t]`, `axis = true` gives `![t, q]`. -/
private def mkPt (axis : Bool) (q t : ℝ) : Fin 2 → ℝ :=
  if axis then ![t, q] else ![q, t]

private lemma contDiff_mkPt (axis : Bool) (q : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mkPt axis q) := by
  refine contDiff_pi.mpr fun i => ?_
  cases axis <;> fin_cases i <;> simp [mkPt, contDiff_const, contDiff_fun_id]

/-- Higher derivatives of `t ↦ α(mkPt axis q t)` are uniformly bounded by `‖iteratedFDeriv ℝ j α‖`. -/
private lemma iteratedDeriv_comp_mkPt_bound (axis : Bool) (α : TestFun 2) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q t : ℝ), ‖iteratedDeriv j (fun s => α.1 (mkPt axis q s)) t‖ ≤ B := by
  -- Note `mkPt axis q s = p₀(q) + s • e_axis` is affine with `‖e_axis‖ = 1`.
  let e : Fin 2 → ℝ := if axis then ![1, 0] else ![0, 1]
  have he : ‖e‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; cases axis <;> fin_cases i <;> norm_num [e]
  have haff : ∀ q s, mkPt axis q s = mkPt axis q 0 + s • e := fun q s => by
    funext i; cases axis <;> fin_cases i <;> simp [mkPt, e]
  have hcont : Continuous (iteratedFDeriv ℝ j α.1) :=
    α.2.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hcs : HasCompactSupport (iteratedFDeriv ℝ j α.1) :=
    α.2.2.iteratedFDeriv j
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max B 0, le_max_right _ _, fun q t => ?_⟩
  have hcomp : ∀ r : ℕ, ∀ s : ℝ,
      iteratedDeriv r (fun τ => α.1 (mkPt axis q τ)) s =
        iteratedFDeriv ℝ r α.1 (mkPt axis q s) (fun _ => e) := by
    intro r
    induction r with
    | zero => intro s; simp
    | succ r ih =>
      intro s
      have heq : iteratedDeriv r (fun τ => α.1 (mkPt axis q τ)) =
          fun τ => iteratedFDeriv ℝ r α.1 (mkPt axis q τ) (fun _ => e) := funext ih
      rw [iteratedDeriv_succ, heq]
      have hd1 : HasFDerivAt (iteratedFDeriv ℝ r α.1)
          (fderiv ℝ (iteratedFDeriv ℝ r α.1) (mkPt axis q s)) (mkPt axis q s) :=
        (α.2.1.differentiable_iteratedFDeriv
          (by exact_mod_cast (WithTop.coe_lt_top r))).differentiableAt.hasFDerivAt
      have hd2 : HasDerivAt (mkPt axis q) e s := by
        rw [show mkPt axis q = fun τ => mkPt axis q 0 + τ • e from funext (haff q)]
        simpa using ((hasDerivAt_id s).smul_const e).const_add (mkPt axis q 0)
      have hd3 : HasDerivAt (fun τ => iteratedFDeriv ℝ r α.1 (mkPt axis q τ))
          (fderiv ℝ (iteratedFDeriv ℝ r α.1) (mkPt axis q s) e) s :=
        hd1.comp_hasDerivAt s hd2
      let evalE := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin 2 → ℝ) ℂ (fun _ => e)
      have hd4 : HasDerivAt (fun τ => evalE (iteratedFDeriv ℝ r α.1 (mkPt axis q τ)))
          (evalE (fderiv ℝ (iteratedFDeriv ℝ r α.1) (mkPt axis q s) e)) s :=
        evalE.hasFDerivAt.comp_hasDerivAt s hd3
      change deriv (fun τ => evalE (iteratedFDeriv ℝ r α.1 (mkPt axis q τ))) s = _
      rw [hd4.deriv, iteratedFDeriv_succ_apply_left]
      rfl
  rw [hcomp j t]
  have hle := (iteratedFDeriv ℝ j α.1 (mkPt axis q t)).le_opNorm (fun _ => e)
  have hprod : ∏ _ : Fin j, ‖e‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => he)
  calc ‖iteratedFDeriv ℝ j α.1 (mkPt axis q t) (fun _ => e)‖
      ≤ ‖iteratedFDeriv ℝ j α.1 (mkPt axis q t)‖ * 1 :=
        hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ j α.1 (mkPt axis q t)‖ := mul_one _
    _ ≤ max B 0 := (hB _).trans (le_max_left _ _)

/-- Build the fiber-series distribution `∑' k, w_k ∫ f_k(t) α(mkPt axis (q_k) t) dt` on `ℝ²`. -/
private noncomputable def fiberTerm (axis : Bool) (f : ℕ → ℝ → ℝ) (k : ℕ) (α : TestFun 2) : ℂ :=
  (mkWeight f k : ℂ) * ∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t)

private lemma norm_integral_profile_le {g : ℝ → ℝ}
    (hsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 2) (h : ℝ → ℂ)
    {M : ℝ} (hbound : ∀ t, ‖h t‖ ≤ M) (G : ℝ) (hG : ∀ t, ‖g t‖ ≤ G) :
    ‖∫ t : ℝ, (g t : ℂ) * h t‖ ≤ 3 * G * M := by
  have hzero : ∀ t ∉ Set.Icc (-1 : ℝ) 2, (g t : ℂ) * h t = 0 := fun t ht => by
    have : g t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hsupp hm)
    simp [this]
  have heq : ∫ t : ℝ, (g t : ℂ) * h t = ∫ t in Set.Icc (-1 : ℝ) 2, (g t : ℂ) * h t := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  rw [heq]
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hpt : ∀ t : ℝ, ‖(g t : ℂ) * h t‖ ≤ G * M := fun t => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hG t) (hbound t) (norm_nonneg _) hG0
  calc ‖∫ t in Set.Icc (-1 : ℝ) 2, (g t : ℂ) * h t‖
      ≤ (G * M) * volume.real (Set.Icc (-1 : ℝ) 2) :=
        norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Icc]) fun t _ => hpt t
    _ = 3 * G * M := by
        rw [Real.volume_real_Icc_of_le (by norm_num)]; ring

private lemma summable_fiberTerm (axis : Bool) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2) (α : TestFun 2) :
    Summable (fun k => fiberTerm axis f k α) := by
  obtain ⟨M, hM⟩ := α.2.1.continuous.bounded_above_of_compact_support α.2.2
  let M' := max M 0
  have hsum := (summable_mkWeight_mul_derivSup hf hcs 0).mul_left 3 |>.mul_right M'
  refine Summable.of_norm_bounded hsum fun k => ?_
  have hw : 0 ≤ mkWeight f k := (mkWeight_pos hf hcs k).le
  rw [fiberTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  have hint := norm_integral_profile_le (hsupp k)
    (fun t => α.1 (mkPt axis (denseSeq k) t))
    (fun _ => (hM _).trans (le_max_left M 0))
    (derivSup (f k) 0) (fun t => by simpa using norm_iteratedDeriv_le_derivSup (hf k) (hcs k) 0 t)
  calc mkWeight f k * ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t)‖
      ≤ mkWeight f k * (3 * derivSup (f k) 0 * M') := mul_le_mul_of_nonneg_left hint hw
    _ = 3 * (mkWeight f k * derivSup (f k) 0) * M' := by ring

private noncomputable def mkFiberDist (axis : Bool) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2) : Distribution 2 where
  toFun α := ∑' k : ℕ, fiberTerm axis f k α
  map_add' α β := by
    have hadd : ∀ k, fiberTerm axis f k (α.add β) =
        fiberTerm axis f k α + fiberTerm axis f k β := fun k => by
      have hi : ∀ γ : TestFun 2,
          Integrable (fun t : ℝ => (f k t : ℂ) * γ.1 (mkPt axis (denseSeq k) t)) := fun γ =>
        ((Complex.continuous_ofReal.comp (hf k).continuous).mul
          (γ.2.1.continuous.comp (contDiff_mkPt axis _).continuous)).integrable_of_hasCompactSupport
          ((hcs k).comp_left Complex.ofReal_zero).mul_right
      simp only [fiberTerm, TestFun.add, mul_add]
      rw [integral_add (hi α) (hi β), mul_add]
    simp_rw [hadd]
    exact (summable_fiberTerm axis hf hcs hsupp α).tsum_add
      (summable_fiberTerm axis hf hcs hsupp β)
  map_smul' c α := by
    have hsm : ∀ k, fiberTerm axis f k (α.smul c) = c * fiberTerm axis f k α := fun k => by
      simp only [fiberTerm, TestFun.smul]
      have : (fun t : ℝ => (f k t : ℂ) * (c * α.1 (mkPt axis (denseSeq k) t))) =
          fun t => c * ((f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t)) :=
        funext fun _ => by ring
      rw [this, integral_const_mul]; ring
    simp_rw [hsm, tsum_mul_left]
  bound' _ _ := by
    have hs := summable_mkWeight_mul_derivSup hf hcs 0
    refine ⟨3 * ∑' k, mkWeight f k * derivSup (f k) 0, 0,
      mul_nonneg (by norm_num) (tsum_nonneg fun k =>
        mul_nonneg (mkWeight_pos hf hcs k).le (derivSup_nonneg (hf k) (hcs k) 0)), ?_⟩
    intro α _ M _ hbound
    have h0 : ∀ x, ‖α.1 x‖ ≤ M := fun x => by
      simpa [norm_iteratedFDeriv_zero] using hbound 0 le_rfl x
    calc ‖∑' k, fiberTerm axis f k α‖
        ≤ ∑' k, ‖fiberTerm axis f k α‖ :=
          norm_tsum_le_tsum_norm (summable_fiberTerm axis hf hcs hsupp α).norm
      _ ≤ ∑' k, 3 * (mkWeight f k * derivSup (f k) 0) * M := by
          refine (summable_fiberTerm axis hf hcs hsupp α).norm.tsum_le_tsum (fun k => ?_)
            ((hs.mul_left 3).mul_right M)
          have hw := (mkWeight_pos hf hcs k).le
          rw [fiberTerm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
          have hint := norm_integral_profile_le (hsupp k)
            (fun t => α.1 (mkPt axis (denseSeq k) t))
            (fun _ => h0 _) (derivSup (f k) 0)
            (fun t => by simpa using norm_iteratedDeriv_le_derivSup (hf k) (hcs k) 0 t)
          calc mkWeight f k * ‖∫ t, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t)‖
              ≤ mkWeight f k * (3 * derivSup (f k) 0 * M) := mul_le_mul_of_nonneg_left hint hw
            _ = 3 * (mkWeight f k * derivSup (f k) 0) * M := by ring
      _ = (3 * ∑' k, mkWeight f k * derivSup (f k) 0) * M := by
          rw [tsum_mul_right, tsum_mul_left]

/-- Compact distributional support of `mkFiberDist` (contained in `[-1, 2]²`). -/
private lemma mkFiberDist_compactSupport (axis : Bool) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2) :
    (mkFiberDist axis f hf hcs hsupp).HasCompactDistSupport := by
  let u := mkFiberDist axis f hf hcs hsupp
  have hclosed : IsClosed u.distSupport := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hx' : ¬ ∀ U : Set (Fin 2 → ℝ), IsOpen U → x ∈ U → ¬ u.VanishesOn U := hx
    simp only [not_forall, Classical.not_not] at hx'
    obtain ⟨U, hU, hxU, hvan⟩ := hx'
    exact Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy hys => hys U hU hy hvan
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 2
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_cl : IsClosed box := hbox_cpt.isClosed
  have hsub : u.distSupport ⊆ box := fun x hx => by
    by_contra hnb
    refine hx boxᶜ hbox_cl.isOpen_compl hnb fun α hα => ?_
    change ∑' k, fiberTerm axis f k α = 0
    suffices hterm : ∀ k, fiberTerm axis f k α = 0 by simp [hterm]
    intro k
    simp only [fiberTerm]
    suffices ∀ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) = 0 by simp [this]
    intro t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · have hpt : mkPt axis (denseSeq k) t ∈ box := by
        intro i _
        have hq := denseSeq_mem k
        cases axis <;> fin_cases i <;> simp [mkPt, ht] <;> constructor <;> linarith [hq.1, hq.2]
      have hα0 : α.1 (mkPt axis (denseSeq k) t) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hα hm hpt
      simp [hα0]
    · have hf0 : f k t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hsupp k hm)
      simp [hf0]
  exact hbox_cpt.of_isClosed_subset hclosed hsub

/-- Open unit square `(0, 1)²` is contained in the distributional support of `mkFiberDist` whenever
each `f k ≥ 0` and vanishes at only finitely many points in `(0, 1)`. -/
private lemma unitSquare_subset_support (axis : Bool) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2)
    (hnn : ∀ k t, 0 ≤ f k t)
    (hpos : ∀ (k : ℕ) {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Set.Ioo a b, 0 < f k t)
    {x : Fin 2 → ℝ} (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1) (hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    x ∈ (mkFiberDist axis f hf hcs hsupp).distSupport := by
  intro U hU hxU hvan
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let cq : ℝ := if axis then x 1 else x 0
  let ct : ℝ := if axis then x 0 else x 1
  have hcq : cq ∈ Set.Ioo (0 : ℝ) 1 := by cases axis <;> simpa [cq]
  have hct : ct ∈ Set.Ioo (0 : ℝ) 1 := by cases axis <;> simpa [ct]
  let δ : ℝ := min (ε / 2) (min (min cq (1 - cq)) (min ct (1 - ct)))
  have hδ : 0 < δ := by
    refine lt_min (half_pos hε) (lt_min (lt_min hcq.1 (sub_pos.mpr hcq.2))
      (lt_min hct.1 (sub_pos.mpr hct.2)))
  have hq0 : 0 ≤ cq - δ := by
    have : δ ≤ cq := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hq1 : cq + δ ≤ 1 := by
    have : δ ≤ 1 - cq := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have ht0 : 0 ≤ ct - δ := by
    have : δ ≤ ct := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have ht1 : ct + δ ≤ 1 := by
    have : δ ≤ 1 - ct := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  obtain ⟨k₀, hk₀⟩ := denseSeq_hits hq0 (by linarith) hq1
  obtain ⟨t₀, ht₀, hft₀⟩ := hpos k₀ ht0 (by linarith) ht1
  let p₀ : Fin 2 → ℝ := mkPt axis (denseSeq k₀) t₀
  let r : ℝ := min (δ / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  let b : ContDiffBump p₀ :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  let α : TestFun 2 :=
    ⟨fun y => (b y : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hα_supp : tsupport α.1 ⊆ U := by
    have hcb : tsupport α.1 ⊆ Metric.closedBall p₀ r := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      have hby : y ∈ Function.support b := fun h0 => hy (by simp [α, h0])
      rw [b.support_eq] at hby
      exact Metric.ball_subset_closedBall hby
    intro y hy
    have hy' : dist y p₀ ≤ r := Metric.mem_closedBall.mp (hcb hy)
    have hp₀x : dist p₀ x ≤ δ := by
      rw [dist_pi_le_iff hδ.le]; intro i
      cases axis <;> fin_cases i <;>
        simp only [p₀, mkPt, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, abs_le,
          ↓reduceIte, Bool.false_eq_true] <;>
        simp only [cq, ct, ↓reduceIte, Bool.false_eq_true, Set.mem_Ioo] at hk₀ ht₀ <;>
        constructor <;> linarith [hk₀.1, hk₀.2, ht₀.1, ht₀.2]
    refine hball (Metric.mem_ball.mpr ?_)
    have h1 : r ≤ δ / 2 := min_le_left _ _
    have h2 : δ ≤ ε / 2 := min_le_left _ _
    linarith [dist_triangle y p₀ x]
  -- Every real term of `u(α)` is `≥ 0`, and the `k₀` term is strictly positive.
  let rt (k : ℕ) : ℝ := mkWeight f k * ∫ t : ℝ, f k t * b (mkPt axis (denseSeq k) t)
  have hterm_eq : ∀ k, fiberTerm axis f k α = (rt k : ℂ) := fun k => by
    simp only [fiberTerm, rt, α, Complex.ofReal_mul]
    congr 1
    have : (fun t : ℝ => (f k t : ℂ) * (b (mkPt axis (denseSeq k) t) : ℂ)) =
        fun t => ((f k t * b (mkPt axis (denseSeq k) t) : ℝ) : ℂ) :=
      funext fun _ => (Complex.ofReal_mul _ _).symm
    rw [this, integral_complex_ofReal]
  have hsum_rt : Summable rt := by
    have hs := summable_fiberTerm axis hf hcs hsupp α
    simp_rw [hterm_eq] at hs
    exact Complex.summable_ofReal.mp hs
  have hrt_nn : ∀ k, 0 ≤ rt k := fun k =>
    mul_nonneg (mkWeight_pos hf hcs k).le
      (integral_nonneg fun t => mul_nonneg (hnn k t) b.nonneg)
  have hrt_pos : 0 < rt k₀ := by
    refine mul_pos (mkWeight_pos hf hcs k₀) ?_
    have hg_cont : Continuous (fun t => f k₀ t * b (mkPt axis (denseSeq k₀) t)) :=
      (hf k₀).continuous.mul (b.continuous.comp (contDiff_mkPt axis _).continuous)
    have hg_int : Integrable (fun t => f k₀ t * b (mkPt axis (denseSeq k₀) t)) :=
      hg_cont.integrable_of_hasCompactSupport (hcs k₀).mul_right
    have hg_pos : 0 < f k₀ t₀ * b (mkPt axis (denseSeq k₀) t₀) := by
      have hb1 : b (mkPt axis (denseSeq k₀) t₀) = 1 :=
        b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
      rw [hb1, mul_one]; exact hft₀
    exact (integral_pos_iff_support_of_nonneg (fun t => mul_nonneg (hnn k₀ t) b.nonneg) hg_int).mpr
      (hg_cont.isOpen_support.measure_pos volume ⟨t₀, ne_of_gt hg_pos⟩)
  have hpos_sum : 0 < ∑' k, rt k :=
    lt_of_lt_of_le hrt_pos (hsum_rt.le_tsum k₀ fun k _ => hrt_nn k)
  have hzero : (mkFiberDist axis f hf hcs hsupp).toFun α = 0 := hvan α hα_supp
  change ∑' k, fiberTerm axis f k α = 0 at hzero
  simp_rw [hterm_eq] at hzero
  rw [← Complex.ofReal_tsum] at hzero
  exact hpos_sum.ne' (Complex.ofReal_eq_zero.mp hzero)

/-! ### 1D integration by parts for compactly supported smooth functions -/

private lemma fourier1D_ibp :
    ∀ (N : ℕ) (g : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) g → tsupport g ⊆ Set.Icc (-1 : ℝ) 2 →
      ∀ τ : ℝ, (Complex.I * (τ : ℂ)) ^ N * (∫ t : ℝ, g t * Complex.exp (-Complex.I * t * τ)) =
        ∫ t : ℝ, iteratedDeriv N g t * Complex.exp (-Complex.I * t * τ)
  | 0, g, _, _, _ => by simp
  | N + 1, g, hg, hsupp, τ => by
    have hdg : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_top_deriv hg
    have hdsupp : tsupport (deriv g) ⊆ Set.Icc (-1 : ℝ) 2 := by
      have h1 := tsupport_iteratedDeriv_le 1 g
      rw [iteratedDeriv_one] at h1
      exact h1.trans hsupp
    have hstep : (Complex.I * (τ : ℂ)) * (∫ t : ℝ, g t * Complex.exp (-Complex.I * t * τ)) =
        ∫ t : ℝ, deriv g t * Complex.exp (-Complex.I * t * τ) := by
      have hvan : ∀ (h : ℝ → ℂ), tsupport h ⊆ Set.Icc (-1 : ℝ) 2 →
          ∫ t : ℝ, h t * Complex.exp (-Complex.I * t * τ) =
            ∫ t in (-2 : ℝ)..3, h t * Complex.exp (-Complex.I * t * τ) := fun h hh => by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        have h1 : ∀ t ∉ Set.Ioc (-2 : ℝ) 3, h t * Complex.exp (-Complex.I * t * τ) = 0 :=
          fun t ht => by
            have hni : t ∉ Set.Icc (-1 : ℝ) 2 := fun hm =>
              ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
            simp [image_eq_zero_of_notMem_tsupport fun hm => hni (hh hm)]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero h1).symm
      rw [hvan g hsupp, hvan (deriv g) hdsupp]
      let F (t : ℝ) : ℂ := g t * Complex.exp (-Complex.I * t * τ)
      have hF : ∀ t ∈ Set.uIcc (-2 : ℝ) 3,
          HasDerivAt F (deriv g t * Complex.exp (-Complex.I * t * τ) +
            g t * (Complex.exp (-Complex.I * t * τ) * (-Complex.I * τ))) t := fun t _ => by
        have h1 : HasDerivAt g (deriv g t) t :=
          (hg.differentiable (by simp)).differentiableAt.hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ) * (τ : ℂ))
            (-Complex.I * (τ : ℂ)) t := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)).mul_const (τ : ℂ)
        exact h1.mul (hlin.cexp)
      have hint1 : IntervalIntegrable (fun t => deriv g t * Complex.exp (-Complex.I * t * τ))
          volume (-2) 3 :=
        (hdg.continuous.mul (by fun_prop)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable
          (fun t => g t * (Complex.exp (-Complex.I * t * τ) * (-Complex.I * τ)))
          volume (-2) 3 :=
        (hg.continuous.mul (by fun_prop)).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint1.add hint2)
      have hg_end1 : g (-2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => by have := hsupp hm; linarith [this.1]
      have hg_end2 : g 3 = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => by have := hsupp hm; linarith [this.2]
      simp only [F, hg_end1, hg_end2, zero_mul, sub_zero] at hftc
      rw [intervalIntegral.integral_add hint1 hint2] at hftc
      have hpull : (∫ t in (-2 : ℝ)..3,
            g t * (Complex.exp (-Complex.I * t * τ) * (-Complex.I * τ))) =
          -(Complex.I * (τ : ℂ)) * ∫ t in (-2 : ℝ)..3, g t * Complex.exp (-Complex.I * t * τ) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hpull] at hftc
      linear_combination -hftc
    have hih := fourier1D_ibp N (deriv g) hdg hdsupp τ
    rw [pow_succ, mul_assoc, hstep, hih, ← iteratedDeriv_succ']

private lemma fourier1D_decay (N : ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2)
    (axis : Bool) (α : TestFun 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ,
      ∑' k : ℕ, mkWeight f k *
        ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * τ)‖ ≤ C / (1 + τ ^ 2) ^ N := by
  -- Prove uniform bound `|τ|^m * ∑' k, mkWeight f k * ‖I_k(τ)‖ ≤ D_m` for every `m : ℕ`.
  have hmon : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : ℝ,
      |τ| ^ m * (∑' k : ℕ, mkWeight f k *
        ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * τ)‖) ≤ D := by
    intro m
    choose B hBnn hB using fun r : ℕ => iteratedDeriv_comp_mkPt_bound axis α r
    have hsum_term : Summable (fun k : ℕ => 3 * mkWeight f k *
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * derivSup (f k) r * B (m - r)) := by
      have : ∀ r ∈ Finset.range (m + 1), Summable (fun k : ℕ =>
          3 * (m.choose r : ℝ) * B (m - r) * (mkWeight f k * derivSup (f k) r)) :=
        fun r _ => (summable_mkWeight_mul_derivSup hf hcs r).mul_left _
      refine (summable_sum this).congr fun k => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    refine ⟨∑' k, 3 * mkWeight f k *
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * derivSup (f k) r * B (m - r),
      tsum_nonneg fun k => mul_nonneg (mul_nonneg (by norm_num) (mkWeight_pos hf hcs k).le)
        (Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (derivSup_nonneg (hf k) (hcs k) r)) (hBnn _)), fun τ => ?_⟩
    have hIk_sum : Summable (fun k : ℕ => mkWeight f k *
        ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * τ)‖) := by
      obtain ⟨M, hM⟩ := α.2.1.continuous.bounded_above_of_compact_support α.2.2
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mkWeight_pos hf hcs k).le (norm_nonneg _))
        (fun k => ?_) (((summable_mkWeight_mul_derivSup hf hcs 0).mul_left 3).mul_right (max M 0))
      have hint := norm_integral_profile_le (hsupp k)
        (fun t => α.1 (mkPt axis (denseSeq k) t) * Complex.exp (-Complex.I * t * τ))
        (fun t => by
          have hexp : ‖Complex.exp (-Complex.I * t * τ)‖ = 1 := by
            rw [show -Complex.I * (t : ℂ) * (τ : ℂ) = ((-(t * τ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [norm_mul, hexp, mul_one]
          exact (hM _).trans (le_max_left M 0))
        (derivSup (f k) 0) (fun t => by simpa using norm_iteratedDeriv_le_derivSup (hf k) (hcs k) 0 t)
      calc mkWeight f k * _ ≤ mkWeight f k * (3 * derivSup (f k) 0 * max M 0) :=
            mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hint) (mkWeight_pos hf hcs k).le
        _ = 3 * (mkWeight f k * derivSup (f k) 0) * max M 0 := by ring
    rw [← tsum_mul_left]
    refine (hIk_sum.mul_left _).tsum_le_tsum (fun k => ?_) hsum_term
    let gk (t : ℝ) : ℂ := (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t)
    have hgk_cd : ContDiff ℝ (⊤ : ℕ∞) gk :=
      (Complex.ofRealCLM.contDiff.comp (hf k)).mul
        (α.2.1.comp (contDiff_mkPt axis (denseSeq k)))
    have hgk_supp : tsupport gk ⊆ Set.Icc (-1 : ℝ) 2 :=
      closure_minimal (fun t ht => hsupp k (subset_closure fun h0 => ht (by simp [gk, h0])))
        isClosed_Icc
    have hibp := congrArg norm (fourier1D_ibp m gk hgk_cd hgk_supp τ)
    have hnorm_Iτ : ‖(Complex.I * (τ : ℂ)) ^ m‖ = |τ| ^ m := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hnorm_Iτ] at hibp
    have hpt : ∀ t : ℝ, ‖iteratedDeriv m gk t‖ ≤
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * derivSup (f k) r * B (m - r) := fun t => by
      have hcd1 : ContDiffAt ℝ m (fun s : ℝ => (f k s : ℂ)) t :=
        ((Complex.ofRealCLM.contDiff.comp (hf k)).of_le (by exact_mod_cast le_top)).contDiffAt
      have hcd2 : ContDiffAt ℝ m (fun s : ℝ => α.1 (mkPt axis (denseSeq k) s)) t :=
        ((α.2.1.comp (contDiff_mkPt axis (denseSeq k))).of_le (by exact_mod_cast le_top)).contDiffAt
      have hleib := iteratedDeriv_mul hcd1 hcd2
      change ‖iteratedDeriv m ((fun s => (f k s : ℂ)) * fun s => α.1 (mkPt axis (denseSeq k) s)) t‖ ≤ _
      rw [hleib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hofR : ∀ (j : ℕ) (u : ℝ),
          iteratedDeriv j (fun s : ℝ => (f k s : ℂ)) u = ((iteratedDeriv j (f k) u : ℝ) : ℂ) := by
        intro j; induction j with
        | zero => intro u; simp
        | succ j ih =>
          intro u
          rw [iteratedDeriv_succ, show iteratedDeriv j (fun s : ℝ => (f k s : ℂ)) =
              fun s => ((iteratedDeriv j (f k) s : ℝ) : ℂ) from funext ih, iteratedDeriv_succ]
          have hd : HasDerivAt (iteratedDeriv j (f k)) (deriv (iteratedDeriv j (f k)) u) u :=
            ((contDiff_top_iteratedDeriv j (hf k)).differentiable
              (by simp)).differentiableAt.hasDerivAt
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hd).deriv
      rw [hofR r t, Complex.norm_real, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (norm_iteratedDeriv_le_derivSup (hf k) (hcs k) r t)
          (hB (m - r) (denseSeq k) t) (norm_nonneg _) (derivSup_nonneg (hf k) (hcs k) r))
        (Nat.cast_nonneg (m.choose r))
    have hbd : ‖∫ t : ℝ, iteratedDeriv m gk t * Complex.exp (-Complex.I * t * τ)‖ ≤
        3 * ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * derivSup (f k) r * B (m - r) := by
      have hds : tsupport (iteratedDeriv m gk) ⊆ Set.Icc (-1 : ℝ) 2 :=
        (tsupport_iteratedDeriv_le m gk).trans hgk_supp
      have hzero : ∀ t ∉ Set.Icc (-1 : ℝ) 2,
          iteratedDeriv m gk t * Complex.exp (-Complex.I * t * τ) = 0 := fun t ht => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => ht (hds hm)]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine (norm_setIntegral_le_of_norm_le_const
        (C := ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * derivSup (f k) r * B (m - r))
        (by simp [Real.volume_Icc]) fun t _ => ?_).trans ?_
      · have hexp : ‖Complex.exp (-Complex.I * t * τ)‖ = 1 := by
          rw [show -Complex.I * (t : ℂ) * (τ : ℂ) = ((-(t * τ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, mul_one]; exact hpt t
      · rw [Real.volume_real_Icc_of_le (by norm_num)]
        exact le_of_eq (by ring)
    have hw := (mkWeight_pos hf hcs k).le
    calc |τ| ^ m * (mkWeight f k * ‖∫ t, gk t * Complex.exp (-Complex.I * t * τ)‖)
        = mkWeight f k * (|τ| ^ m * ‖∫ t, gk t * Complex.exp (-Complex.I * t * τ)‖) := by ring
      _ = mkWeight f k * ‖∫ t, iteratedDeriv m gk t * Complex.exp (-Complex.I * t * τ)‖ := by
          rw [hibp]
      _ ≤ mkWeight f k * (3 * ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) * derivSup (f k) r * B (m - r)) := mul_le_mul_of_nonneg_left hbd hw
      _ = 3 * mkWeight f k * _ := by ring
  obtain ⟨D₀, hD₀, hb₀⟩ := hmon 0
  obtain ⟨D₁, hD₁, hb₁⟩ := hmon (2 * N)
  refine ⟨(2 : ℝ) ^ N * (D₀ + D₁), mul_nonneg (by positivity) (add_nonneg hD₀ hD₁), fun τ => ?_⟩
  have hden : 0 < (1 + τ ^ 2) ^ N := by positivity
  rw [le_div_iff₀ hden]
  set S := ∑' k : ℕ, mkWeight f k *
    ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) * Complex.exp (-Complex.I * t * τ)‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun k =>
    mul_nonneg (mkWeight_pos hf hcs k).le (norm_nonneg _)
  have hpow : (1 + τ ^ 2) ^ N ≤ (2 : ℝ) ^ N * (1 + |τ| ^ (2 * N)) := by
    by_cases h1 : |τ| ≤ 1
    · have hτ2 : τ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg τ]
      have hle : (1 + τ ^ 2) ^ N ≤ (2 : ℝ) ^ N := by gcongr; linarith
      have hnn : 0 ≤ |τ| ^ (2 * N) := by positivity
      nlinarith [show (0 : ℝ) ≤ 2 ^ N by positivity]
    · have hτ2 : 1 ≤ τ ^ 2 := by rw [← sq_abs]; nlinarith [lt_of_not_ge h1]
      have hle : (1 + τ ^ 2) ^ N ≤ (2 * τ ^ 2) ^ N := by gcongr; linarith
      have heq : (2 * τ ^ 2) ^ N = (2 : ℝ) ^ N * |τ| ^ (2 * N) := by
        rw [mul_pow, ← sq_abs, ← pow_mul, mul_comm 2 N]
      nlinarith [show (0 : ℝ) ≤ 2 ^ N by positivity]
  have h0' : S ≤ D₀ := by have h := hb₀ τ; rwa [pow_zero, one_mul] at h
  have h1' : |τ| ^ (2 * N) * S ≤ D₁ := hb₁ τ
  calc S * (1 + τ ^ 2) ^ N
      ≤ S * ((2 : ℝ) ^ N * (1 + |τ| ^ (2 * N))) := mul_le_mul_of_nonneg_left hpow hS_nn
    _ = (2 : ℝ) ^ N * (S + |τ| ^ (2 * N) * S) := by ring
    _ ≤ (2 : ℝ) ^ N * (D₀ + D₁) := by gcongr

/-- Explicit formula for `locFourier` of `mkFiberDist`. -/
private lemma mkFiberDist_locFourier (axis : Bool) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2) (α : TestFun 2) (ξ : Fin 2 → ℝ) :
    (mkFiberDist axis f hf hcs hsupp).locFourier α ξ =
      let ξq := if axis then ξ 1 else ξ 0
      let ξt := if axis then ξ 0 else ξ 1
      ∑' k : ℕ, (mkWeight f k : ℂ) * Complex.exp (-Complex.I * denseSeq k * ξq) *
        ∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * ξt) := by
  change ∑' k, fiberTerm axis f k (α.fourierTwist ξ) = _
  refine tsum_congr fun k => ?_
  simp only [fiberTerm, TestFun.fourierTwist, TestFun.fourierPhase]
  have hphase : ∀ t : ℝ,
      Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt axis (denseSeq k) t j * ξ j : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * denseSeq k * (if axis then ξ 1 else ξ 0)) *
          Complex.exp (-Complex.I * t * (if axis then ξ 0 else ξ 1)) := fun t => by
    rw [← Complex.exp_add]; congr 1
    rw [Fin.sum_univ_two]
    cases axis <;> simp [mkPt] <;> ring
  have hint : (∫ t : ℝ, (f k t : ℂ) * (α.1 (mkPt axis (denseSeq k) t) *
        Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt axis (denseSeq k) t j * ξ j : ℝ) : ℂ)))) =
      Complex.exp (-Complex.I * denseSeq k * (if axis then ξ 1 else ξ 0)) *
        ∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * (if axis then ξ 0 else ξ 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [hphase t]; ring
  rw [hint, ← mul_assoc]

private lemma norm_mkFiberDist_locFourier_le (axis : Bool) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2) (α : TestFun 2) (ξ : Fin 2 → ℝ) :
    let ξt := if axis then ξ 0 else ξ 1
    ‖(mkFiberDist axis f hf hcs hsupp).locFourier α ξ‖ ≤
      ∑' k : ℕ, mkWeight f k *
        ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * ξt)‖ := by
  rw [mkFiberDist_locFourier]
  set ξq : ℝ := if axis then ξ 1 else ξ 0
  set ξt : ℝ := if axis then ξ 0 else ξ 1
  have hsum := summable_fiberTerm axis hf hcs hsupp (α.fourierTwist ξ)
  have hnorm_eq : ∀ k,
      ‖(mkWeight f k : ℂ) * Complex.exp (-Complex.I * denseSeq k * ξq) *
        ∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * ξt)‖ =
      mkWeight f k * ‖∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
        Complex.exp (-Complex.I * t * ξt)‖ := fun k => by
    have hexp : ‖Complex.exp (-Complex.I * denseSeq k * ξq)‖ = 1 := by
      rw [show -Complex.I * (denseSeq k : ℂ) * (ξq : ℂ) =
        ((-(denseSeq k * ξq) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mkWeight_pos hf hcs k).le, hexp, mul_one]
  have hs' : Summable (fun k =>
      ‖(mkWeight f k : ℂ) * Complex.exp (-Complex.I * denseSeq k * ξq) *
        ∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * t * ξt)‖) := by
    refine hsum.norm.congr fun k => ?_
    simp only [fiberTerm, TestFun.fourierTwist, TestFun.fourierPhase]
    have hphase : ∀ t : ℝ,
        Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt axis (denseSeq k) t j * ξ j : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * denseSeq k * ξq) *
            Complex.exp (-Complex.I * t * ξt) := fun t => by
      rw [← Complex.exp_add]; congr 1; rw [Fin.sum_univ_two]
      cases axis <;> simp [mkPt, ξq, ξt] <;> ring
    have hint : (∫ t : ℝ, (f k t : ℂ) * (α.1 (mkPt axis (denseSeq k) t) *
          Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt axis (denseSeq k) t j * ξ j : ℝ) : ℂ)))) =
        Complex.exp (-Complex.I * denseSeq k * ξq) *
          ∫ t : ℝ, (f k t : ℂ) * α.1 (mkPt axis (denseSeq k) t) *
            Complex.exp (-Complex.I * t * ξt) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [hphase t]; ring)
    rw [hint, ← mul_assoc]
  exact (norm_tsum_le_tsum_norm hs').trans (le_of_eq (tsum_congr hnorm_eq))

/-- Wavefront confinement: `(x, ξ) ∈ WF(mkFiberDist axis f) → (if axis then ξ 0 else ξ 1) = 0`. -/
private lemma mkFiberDist_wavefront (axis : Bool) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) (hcs : ∀ k, HasCompactSupport (f k))
    (hsupp : ∀ k, tsupport (f k) ⊆ Set.Icc (-1 : ℝ) 2)
    {x ξ : Fin 2 → ℝ} (hmem : (x, ξ) ∈ (mkFiberDist axis f hf hcs hsupp).wavefrontSet) :
    (if axis then ξ 0 else ξ 1) = 0 := by
  by_contra hne
  refine hmem.2 ?_
  -- Pick a bump `α` with `α x = 1`, and open cone `|ξ_q| < R * |ξ_t|`.
  let bx : ContDiffBump x :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let α : TestFun 2 :=
    ⟨fun y => (bx y : ℂ), Complex.ofRealCLM.contDiff.comp bx.contDiff,
      bx.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hαx : α.1 x ≠ 0 := by
    have : bx x = 1 := bx.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [α, this]
  let idxT : Fin 2 := if axis then 0 else 1
  let idxQ : Fin 2 := if axis then 1 else 0
  have hneT : |ξ idxT| > 0 := abs_pos.mpr (by cases axis <;> simpa [idxT] using hne)
  let R : ℝ := |ξ idxQ| / |ξ idxT| + 1
  have hR : 1 ≤ R := by simp only [R]; linarith [div_nonneg (abs_nonneg (ξ idxQ)) hneT.le]
  let Γ : Set (Fin 2 → ℝ) := {η | |η idxQ| < R * |η idxT|}
  have hcone : Distribution.IsOpenConeNbhd Γ ξ := by
    refine ⟨isOpen_lt (continuous_abs.comp (continuous_apply idxQ))
      (continuous_const.mul (continuous_abs.comp (continuous_apply idxT))), ?_, ?_⟩
    · show |ξ idxQ| < R * |ξ idxT|
      simp only [R, add_mul, div_mul_cancel₀ _ hneT.ne', one_mul]; linarith
    · intro t ht η hη
      show |t * η idxQ| < R * |t * η idxT|
      rw [abs_mul, abs_mul, abs_of_pos ht]
      have : |η idxQ| < R * |η idxT| := hη
      nlinarith
  refine ⟨α, Γ, hαx, hcone, fun N => ?_⟩
  obtain ⟨C, hC, hdec⟩ := fourier1D_decay N hf hcs hsupp axis α
  refine ⟨(2 * R) ^ N * C, fun η hη => ?_⟩
  have hη' : |η idxQ| < R * |η idxT| := hη
  have hnorm_η : ‖η‖ ≤ R * |η idxT| := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
    intro i
    cases axis <;> fin_cases i <;>
      simp only [idxT, idxQ, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs] at hη' ⊢
    · exact hη'.le
    · exact le_mul_of_one_le_left (abs_nonneg _) hR
    · exact le_mul_of_one_le_left (abs_nonneg _) hR
    · exact hη'.le
  have h1le : 1 + ‖η‖ ≤ R * (1 + |η idxT|) := by nlinarith [abs_nonneg (η idxT)]
  have hsq : 1 + |η idxT| ≤ 2 * (1 + (η idxT) ^ 2) := by
    nlinarith [sq_nonneg (|η idxT| - 1), sq_abs (η idxT)]
  have hpow : (1 + ‖η‖) ^ N ≤ (2 * R) ^ N * (1 + (η idxT) ^ 2) ^ N := by
    calc (1 + ‖η‖) ^ N ≤ (R * (2 * (1 + (η idxT) ^ 2))) ^ N := by
          gcongr; exact h1le.trans (by nlinarith)
      _ = (2 * R) ^ N * (1 + (η idxT) ^ 2) ^ N := by rw [← mul_assoc, mul_comm R 2, mul_pow]
  have hloc : ‖(mkFiberDist axis f hf hcs hsupp).locFourier α η‖ ≤
      C / (1 + (η idxT) ^ 2) ^ N := by
    have h1 := norm_mkFiberDist_locFourier_le axis hf hcs hsupp α η
    have h2 := hdec (η idxT)
    have hidx : (if axis then η 0 else η 1) = η idxT := by cases axis <;> rfl
    rw [hidx] at h1
    exact h1.trans h2
  have hden : 0 < (1 + (η idxT) ^ 2) ^ N := by positivity
  calc (1 + ‖η‖) ^ N * ‖(mkFiberDist axis f hf hcs hsupp).locFourier α η‖
      ≤ ((2 * R) ^ N * (1 + (η idxT) ^ 2) ^ N) * (C / (1 + (η idxT) ^ 2) ^ N) :=
        mul_le_mul hpow hloc (norm_nonneg _) (by positivity)
    _ = (2 * R) ^ N * C := by rw [mul_assoc, mul_div_cancel₀ _ hden.ne']

/-! ### 1D Fourier inversion in Hörmander's normalization -/

private lemma hormander_fourier_inv_1D (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : tsupport g ⊆ Set.Icc (-1 : ℝ) 2) (r : ℝ) :
    Integrable (fun τ : ℝ => ∫ t : ℝ, g t * Complex.exp (-Complex.I * t * τ)) ∧
    (∫ τ : ℝ, (∫ t : ℝ, g t * Complex.exp (-Complex.I * t * τ)) *
      Complex.exp (Complex.I * r * τ)) = (2 * Real.pi : ℂ) * g r := by
  let G (τ : ℝ) : ℂ := ∫ t : ℝ, g t * Complex.exp (-Complex.I * t * τ)
  have hg_cs : HasCompactSupport g :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp
  have hg_int : Integrable g := hg.continuous.integrable_of_hasCompactSupport hg_cs
  have hIcc_fin : volume (Set.Icc (-1 : ℝ) 2) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  -- Show `G` is continuous and `‖G τ‖ ≤ C / (1 + τ^2)` hence integrable.
  have hG_cont : Continuous G := by
    have hzero : G = fun τ : ℝ => ∫ t in Set.Icc (-1 : ℝ) 2,
        g t * Complex.exp (-Complex.I * t * (τ : ℂ)) :=
      funext fun τ => (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport fun hm => ht (hsupp hm), zero_mul]).symm
    rw [hzero]
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hg_cs
    refine continuous_of_dominated (bound := fun _ => M)
      (fun _ => (hg.continuous.mul (by fun_prop)).aestronglyMeasurable)
      (fun τ => Eventually.of_forall fun t => ?_)
      (integrableOn_const hIcc_fin.ne)
      (Eventually.of_forall fun _ => by fun_prop)
    have hexp : ‖Complex.exp (-Complex.I * t * τ)‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) * (τ : ℂ) = ((-(t * τ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, mul_one]; exact hM t
  have hG_bd : ∃ C : ℝ, ∀ τ : ℝ, ‖G τ‖ ≤ C / (1 + τ ^ 2) := by
    have hbd_m : ∀ m : ℕ, ∃ Dm : ℝ, 0 ≤ Dm ∧ ∀ τ : ℝ, |τ| ^ m * ‖G τ‖ ≤ Dm := fun m => by
      have hcd_m : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m g) := contDiff_top_iteratedDeriv m hg
      have hsupp_m : tsupport (iteratedDeriv m g) ⊆ Set.Icc (-1 : ℝ) 2 :=
        (tsupport_iteratedDeriv_le m g).trans hsupp
      have hcs_m : HasCompactSupport (iteratedDeriv m g) :=
        IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport (iteratedDeriv m g)) hsupp_m
      obtain ⟨M, hM⟩ := hcd_m.continuous.bounded_above_of_compact_support hcs_m
      refine ⟨3 * max M 0, mul_nonneg (by norm_num) (le_max_right _ _), fun τ => ?_⟩
      have hibp := congrArg norm (fourier1D_ibp m g hg hsupp τ)
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs] at hibp
      rw [hibp]
      have hset : (∫ t : ℝ, iteratedDeriv m g t * Complex.exp (-Complex.I * t * τ)) =
          ∫ t in Set.Icc (-1 : ℝ) 2, iteratedDeriv m g t * Complex.exp (-Complex.I * t * τ) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          rw [image_eq_zero_of_notMem_tsupport fun hm => ht (hsupp_m hm), zero_mul]).symm
      rw [hset]
      refine (norm_setIntegral_le_of_norm_le_const (C := max M 0) hIcc_fin fun t _ => ?_).trans ?_
      · have hexp : ‖Complex.exp (-Complex.I * t * τ)‖ = 1 := by
          rw [show -Complex.I * (t : ℂ) * (τ : ℂ) = ((-(t * τ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp, mul_one]; exact (hM t).trans (le_max_left _ _)
      · rw [Real.volume_real_Icc_of_le (by norm_num)]
        exact le_of_eq (by ring)
    obtain ⟨D₀, _, h0⟩ := hbd_m 0
    obtain ⟨D₂, _, h2⟩ := hbd_m 2
    refine ⟨D₀ + D₂, fun τ => (le_div_iff₀ (by positivity)).mpr ?_⟩
    have h0' : ‖G τ‖ ≤ D₀ := by have h := h0 τ; rwa [pow_zero, one_mul] at h
    have h2' : τ ^ 2 * ‖G τ‖ ≤ D₂ := by rw [← sq_abs]; exact h2 τ
    linarith
  obtain ⟨C, hC⟩ := hG_bd
  have hG_int : Integrable G :=
    integrable_inv_one_add_sq.const_mul C |>.mono' hG_cont.aestronglyMeasurable
      (Eventually.of_forall fun τ => by simpa [div_eq_mul_inv] using hC τ)
  -- Relate `𝓕 g s = G (2 * π * s)` and apply `Continuous.fourierInv_fourier_eq`.
  have hFg : ∀ s : ℝ, 𝓕 g s = G (2 * Real.pi * s) := fun s => by
    rw [Real.fourier_real_eq]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  have hFg_int : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun s => G (2 * Real.pi * s) from funext hFg]
    exact hG_int.comp_mul_left' (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hinv := congrFun (hg.continuous.fourierInv_fourier_eq hg_int hFg_int) r
  have hfinv_eq : 𝓕⁻ (𝓕 g) r = 𝓕 (𝓕 g) (-r) := by
    rw [Real.fourierInv_eq_fourier_neg]
  rw [hfinv_eq, Real.fourier_real_eq] at hinv
  have hmatch :
      (∫ s : ℝ, G (2 * Real.pi * s) *
        Complex.exp (Complex.I * r * ((2 * Real.pi * s : ℝ) : ℂ))) = g r := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [hFg s, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  -- Substitute `τ = 2 * π * s` via `Measure.integral_comp_mul_left`.
  have hsub := Measure.integral_comp_mul_left
    (fun τ : ℝ => G τ * Complex.exp (Complex.I * r * τ)) (a := 2 * Real.pi)
  have hpos : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := abs_of_pos (inv_pos.mpr Real.two_pi_pos)
  rw [hpos, Complex.real_smul, hmatch] at hsub
  refine ⟨hG_int, ?_⟩
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  calc ∫ τ : ℝ, G τ * Complex.exp (Complex.I * r * τ)
      = (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) *
          ∫ τ : ℝ, G τ * Complex.exp (Complex.I * r * τ)) := by
        rw [← mul_assoc]; push_cast; rw [mul_inv_cancel₀ hpi_ne, one_mul]
    _ = (2 * Real.pi : ℂ) * g r := by rw [← hsub]

/-! ### Verify `IsHormanderProduct u v 0` and assemble `disproof` -/

private noncomputable def distU : Distribution 2 :=
  mkFiberDist false psi psi_contDiff psi_hasCompactSupport psi_tsupport

private noncomputable def distV : Distribution 2 :=
  mkFiberDist true phi phi_contDiff phi_hasCompactSupport phi_tsupport

private lemma hormanderProduct_uv_zero :
    Distribution.IsHormanderProduct distU distV (Distribution.zero 2) := by
  intro _
  refine ⟨Set.univ, isOpen_univ, trivial, fun χ₁ χ₂ _ _ ξ => ?_⟩
  -- Express `distU.locFourier χ₁ η` and `distV.locFourier χ₂ (ξ - η)`.
  let g (k : ℕ) (y : ℝ) : ℂ := (psi k y : ℂ) * χ₁.1 ![denseSeq k, y]
  let h (m : ℕ) (x : ℝ) : ℂ := (phi m x : ℂ) * χ₂.1 ![x, denseSeq m]
  let G (k : ℕ) (τ : ℝ) : ℂ := ∫ y : ℝ, g k y * Complex.exp (-Complex.I * y * τ)
  let H (m : ℕ) (τ : ℝ) : ℂ := ∫ x : ℝ, h m x * Complex.exp (-Complex.I * x * τ)
  let c (k : ℕ) : ℝ := mkWeight psi k
  let d (m : ℕ) : ℝ := mkWeight phi m
  obtain ⟨C₁, hC₁, hdec₁⟩ := fourier1D_decay 1 psi_contDiff psi_hasCompactSupport psi_tsupport false χ₁
  obtain ⟨C₂, hC₂, hdec₂⟩ := fourier1D_decay 1 phi_contDiff phi_hasCompactSupport phi_tsupport true χ₂
  have hu_eq : ∀ η : Fin 2 → ℝ, distU.locFourier χ₁ η =
      ∑' k : ℕ, (c k : ℂ) * Complex.exp (-Complex.I * denseSeq k * η 0) * G k (η 1) :=
    fun η => mkFiberDist_locFourier false psi_contDiff psi_hasCompactSupport psi_tsupport χ₁ η
  have hv_eq : ∀ η : Fin 2 → ℝ, distV.locFourier χ₂ (ξ - η) =
      ∑' m : ℕ, (d m : ℂ) * Complex.exp (-Complex.I * denseSeq m * ((ξ 1 - η 1 : ℝ) : ℂ)) *
        H m (ξ 0 - η 0) :=
    fun η => mkFiberDist_locFourier true phi_contDiff phi_hasCompactSupport phi_tsupport χ₂ (ξ - η)
  have hIcc_fin : volume (Set.Icc (-1 : ℝ) 2) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  -- Identify `Fin 2 → ℝ` with `ℝ × ℝ` via `MeasurableEquiv.finTwoArrow`.
  have hg_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k) := fun k =>
    (Complex.ofRealCLM.contDiff.comp (psi_contDiff k)).mul (χ₁.2.1.comp (contDiff_mkPt false _))
  have hh_cd : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (h m) := fun m =>
    (Complex.ofRealCLM.contDiff.comp (phi_contDiff m)).mul (χ₂.2.1.comp (contDiff_mkPt true _))
  have hg_supp : ∀ k, tsupport (g k) ⊆ Set.Icc (-1 : ℝ) 2 := fun k =>
    closure_minimal (fun t ht => psi_tsupport k (subset_closure fun h0 => ht (by simp [g, h0])))
      isClosed_Icc
  have hh_supp : ∀ m, tsupport (h m) ⊆ Set.Icc (-1 : ℝ) 2 := fun m =>
    closure_minimal (fun t ht => phi_tsupport m (subset_closure fun h0 => ht (by simp [h, h0])))
      isClosed_Icc
  have hG_cont : ∀ k, Continuous (G k) := fun k => by
    have hz : G k = fun τ : ℝ =>
        ∫ y in Set.Icc (-1 : ℝ) 2, g k y * Complex.exp (-Complex.I * y * (τ : ℂ)) :=
      funext fun τ => (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport fun hm => hy (hg_supp k hm), zero_mul]).symm
    rw [hz]
    have hcs : HasCompactSupport (g k) :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport (g k)) (hg_supp k)
    obtain ⟨M, hM⟩ := (hg_cd k).continuous.bounded_above_of_compact_support hcs
    refine continuous_of_dominated (bound := fun _ => M)
      (fun _ => ((hg_cd k).continuous.mul (by fun_prop)).aestronglyMeasurable)
      (fun τ => Eventually.of_forall fun y => ?_)
      (integrableOn_const hIcc_fin.ne)
      (Eventually.of_forall fun _ => by fun_prop)
    have hexp : ‖Complex.exp (-Complex.I * y * τ)‖ = 1 := by
      rw [show -Complex.I * (y : ℂ) * (τ : ℂ) = ((-(y * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, mul_one]; exact hM y
  have hH_cont : ∀ m, Continuous (H m) := fun m => by
    have hz : H m = fun τ : ℝ =>
        ∫ x in Set.Icc (-1 : ℝ) 2, h m x * Complex.exp (-Complex.I * x * (τ : ℂ)) :=
      funext fun τ => (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun hm => hx (hh_supp m hm), zero_mul]).symm
    rw [hz]
    have hcs : HasCompactSupport (h m) :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport (h m)) (hh_supp m)
    obtain ⟨M, hM⟩ := (hh_cd m).continuous.bounded_above_of_compact_support hcs
    refine continuous_of_dominated (bound := fun _ => M)
      (fun _ => ((hh_cd m).continuous.mul (by fun_prop)).aestronglyMeasurable)
      (fun τ => Eventually.of_forall fun x => ?_)
      (integrableOn_const hIcc_fin.ne)
      (Eventually.of_forall fun _ => by fun_prop)
    have hexp : ‖Complex.exp (-Complex.I * x * τ)‖ = 1 := by
      rw [show -Complex.I * (x : ℂ) * (τ : ℂ) = ((-(x * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp, mul_one]; exact hM x
  -- Dominating integrable bound on `Fin 2 → ℝ`: `(C₂ / (1 + (ξ 0 - η 0)^2)) * (C₁ / (1 + (η 1)^2))`.
  let dom (η : Fin 2 → ℝ) : ℝ :=
    (C₂ / (1 + (ξ 0 - η 0) ^ 2)) * (C₁ / (1 + (η 1) ^ 2))
  have hdom_int : Integrable dom := by
    have hi0 : Integrable (fun s : ℝ => C₂ / (1 + (ξ 0 - s) ^ 2)) := by
      simpa [div_eq_mul_inv] using
        (integrable_inv_one_add_sq.const_mul C₂).comp_sub_left (ξ 0)
    have hi1 : Integrable (fun s : ℝ => C₁ / (1 + s ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul C₁
    have hprod : Integrable (fun p : ℝ × ℝ => (C₂ / (1 + (ξ 0 - p.1) ^ 2)) * (C₁ / (1 + p.2 ^ 2))) :=
      hi0.mul_prod hi1
    exact (volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _) |>.mpr hprod
  -- Partial products `P_N(η)` converge pointwise to `locFourier u χ₁ η * locFourier v χ₂ (ξ - η)`
  -- and each `P_N` has `‖P_N η‖ ≤ dom η` and integral `0`.
  let uTerm (k : ℕ) (η : Fin 2 → ℝ) : ℂ :=
    (c k : ℂ) * Complex.exp (-Complex.I * denseSeq k * η 0) * G k (η 1)
  let vTerm (m : ℕ) (η : Fin 2 → ℝ) : ℂ :=
    (d m : ℂ) * Complex.exp (-Complex.I * denseSeq m * ((ξ 1 - η 1 : ℝ) : ℂ)) * H m (ξ 0 - η 0)
  have hu_norm : ∀ k η, ‖uTerm k η‖ = c k * ‖G k (η 1)‖ := fun k η => by
    have hexp : ‖Complex.exp (-Complex.I * denseSeq k * η 0)‖ = 1 := by
      rw [show -Complex.I * (denseSeq k : ℂ) * (η 0 : ℂ) =
        ((-(denseSeq k * η 0) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mkWeight_pos psi_contDiff psi_hasCompactSupport k).le, hexp, mul_one]
  have hv_norm : ∀ m η, ‖vTerm m η‖ = d m * ‖H m (ξ 0 - η 0)‖ := fun m η => by
    have hexp : ‖Complex.exp (-Complex.I * denseSeq m * ((ξ 1 - η 1 : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * (denseSeq m : ℂ) * ((ξ 1 - η 1 : ℝ) : ℂ) =
        ((-(denseSeq m * (ξ 1 - η 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mkWeight_pos phi_contDiff phi_hasCompactSupport m).le, hexp, mul_one]
  have hu_sum : ∀ η, Summable (fun k => ‖uTerm k η‖) := fun η => by
    simp_rw [hu_norm]
    have hs := summable_fiberTerm false psi_contDiff psi_hasCompactSupport psi_tsupport
      (χ₁.fourierTwist η)
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mkWeight_pos psi_contDiff psi_hasCompactSupport k).le (norm_nonneg _))
      (fun k => le_of_eq ?_) hs.norm
    rw [← hu_norm k η]
    simp only [uTerm, fiberTerm, TestFun.fourierTwist, TestFun.fourierPhase, G, g, c]
    have hint : (∫ t : ℝ, (psi k t : ℂ) * (χ₁.1 (mkPt false (denseSeq k) t) *
          Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt false (denseSeq k) t j * η j : ℝ) : ℂ)))) =
        Complex.exp (-Complex.I * denseSeq k * η 0) *
          ∫ y : ℝ, (psi k y : ℂ) * χ₁.1 ![denseSeq k, y] * Complex.exp (-Complex.I * y * η 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hp : Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt false (denseSeq k) y j * η j : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * denseSeq k * η 0) * Complex.exp (-Complex.I * y * η 1) := by
        rw [← Complex.exp_add]; congr 1; rw [Fin.sum_univ_two]; simp [mkPt]; ring
      dsimp only; rw [hp]; simp [mkPt]; ring
    rw [hint, ← mul_assoc]
  have hv_sum : ∀ η, Summable (fun m => ‖vTerm m η‖) := fun η => by
    simp_rw [hv_norm]
    have hs := summable_fiberTerm true phi_contDiff phi_hasCompactSupport phi_tsupport
      (χ₂.fourierTwist (ξ - η))
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (mkWeight_pos phi_contDiff phi_hasCompactSupport m).le (norm_nonneg _))
      (fun m => le_of_eq ?_) hs.norm
    rw [← hv_norm m η]
    simp only [vTerm, fiberTerm, TestFun.fourierTwist, TestFun.fourierPhase, H, h, d, Pi.sub_apply]
    have hint : (∫ t : ℝ, (phi m t : ℂ) * (χ₂.1 (mkPt true (denseSeq m) t) *
          Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt true (denseSeq m) t j * (ξ j - η j) : ℝ) : ℂ)))) =
        Complex.exp (-Complex.I * denseSeq m * ((ξ 1 - η 1 : ℝ) : ℂ)) *
          ∫ x : ℝ, (phi m x : ℂ) * χ₂.1 ![x, denseSeq m] *
            Complex.exp (-Complex.I * x * ((ξ 0 - η 0 : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hp : Complex.exp (-Complex.I * ((∑ j : Fin 2, mkPt true (denseSeq m) x j * (ξ j - η j) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * denseSeq m * ((ξ 1 - η 1 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * x * ((ξ 0 - η 0 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; rw [Fin.sum_univ_two]; simp [mkPt]; ring
      dsimp only; rw [hp]; simp [mkPt]; ring
    rw [hint, ← mul_assoc]
  let P (N : ℕ) (η : Fin 2 → ℝ) : ℂ :=
    (∑ k ∈ Finset.range N, uTerm k η) * (∑ m ∈ Finset.range N, vTerm m η)
  have hP_cont : ∀ N, Continuous (P N) := fun N =>
    (continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (by fun_prop)).mul ((hG_cont k).comp (continuous_apply 1))).mul
    (continuous_finsetSum _ fun m _ =>
      (continuous_const.mul (by fun_prop)).mul
        ((hH_cont m).comp (continuous_const.sub (continuous_apply 0))))
  have hP_tend : ∀ η, Tendsto (fun N => P N η) atTop
      (𝓝 (distU.locFourier χ₁ η * distV.locFourier χ₂ (ξ - η))) := fun η => by
    rw [hu_eq η, hv_eq η]
    exact ((hu_sum η).of_norm.hasSum.tendsto_sum_nat).mul
      ((hv_sum η).of_norm.hasSum.tendsto_sum_nat)
  have hdec₁' : ∀ τ : ℝ, ∑' k : ℕ, c k * ‖G k τ‖ ≤ C₁ / (1 + τ ^ 2) := fun τ => by
    have hd := hdec₁ τ; rw [pow_one] at hd; exact hd
  have hdec₂' : ∀ τ : ℝ, ∑' m : ℕ, d m * ‖H m τ‖ ≤ C₂ / (1 + τ ^ 2) := fun τ => by
    have hd := hdec₂ τ; rw [pow_one] at hd; exact hd
  have hP_bd : ∀ N η, ‖P N η‖ ≤ dom η := fun N η => by
    rw [norm_mul]
    have h1 : ‖∑ k ∈ Finset.range N, uTerm k η‖ ≤ C₁ / (1 + (η 1) ^ 2) :=
      (norm_sum_le _ _).trans <|
        ((hu_sum η).sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _).trans <| by
          simp_rw [hu_norm]; exact hdec₁' (η 1)
    have h2 : ‖∑ m ∈ Finset.range N, vTerm m η‖ ≤ C₂ / (1 + (ξ 0 - η 0) ^ 2) :=
      (norm_sum_le _ _).trans <|
        ((hv_sum η).sum_le_tsum (Finset.range N) fun _ _ => norm_nonneg _).trans <| by
          simp_rw [hv_norm]; exact hdec₂' (ξ 0 - η 0)
    calc ‖∑ k ∈ Finset.range N, uTerm k η‖ * ‖∑ m ∈ Finset.range N, vTerm m η‖
        ≤ (C₁ / (1 + (η 1) ^ 2)) * (C₂ / (1 + (ξ 0 - η 0) ^ 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hC₁ (by positivity))
      _ = dom η := mul_comm _ _
  -- Every single pair `(k, m)` integrates to `0` by 1D Fourier inversion + `phi_mul_psi_zero`.
  have hpair_zero : ∀ k m : ℕ, ∫ η : Fin 2 → ℝ, uTerm k η * vTerm m η = 0 := fun k m => by
    obtain ⟨hG_int, hG_inv⟩ := hormander_fourier_inv_1D (g k) (hg_cd k) (hg_supp k) (denseSeq m)
    obtain ⟨hH_int, hH_inv⟩ := hormander_fourier_inv_1D (h m) (hh_cd m) (hh_supp m) (denseSeq k)
    let f0 (s : ℝ) : ℂ := H m (ξ 0 - s) * Complex.exp (-Complex.I * denseSeq k * s)
    let f1 (s : ℝ) : ℂ := G k s * Complex.exp (Complex.I * denseSeq m * s)
    have hrewrite : ∀ η : Fin 2 → ℝ, uTerm k η * vTerm m η =
        ((c k : ℂ) * (d m : ℂ) * Complex.exp (-Complex.I * denseSeq m * ξ 1)) *
          (f0 (η 0) * f1 (η 1)) := fun η => by
      simp only [uTerm, vTerm, f0, f1]
      have hexp : Complex.exp (-Complex.I * denseSeq m * ((ξ 1 - η 1 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * denseSeq m * ξ 1) * Complex.exp (Complex.I * denseSeq m * η 1) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hrewrite]
    have hfin2 : (∫ η : Fin 2 → ℝ, f0 (η 0) * f1 (η 1)) =
        (∫ s : ℝ, f0 s) * (∫ s : ℝ, f1 s) :=
      ((volume_preserving_finTwoArrow ℝ).integral_comp
        (MeasurableEquiv.measurableEmbedding _) (fun p : ℝ × ℝ => f0 p.1 * f1 p.2)).trans
        (integral_prod_mul (μ := volume) (ν := volume) f0 f1)
    rw [integral_const_mul, hfin2]
    -- Compute `∫ f1 = (2π) * g k (denseSeq m)` and `∫ f0 = (2π) e^{-i q_k ξ_0} * h m (denseSeq k)`.
    have hf1 : ∫ s : ℝ, f1 s = (2 * Real.pi : ℂ) * g k (denseSeq m) := hG_inv
    have hf0 : ∫ s : ℝ, f0 s =
        Complex.exp (-Complex.I * denseSeq k * ξ 0) * ((2 * Real.pi : ℂ) * h m (denseSeq k)) := by
      have hsub := integral_sub_left_eq_self
        (fun τ : ℝ => H m τ * Complex.exp (-Complex.I * denseSeq k * ((ξ 0 - τ : ℝ) : ℂ)))
        volume (ξ 0)
      change (∫ s : ℝ, H m (ξ 0 - s) * Complex.exp (-Complex.I * denseSeq k * s)) = _
      have heq : (fun s : ℝ => H m (ξ 0 - s) * Complex.exp (-Complex.I * denseSeq k * s)) =
          fun s => H m (ξ 0 - s) *
            Complex.exp (-Complex.I * denseSeq k * ((ξ 0 - (ξ 0 - s) : ℝ) : ℂ)) :=
        funext fun s => by congr 2; push_cast; ring
      rw [heq, hsub]
      have hsplit :
          (fun τ : ℝ => H m τ * Complex.exp (-Complex.I * denseSeq k * ((ξ 0 - τ : ℝ) : ℂ))) =
          fun τ => Complex.exp (-Complex.I * denseSeq k * ξ 0) *
            (H m τ * Complex.exp (Complex.I * denseSeq k * τ)) := funext fun τ => by
        have : Complex.exp (-Complex.I * denseSeq k * ((ξ 0 - τ : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * denseSeq k * ξ 0) *
              Complex.exp (Complex.I * denseSeq k * τ) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      rw [hsplit, integral_const_mul, hH_inv]
    rw [hf0, hf1]
    have hgh : h m (denseSeq k) * g k (denseSeq m) = 0 := by
      simp only [g, h]
      have h0 : (phi m (denseSeq k) : ℂ) * (psi k (denseSeq m) : ℂ) = 0 := by
        rw [← Complex.ofReal_mul, phi_mul_psi_zero, Complex.ofReal_zero]
      calc (phi m (denseSeq k) : ℂ) * χ₂.1 ![denseSeq k, denseSeq m] *
            ((psi k (denseSeq m) : ℂ) * χ₁.1 ![denseSeq k, denseSeq m])
          = ((phi m (denseSeq k) : ℂ) * (psi k (denseSeq m) : ℂ)) *
              (χ₂.1 ![denseSeq k, denseSeq m] * χ₁.1 ![denseSeq k, denseSeq m]) := by ring
        _ = 0 := by rw [h0, zero_mul]
    linear_combination ((c k : ℂ) * (d m : ℂ) * Complex.exp (-Complex.I * denseSeq m * ξ 1) *
      Complex.exp (-Complex.I * denseSeq k * ξ 0) * (2 * Real.pi : ℂ) ^ 2) * hgh
  have hpair_int : ∀ k m : ℕ, Integrable (fun η : Fin 2 → ℝ => uTerm k η * vTerm m η) := fun k m =>
    hdom_int.mono'
      (((continuous_const.mul (by fun_prop)).mul ((hG_cont k).comp (continuous_apply 1))).mul
        ((continuous_const.mul (by fun_prop)).mul
          ((hH_cont m).comp (continuous_const.sub (continuous_apply 0))))).aestronglyMeasurable
      (Eventually.of_forall fun η => by
        rw [norm_mul]
        have h1 : ‖uTerm k η‖ ≤ C₁ / (1 + (η 1) ^ 2) :=
          ((hu_sum η).le_tsum k fun _ _ => norm_nonneg _).trans
            (by simp_rw [hu_norm]; exact hdec₁' (η 1))
        have h2 : ‖vTerm m η‖ ≤ C₂ / (1 + (ξ 0 - η 0) ^ 2) :=
          ((hv_sum η).le_tsum m fun _ _ => norm_nonneg _).trans
            (by simp_rw [hv_norm]; exact hdec₂' (ξ 0 - η 0))
        simpa [dom, mul_comm] using
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hC₁ (by positivity)))
  have hP_zero : ∀ N, ∫ η : Fin 2 → ℝ, P N η = 0 := fun N => by
    have hexp : (fun η : Fin 2 → ℝ => P N η) =
        fun η => ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, uTerm k η * vTerm m η :=
      funext fun η => Finset.sum_mul_sum _ _ _ _
    rw [hexp, integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun m _ => hpair_int k m]
    exact Finset.sum_eq_zero fun k _ => by
      rw [integral_finsetSum _ fun m _ => hpair_int k m]
      exact Finset.sum_eq_zero fun m _ => hpair_zero k m
  have hmeas_lim : AEStronglyMeasurable
      (fun η : Fin 2 → ℝ => distU.locFourier χ₁ η * distV.locFourier χ₂ (ξ - η)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hP_cont N).aestronglyMeasurable)
      (Eventually.of_forall hP_tend)
  have hlim_bd : ∀ η, ‖distU.locFourier χ₁ η * distV.locFourier χ₂ (ξ - η)‖ ≤ dom η := fun η =>
    le_of_tendsto ((hP_tend η).norm) (Eventually.of_forall fun N => hP_bd N η)
  have hint_lim : Integrable
      (fun η : Fin 2 → ℝ => distU.locFourier χ₁ η * distV.locFourier χ₂ (ξ - η)) :=
    hdom_int.mono' hmeas_lim (Eventually.of_forall hlim_bd)
  have htend_int : Tendsto (fun N => ∫ η : Fin 2 → ℝ, P N η) atTop
      (𝓝 (∫ η : Fin 2 → ℝ, distU.locFourier χ₁ η * distV.locFourier χ₂ (ξ - η))) :=
    tendsto_integral_of_dominated_convergence dom
      (fun N => (hP_cont N).aestronglyMeasurable) hdom_int
      (fun N => Eventually.of_forall (hP_bd N)) (Eventually.of_forall hP_tend)
  simp_rw [hP_zero] at htend_int
  have hint_zero : (∫ η : Fin 2 → ℝ, distU.locFourier χ₁ η * distV.locFourier χ₂ (ξ - η)) = 0 :=
    tendsto_nhds_unique htend_int tendsto_const_nhds
  refine ⟨hint_lim, ?_⟩
  rw [hint_zero, mul_zero]; rfl

/-- Helper: every nonempty open subinterval `(a, b) ⊆ [0, 1]` contains a point avoiding any finite
set `s : Finset ℕ`. -/
private lemma exists_in_Ioo_avoiding (s : Finset ℕ) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ i ∈ s, t ≠ denseSeq i := by
  let S : Finset ℝ := s.image denseSeq
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨t, ht, hnot⟩ := (hinf.sdiff S.finite_toSet).nonempty
  exact ⟨t, ht, fun i hi h => hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, h.symm⟩))⟩

private theorem main_false : ¬ (type_of% @OMA.S_mo_426431.main) := by
  intro hmain
  have hu_cpt : distU.HasCompactDistSupport :=
    mkFiberDist_compactSupport false psi_contDiff psi_hasCompactSupport psi_tsupport
  have hv_cpt : distV.HasCompactDistSupport :=
    mkFiberDist_compactSupport true phi_contDiff phi_hasCompactSupport phi_tsupport
  have hdisj : Disjoint distU.wavefrontSet distV.wavefrontSet := by
    rw [Set.disjoint_left]
    rintro ⟨x, ξ⟩ hu hv
    have h1 : ξ 1 = 0 := by
      simpa using mkFiberDist_wavefront false psi_contDiff psi_hasCompactSupport psi_tsupport hu
    have h0 : ξ 0 = 0 := by
      simpa using mkFiberDist_wavefront true phi_contDiff phi_hasCompactSupport phi_tsupport hv
    refine hu.1 (funext fun i => ?_)
    fin_cases i <;> assumption
  have hanti : ∀ x ξ : Fin 2 → ℝ, (x, ξ) ∈ distU.wavefrontSet → (x, -ξ) ∉ distV.wavefrontSet := by
    intro x ξ hu hv
    have h1 : ξ 1 = 0 := by
      simpa using mkFiberDist_wavefront false psi_contDiff psi_hasCompactSupport psi_tsupport hu
    have h0 : (-ξ) 0 = 0 := by
      simpa using mkFiberDist_wavefront true phi_contDiff phi_hasCompactSupport phi_tsupport hv
    have h0' : ξ 0 = 0 := neg_eq_zero.mp h0
    refine hu.1 (funext fun i => ?_)
    fin_cases i <;> assumption
  obtain ⟨_, hdense⟩ := hmain 2 (by norm_num) distU distV hu_cpt hv_cpt hdisj hanti
    hormanderProduct_uv_zero
  let sq : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1
  have hsq_open : IsOpen sq := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hsq_ne : sq.Nonempty := ⟨![1 / 2, 1 / 2], fun i _ => by fin_cases i <;> norm_num⟩
  obtain ⟨x, hxsq, hxun⟩ := hdense.inter_open_nonempty sq hsq_open hsq_ne
  have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := hxsq 0 trivial
  have hx1 : x 1 ∈ Set.Ioo (0 : ℝ) 1 := hxsq 1 trivial
  have hxu : x ∈ distU.distSupport :=
    unitSquare_subset_support false psi_contDiff psi_hasCompactSupport psi_tsupport psi_nonneg
      (fun k a b ha hab hb => by
        obtain ⟨t, ht, hne⟩ := exists_in_Ioo_avoiding (Finset.range (k + 1)) hab
        refine ⟨t, ht, ?_⟩
        simp only [psi]
        rw [chi0_one_of_mem ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, one_mul]
        exact Finset.prod_pos fun m hm => sq_pos_of_ne_zero (sub_ne_zero.mpr (hne m hm)))
      hx0 hx1
  have hxv : x ∈ distV.distSupport :=
    unitSquare_subset_support true phi_contDiff phi_hasCompactSupport phi_tsupport phi_nonneg
      (fun m a b ha hab hb => by
        obtain ⟨t, ht, hne⟩ := exists_in_Ioo_avoiding (Finset.range m) hab
        refine ⟨t, ht, ?_⟩
        simp only [phi]
        rw [chi0_one_of_mem ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, one_mul]
        exact Finset.prod_pos fun k hk => sq_pos_of_ne_zero (sub_ne_zero.mpr (hne k hk)))
      hx0 hx1
  rcases hxun with hnu | hnv
  · exact hnu hxu
  · exact hnv hxv


end OMA.P_mo_426431

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426431.main) :=
  OMA.P_mo_426431.main_false
