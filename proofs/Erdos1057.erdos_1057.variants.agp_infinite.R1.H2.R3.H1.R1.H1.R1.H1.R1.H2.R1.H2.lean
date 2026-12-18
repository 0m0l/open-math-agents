import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Step of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H2.R1` (the parity-system count): `H2`, the Halász–Montgomery duality inequality for the zero detector.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `GramFunction.halasz_duality_frozen` and its dependencies),
used with the author permission; flattened into one file by the submitter.
-/
section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
noncomputable def Rpar (D : ℝ) : ℝ := D ^ (1/100 : ℝ)
noncomputable def M0par (D : ℝ) : ℝ := D ^ (3/5 : ℝ)
noncomputable def z1par (D : ℝ) : ℝ := D ^ (31/50 : ℝ)
noncomputable def z2par (D : ℝ) : ℝ := D ^ (63/100 : ℝ)
noncomputable def Xpar (D : ℝ) : ℝ := D ^ (6/5 : ℝ)
noncomputable def ellpar (D : ℝ) : ℝ := (1/100) * Real.log D
lemma posLog_of_le_one {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) : Real.posLog x = 0 := by
  simp only [Real.posLog, max_eq_left_iff]
  exact Real.log_nonpos h0 hx
lemma posLog_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.posLog x = Real.log x := by
  simp only [Real.posLog, max_eq_right_iff]
  exact Real.log_nonneg hx
lemma posLog_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    Real.posLog (x * c) ≤ Real.posLog x + Real.log c := by
  rcases le_or_gt (x * c) 1 with h | h
  · rw [posLog_of_le_one (by positivity) h]
    exact add_nonneg Real.posLog_nonneg (Real.log_nonneg hc)
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h0 | h0
      · exact h0
      · exfalso; rw [← h0, zero_mul] at h; exact absurd h (by norm_num)
    rw [posLog_of_one_le h.le, Real.log_mul (ne_of_gt hx0) (by linarith)]
    have hlx : Real.log x ≤ Real.posLog x := by
      simp only [Real.posLog]
      exact le_max_right _ _
    linarith
noncomputable def bvLam (z1 z2 : ℝ) (δ : ℕ) : ℝ :=
  (μ δ : ℝ) * (Real.posLog (z2 / δ) - Real.posLog (z1 / δ)) / Real.log (z2 / z1)
noncomputable def bvA (z1 z2 : ℝ) (n : ℕ) : ℝ := ∑ δ ∈ n.divisors, bvLam z1 z2 δ
lemma abs_bvLam_le_one {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (δ : ℕ) :
    |bvLam z1 z2 δ| ≤ 1 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδpos
  · simp [bvLam]
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδpos
  have hlogpos : 0 < Real.log (z2 / z1) := Real.log_pos ((one_lt_div hz1).mpr hz12)
  have hz1' : z1 ≠ 0 := ne_of_gt hz1
  have hδ' : (δ : ℝ) ≠ 0 := ne_of_gt hδR
  have hmono : Real.posLog (z1 / δ) ≤ Real.posLog (z2 / δ) :=
    Real.posLog_le_posLog (div_nonneg hz1.le hδR.le) (by gcongr)
  have hupper : Real.posLog (z2 / δ) ≤ Real.posLog (z1 / δ) + Real.log (z2 / z1) := by
    have h : z2 / (δ : ℝ) = z1 / δ * (z2 / z1) := by
      field_simp
    rw [h]
    exact posLog_mul_le (div_nonneg hz1.le hδR.le) (le_of_lt ((one_lt_div hz1).mpr hz12))
  rw [bvLam, abs_div, abs_of_pos hlogpos, div_le_one hlogpos, abs_mul]
  have h1 : |(μ δ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |Real.posLog (z2 / δ) - Real.posLog (z1 / δ)| ≤ Real.log (z2 / z1) := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |(μ δ : ℝ)| * |Real.posLog (z2 / δ) - Real.posLog (z1 / δ)|
      ≤ 1 * Real.log (z2 / z1) := mul_le_mul h1 h2 (abs_nonneg _) one_pos.le
    _ = Real.log (z2 / z1) := one_mul _
noncomputable def fmp (n : ℕ) : ℝ := (μ n : ℝ) * (n.totient : ℝ)
noncomputable def psi (r n : ℕ) : ℝ := fmp (Nat.gcd r n)
lemma abs_fmp_le_totient (n : ℕ) : |fmp n| ≤ (n.totient : ℝ) := by
  rw [fmp, abs_mul]
  have h1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc |(μ n : ℝ)| * |(n.totient : ℝ)| ≤ 1 * |(n.totient : ℝ)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (n.totient : ℝ) := by rw [one_mul, abs_of_nonneg (by positivity)]
lemma abs_psi_le {r : ℕ} (hr : r ≠ 0) (n : ℕ) : |psi r n| ≤ (r : ℝ) := by
  refine (abs_fmp_le_totient _).trans ?_
  have h1 : (Nat.gcd r n).totient ≤ Nat.gcd r n := Nat.totient_le _
  have h2 : Nat.gcd r n ≤ r := Nat.gcd_le_left n (Nat.pos_of_ne_zero hr)
  exact_mod_cast h1.trans h2
open scoped Classical in
noncomputable def Rset (N : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊R⌋₊).filter fun r => Squarefree r ∧ r.Coprime N
noncomputable def Pfun (N : ℕ) (R : ℝ) (n : ℕ) : ℝ := ∑ r ∈ Rset N R, psi r n / r
lemma mem_Rset {N : ℕ} {R : ℝ} {r : ℕ} :
    r ∈ Rset N R ↔ (1 ≤ r ∧ r ≤ ⌊R⌋₊) ∧ Squarefree r ∧ r.Coprime N := by
  classical
  simp [Rset, Finset.mem_filter, Finset.mem_Icc]
lemma card_Rset_le (N : ℕ) (R : ℝ) : (Rset N R).card ≤ ⌊R⌋₊ := by
  classical
  calc (Rset N R).card ≤ (Finset.Icc 1 ⌊R⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊R⌋₊ := by rw [Nat.card_Icc]; omega
lemma abs_Pfun_le (N : ℕ) (R : ℝ) (n : ℕ) : |Pfun N R n| ≤ (⌊R⌋₊ : ℝ) := by
  calc |Pfun N R n| ≤ ∑ r ∈ Rset N R, |psi r n / r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Rset N R, 1 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Rset.mp hr).1.1
        have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
        rw [abs_div, abs_of_pos hrR, div_le_one hrR]
        exact abs_psi_le (by omega) n
    _ = (Rset N R).card := by simp
    _ ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast card_Rset_le N R
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
end LSeriesFactorisation
noncomputable def Wwin (M0 X ell : ℝ) (n : ℕ) : ℝ :=
  (1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η))
    - (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
lemma continuous_windowIntegrand (n : ℕ) :
    Continuous fun η : ℝ => Real.exp (-(n : ℝ) / Real.exp η) :=
  Real.continuous_exp.comp
    (continuous_const.div Real.continuous_exp fun x => (Real.exp_pos x).ne')
lemma exp_sub_exp_le_Wwin {M0 X ell : ℝ} (hM0 : 0 < M0) (hX : 0 < X) (hell : 0 < ell)
    (n : ℕ) :
    Real.exp (-(n : ℝ) / X) - Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) ≤ Wwin M0 X ell n := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => Real.exp (-(n : ℝ) / Real.exp η))
      MeasureTheory.volume a b := fun a b => (continuous_windowIntegrand n).intervalIntegrable a b
  have h1 : ell * Real.exp (-(n : ℝ) / X)
      ≤ ∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η) := by
    have hmono : ∀ η ∈ Set.Icc (Real.log X) (Real.log X + ell),
        Real.exp (-(n : ℝ) / X) ≤ Real.exp (-(n : ℝ) / Real.exp η) := by
      intro η hη
      have hXη : X ≤ Real.exp η := by
        calc X = Real.exp (Real.log X) := (Real.exp_log hX).symm
          _ ≤ Real.exp η := Real.exp_le_exp.mpr hη.1
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hX hXη
    calc ell * Real.exp (-(n : ℝ) / X)
        = ∫ _η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / X) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
            (intervalIntegrable_const) (hint _ _) hmono
  have h2 : (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
      ≤ ell * Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
    have hmono : ∀ ξ ∈ Set.Icc (Real.log M0) (Real.log M0 + ell),
        Real.exp (-(n : ℝ) / Real.exp ξ) ≤ Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
      intro ξ hξ
      have hMξ : Real.exp ξ ≤ M0 * Real.exp ell := by
        calc Real.exp ξ ≤ Real.exp (Real.log M0 + ell) := Real.exp_le_exp.mpr hξ.2
          _ = M0 * Real.exp ell := by rw [Real.exp_add, Real.exp_log hM0]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos ξ) hMξ
    calc (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
        ≤ ∫ _ξ in Real.log M0..(Real.log M0 + ell),
            Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) :=
          intervalIntegral.integral_mono_on (by linarith) (hint _ _)
            (intervalIntegrable_const) hmono
      _ = ell * Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  rw [Wwin, sub_le_sub_iff]
  have e1 : Real.exp (-(n : ℝ) / X) ≤ (1 / ell)
      * ∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η) := by
    calc Real.exp (-(n : ℝ) / X) = (1 / ell) * (ell * Real.exp (-(n : ℝ) / X)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : (1 / ell)
      * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
      ≤ Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
    calc (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell),
            Real.exp (-(n : ℝ) / Real.exp ξ))
        ≤ (1 / ell) * (ell * Real.exp (-(n : ℝ) / (M0 * Real.exp ell))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by field_simp
  linarith
lemma Wwin_pos {M0 X ell : ℝ} (hM0 : 0 < M0) (hell : 0 < ell)
    (hlt : M0 * Real.exp ell < X) {n : ℕ} (hn : 1 ≤ n) : 0 < Wwin M0 X ell n := by
  have hX : 0 < X := lt_trans (by positivity) hlt
  refine lt_of_lt_of_le ?_ (exp_sub_exp_le_Wwin hM0 hX hell n)
  rw [sub_pos]
  refine Real.exp_lt_exp.mpr ?_
  rw [neg_div, neg_div, neg_lt_neg_iff]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_lt_div_of_pos_left hnpos (by positivity) hlt
noncomputable def bMaj (N : ℕ) (R M0 X ell : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (Pfun N R n) ^ 2 * Wwin M0 X ell n
noncomputable def cDet (N : ℕ) (z1 z2 R X σ : ℝ) (n : ℕ) : ℝ :=
  if z1 < (n : ℝ) then
    bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) * (n : ℝ) ^ (-σ)
  else 0
noncomputable def Fdet {N : ℕ} (χ : DirichletCharacter ℂ N) (z1 z2 R X : ℝ) (ρ : ℂ) : ℂ :=
  ∑' n : ℕ, if z1 < (n : ℝ) then
    ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
  else 0
lemma abs_bvA_le {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (n : ℕ) :
    |bvA z1 z2 n| ≤ (n : ℝ) := by
  calc |bvA z1 z2 n| ≤ ∑ δ ∈ n.divisors, |bvLam z1 z2 δ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _δ ∈ n.divisors, 1 :=
        Finset.sum_le_sum fun δ _ => abs_bvLam_le_one hz1 hz12 δ
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
              Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
          exact_mod_cast hcard
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
end TwoLine
section PLStrip
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
end RightEdge
section GammaLineOne
end GammaLineOne
section Growth
end Growth
section GammaInterp
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
end Helpers
section RectInt
end RectInt
section Winding
end Winding
section CauchyFormula
end CauchyFormula
section PerronKernel
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
end EulerFactors
section DivisorBound
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
end ZetaRep
section ZetaHelpers
end ZetaHelpers
section ZetaEdges
end ZetaEdges
section ZetaConvexity
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
open Detector
end DetectionShift
end Carmichael
end
section
namespace Carmichael
namespace GramFunction
open Complex MeasureTheory Detector DetectionShift
open scoped Real ComplexConjugate
lemma tsum_mul_le_sqrt_mul_sqrt {x y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (hx2 : Summable fun n => x n ^ 2) (hy2 : Summable fun n => y n ^ 2) :
    ∑' n, x n * y n ≤ Real.sqrt (∑' n, x n ^ 2) * Real.sqrt (∑' n, y n ^ 2) := by
  refine Real.tsum_le_of_sum_le (fun n => mul_nonneg (hx n) (hy n)) fun s => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq s x y
  have hs1 : ∑ i ∈ s, x i ^ 2 ≤ ∑' n, x n ^ 2 := hx2.sum_le_tsum s (fun n _ => sq_nonneg _)
  have hs2 : ∑ i ∈ s, y i ^ 2 ≤ ∑' n, y n ^ 2 := hy2.sum_le_tsum s (fun n _ => sq_nonneg _)
  have hA : 0 ≤ ∑' n, x n ^ 2 := tsum_nonneg fun n => sq_nonneg _
  have hB : 0 ≤ ∑' n, y n ^ 2 := tsum_nonneg fun n => sq_nonneg _
  have hs1' : 0 ≤ ∑ i ∈ s, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul hA]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  calc (∑ i ∈ s, x i * y i) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * ∑ i ∈ s, y i ^ 2 := h
    _ ≤ (∑' n, x n ^ 2) * ∑' n, y n ^ 2 := mul_le_mul hs1 hs2 (by positivity) hA
noncomputable def Fgen {N : ℕ} (c : ℕ → ℂ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, c n * χ n * (n : ℂ) ^ (-s)
noncomputable def Bgen {N : ℕ} (b : ℕ → ℝ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((b n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-s)
lemma norm_natCast_cpow_neg_le_one {n : ℕ} {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), norm_zero]; exact zero_le_one
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by simp [hs])
lemma conj_char_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℕ) :
    conj (χ n) = χ⁻¹ n := by
  rw [← MulChar.star_apply' χ (n : ZMod N)]
  rfl
lemma conj_natCast_cpow (n : ℕ) (s : ℂ) : conj ((n : ℂ) ^ (-s)) = (n : ℂ) ^ (-conj s) := by
  have h := Complex.cpow_conj (n : ℂ) (-s) (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast, map_neg] at h
  exact h.symm
lemma char_cpow_mul_conj {N : ℕ} [NeZero N] (χj χk : DirichletCharacter ℂ N) (sj sk : ℂ)
    {n : ℕ} (hn : n ≠ 0) :
    χj n * (n : ℂ) ^ (-sj) * conj (χk n * (n : ℂ) ^ (-sk))
      = (χj * χk⁻¹) n * (n : ℂ) ^ (-(sj + conj sk)) := by
  rw [map_mul, conj_char_apply, conj_natCast_cpow, MulChar.mul_apply, neg_add,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  ring
theorem halasz_duality {N : ℕ} [NeZero N] {J : Type*} [Fintype J]
    (s : J → ℂ) (χ : J → DirichletCharacter ℂ N) (hs : ∀ j, 0 ≤ (s j).re)
    (c : ℕ → ℂ) (b : ℕ → ℝ) (hb0 : b 0 = 0)
    (hb : ∀ n, 0 ≤ b n) (hbc : ∀ n, c n ≠ 0 → 0 < b n)
    (hsum : Summable fun n => ‖c n‖ ^ 2 / b n) (hbs : Summable b) :
    (∑ j, ‖Fgen c (χ j) (s j)‖) ^ 2
      ≤ (∑' n, ‖c n‖ ^ 2 / b n)
        * ∑ j, ∑ k, ‖Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k))‖ := by
  classical
  set a : ℕ → ℝ := fun n => ‖c n‖ ^ 2 / b n with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => div_nonneg (sq_nonneg _) (hb n)
  have hcn : ∀ n, ‖c n‖ = Real.sqrt (a n) * Real.sqrt (b n) := by
    intro n
    rcases eq_or_ne (c n) 0 with h0 | h0
    · simp only [ha, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, Real.sqrt_zero, zero_mul]
    · have hbn : 0 < b n := hbc n h0
      simp only [ha]
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hbn.ne', Real.sqrt_sq (norm_nonneg _)]
  have hcsum : Summable fun n => ‖c n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((hsum.add hbs).div_const 2)
    rw [hcn n]
    have h1 := Real.sq_sqrt (ha0 n)
    have h2 := Real.sq_sqrt (hb n)
    have h3 := Real.sqrt_nonneg (a n)
    have h4 := Real.sqrt_nonneg (b n)
    show Real.sqrt (a n) * Real.sqrt (b n) ≤ (a n + b n) / 2
    nlinarith [sq_nonneg (Real.sqrt (a n) - Real.sqrt (b n))]
  set F : J → ℂ := fun j => Fgen c (χ j) (s j) with hF
  set η : J → ℂ := fun j => if F j = 0 then 1 else F j / (‖F j‖ : ℂ) with hη
  have hη1 : ∀ j, ‖η j‖ = 1 := by
    intro j
    simp only [hη]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hηF : ∀ j, conj (η j) * F j = (‖F j‖ : ℂ) := by
    intro j
    simp only [hη]
    split_ifs with h
    · simp [h]
    · have hF0 : ‖F j‖ ≠ 0 := norm_ne_zero_iff.mpr h
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_div]
      congr 1
      field_simp
  have hterm : ∀ j, Summable fun n : ℕ => c n * χ j n * (n : ℂ) ^ (-(s j)) := by
    intro j
    refine Summable.of_norm_bounded hcsum fun n => ?_
    rw [norm_mul, norm_mul]
    calc ‖c n‖ * ‖χ j n‖ * ‖(n : ℂ) ^ (-(s j))‖ ≤ ‖c n‖ * 1 * 1 := by
          gcongr
          · exact (χ j).norm_le_one _
          · exact norm_natCast_cpow_neg_le_one (hs j)
      _ = ‖c n‖ := by ring
  set G : ℕ → ℂ := fun n => ∑ j, conj (η j) * (χ j n * (n : ℂ) ^ (-(s j))) with hG
  have hGle : ∀ n, ‖G n‖ ≤ Fintype.card J := by
    intro n
    simp only [hG]
    calc ‖∑ j, conj (η j) * (χ j n * (n : ℂ) ^ (-(s j)))‖
        ≤ ∑ j, ‖conj (η j) * (χ j n * (n : ℂ) ^ (-(s j)))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : J, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, hη1]
          calc 1 * (‖χ j n‖ * ‖(n : ℂ) ^ (-(s j))‖) ≤ 1 * (1 * 1) := by
                gcongr
                · exact (χ j).norm_le_one _
                · exact norm_natCast_cpow_neg_le_one (hs j)
            _ = 1 := by ring
      _ = Fintype.card J := by simp
  have hstep1 : ((∑ j, ‖F j‖ : ℝ) : ℂ) = ∑' n, c n * G n := by
    push_cast
    calc ∑ j, (‖F j‖ : ℂ) = ∑ j, conj (η j) * F j := by simp_rw [hηF]
      _ = ∑ j, ∑' n, conj (η j) * (c n * χ j n * (n : ℂ) ^ (-(s j))) := by
          simp_rw [hF, Fgen, tsum_mul_left]
      _ = ∑' n, ∑ j, conj (η j) * (c n * χ j n * (n : ℂ) ^ (-(s j))) := by
          rw [Summable.tsum_finsetSum]
          intro j _
          exact (hterm j).mul_left _
      _ = ∑' n, c n * G n := by
          refine tsum_congr fun n => ?_
          simp only [hG, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hcG : Summable fun n => ‖c n * G n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (hcsum.mul_right (Fintype.card J : ℝ))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hGle n) (norm_nonneg _)
  have hy2 : Summable fun n => (Real.sqrt (b n) * ‖G n‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (hbs.mul_right ((Fintype.card J : ℝ) ^ 2))
    rw [mul_pow, Real.sq_sqrt (hb n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hGle n) 2) (hb n)
  have hx2 : Summable fun n => (Real.sqrt (a n)) ^ 2 := by
    refine hsum.congr fun n => ?_
    rw [Real.sq_sqrt (ha0 n)]
  have hCS : ∑' n, ‖c n * G n‖
      ≤ Real.sqrt (∑' n, a n) * Real.sqrt (∑' n, b n * ‖G n‖ ^ 2) := by
    have h := tsum_mul_le_sqrt_mul_sqrt (x := fun n => Real.sqrt (a n))
      (y := fun n => Real.sqrt (b n) * ‖G n‖) (fun n => Real.sqrt_nonneg _)
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hx2 hy2
    have e1 : ∀ n, ‖c n * G n‖ = Real.sqrt (a n) * (Real.sqrt (b n) * ‖G n‖) := by
      intro n; rw [norm_mul, hcn n]; ring
    have e2 : ∀ n, (Real.sqrt (a n)) ^ 2 = a n := fun n => Real.sq_sqrt (ha0 n)
    have e3 : ∀ n, (Real.sqrt (b n) * ‖G n‖) ^ 2 = b n * ‖G n‖ ^ 2 := by
      intro n; rw [mul_pow, Real.sq_sqrt (hb n)]
    simp only [e1, e2, e3] at h ⊢
    exact h
  have hsqF : (∑ j, ‖F j‖) ^ 2 ≤ (∑' n, a n) * ∑' n, b n * ‖G n‖ ^ 2 := by
    have hA : 0 ≤ ∑' n, a n := tsum_nonneg ha0
    have hB : 0 ≤ ∑' n, b n * ‖G n‖ ^ 2 := tsum_nonneg fun n => mul_nonneg (hb n) (sq_nonneg _)
    have h1 : ∑ j, ‖F j‖ ≤ ∑' n, ‖c n * G n‖ := by
      have := norm_tsum_le_tsum_norm hcG
      rw [← hstep1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at this
      exact this
    have h2 : ∑ j, ‖F j‖ ≤ Real.sqrt ((∑' n, a n) * ∑' n, b n * ‖G n‖ ^ 2) := by
      rw [Real.sqrt_mul hA]; exact h1.trans hCS
    have h3 : 0 ≤ ∑ j, ‖F j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    calc (∑ j, ‖F j‖) ^ 2 ≤ (Real.sqrt ((∑' n, a n) * ∑' n, b n * ‖G n‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ h3 h2 2
      _ = (∑' n, a n) * ∑' n, b n * ‖G n‖ ^ 2 := Real.sq_sqrt (mul_nonneg hA hB)
  have hBterm : ∀ j k, Summable fun n : ℕ =>
      ((b n : ℝ) : ℂ) * (χ j * (χ k)⁻¹) n * (n : ℂ) ^ (-(s j + conj (s k))) := by
    intro j k
    refine Summable.of_norm_bounded hbs fun n => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb n)]
    have hre : 0 ≤ (s j + conj (s k)).re := by
      rw [Complex.add_re, Complex.conj_re]; linarith [hs j, hs k]
    calc b n * ‖(χ j * (χ k)⁻¹) n‖ * ‖(n : ℂ) ^ (-(s j + conj (s k)))‖ ≤ b n * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((χ j * (χ k)⁻¹).norm_le_one _) (hb n))
            (norm_natCast_cpow_neg_le_one hre) (norm_nonneg _) (by linarith [hb n])
      _ = b n := by ring
  have hexpand : ∀ n, ((b n * ‖G n‖ ^ 2 : ℝ) : ℂ)
      = ∑ j, ∑ k, (conj (η j) * η k)
          * (((b n : ℝ) : ℂ) * (χ j * (χ k)⁻¹) n * (n : ℂ) ^ (-(s j + conj (s k)))) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hb0]
    have hGG : ((‖G n‖ ^ 2 : ℝ) : ℂ) = G n * conj (G n) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hGG]
    simp only [hG]
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_conj]
    have := char_cpow_mul_conj (χ j) (χ k) (s j) (s k) hn
    linear_combination ((b n : ℝ) : ℂ) * conj (η j) * η k * this
  have hstep3 : ∑' n, b n * ‖G n‖ ^ 2
      ≤ ∑ j, ∑ k, ‖Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k))‖ := by
    have hsum2 : Summable fun n => b n * ‖G n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hb n) (sq_nonneg _)) (fun n => ?_)
        (hbs.mul_right ((Fintype.card J : ℝ) ^ 2))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hGle n) 2) (hb n)
    have hcast : ((∑' n, b n * ‖G n‖ ^ 2 : ℝ) : ℂ)
        = ∑ j, ∑ k, (conj (η j) * η k) * Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k)) := by
      rw [Complex.ofReal_tsum]
      simp_rw [hexpand]
      rw [Summable.tsum_finsetSum fun j _ => ?_]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Summable.tsum_finsetSum fun k _ => (hBterm j k).mul_left _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tsum_mul_left, Bgen]
      · exact summable_sum fun k _ => (hBterm j k).mul_left _
    have hnn : 0 ≤ ∑' n, b n * ‖G n‖ ^ 2 := tsum_nonneg fun n => mul_nonneg (hb n) (sq_nonneg _)
    calc ∑' n, b n * ‖G n‖ ^ 2 = ‖((∑' n, b n * ‖G n‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ j, ∑ k, (conj (η j) * η k) * Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k))‖ := by
          rw [hcast]
      _ ≤ ∑ j, ∑ k, ‖(conj (η j) * η k) * Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ = ∑ j, ∑ k, ‖Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k))‖ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, hη1, hη1, one_mul, one_mul]
  have hA : 0 ≤ ∑' n, a n := tsum_nonneg ha0
  calc (∑ j, ‖Fgen c (χ j) (s j)‖) ^ 2 = (∑ j, ‖F j‖) ^ 2 := rfl
    _ ≤ (∑' n, a n) * ∑' n, b n * ‖G n‖ ^ 2 := hsqF
    _ ≤ (∑' n, a n) * ∑ j, ∑ k, ‖Bgen b (χ j * (χ k)⁻¹) (s j + conj (s k))‖ :=
        mul_le_mul_of_nonneg_left hstep3 hA
noncomputable def Bgram (N : ℕ) (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N) (𝔰 : ℂ) : ℂ :=
  Bgen (bMaj N R M0 X ell) χ 𝔰
lemma bMaj_zero (N : ℕ) (R M0 X ell : ℝ) : bMaj N R M0 X ell 0 = 0 := by
  simp [bMaj]
lemma ellpar_pos {D : ℝ} (hD : 1 < D) : 0 < ellpar D := by
  rw [ellpar]; have := Real.log_pos hD; positivity
lemma Fgen_cDet_eq_Fdet {N : ℕ} (χ : DirichletCharacter ℂ N) {z1 z2 R X σ : ℝ} (hz1 : 0 < z1)
    (ρ : ℂ) :
    Fgen (fun n => ((cDet N z1 z2 R X σ n : ℝ) : ℂ)) χ (ρ - σ) = Fdet χ z1 z2 R X ρ := by
  unfold Fgen Fdet
  refine tsum_congr fun n => ?_
  dsimp only
  unfold cDet
  split_ifs with h
  · have hn0 : (0 : ℝ) < n := lt_trans hz1 h
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hn0.le, Complex.ofReal_natCast,
      Complex.ofReal_neg]
    have : (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(ρ - σ)) = (n : ℂ) ^ (-ρ) := by
      rw [← Complex.cpow_add _ _ hnc]; congr 1; ring
    rw [← this]
    ring
  · simp only [Complex.ofReal_zero, zero_mul]
lemma Wwin_ge_third {M0 X ell z1 : ℝ} (hM0 : 0 < M0) (hell : 0 < ell) (hz1 : 0 < z1)
    (hMz : M0 * Real.exp ell ≤ z1) (hzX : 2 * z1 ≤ X) {n : ℕ} (hn : z1 < n) :
    (1 / 3) * Real.exp (-(n : ℝ) / X) ≤ Wwin M0 X ell n := by
  have hX : 0 < X := by linarith
  have hMe : 0 < M0 * Real.exp ell := by positivity
  refine le_trans ?_ (exp_sub_exp_le_Wwin hM0 hX hell n)
  have hn0 : (0 : ℝ) < n := lt_trans hz1 hn
  have h1 : Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) ≤ Real.exp (-(n : ℝ) / z1) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn0.le hMe hMz
  have h2 : Real.exp (-(n : ℝ) / z1) ≤ Real.exp (-(1 / 2)) * Real.exp (-(n : ℝ) / X) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have key : (1 / 2 : ℝ) ≤ (n : ℝ) / z1 - (n : ℝ) / X := by
      have e : (n : ℝ) / z1 - (n : ℝ) / X = (n : ℝ) * ((X - z1) / (z1 * X)) := by
        field_simp
      rw [e]
      have h3 : (z1 : ℝ) * ((X - z1) / (z1 * X)) = 1 - z1 / X := by field_simp
      have h4 : z1 / X ≤ 1 / 2 := by rw [div_le_iff₀ hX]; linarith
      have h5 : 0 ≤ (X - z1) / (z1 * X) := by
        apply div_nonneg <;> nlinarith
      calc (1 / 2 : ℝ) ≤ 1 - z1 / X := by linarith
        _ = z1 * ((X - z1) / (z1 * X)) := h3.symm
        _ ≤ (n : ℝ) * ((X - z1) / (z1 * X)) := mul_le_mul_of_nonneg_right hn.le h5
    have e1 : -(n : ℝ) / z1 = -((n : ℝ) / z1) := neg_div _ _
    have e2 : -(n : ℝ) / X = -((n : ℝ) / X) := neg_div _ _
    rw [e1, e2]
    linarith
  have h3 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h4 : 0 < Real.exp (-(n : ℝ) / X) := Real.exp_pos _
  calc (1 / 3) * Real.exp (-(n : ℝ) / X)
      = Real.exp (-(n : ℝ) / X) - (2 / 3) * Real.exp (-(n : ℝ) / X) := by ring
    _ ≤ Real.exp (-(n : ℝ) / X) - Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) := by
        have : Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) ≤ (2 / 3) * Real.exp (-(n : ℝ) / X) := by
          calc Real.exp (-(n : ℝ) / (M0 * Real.exp ell)) ≤ Real.exp (-(1 / 2)) * Real.exp (-(n : ℝ) / X) :=
                h1.trans h2
            _ ≤ (2 / 3) * Real.exp (-(n : ℝ) / X) := mul_le_mul_of_nonneg_right h3 h4.le
        linarith
lemma cDet_sq_div_bMaj_le (N : ℕ) {z1 z2 R M0 X ell σ : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2)
    (hM0 : 0 < M0) (hell : 0 < ell) (hMz : M0 * Real.exp ell ≤ z1) (hzX : 2 * z1 ≤ X)
    (hσ : 0 ≤ σ) (n : ℕ) :
    (cDet N z1 z2 R X σ n) ^ 2 / bMaj N R M0 X ell n
      ≤ 3 * ((n : ℝ) ^ 3 * Real.exp (-(1 / X)) ^ n) := by
  have hz10 : 0 < z1 := by linarith
  have hX : 0 < X := by linarith
  have hexp : Real.exp (-(1 / X)) ^ n = Real.exp (-(n : ℝ) / X) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  unfold cDet bMaj
  split_ifs with h
  · have hn0 : (0 : ℝ) < n := lt_trans hz10 h
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hW := Wwin_ge_third hM0 hell hz10 hMz hzX h
    have hWpos : 0 < Wwin M0 X ell n := lt_of_lt_of_le (by positivity) hW
    rcases eq_or_ne (Pfun N R n) 0 with hP | hP
    · rw [hP]; simp; positivity
    · have hPsq : 0 < (Pfun N R n) ^ 2 := by positivity
      have hb : 0 < (n : ℝ)⁻¹ * (Pfun N R n) ^ 2 * Wwin M0 X ell n := by positivity
      rw [div_le_iff₀ hb]
      have hA : (bvA z1 z2 n) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_bvA_le hz10 hz12 n) 2
      have hpow : ((n : ℝ) ^ (-σ)) ^ 2 ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have he : 0 < Real.exp (-(n : ℝ) / X) := Real.exp_pos _
      have hWe : Real.exp (-(n : ℝ) / X) ≤ 3 * Wwin M0 X ell n := by linarith
      calc (bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) * (n : ℝ) ^ (-σ)) ^ 2
          = (Pfun N R n) ^ 2 * Real.exp (-(n : ℝ) / X)
            * ((bvA z1 z2 n) ^ 2 * ((n : ℝ) ^ (-σ)) ^ 2 * Real.exp (-(n : ℝ) / X)) := by ring
        _ ≤ (Pfun N R n) ^ 2 * Real.exp (-(n : ℝ) / X)
            * ((n : ℝ) ^ 2 * 1 * (3 * Wwin M0 X ell n)) := by gcongr
        _ = 3 * ((n : ℝ) ^ 3 * Real.exp (-(n : ℝ) / X))
            * ((n : ℝ)⁻¹ * (Pfun N R n) ^ 2 * Wwin M0 X ell n) := by
          field_simp
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
theorem halasz_duality_detector (N : ℕ) [NeZero N] {J : Type*} [Fintype J]
    (ρ : J → ℂ) (χ : J → DirichletCharacter ℂ N) {σ : ℝ} (hσ : 0 ≤ σ)
    (hρ : ∀ j, σ ≤ (ρ j).re) {z1 z2 R M0 X ell : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2)
    (hM0 : 0 < M0) (hell : 0 < ell) (hMz : M0 * Real.exp ell ≤ z1) (hzX : 2 * z1 ≤ X) :
    (∑ j, ‖Fdet (χ j) z1 z2 R X (ρ j)‖) ^ 2
      ≤ (∑' n, (cDet N z1 z2 R X σ n) ^ 2 / bMaj N R M0 X ell n)
        * ∑ j, ∑ k, ‖Bgram N R M0 X ell (χ j * (χ k)⁻¹) ((ρ j - σ) + conj (ρ k - σ))‖ := by
  have hz10 : 0 < z1 := by linarith
  have hX : 0 < X := by linarith
  have hlt : M0 * Real.exp ell < X := by linarith
  set c : ℕ → ℂ := fun n => ((cDet N z1 z2 R X σ n : ℝ) : ℂ) with hc
  set b : ℕ → ℝ := bMaj N R M0 X ell with hb
  have hcn : ∀ n, ‖c n‖ ^ 2 = (cDet N z1 z2 R X σ n) ^ 2 := by
    intro n; rw [hc]; simp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hb0 : b 0 = 0 := bMaj_zero N R M0 X ell
  have hbnn : ∀ n, 0 ≤ b n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hb0]
    · simp only [hb, bMaj]
      have := Wwin_pos hM0 hell hlt hn
      positivity
  have hbc : ∀ n, c n ≠ 0 → 0 < b n := by
    intro n hcn0
    simp only [hc, cDet, ne_eq, Complex.ofReal_eq_zero] at hcn0
    split_ifs at hcn0 with h
    · have hn : 1 ≤ n := by
        have : (0 : ℝ) < n := lt_trans hz10 h
        exact_mod_cast this
      have hP : Pfun N R n ≠ 0 := by
        intro hP; apply hcn0; rw [hP]; ring
      simp only [hb, bMaj]
      have := Wwin_pos hM0 hell hlt hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hPsq : 0 < (Pfun N R n) ^ 2 := by positivity
      positivity
    · exact absurd rfl hcn0
  have hsum : Summable fun n => ‖c n‖ ^ 2 / b n := by
    simp_rw [hcn]
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (hbnn n))
      (fun n => cDet_sq_div_bMaj_le N hz1 hz12 hM0 hell hMz hzX hσ n) ?_
    refine Summable.mul_left 3 ?_
    have hq : ‖Real.exp (-(1 / X))‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      have : (0 : ℝ) < 1 / X := by positivity
      linarith
    exact summable_pow_mul_geometric_of_norm_lt_one 3 hq
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le hbnn (fun n => ?_)
      ((summable_pow_mul_geometric_of_norm_lt_one 1 (by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        have : (0 : ℝ) < 1 / (X * Real.exp ell) := by positivity
        linarith : ‖Real.exp (-(1 / (X * Real.exp ell)))‖ < 1)).mul_left ((⌊R⌋₊ : ℝ) ^ 2))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hb0]; positivity
    · simp only [hb, bMaj]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hW : Wwin M0 X ell n ≤ Real.exp (-(1 / (X * Real.exp ell))) ^ n := by
        rw [← Real.exp_nat_mul]
        have hint : ∀ a b : ℝ, IntervalIntegrable (fun η : ℝ => Real.exp (-(n : ℝ) / Real.exp η))
            volume a b := fun a b => (continuous_windowIntegrand n).intervalIntegrable a b
        have h2 : 0 ≤ ∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ) :=
          intervalIntegral.integral_nonneg (by linarith) fun ξ _ => (Real.exp_pos _).le
        have h1 : ∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η)
            ≤ ell * Real.exp (-(n : ℝ) / (X * Real.exp ell)) := by
          have hmono : ∀ η ∈ Set.Icc (Real.log X) (Real.log X + ell),
              Real.exp (-(n : ℝ) / Real.exp η) ≤ Real.exp (-(n : ℝ) / (X * Real.exp ell)) := by
            intro η hη
            have hXη : Real.exp η ≤ X * Real.exp ell := by
              calc Real.exp η ≤ Real.exp (Real.log X + ell) := Real.exp_le_exp.mpr hη.2
                _ = X * Real.exp ell := by rw [Real.exp_add, Real.exp_log hX]
            refine Real.exp_le_exp.mpr ?_
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left hn0.le (Real.exp_pos η) hXη
          calc ∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η)
              ≤ ∫ _η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / (X * Real.exp ell)) :=
                intervalIntegral.integral_mono_on (by linarith) (hint _ _)
                  intervalIntegrable_const hmono
            _ = ell * Real.exp (-(n : ℝ) / (X * Real.exp ell)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
        rw [Wwin]
        have : (1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η))
            ≤ Real.exp (-(n : ℝ) / (X * Real.exp ell)) := by
          calc (1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η))
              ≤ (1 / ell) * (ell * Real.exp (-(n : ℝ) / (X * Real.exp ell))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = Real.exp (-(n : ℝ) / (X * Real.exp ell)) := by field_simp
        have e : (n : ℝ) * -(1 / (X * Real.exp ell)) = -(n : ℝ) / (X * Real.exp ell) := by ring
        rw [e]
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ell) h2]
      have hP : (Pfun N R n) ^ 2 ≤ (⌊R⌋₊ : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_Pfun_le N R n) 2
      have hWnn : 0 ≤ Wwin M0 X ell n := (Wwin_pos hM0 hell hlt hn).le
      calc (n : ℝ)⁻¹ * (Pfun N R n) ^ 2 * Wwin M0 X ell n
          ≤ 1 * (⌊R⌋₊ : ℝ) ^ 2 * Real.exp (-(1 / (X * Real.exp ell))) ^ n := by
            gcongr
            exact inv_le_one_of_one_le₀ hn1
        _ ≤ (⌊R⌋₊ : ℝ) ^ 2 * ((n : ℝ) ^ 1 * Real.exp (-(1 / (X * Real.exp ell))) ^ n) := by
            rw [pow_one, one_mul]
            exact mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (pow_nonneg (Real.exp_pos _).le n) hn1) (by positivity)
  have h := halasz_duality (fun j => ρ j - σ) χ
    (fun j => by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hρ j])
    c b hb0 hbnn hbc hsum hbs
  simp only [hcn] at h
  have hF : ∀ j, Fgen c (χ j) (ρ j - σ) = Fdet (χ j) z1 z2 R X (ρ j) :=
    fun j => Fgen_cDet_eq_Fdet (χ j) hz10 (ρ j)
  simp only [hF] at h
  exact h
lemma frozen_window_hyps {D : ℝ} (hD : 1 < D) (hLD : 2 ≤ Real.log D) :
    1 ≤ z1par D ∧ z1par D < z2par D ∧ M0par D * Real.exp (ellpar D) ≤ z1par D
      ∧ 2 * z1par D ≤ Xpar D := by
  have hD0 : 0 < D := by linarith
  refine ⟨Real.one_le_rpow hD.le (by norm_num), ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
  · rw [M0par, z1par, ellpar, Real.rpow_def_of_pos hD0, Real.rpow_def_of_pos hD0,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  · rw [z1par, Xpar]
    have h : (2 : ℝ) ≤ D ^ (29 / 50 : ℝ) := by
      rw [Real.rpow_def_of_pos hD0]
      have := Real.add_one_le_exp (Real.log D * (29 / 50))
      linarith
    calc 2 * D ^ (31 / 50 : ℝ) ≤ D ^ (29 / 50 : ℝ) * D ^ (31 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hD0.le _)
      _ = D ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hD0]; norm_num
theorem halasz_duality_frozen (N : ℕ) [NeZero N] {D : ℝ} (hD : 1 < D) (hLD : 2 ≤ Real.log D)
    {J : Type*} [Fintype J] (ρ : J → ℂ) (χ : J → DirichletCharacter ℂ N) {σ : ℝ} (hσ : 0 ≤ σ)
    (hρ : ∀ j, σ ≤ (ρ j).re) :
    (∑ j, ‖Fdet (χ j) (z1par D) (z2par D) (Rpar D) (Xpar D) (ρ j)‖) ^ 2
      ≤ (∑' n, (cDet N (z1par D) (z2par D) (Rpar D) (Xpar D) σ n) ^ 2
            / bMaj N (Rpar D) (M0par D) (Xpar D) (ellpar D) n)
        * ∑ j, ∑ k, ‖Bgram N (Rpar D) (M0par D) (Xpar D) (ellpar D) (χ j * (χ k)⁻¹)
            ((ρ j - σ) + conj (ρ k - σ))‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := frozen_window_hyps hD hLD
  exact halasz_duality_detector N ρ χ hσ hρ h1 h2 (Real.rpow_pos_of_pos (by linarith) _)
    (ellpar_pos hD) h3 h4
end GramFunction
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
end Helpers
section Generic
end Generic
section ZeroBox
variable {N : ℕ} [NeZero N]
end ZeroBox
section Eta
end Eta
section Disks
end Disks
section BoxCount
end BoxCount
section Interface
end Interface
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
end Helpers
section ZeroDisk
variable {N : ℕ} [NeZero N]
end ZeroDisk
section Factorization
variable {N : ℕ} [NeZero N]
end Factorization
section AnalyticLog
end AnalyticLog
section BCSchwarz
end BCSchwarz
section Landau
variable {N : ℕ} [NeZero N]
end Landau
section GoodLine
variable {N : ℕ} [NeZero N]
end GoodLine
end Carmichael
end
section
open Complex Finset Metric Filter Carmichael
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Census
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
section Series
variable {N : ℕ} [NeZero N]
end Series
end
end Carmichael
end
section
namespace Carmichael
open Complex Finset Set Metric intervalIntegral MeasureTheory Filter
open scoped Real Topology Interval
namespace EF
section Elementary
end Elementary
section IntegralHelpers
end IntegralHelpers
section Pigeonhole
end Pigeonhole
section SeriesSide
variable {N : ℕ}
section KerErrBounds
variable {y c T : ℝ}
end KerErrBounds
end SeriesSide
section Interchange
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end Interchange
section GenericDisk
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
end DiskData
end GenericDisk
section RectResidue
end RectResidue
section Strip
end Strip
section Chain
end Chain
section BoxZeros
end BoxZeros
section WeightLemma
end WeightLemma
section SigmaPigeonhole
end SigmaPigeonhole
section LeftEdge
end LeftEdge
section Conjugation
end Conjugation
section HorizEdge
end HorizEdge
section RightEdge
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end RightEdge
section Instances
variable {N : ℕ} [NeZero N]
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
end GFun
section EtaZeta
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
namespace Representatives
open Complex Finset Metric
open scoped Classical
noncomputable section
variable {d : ℕ} [NeZero d]
end
end Representatives
end Carmichael
end
section
namespace Carmichael
namespace BVL2
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
section Frozen
open Detector
end Frozen
section FrozenStar
open Detector
end FrozenStar
section SigmaExtension
end SigmaExtension
section SigmaMain
end SigmaMain
section Diagonalisation
open Detector
end Diagonalisation
section UncondStar
open Detector
end UncondStar
end BVL2
end Carmichael
end
section
namespace Carmichael
end Carmichael
end
section
namespace Carmichael
open Complex Set
end Carmichael
end
section
namespace Carmichael
namespace ZetaZeroFree
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical ArithmeticFunction
end ZetaZeroFree
open ZetaZeroFree
end Carmichael
end
section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
end
end
section
namespace Mertens
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log
end Mertens
end
section
namespace Carmichael
namespace ZeroDensity
open Complex Finset Detector DetectionShift GramFunction Representatives
open scoped Classical Real ComplexConjugate
noncomputable section
section ParitySystem
variable {d : ℕ} [NeZero d]
end ParitySystem
section Mertens
open ArithmeticFunction
end Mertens
end
end ZeroDensity
end Carmichael
end
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  @Carmichael.GramFunction.halasz_duality_frozen
