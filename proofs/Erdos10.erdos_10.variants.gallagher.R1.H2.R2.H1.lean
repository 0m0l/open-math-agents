import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2
import Mathlib

/- Step Erdos10.erdos_10.variants.gallagher.R1.H2.R2.H1 (Erdős 10, Gallagher variant), Lean 4 / Mathlib.
H1: the local explicit formula for short sums of Λχ (Perron, rectangle residues, zeros near Re s = 1).
The modules of the Gallagher development are concatenated below in dependency order, restricted to
the declarations this step uses; each sits in its own section.

Ported code (Apache-2.0), kept with its provenance notes:
  UpLBlock: # Block-series continuation of `L(s, χ)` (ported)
  
  Ported verbatim (namespace renamed) from the merged Apache-2.0 Bombieri–Vinogradov proof
  `ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H1`
  (section `BVHeight`, adapted there from kimihiro64/bombieri-vinogradov and PrimeNumberTheoremAnd,
  Apache-2.0).
  
  For a nonprincipal `χ` mod `N`, on `ball (2 + i t) (7/4)`:
  `L(s, χ) = ∑_k ∑_{j mod N} χ(j) (kN + j)^{-s}` with block majorant `(4 + |t|) N² (k+1)^{-5/4}`.
  UpPerron: # Rectangle integrals, residues and the truncated Perron formula for L-prime over L (ported)
  
  Ported verbatim from the merged Apache-2.0 Bombieri-Vinogradov proof
  `ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H1`
  (lines 218-5204; adapted there from PrimeNumberTheoremAnd, kimihiro64/bombieri-vinogradov and
  openai/math, Apache-2.0). Main result used here:
  `BombieriVinogradov.SiegelWalfisz.exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized`.
-/

section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory intervalIntegral
namespace Gallagher
noncomputable def shortSum (a : ℕ → ℂ) (x H m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 x, if m < n + H ∧ n ≤ m then a n else 0
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Filter
namespace Gallagher
noncomputable def shortErr (x H r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ :=
  (1 / (H : ℝ)) * (Finset.range (x + H + 1)).sup' (by simp)
    (fun m => ‖shortSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod r) -
      (if r = 1 then 1 else 0)) x H m‖)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Filter Topology
namespace Gallagher
noncomputable def Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ :=
  if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; DirichletCharacter.LFunction χ s
lemma Lfun_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) : Lfun χ = χ.LFunction := by
  funext s; unfold Lfun; rw [dif_neg (NeZero.ne r)]
noncomputable def zmult {r : ℕ} (χ : DirichletCharacter ℂ r) (ρ : ℂ) : ℕ :=
  max 1 (analyticOrderAt (Lfun χ) ρ).toNat
def ExplicitShortStmt : Prop :=
  ∃ (C A : ℝ), 0 < C ∧ 0 < A ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (T H : ℕ), χ.IsPrimitive → 1 ≤ r → r ≤ x →
      2 ≤ T → T ≤ x → (x : ℝ) ^ (1 / 2 : ℝ) ≤ H → H ≤ x →
      ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun χ ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ T + 1) ∧
        shortErr x H r χ ≤ 2 * ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) +
          C * (Real.log x ^ 2 * x / ((T : ℝ) * H) + (x : ℝ) ^ (99 / 100 : ℝ) * (T : ℝ) ^ A / H)
end Gallagher
end
section
section
noncomputable section
open Complex Filter LSeries Metric Set Topology
namespace Gallagher.BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith
noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)
theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)
theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring
noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s
theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)
theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)
theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl
  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _
theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs
end
end Gallagher.BVHeight
end
end
end
section
open Complex Filter Topology
namespace Gallagher
noncomputable def Lzeta : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma Lzeta_of_ne {s : ℂ} (hs : s ≠ 1) : Lzeta s = (s - 1) * riemannZeta s := by
  unfold Lzeta; rw [Function.update_of_ne hs]
lemma Lzeta_one : Lzeta 1 = 1 := by unfold Lzeta; simp
lemma Lzeta_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    Lzeta =ᶠ[𝓝 s] (fun w => (w - 1) * riemannZeta w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Lzeta_of_ne hw
lemma differentiable_Lzeta : Differentiable ℂ Lzeta := by
  have hcont : ContinuousAt Lzeta 1 := by
    unfold Lzeta
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one
  have hoff : DifferentiableOn ℂ Lzeta (Set.univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const _)).mul (differentiableAt_riemannZeta hs1)
    exact (hd.congr_of_eventuallyEq (Lzeta_eventuallyEq hs1)).differentiableWithinAt
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (s := Set.univ) (c := 1) Filter.univ_mem).mp ⟨hoff, hcont⟩
  exact fun s => (h s (Set.mem_univ s)).differentiableAt Filter.univ_mem
noncomputable def Lent {r : ℕ} (χ : DirichletCharacter ℂ r) : ℂ → ℂ :=
  if r = 1 then Lzeta else Lfun χ
lemma ne_one_of_primitive {r : ℕ} (hr : 2 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    χ ≠ 1 := by
  intro h
  have : NeZero r := ⟨by omega⟩
  have hc := hχ
  unfold DirichletCharacter.IsPrimitive at hc
  rw [h, DirichletCharacter.conductor_one] at hc
  omega
lemma differentiable_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Differentiable ℂ (Lent χ) := by
  unfold Lent
  split_ifs with h1
  · exact differentiable_Lzeta
  · have : NeZero r := ⟨by omega⟩
    rw [Lfun_eq]
    exact DirichletCharacter.differentiable_LFunction (ne_one_of_primitive (by omega) χ hχ)
lemma Lent_eq_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = (s - 1) * Lfun χ s := by
  subst hr1
  unfold Lent
  rw [if_pos rfl, Lzeta_of_ne hs, Lfun_eq, DirichletCharacter.LFunction_modOne_eq]
lemma Lent_eventuallyEq_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ =ᶠ[𝓝 s] (fun w => (w - 1) * Lfun χ w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Lent_eq_mul χ hr1 hw
lemma Lent_eq_Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r ≠ 1) : Lent χ = Lfun χ := by
  unfold Lent; rw [if_neg hr1]
lemma Lent_zero_iff {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = 0 ↔ Lfun χ s = 0 := by
  by_cases hr1 : r = 1
  · rw [Lent_eq_mul χ hr1 hs, mul_eq_zero, sub_eq_zero]
    simp [hs]
  · rw [Lent_eq_Lfun χ hr1]
lemma Lent_one_ne_zero {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Lent χ 1 ≠ 0 := by
  by_cases hr1 : r = 1
  · unfold Lent; rw [if_pos hr1, Lzeta_one]; exact one_ne_zero
  · rw [Lent_eq_Lfun χ hr1]
    have : NeZero r := ⟨by omega⟩
    rw [Lfun_eq]
    exact DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_primitive (by omega) χ hχ)
lemma analyticAt_Lfun {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (Lfun χ) s := by
  have : NeZero r := ⟨by omega⟩
  rw [Lfun_eq]
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw)
lemma order_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) : analyticOrderAt (Lent χ) s = analyticOrderAt (Lfun χ) s := by
  by_cases hr1 : r = 1
  · rw [analyticOrderAt_congr (Lent_eventuallyEq_mul χ hr1 hs)]
    have h1 : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
    have : (fun w => (w - 1) * Lfun χ w) = (fun w : ℂ => w - 1) * Lfun χ := rfl
    rw [this, analyticOrderAt_mul h1 (analyticAt_Lfun hr χ hs),
      (analyticOrderAt_eq_zero (f := fun w : ℂ => w - 1)).mpr (Or.inr (sub_ne_zero.mpr hs)), zero_add]
  · rw [Lent_eq_Lfun χ hr1]
lemma logDeriv_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) (hL : Lfun χ s ≠ 0) :
    deriv (Lent χ) s / Lent χ s =
      deriv (Lfun χ) s / Lfun χ s + (if r = 1 then 1 / (s - 1) else 0) := by
  by_cases hr1 : r = 1
  · rw [if_pos hr1, (Lent_eventuallyEq_mul χ hr1 hs).deriv_eq, Lent_eq_mul χ hr1 hs]
    have hd : HasDerivAt (fun w => (w - 1) * Lfun χ w)
        (1 * Lfun χ s + (s - 1) * deriv (Lfun χ) s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (analyticAt_Lfun hr χ hs).differentiableAt.hasDerivAt
    rw [hd.deriv]
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp
    ring
  · rw [if_neg hr1, Lent_eq_Lfun χ hr1, add_zero]
end Gallagher
end
section
open Complex Metric Set Filter Topology LSeries
namespace Gallagher
noncomputable def Kz : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma Kz_nonneg : 0 ≤ Kz := tsum_nonneg fun _ => by positivity
theorem norm_LFunction_le_ball (t : ℝ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖χ.LFunction s‖ ≤ (4 + |t|) * (N : ℝ) ^ 2 * Kz := by
  have hsum := BVHeight.characterLBlockMajorant_summable t N
  have hle : ∀ k, ‖BVHeight.characterLBlock χ k s‖ ≤ BVHeight.characterLBlockMajorant t N k :=
    fun k => BVHeight.norm_characterLBlock_le t χ hχ k hs
  have hns : Summable (fun k => ‖BVHeight.characterLBlock χ k s‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hs, BVHeight.characterLBlockSeries]
  calc ‖∑' k, BVHeight.characterLBlock χ k s‖ ≤ ∑' k, ‖BVHeight.characterLBlock χ k s‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k, BVHeight.characterLBlockMajorant t N k := hns.tsum_le_tsum hle hsum
    _ = (4 + |t|) * (N : ℝ) ^ 2 * Kz := by
        unfold BVHeight.characterLBlockMajorant Kz
        rw [tsum_mul_left]
noncomputable def S₀ : ℝ := ∑' n : ℕ, ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖
lemma summable_S₀ : Summable (fun n : ℕ => ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖) :=
  (LSeriesSummable_one_iff.mpr (by simp; norm_num)).norm
lemma one_le_S₀ : 1 ≤ S₀ := by
  have h := summable_S₀.le_tsum 1 (fun n _ => norm_nonneg _)
  have h1 : ‖term 1 ((23 / 20 : ℝ) : ℂ) 1‖ = 1 := by simp [term]
  unfold S₀; linarith
lemma S₀_pos : 0 < S₀ := lt_of_lt_of_le one_pos one_le_S₀
theorem norm_LFunction_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 23 / 20) : 1 / S₀ ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  set f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod N)) *
    (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) with hf
  have hfs : LSeriesSummable f s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1)
  have hterm : ∀ n, ‖term f s n‖ ≤ ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_term_eq, norm_term_eq, if_neg hn, if_neg hn]
    have hre : ((23 / 20 : ℝ) : ℂ).re = s.re := by rw [hs]; simp
    rw [hre]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [hf, Pi.mul_apply, norm_mul, Pi.one_apply, norm_one]
    have h1 : ‖χ (n : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ (n : ZMod N)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbound : ‖LSeries f s‖ ≤ S₀ :=
    (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hterm summable_S₀)
  have h1 : (1 : ℝ) ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * S₀ := by
    calc (1 : ℝ) = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s * LSeries f s‖ := by
          rw [hf, hmul, norm_one]
      _ = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * ‖LSeries f s‖ := norm_mul _ _
      _ ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * S₀ :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  rw [div_le_iff₀ S₀_pos]
  linarith
end Gallagher
end
section
open Complex Metric Set Filter Topology LSeries
namespace Gallagher
noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)
lemma norm_etaTerm_le (t : ℝ) (k : ℕ) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖etaTerm k s‖ ≤ (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
  have hxy : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 * k + 1 ≤ 2 * k + 2 by omega)
  have h := BVHeight.norm_cpow_neg_sub_le t hx1 hxy (le_of_lt (BVHeight.hre t hs)) (BVHeight.hnorm t hs)
  have e1 : ((((2 * k + 1 : ℕ) : ℝ)) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : ((((2 * k + 2 : ℕ) : ℝ)) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [e1, e2] at h
  have hdiff : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h
  unfold etaTerm
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (show k + 1 ≤ 2 * k + 1 by omega))
    (by norm_num)
lemma differentiable_etaTerm (k : ℕ) : Differentiable ℂ (etaTerm k) := by
  intro s
  unfold etaTerm
  have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k + 2 ≠ 0 by omega)
  exact ((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
    ((differentiableAt_id.neg).const_cpow (Or.inl h2))
noncomputable def etaSeries (s : ℂ) : ℂ := ∑' k : ℕ, etaTerm k s
lemma summable_majorant (t : ℝ) : Summable (fun k : ℕ => (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).mul_left _
lemma etaSeries_differentiableOn (t : ℝ) :
    DifferentiableOn ℂ etaSeries (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_majorant t)
    (fun k => (differentiable_etaTerm k).differentiableOn) isOpen_ball
    (fun k _w hw => norm_etaTerm_le t k hw)
lemma norm_etaSeries_le (t : ℝ) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖etaSeries s‖ ≤ (4 + |t|) * Kz := by
  have hle := fun k => norm_etaTerm_le t k hs
  have hns : Summable (fun k => ‖etaTerm k s‖) :=
    (summable_majorant t).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖etaSeries s‖ ≤ ∑' k, ‖etaTerm k s‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := hns.tsum_le_tsum hle (summable_majorant t)
    _ = (4 + |t|) * Kz := by rw [tsum_mul_left]; rfl
lemma etaSeries_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaSeries s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) := by
    have := (LSeriesSummable_one_iff.mpr hs)
    have h2 := (summable_nat_add_iff 1).mpr this
    refine h2.congr fun n => ?_
    simp [LSeries.term, Nat.cast_add]
  have hz : riemannZeta s = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; push_cast; rfl
  set f : ℕ → ℂ := fun n => 1 / ((n + 1 : ℕ) : ℂ) ^ s with hf
  have he : Summable (fun k => f (2 * k)) := hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hsum.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd he ho
  have hodd : ∀ k, f (2 * k + 1) = (2 : ℂ) ^ (-s) * f k := by
    intro k
    simp only [hf]
    have : ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, natCast_mul_natCast_cpow, Complex.cpow_neg]
    push_cast
    field_simp
  have htodd : ∑' k, f (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    simp_rw [hodd]; rw [tsum_mul_left, hz]
  have h3 : ∑' n, f n = riemannZeta s := hz.symm
  have hteven : ∑' k, f (2 * k) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    linear_combination hsplit - htodd + h3
  have hterm : ∀ k, etaTerm k s = f (2 * k) - f (2 * k + 1) := by
    intro k
    simp only [etaTerm, hf, Complex.cpow_neg, one_div]
  unfold etaSeries
  simp_rw [hterm]
  rw [he.tsum_sub ho, hteven, htodd]
  ring
lemma one_notMem_ball {t : ℝ} (ht : 3 ≤ |t|) : (1 : ℂ) ∉ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
  rw [mem_ball, dist_eq_norm, not_lt]
  have h := Complex.abs_im_le_norm ((1 : ℂ) - (2 + I * t))
  simp at h
  linarith
lemma etaSeries_eq {t : ℝ} (ht : 3 ≤ |t|) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    etaSeries s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have h1 : (1 : ℂ) ∉ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := one_notMem_ball ht
  have hE : AnalyticOnNhd ℂ etaSeries (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
    (etaSeries_differentiableOn t).analyticOnNhd isOpen_ball
  have hZ : AnalyticOnNhd ℂ (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s)
      (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    have hw1 : w ≠ 1 := fun h => h1 (h ▸ hw)
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)))).mul
      (differentiableAt_riemannZeta hw1) |>.differentiableWithinAt
  have hc : (2 + I * t : ℂ) ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := mem_ball_self (by norm_num)
  have heq : etaSeries =ᶠ[𝓝 (2 + I * t : ℂ)] (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I * t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
    filter_upwards [hV] with z hz
    exact etaSeries_eq_of_one_lt_re hz
  exact hE.eqOn_of_preconnected_of_eventuallyEq hZ (convex_ball _ _).isPreconnected hc heq hs
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
noncomputable def etaZero (k : ℤ) : ℂ := 1 + ((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) * I
lemma two_mul_two_cpow (s : ℂ) :
    2 * (2 : ℂ) ^ (-s) = Complex.exp ((1 - s) * (Real.log 2 : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  rw [show (1 - s) * (Real.log 2 : ℂ) = (Real.log 2 : ℂ) + (Real.log 2 : ℂ) * -s by ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
theorem one_sub_two_cpow_lower : ∃ c > 0, ∀ s : ℂ, |s.re - 1| ≤ 2 →
    (∀ k : ℤ, 1 / 400 ≤ ‖s - etaZero k‖) → c ≤ ‖1 - 2 * (2 : ℂ) ^ (-s)‖ := by
  set l : ℝ := Real.log 2 with hl
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  set K : Set ℂ := {u : ℂ | |u.re| ≤ 2 * l ∧ |u.im| ≤ Real.pi ∧ l / 400 ≤ ‖u‖} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · exact isClosed_le (continuous_abs.comp continuous_re) continuous_const
      apply IsClosed.inter
      · exact isClosed_le (continuous_abs.comp continuous_im) continuous_const
      · exact isClosed_le continuous_const continuous_norm
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * l + Real.pi, fun u hu => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im u
      linarith [hu.1, hu.2.1]
  have hne : ∀ u ∈ K, 1 - Complex.exp u ≠ 0 := by
    intro u hu h
    have h1 : Complex.exp u = 1 := by linear_combination -h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have him : u.im = n * (2 * Real.pi) := by rw [hn]; simp
    have hn0 : n = 0 := by
      have h2 := hu.2.1
      rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
      have h3 : |(n : ℝ)| ≤ 1 / 2 := by
        by_contra hc; push Not at hc
        have : (1 / 2) * (2 * Real.pi) < |(n : ℝ)| * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hc (by positivity)
        linarith [Real.pi_pos]
      have : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) ≤ 1 / 2 := by rw [Int.cast_abs]; exact h3
        exact_mod_cast (show ((|n| : ℤ) : ℝ) < 1 by linarith)
      exact Int.abs_lt_one_iff.mp this
    rw [hn, hn0] at hu
    have := hu.2.2
    simp at this
    linarith
  by_cases hKn : K.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hKc.exists_isMinOn hKn
      ((continuous_const.sub Complex.continuous_exp).norm.continuousOn)
    refine ⟨‖1 - Complex.exp u₀‖, norm_pos_iff.mpr (hne u₀ hu₀), ?_⟩
    intro s hs hfar
    set u : ℂ := (1 - s) * (l : ℂ) with hu
    set n : ℤ := round (u.im / (2 * Real.pi)) with hn
    set u' : ℂ := u - n * (2 * Real.pi * I) with hu'
    have hexp : Complex.exp u' = Complex.exp u := by
      rw [hu', Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hu'K : u' ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · have : u'.re = (1 - s.re) * l := by simp [hu', hu]
        rw [this, abs_mul, abs_of_pos hl0, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hs hl0.le
      · have him : u'.im = u.im - n * (2 * Real.pi) := by simp [hu']
        rw [him]
        have hr := abs_sub_round (u.im / (2 * Real.pi))
        rw [← hn] at hr
        have hpi : 0 < 2 * Real.pi := by positivity
        have : u.im - n * (2 * Real.pi) = (u.im / (2 * Real.pi) - n) * (2 * Real.pi) := by
          field_simp
        rw [this, abs_mul, abs_of_pos hpi]
        nlinarith [Real.pi_pos]
      · have hk := hfar (-n)
        have heq : u' = -(l : ℂ) * (s - etaZero (-n)) := by
          simp only [hu', hu, etaZero, ← hl]
          have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
          push_cast
          field_simp
          ring
        rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
        nlinarith
    have hmin' := hmin hu'K
    simp only [Set.mem_ofPred_eq] at hmin'
    rw [two_mul_two_cpow, ← hexp]
    exact hmin'
  · refine ⟨1, one_pos, fun s hs hfar => ?_⟩
    exfalso
    apply hKn
    refine ⟨(l : ℂ), ?_, ?_, ?_⟩
    · simp [abs_of_pos hl0]; linarith
    · simp [Real.pi_pos.le]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]; linarith
lemma two_pi_div_log_two : 9 ≤ 2 * Real.pi / Real.log 2 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl0]
  linarith
theorem choose_radius (t : ℝ) : ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧
    ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R, ∀ k : ℤ, 1 / 400 ≤ ‖z - etaZero k‖ := by
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  set d : ℤ → ℝ := fun k => ‖etaZero k - z₀‖ with hd
  have hsph : ∀ R, (∀ k, 1 / 400 ≤ |d k - R|) → ∀ z ∈ sphere z₀ R, ∀ k : ℤ, 1 / 400 ≤ ‖z - etaZero k‖ := by
    intro R hR z hz k
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 := hR k
    have h2 : |d k - R| ≤ ‖z - etaZero k‖ := by
      have := abs_norm_sub_norm_le (etaZero k - z₀) (z - z₀)
      simp only [hd]
      rw [hz] at this
      calc |‖etaZero k - z₀‖ - R| ≤ ‖(etaZero k - z₀) - (z - z₀)‖ := this
        _ = ‖z - etaZero k‖ := by rw [norm_sub_rev]; congr 1; ring
    linarith
  by_cases h : ∀ k, 1 / 400 ≤ |d k - 7 / 8|
  · exact ⟨7 / 8, le_refl _, by norm_num, hsph _ h⟩
  · push Not at h
    obtain ⟨k₁, hk₁⟩ := h
    refine ⟨22 / 25, by norm_num, le_refl _, hsph _ fun k => ?_⟩
    by_cases hk : k = k₁
    · subst hk
      rw [abs_lt] at hk₁
      rw [le_abs]; right; linarith [hk₁.1, hk₁.2]
    ·
      have himk : ∀ j : ℤ, |2 * Real.pi * j / Real.log 2 - t| ≤ d j := by
        intro j
        have := Complex.abs_im_le_norm (etaZero j - z₀)
        simp only [hd]
        refine le_trans (le_of_eq ?_) this
        simp only [etaZero, hz₀, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
        have h2320 : (23 / 20 : ℂ).im = 0 := by norm_num
        rw [h2320]
        ring_nf
      have hdiff : 9 ≤ |2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2| := by
        have hkk : (1 : ℝ) ≤ |(k : ℝ) - k₁| := by
          have : (1 : ℤ) ≤ |k - k₁| := Int.one_le_abs (sub_ne_zero.mpr hk)
          exact_mod_cast this
        have e : 2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2 =
            (2 * Real.pi / Real.log 2) * ((k : ℝ) - k₁) := by ring
        rw [e, abs_mul, abs_of_pos (by positivity [Real.log_pos (show (1:ℝ) < 2 by norm_num)])]
        nlinarith [two_pi_div_log_two]
      have h1 := himk k
      have h2 := himk k₁
      have h3 : |2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2| ≤
          |2 * Real.pi * k / Real.log 2 - t| + |2 * Real.pi * k₁ / Real.log 2 - t| := by
        rw [abs_sub_comm (2 * Real.pi * k₁ / Real.log 2) t]
        exact abs_sub_le _ _ _
      rw [abs_lt] at hk₁
      rw [le_abs]; left; linarith
theorem Lzeta_sphere_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧
    ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R, ‖Lzeta z‖ ≤ C * (|t| + 5) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := one_sub_two_cpow_lower
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (23 / 20 : ℂ) 4).exists_bound_of_continuousOn
    differentiable_Lzeta.continuous.continuousOn
  refine ⟨max 1 (max B₀ (Kz / c)), le_max_left _ _, fun t => ?_⟩
  obtain ⟨R, hR1, hR2, hfar⟩ := choose_radius t
  refine ⟨R, hR1, hR2, fun z hz => ?_⟩
  have hzR : ‖z - (23 / 20 + I * t)‖ = R := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hIt : ‖I * (t : ℂ)‖ = |t| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht5 : (1 : ℝ) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have hC : 0 ≤ max 1 (max B₀ (Kz / c)) := le_trans zero_le_one (le_max_left _ _)
  by_cases ht : |t| < 3
  · have hmem : z ∈ closedBall (23 / 20 : ℂ) 4 := by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z - 23 / 20‖ = ‖(z - (23 / 20 + I * t)) + I * t‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
        _ ≤ 4 := by rw [hzR, hIt]; linarith
    calc ‖Lzeta z‖ ≤ B₀ := hB₀ z hmem
      _ ≤ max 1 (max B₀ (Kz / c)) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ = max 1 (max B₀ (Kz / c)) * 1 := (mul_one _).symm
      _ ≤ max 1 (max B₀ (Kz / c)) * (|t| + 5) ^ 2 := mul_le_mul_of_nonneg_left ht5 hC
  · push Not at ht
    have hball : z ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖z - (2 + I * t)‖ = ‖(z - (23 / 20 + I * t)) + (-(17 / 20 : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖(-(17 / 20 : ℂ))‖ := norm_add_le _ _
        _ < 7 / 4 := by
            rw [hzR, norm_neg]
            have : ‖(17 / 20 : ℂ)‖ = 17 / 20 := by
              rw [show (17 / 20 : ℂ) = ((17 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
              norm_num
            rw [this]; linarith
    have hz1 : z ≠ 1 := fun h => one_notMem_ball ht (h ▸ hball)
    have hre : |z.re - 1| ≤ 2 := by
      have h := Complex.abs_re_le_norm (z - (23 / 20 + I * t))
      rw [hzR] at h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at h
      have h2320 : (23 / 20 : ℂ).re = 23 / 20 := by norm_num
      rw [h2320] at h
      rw [abs_le] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
    have hlow' := hlow z hre (hfar z hz)
    have heta := etaSeries_eq ht hball
    have hetab := norm_etaSeries_le t hball
    have hζ : ‖riemannZeta z‖ ≤ (4 + |t|) * Kz / c := by
      rw [le_div_iff₀ hc]
      have h1 : ‖etaSeries z‖ = ‖1 - 2 * (2 : ℂ) ^ (-z)‖ * ‖riemannZeta z‖ := by
        rw [heta, norm_mul]
      have h2 : c * ‖riemannZeta z‖ ≤ ‖1 - 2 * (2 : ℂ) ^ (-z)‖ * ‖riemannZeta z‖ :=
        mul_le_mul_of_nonneg_right hlow' (norm_nonneg _)
      nlinarith [norm_nonneg (riemannZeta z)]
    have hz1n : ‖z - 1‖ ≤ |t| + 5 := by
      calc ‖z - 1‖ = ‖(z - (23 / 20 + I * t)) + (3 / 20 + I * t)‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖(3 / 20 : ℂ) + I * t‖ := norm_add_le _ _
        _ ≤ R + (3 / 20 + |t|) := by
            rw [hzR]
            gcongr
            calc ‖(3 / 20 : ℂ) + I * t‖ ≤ ‖(3 / 20 : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
              _ = 3 / 20 + |t| := by
                rw [hIt, show (3 / 20 : ℂ) = ((3 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
                norm_num
        _ ≤ |t| + 5 := by linarith
    have hKc : 0 ≤ Kz / c := div_nonneg Kz_nonneg hc.le
    rw [Lzeta_of_ne hz1, norm_mul]
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ (|t| + 5) * ((4 + |t|) * Kz / c) :=
          mul_le_mul hz1n hζ (norm_nonneg _) (by positivity)
      _ ≤ (|t| + 5) * ((|t| + 5) * (Kz / c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hKc
      _ = (Kz / c) * (|t| + 5) ^ 2 := by ring
      _ ≤ max 1 (max B₀ (Kz / c)) * (|t| + 5) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)
theorem Lzeta_center_lower (t : ℝ) : (3 / 20) / S₀ ≤ ‖Lzeta (23 / 20 + I * t)‖ := by
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  have hre : z₀.re = 23 / 20 := by simp [hz₀]
  have hz1 : z₀ ≠ 1 := by
    intro h; rw [h] at hre; simp at hre; norm_num at hre
  rw [Lzeta_of_ne hz1, norm_mul]
  have h1 : 3 / 20 ≤ ‖z₀ - 1‖ := by
    have := Complex.abs_re_le_norm (z₀ - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at this
    norm_num at this ⊢; linarith
  have h2 : 1 / S₀ ≤ ‖riemannZeta z₀‖ := by
    have := norm_LFunction_ge (1 : DirichletCharacter ℂ 1) hre
    rwa [DirichletCharacter.LFunction_modOne_eq] at this
  calc 3 / 20 / S₀ = (3 / 20) * (1 / S₀) := by ring
    _ ≤ ‖z₀ - 1‖ * ‖riemannZeta z₀‖ :=
        mul_le_mul h1 h2 (by have := S₀_pos; positivity) (norm_nonneg _)
end Gallagher
end
section
open Complex Metric Set
namespace Gallagher
theorem logDeriv_le_of_zeroFree {G : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hG : DifferentiableOn ℂ G (ball z₀ R)) (hG0 : ∀ z ∈ ball z₀ R, G z ≠ 0)
    (hGM : ∀ z ∈ ball z₀ R, ‖G z‖ ≤ M * ‖G z₀‖) {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 2) :
    ‖deriv G z / G z‖ ≤ 24 * (Real.log M + 1) / R := by
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hGz₀ : G z₀ ≠ 0 := hG0 z₀ hz₀
  set φ : ℂ → ℂ := fun w => deriv G w / G w with hφ
  have hderiv : DifferentiableOn ℂ (deriv G) (ball z₀ R) := hG.deriv isOpen_ball
  have hφd : DifferentiableOn ℂ φ (ball z₀ R) := hderiv.div hG hG0
  obtain ⟨h, hh0, hh⟩ := (hφd.isExactOn_ball).with_val_at z₀ 0
  have hhd : DifferentiableOn ℂ h (ball z₀ R) := fun w hw => (hh w hw).differentiableAt.differentiableWithinAt
  set ψ : ℂ → ℂ := fun w => G w * Complex.exp (-h w) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball z₀ R) :=
    hG.mul (hhd.neg.cexp)
  have hψ' : (ball z₀ R).EqOn (deriv ψ) 0 := by
    intro w hw
    have hGw : HasDerivAt G (deriv G w) w :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp : HasDerivAt (fun w => Complex.exp (-h w)) (Complex.exp (-h w) * (-φ w)) w :=
      ((hh w hw).neg).cexp
    have h2 : HasDerivAt ψ (deriv G w * Complex.exp (-h w) + G w * (Complex.exp (-h w) * -φ w)) w :=
      hGw.mul hexp
    rw [h2.deriv]
    simp only [Pi.zero_apply, hφ]
    field_simp [hG0 w hw]
    ring
  have hconst : ∀ w ∈ ball z₀ R, ψ w = ψ z₀ :=
    fun w hw => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected hψd hψ' hw hz₀
  have hψz₀ : ψ z₀ = G z₀ := by simp [hψ, hh0]
  have hGexp : ∀ w ∈ ball z₀ R, G w = G z₀ * Complex.exp (h w) := by
    intro w hw
    have := hconst w hw
    rw [hψz₀] at this
    simp only [hψ] at this
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre : ∀ w ∈ ball z₀ R, (h w).re ≤ Real.log M + 1 := by
    intro w hw
    have h1 := hGM w hw
    rw [hGexp w hw, norm_mul, Complex.norm_exp] at h1
    have hpos : 0 < ‖G z₀‖ := norm_pos_iff.mpr hGz₀
    have h2 : Real.exp (h w).re ≤ M := by
      have h1' : ‖G z₀‖ * Real.exp (h w).re ≤ ‖G z₀‖ * M := by linarith [h1]
      exact le_of_mul_le_mul_left h1' hpos
    have h3 : (h w).re ≤ Real.log M := by
      rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact h2
    linarith
  have hA : 0 < Real.log M + 1 := by have := Real.log_nonneg hM; linarith
  have hBC : ∀ w, ‖w - z₀‖ ≤ 3 * R / 4 → ‖h w‖ ≤ 6 * (Real.log M + 1) := by
    intro w hw
    set f : ℂ → ℂ := fun u => h (z₀ + u) with hf
    have hfd : DifferentiableOn ℂ f (ball 0 R) := by
      intro u hu
      have hu' : z₀ + u ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hu
      exact ((hhd.differentiableAt (isOpen_ball.mem_nhds hu')).comp u
        (differentiableAt_id.const_add z₀)).differentiableWithinAt
    have hfmaps : MapsTo f (ball 0 R) {u | u.re ≤ Real.log M + 1} := by
      intro u hu
      have hu' : z₀ + u ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hu
      exact hre _ hu'
    have hwu : w - z₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; linarith
    have hf0 : f 0 = 0 := by simp [hf, hh0]
    have hbc := Complex.borelCaratheodory_zero hA hfd hfmaps hR hwu hf0
    simp only [hf, add_sub_cancel] at hbc
    have hden : R / 4 ≤ R - ‖w - z₀‖ := by linarith
    calc ‖h w‖ ≤ 2 * (Real.log M + 1) * ‖w - z₀‖ / (R - ‖w - z₀‖) := hbc
      _ ≤ 2 * (Real.log M + 1) * (3 * R / 4) / (R / 4) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = 6 * (Real.log M + 1) := by field_simp; ring
  have hcl : closedBall z (R / 4) ⊆ ball z₀ R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ < R := by linarith
  have hdc : DiffContOnCl ℂ h (ball z (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z (by positivity : R / 4 ≠ 0)]
    exact hhd.mono hcl
  have hsph : ∀ w ∈ sphere z (R / 4), ‖h w‖ ≤ 6 * (Real.log M + 1) := by
    intro w hw
    apply hBC
    rw [mem_sphere, dist_eq_norm] at hw
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ 3 * R / 4 := by linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc hsph
  have hzball : z ∈ ball z₀ R := by rw [mem_ball, dist_eq_norm]; linarith
  have hhz : deriv h z = φ z := (hh z hzball).deriv
  rw [hhz] at hcauchy
  calc ‖deriv G z / G z‖ = ‖φ z‖ := rfl
    _ ≤ 6 * (Real.log M + 1) / (R / 4) := hcauchy
    _ = 24 * (Real.log M + 1) / R := by field_simp; ring
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
lemma remove_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {ρ : ℂ} (hρ : ρ ∈ U)
    {m : ℕ} (hm : analyticOrderAt f ρ = m) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ G ρ ≠ 0 ∧ ∀ z, f z = (z - ρ) ^ m * G z := by
  obtain ⟨g, hg, hgρ, hev⟩ := (hf ρ hρ).analyticOrderAt_eq_natCast.mp hm
  refine ⟨fun z => if z = ρ then g ρ else f z / (z - ρ) ^ m, ?_, by simpa using hgρ, ?_⟩
  · intro w hw
    by_cases hwρ : w = ρ
    · subst hwρ
      apply hg.congr
      filter_upwards [hev] with z hz
      by_cases hzρ : z = w
      · subst hzρ; simp
      · simp only [if_neg hzρ]
        rw [hz, smul_eq_mul]
        field_simp [pow_ne_zero m (sub_ne_zero.mpr hzρ)]
    · have hev2 : (fun z => f z / (z - ρ) ^ m) =ᶠ[𝓝 w]
          (fun z => if z = ρ then g ρ else f z / (z - ρ) ^ m) := by
        filter_upwards [isOpen_ne.mem_nhds hwρ] with z hz
        simp [hz]
      refine AnalyticAt.congr ?_ hev2
      exact (hf w hw).div ((analyticAt_id.sub analyticAt_const).pow m)
        (pow_ne_zero _ (sub_ne_zero.mpr hwρ))
  · intro z
    by_cases hzρ : z = ρ
    · subst hzρ
      have := hev.self_of_nhds
      simpa using this
    · simp only [if_neg hzρ]
      field_simp [pow_ne_zero m (sub_ne_zero.mpr hzρ)]
lemma remove_zeros {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (m : ℂ → ℕ)
    (Z : Finset ℂ) (hZU : ∀ ρ ∈ Z, ρ ∈ U) (hm : ∀ ρ ∈ Z, analyticOrderAt f ρ = m ρ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ (∀ ρ ∈ Z, G ρ ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * G z := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G₁, hG₁, hG₁0, hG₁eq⟩ := ih (fun ρ hρ => hZU ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hm ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZU a (Finset.mem_insert_self a S)
    have hPa : (∏ ρ ∈ S, (a - ρ) ^ (m ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (fun h => ha (h ▸ hρ)))
    have hPan : AnalyticAt ℂ (fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) a := by fun_prop
    have hord : analyticOrderAt G₁ a = m a := by
      have h1 : analyticOrderAt f a =
          analyticOrderAt ((fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) * G₁) a := by
        congr 1; funext z; exact hG₁eq z
      have h0 : analyticOrderAt (fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) a = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hPa)
      rw [analyticOrderAt_mul hPan (hG₁ a haU), h0, zero_add] at h1
      rw [← h1, hm a (Finset.mem_insert_self a S)]
    obtain ⟨G, hG, hGa, hGeq⟩ := remove_zero hG₁ haU hord
    refine ⟨G, hG, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρS
      · exact hGa
      · have := hG₁0 ρ hρS
        rw [hGeq ρ] at this
        exact right_ne_zero_of_mul this
    · intro z
      rw [hG₁eq z, hGeq z, Finset.prod_insert ha]
      ring
lemma orders_finite {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∀ ρ ∈ closedBall z₀ R, analyticOrderAt f ρ ≠ ⊤ := by
  intro ρ hρ
  have hz₀ : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR
  refine hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ R).isPreconnected hz₀ hρ ?_
  rw [(analyticOrderAt_eq_zero (f := f)).mpr (Or.inr hf0)]
  exact ENat.zero_ne_top
theorem landau_logDeriv {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0)
    (hfM : ∀ z ∈ sphere z₀ R, ‖f z‖ ≤ M * ‖f z₀‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ R / 2)
    {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 4) (hfz : f z ≠ 0) :
    ‖deriv f z / f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
      48 * (Real.log M + 1) / R := by
  set U : Set ℂ := {w | AnalyticAt ℂ f w} with hU
  have hfU : AnalyticOnNhd ℂ f U := fun w hw => hw
  have hcU : closedBall z₀ R ⊆ U := fun w hw => hf w hw
  have hZcl : ∀ ρ ∈ Z, ρ ∈ closedBall z₀ R := by
    intro ρ hρ
    rw [mem_closedBall, dist_eq_norm]
    have := ((hZ ρ).mp hρ).2; linarith
  have hfin := orders_finite hR.le hf hf0
  have hm : ∀ ρ ∈ Z, analyticOrderAt f ρ = (analyticOrderNatAt f ρ : ℕ∞) := fun ρ hρ =>
    (Nat.cast_analyticOrderNatAt (hfin ρ (hZcl ρ hρ))).symm
  obtain ⟨G, hG, hG0, hGeq⟩ :=
    remove_zeros hfU (analyticOrderNatAt f) Z (fun ρ hρ => hcU (hZcl ρ hρ)) hm
  set P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ (analyticOrderNatAt f ρ) with hP
  have hfPG : f = fun w => P w * G w := funext hGeq
  have hGnz : ∀ w ∈ closedBall z₀ (R / 2), G w ≠ 0 := by
    intro w hw
    by_cases hwZ : w ∈ Z
    · exact hG0 w hwZ
    · have hfw : f w ≠ 0 := by
        intro h0
        apply hwZ
        rw [hZ]
        refine ⟨h0, ?_⟩
        rw [mem_closedBall, dist_eq_norm] at hw; exact hw
      intro hGw
      apply hfw
      rw [hGeq w, hGw, mul_zero]
  have hz₀Z : P z₀ ≠ 0 := by
    intro h; apply hf0; rw [hGeq z₀]; simp only [hP] at h; rw [h, zero_mul]
  have hGbound : ∀ w ∈ closedBall z₀ R, ‖G w‖ ≤ M * ‖G z₀‖ := by
    have hdc : DiffContOnCl ℂ G (ball z₀ R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z₀ hR.ne']
      exact fun w hw => (hG w (hcU hw)).differentiableAt.differentiableWithinAt
    intro w hw
    have hw' : w ∈ closure (ball z₀ R) := by rw [closure_ball z₀ hR.ne']; exact hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_ hw'
    intro u hu
    rw [frontier_ball z₀ hR.ne', mem_sphere, dist_eq_norm] at hu
    have hfar : ∀ ρ ∈ Z, ‖z₀ - ρ‖ ≤ ‖u - ρ‖ := by
      intro ρ hρ
      have h1 := ((hZ ρ).mp hρ).2
      have h2 : ‖u - z₀‖ ≤ ‖u - ρ‖ + ‖ρ - z₀‖ := by
        calc ‖u - z₀‖ = ‖(u - ρ) + (ρ - z₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z₀ ρ]
      linarith
    have hPle : ‖P z₀‖ ≤ ‖P u‖ := by
      simp only [hP, norm_prod, norm_pow]
      exact Finset.prod_le_prod (fun ρ _ => by positivity)
        (fun ρ hρ => pow_le_pow_left₀ (norm_nonneg _) (hfar ρ hρ) _)
    have hPz₀pos : 0 < ‖P z₀‖ := norm_pos_iff.mpr hz₀Z
    have hfu := hfM u (by rw [mem_sphere, dist_eq_norm]; exact hu)
    rw [hGeq u, hGeq z₀, norm_mul, norm_mul] at hfu
    have hPupos : 0 < ‖P u‖ := lt_of_lt_of_le hPz₀pos hPle
    have : ‖P u‖ * ‖G u‖ ≤ ‖P u‖ * (M * ‖G z₀‖) := by
      calc ‖P u‖ * ‖G u‖ ≤ M * (‖P z₀‖ * ‖G z₀‖) := hfu
        _ ≤ M * (‖P u‖ * ‖G z₀‖) := by gcongr
        _ = ‖P u‖ * (M * ‖G z₀‖) := by ring
    exact le_of_mul_le_mul_left this hPupos
  have hGd : DifferentiableOn ℂ G (ball z₀ (R / 2)) := fun w hw =>
    (hG w (hcU (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw))).differentiableAt.differentiableWithinAt
  have hA := logDeriv_le_of_zeroFree (by positivity : 0 < R / 2) hM hGd
    (fun w hw => hGnz w (ball_subset_closedBall hw))
    (fun w hw => hGbound w (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw))
    (by linarith : ‖z - z₀‖ ≤ R / 2 / 2)
  have hzZ : ∀ ρ ∈ Z, z - ρ ≠ 0 := by
    intro ρ hρ h
    apply hfz
    rw [sub_eq_zero.mp h]
    exact ((hZ ρ).mp hρ).1
  have hPz : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzZ ρ hρ)
  have hGz : G z ≠ 0 := by
    intro h; apply hfz; rw [hGeq z, h, mul_zero]
  have hzU : z ∈ U := hcU (by rw [mem_closedBall, dist_eq_norm]; linarith)
  have hlog : deriv f z / f z = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + deriv G z / G z := by
    have h1 : deriv f z / f z = logDeriv (fun w => P w * G w) z := by
      rw [← hfPG]; rfl
    rw [h1, logDeriv_mul z hPz hGz (by simp only [hP]; fun_prop) (hG z hzU).differentiableAt]
    congr 1
    have hprod := logDeriv_prod (s := Z) (x := z)
      (f := fun ρ (w : ℂ) => (w - ρ) ^ (analyticOrderNatAt f ρ))
      (fun ρ hρ => pow_ne_zero _ (hzZ ρ hρ)) (fun ρ _ => by fun_prop)
    have hPeq : P = (fun w => ∏ ρ ∈ Z, (fun ρ (w : ℂ) => (w - ρ) ^ (analyticOrderNatAt f ρ)) ρ w) := by
      funext w; simp [hP]
    rw [hPeq, hprod]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - ρ) (x := z) (by fun_prop)
      (analyticOrderNatAt f ρ)
    rw [hp, logDeriv_apply]
    simp only [deriv_sub_const, deriv_id'']
    field_simp
  rw [hlog, add_sub_cancel_left]
  calc ‖deriv G z / G z‖ ≤ 24 * (Real.log M + 1) / (R / 2) := hA
    _ = 48 * (Real.log M + 1) / R := by field_simp; ring
end Gallagher
end
section
open Complex Metric Set Filter Topology MeromorphicOn
namespace Gallagher
lemma divisor_eq_order {F : ℂ → ℂ} {U : Set ℂ} (hF : AnalyticOnNhd ℂ F U) {u : ℂ} (hu : u ∈ U)
    (hfin : analyticOrderAt F u ≠ ⊤) :
    divisor F U u = (analyticOrderNatAt F u : ℤ) := by
  rw [hF.divisor_apply hu, ← Nat.cast_analyticOrderNatAt hfin]
  simp
theorem exists_zero_finset {f : ℂ → ℂ} {z₀ : ℂ} {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∃ Z : Finset ℂ, ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ r := by
  set U := closedBall z₀ r
  have hfU : AnalyticOnNhd ℂ f U := hf.mono (closedBall_subset_closedBall hrR)
  have hfinU := orders_finite hr hfU hf0
  have hsupp := (divisor f U).finiteSupport (isCompact_closedBall z₀ r)
  have hsub : {ρ | f ρ = 0 ∧ ‖ρ - z₀‖ ≤ r} ⊆ (divisor f U).support := by
    intro ρ ⟨h0, hρ⟩
    have hρU : ρ ∈ U := by rw [mem_closedBall, dist_eq_norm]; exact hρ
    rw [Function.mem_support, divisor_eq_order hfU hρU (hfinU ρ hρU)]
    have hpos : analyticOrderAt f ρ ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨hfU ρ hρU, h0⟩
    have : analyticOrderNatAt f ρ ≠ 0 := by
      intro h
      apply hpos
      rw [← Nat.cast_analyticOrderNatAt (hfinU ρ hρU), h, Nat.cast_zero]
    exact_mod_cast this
  refine ⟨(hsupp.subset hsub).toFinset, fun ρ => ?_⟩
  rw [Set.Finite.mem_toFinset]; rfl
theorem landau_count {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0)
    (hfM : ∀ z ∈ sphere z₀ R, ‖f z‖ ≤ M * ‖f z₀‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ R / 2) :
    ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) ≤ Real.log M / Real.log 2 := by
  set c : ℂ := (f z₀)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hf0
  set F : ℂ → ℂ := fun z => f z * c with hF
  have hFa : AnalyticOnNhd ℂ F (closedBall z₀ R) := fun z hz => (hf z hz).mul analyticAt_const
  have hFz₀ : F z₀ = 1 := by simp [hF, hc, hf0]
  have hord : ∀ u ∈ closedBall z₀ R, analyticOrderAt F u = analyticOrderAt f u := by
    intro u hu
    have : F = f * (fun _ => c) := rfl
    rw [this, analyticOrderAt_mul (hf u hu) analyticAt_const,
      (analyticOrderAt_eq_zero (f := fun _ : ℂ => c)).mpr (Or.inr hc0), add_zero]
  have habsR : |R| = R := abs_of_pos hR
  have habsr : |R / 2| = R / 2 := abs_of_pos (by positivity)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := z₀) (r := R / 2) (R := R) (M := M) (f := F)
    (by rw [habsr]; positivity) (by rw [habsr, habsR]; linarith) hM (by rw [habsR]; exact hFa)
    (by rw [hFz₀]; exact one_ne_zero)
    (by
      intro z hz
      rw [habsR] at hz
      have := hfM z hz
      simp only [hF, norm_mul, hc, norm_inv]
      rw [mul_inv_le_iff₀ (norm_pos_iff.mpr hf0)]
      linarith)
  rw [hFz₀, norm_one, div_one, show R / (R / 2) = 2 by field_simp] at hJ
  rw [habsr] at hJ
  set U := closedBall z₀ (R / 2)
  have hFU : AnalyticOnNhd ℂ F U := hFa.mono (closedBall_subset_closedBall (by linarith))
  have hfin := orders_finite hR.le hf hf0
  have hsupp : (Function.support (divisor F U)) ⊆ (Z : Set ℂ) := by
    intro u hu
    rw [Function.mem_support] at hu
    have huU : u ∈ U := by
      by_contra h
      exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h)
    have huR : u ∈ closedBall z₀ R := closedBall_subset_closedBall (by linarith) huU
    rw [Finset.mem_coe, hZ]
    refine ⟨?_, by rw [mem_closedBall, dist_eq_norm] at huU; exact huU⟩
    by_contra hfu
    apply hu
    rw [divisor_eq_order hFU huU (by rw [hord u huR]; exact hfin u huR)]
    have : analyticOrderAt F u = 0 := by
      rw [hord u huR]; exact analyticOrderAt_eq_zero.mpr (Or.inr hfu)
    simp [analyticOrderNatAt, this]
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hJ
  have hZU : ∀ ρ ∈ Z, ρ ∈ U := by
    intro ρ hρ; rw [mem_closedBall, dist_eq_norm]; exact ((hZ ρ).mp hρ).2
  have heq : ∀ ρ ∈ Z, (divisor F U ρ : ℝ) = (analyticOrderNatAt f ρ : ℝ) := by
    intro ρ hρ
    have hρR : ρ ∈ closedBall z₀ R := closedBall_subset_closedBall (by linarith) (hZU ρ hρ)
    rw [divisor_eq_order hFU (hZU ρ hρ) (by rw [hord ρ hρR]; exact hfin ρ hρR)]
    simp [analyticOrderNatAt, hord ρ hρR]
  push_cast at hJ
  calc ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) = ∑ ρ ∈ Z, (divisor F U ρ : ℝ) :=
        Finset.sum_congr rfl fun ρ hρ => (heq ρ hρ).symm
    _ ≤ Real.log M / Real.log 2 := hJ
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
noncomputable def Mland (K : ℝ) (r : ℕ) (t : ℝ) : ℝ := K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2
lemma one_le_Mland {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : 1 ≤ Mland K r t := by
  unfold Mland
  have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr)
  have h2 : (1 : ℝ) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have h3 : (1 : ℝ) ≤ K * (r : ℝ) ^ 2 := by nlinarith
  nlinarith
theorem Lent_setup : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ Lent χ (23 / 20 + I * t) ≠ 0 ∧
      ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R,
        ‖Lent χ z‖ ≤ Mland K r t * ‖Lent χ (23 / 20 + I * t)‖ := by
  obtain ⟨Cζ, hCζ, hζ⟩ := Lzeta_sphere_bound
  have hS := S₀_pos
  refine ⟨max 1 (max (Cζ * (20 * S₀ / 3)) (Kz * S₀)), le_max_left _ _, ?_⟩
  intro r χ hr hχ t
  set K := max 1 (max (Cζ * (20 * S₀ / 3)) (Kz * S₀)) with hKdef
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  have hre : z₀.re = 23 / 20 := by simp [hz₀]
  have ht5 : 0 ≤ (|t| + 5) ^ 2 := by positivity
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr)
  by_cases hr1 : r = 1
  · obtain ⟨R, hR1, hR2, hbd⟩ := hζ t
    have hL : Lent χ = Lzeta := by unfold Lent; rw [if_pos hr1]
    have hlow := Lzeta_center_lower t
    have hlow0 : 0 < ‖Lzeta z₀‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨R, hR1, hR2, ?_, ?_⟩
    · rw [hL]; exact norm_pos_iff.mp hlow0
    · intro z hz
      rw [hL]
      have h1 := hbd z hz
      have h2 : 1 ≤ (20 * S₀ / 3) * ‖Lzeta z₀‖ := by
        have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 20 * S₀ / 3 by positivity)
        rwa [show 20 * S₀ / 3 * (3 / 20 / S₀) = 1 by field_simp] at this
      calc ‖Lzeta z‖ ≤ Cζ * (|t| + 5) ^ 2 := h1
        _ ≤ Cζ * (|t| + 5) ^ 2 * ((20 * S₀ / 3) * ‖Lzeta z₀‖) := by
            have : 0 ≤ Cζ * (|t| + 5) ^ 2 := by positivity
            nlinarith
        _ = (Cζ * (20 * S₀ / 3)) * 1 * (|t| + 5) ^ 2 * ‖Lzeta z₀‖ := by ring
        _ ≤ K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖Lzeta z₀‖ := by
            gcongr
            exact le_trans (le_max_left _ _) (le_max_right _ _)
        _ = Mland K r t * ‖Lzeta z₀‖ := by rfl
  · have : NeZero r := ⟨by omega⟩
    have hχ1 := ne_one_of_primitive (by omega) χ hχ
    have hL : Lent χ = χ.LFunction := by rw [Lent_eq_Lfun χ hr1, Lfun_eq]
    have hlow := norm_LFunction_ge χ hre
    have hlow0 : 0 < ‖χ.LFunction z₀‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨22 / 25, by norm_num, le_refl _, ?_, ?_⟩
    · rw [hL]; exact norm_pos_iff.mp hlow0
    · intro z hz
      rw [hL]
      have hball : z ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
        rw [mem_sphere, dist_eq_norm] at hz
        rw [mem_ball, dist_eq_norm]
        calc ‖z - (2 + I * t)‖ = ‖(z - z₀) + (-(17 / 20 : ℂ))‖ := by rw [hz₀]; ring_nf
          _ ≤ ‖z - z₀‖ + ‖(-(17 / 20 : ℂ))‖ := norm_add_le _ _
          _ < 7 / 4 := by
              rw [hz, norm_neg]
              have : ‖(17 / 20 : ℂ)‖ = 17 / 20 := by
                rw [show (17 / 20 : ℂ) = ((17 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
                norm_num
              rw [this]; norm_num
      have h1 := norm_LFunction_le_ball t χ hχ1 hball
      have h2 : 1 ≤ S₀ * ‖χ.LFunction z₀‖ := by
        have := mul_le_mul_of_nonneg_left hlow hS.le
        rwa [show S₀ * (1 / S₀) = 1 by field_simp] at this
      have h4 : (4 + |t|) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
      calc ‖χ.LFunction z‖ ≤ (4 + |t|) * (r : ℝ) ^ 2 * Kz := h1
        _ ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz := by
            have := Kz_nonneg
            gcongr
        _ ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz * (S₀ * ‖χ.LFunction z₀‖) := by
            have : 0 ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz := by have := Kz_nonneg; positivity
            nlinarith
        _ = (Kz * S₀) * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖χ.LFunction z₀‖ := by ring
        _ ≤ K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖χ.LFunction z₀‖ := by
            gcongr
            exact le_trans (le_max_right _ _) (le_max_right _ _)
        _ = Mland K r t * ‖χ.LFunction z₀‖ := rfl
theorem Lent_landau : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ ‖ρ - (23 / 20 + I * t)‖ ≤ R / 2) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) ≤ Real.log (Mland K r t) / Real.log 2) ∧
      ∀ z : ℂ, ‖z - (23 / 20 + I * t)‖ ≤ R / 4 → Lent χ z ≠ 0 →
        ‖deriv (Lent χ) z / Lent χ z - ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ ≤
          55 * (Real.log (Mland K r t) + 1) := by
  obtain ⟨K, hK, hset⟩ := Lent_setup
  refine ⟨K, hK, fun r χ hr hχ t => ?_⟩
  obtain ⟨R, hR1, hR2, h0, hbd⟩ := hset r χ hr hχ t
  have hRpos : 0 < R := by linarith
  have hM := one_le_Mland hK hr t
  have hf : AnalyticOnNhd ℂ (Lent χ) (closedBall (23 / 20 + I * t) R) := fun z _ =>
    (differentiable_Lent hr χ hχ).analyticAt z
  obtain ⟨Z, hZ⟩ := exists_zero_finset (R := R) (r := R / 2) (by linarith) (by linarith) hf h0
  refine ⟨R, hR1, hR2, Z, hZ, landau_count hRpos hM hf h0 hbd Z hZ, ?_⟩
  intro z hz hzne
  have h := landau_logDeriv hRpos hM hf h0 hbd Z hZ hz hzne
  refine h.trans ?_
  have hlog : 0 ≤ Real.log (Mland K r t) + 1 := by have := Real.log_nonneg hM; linarith
  rw [div_le_iff₀ hRpos]
  nlinarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate
namespace Gallagher
lemma re_lt_one_of_zero {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {ρ : ℂ} (h0 : Lfun χ ρ = 0)
    (h1 : ρ ≠ 1) : ρ.re < 1 := by
  by_contra hge
  push Not at hge
  rw [Lfun_eq] at h0
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h1) hge h0
end Gallagher
end
section
section
section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
namespace Rectangle
end Rectangle
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl
@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl
lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc
theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)
theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)
lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
end
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y
noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩
theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]
def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module
theorem ContinuousOn.rectangleBorder_integrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩
theorem ContinuousOn.rectangleBorderIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))
theorem ContinuousOn.rectangleBorderNoPIntegrable {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩
theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)
theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable
theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]
lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]
lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]
lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]
lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf
theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]
lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior
end
section
open Filter Set Complex Real
open scoped Topology in
private theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  have H := log_deriv_riemannZeta_add_inv_sub_bounded.neg_left
  apply H.congr_left
  intro z
  change -(deriv riemannZeta z / riemannZeta z + (z-1)⁻¹) = -deriv riemannZeta z / riemannZeta z - (z-1)⁻¹
  ring
lemma ShiftZeroBound :
    ∃ (C : ℝ), C ≥ 1 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
  have zetaAnalyticOnNhd : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ := DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  have oneAddContinuous : Continuous (fun x : ℝ => (1 + (x : ℂ))) :=
    Continuous.add continuous_const continuous_ofReal
  have ShiftZeroBoundNear :
      ∃ (C r : ℝ), r ∈ Ioo 0 1 ∧
        ∀ (δ : ℝ), δ ∈ Ioo 0 r →
          -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
    rcases Metric.mem_nhdsWithin_iff.mp hC with ⟨ε, εpos, hε⟩
    refine ⟨C, min ε (1 / 2), ⟨?_, fun δ δrange => ?_⟩⟩
    · constructor
      · positivity
      · exact lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
    · have δin : ((1 : ℂ) + δ) ∈ Metric.ball 1 ε ∩ {1}ᶜ := by
        simp only [mem_inter_iff, Metric.mem_ball, dist_self_add_left, norm_real, norm_eq_abs,
          mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero, abs_lt]
        exact ⟨⟨by linarith [δrange.1], by linarith [δrange.2, min_le_left ε (1 / 2)]⟩,
          by linarith [δrange.1]⟩
      have reBound := (Complex.re_le_norm _).trans (hε δin)
      simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, add_sub_cancel_left, sub_re, inv_re,
        ofReal_re, normSq_ofReal, div_self_mul_self', Pi.one_apply, norm_one, mul_one,
        tsub_le_iff_right] at reBound
      simp only [one_div, ← Complex.neg_re, ← neg_div, add_comm _ C, reBound]
  obtain ⟨C₀, r, rIn, boundNear⟩ := ShiftZeroBoundNear
  have ShiftZeroBoundCompact :
      ∃ (C : ℝ), ∀ (δ : ℝ), δ ∈ Icc r 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    simp only [← sub_le_iff_le_add', ← Complex.neg_re]
    refine ⟨_, fun δ hδ => le_csSup (IsCompact.bddAbove (isCompact_Icc.image_of_continuousOn ?_))
      (Set.mem_image_of_mem _ hδ)⟩
    refine ContinuousOn.add (Complex.continuous_re.comp_continuousOn
      (ContinuousOn.neg (ContinuousOn.div (ContinuousOn.comp zetaAnalyticOnNhd.deriv.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (ContinuousOn.comp zetaAnalyticOnNhd.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (fun x hx => riemannZeta_ne_zero_of_one_lt_re ?_)))) (ContinuousOn.neg
        (ContinuousOn.div continuousOn_const continuousOn_id ?_))
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right]
      linarith [rIn.1, hx.1]
    · simp only [ne_eq]
      exact fun x hx => by linarith [rIn.1, hx.1]
  obtain ⟨C₁, boundCompact⟩ := ShiftZeroBoundCompact
  refine ⟨1 + max |C₀| |C₁|, ?_, fun δ δrange => ?_⟩
  · simp only [ge_iff_le, le_add_iff_nonneg_right, le_sup_iff, abs_nonneg, or_self]
  · by_cases δ_lt_r : δ < r
    · have δIn : δ ∈ Ioo 0 r := by simp only [mem_Ioo, δrange.1, δ_lt_r, and_self]
      apply le_trans (boundNear δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₀, le_max_left |C₀| |C₁|]
    · have δIn : δ ∈ Icc r 1 := by
        simp only [mem_Icc, δrange.2.le, ← not_lt, δ_lt_r, not_false_eq_true, and_self]
      apply le_trans (boundCompact δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₁, le_max_right |C₀| |C₁|]
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def explicitFormulaIntegrand {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (s : Complex) : Complex :=
  logDeriv chi.LFunction s * (-((x : Complex) ^ s / s))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronStepWeight (y : Real) : Real :=
  if y < 1 then 0 else if y = 1 then 1 / 2 else 1
def perronKernelIntegrand (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s
def truncatedPerronKernel (y c T : Real) : Complex :=
  VIntegral' (perronKernelIntegrand y) c (-T) T
@[simp] theorem perronStepWeight_one : perronStepWeight 1 = 1 / 2 := by
  simp [perronStepWeight]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem perronKernelIntegrand_eq_exp {y : Real} (hy : 0 < y) (s : Complex) :
    perronKernelIntegrand y s =
      Complex.exp ((Real.log y : Complex) * s) / s := by
  rw [perronKernelIntegrand,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [Complex.ofReal_log hy.le]
theorem holomorphicOn_perronKernelIntegrand {y : Real} (hy : 0 < y) :
    HolomorphicOn (perronKernelIntegrand y) {s : Complex | 0 < s.re} := by
  intro s hs
  have hsne : Ne s 0 := by
    intro hzero
    subst s
    simp at hs
  have hEq :
      perronKernelIntegrand y =
        fun z : Complex => Complex.exp ((Real.log y : Complex) * z) / z := by
    funext z
    exact perronKernelIntegrand_eq_exp hy z
  rw [hEq]
  fun_prop
theorem norm_perronKernelIntegrand {y : Real} (hy : 0 < y) (s : Complex) :
    norm (perronKernelIntegrand y s) = y ^ s.re / norm s := by
  rw [perronKernelIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def twistedMangoldtSequence {N : Nat}
    (chi : DirichletCharacter Complex N) (n : Nat) : Complex :=
  chi n * (ArithmeticFunction.vonMangoldt n : Complex)
def explicitFormulaDirichletTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) (s : Complex) : Complex :=
  LSeries.term (twistedMangoldtSequence chi) s n *
    ((x : Complex) ^ s / s)
def explicitFormulaVerticalIntegral {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) : Complex :=
  VIntegral' (explicitFormulaIntegrand chi x) c (-T) T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def scalarPerronSeriesTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Complex :=
  if n = 0 then 0 else
    twistedMangoldtSequence chi n *
      truncatedPerronKernel ((x : Real) / (n : Real)) c T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem explicitFormulaDirichletTerm_eq_coeff_mul_perronKernel
    {N : Nat} (chi : DirichletCharacter Complex N) (x n : Nat)
    (s : Complex) (hn : Ne n 0) :
    explicitFormulaDirichletTerm chi x n s =
      twistedMangoldtSequence chi n *
        perronKernelIntegrand ((x : Real) / (n : Real)) s := by
  rw [explicitFormulaDirichletTerm, LSeries.term_def, if_neg hn,
    perronKernelIntegrand]
  rw [Complex.ofReal_div]
  rw [Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg x)
    (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast]
  ring
theorem VIntegral_explicitFormulaDirichletTerm_eq_scalarPerronSeriesTerm
    {N : Nat} (chi : DirichletCharacter Complex N) (x n : Nat)
    (c T : Real) :
    VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T =
      scalarPerronSeriesTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronSeriesTerm, explicitFormulaDirichletTerm,
      LSeries.term_def, VIntegral', VIntegral]
  case neg =>
    have hFunctions : (fun t : Real =>
        explicitFormulaDirichletTerm chi x n (c + t * Complex.I)) =
        fun t : Real => twistedMangoldtSequence chi n *
          perronKernelIntegrand ((x : Real) / (n : Real))
            (c + t * Complex.I) := by
      funext t
      exact explicitFormulaDirichletTerm_eq_coeff_mul_perronKernel chi x n
        (c + t * Complex.I) hn
    rw [scalarPerronSeriesTerm, if_neg hn]
    simp only [VIntegral', VIntegral, truncatedPerronKernel]
    rw [hFunctions, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem neg_logDeriv_LFunction_eq_LSeries
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 1 < s.re) :
    -logDeriv chi.LFunction s = LSeries (twistedMangoldtSequence chi) s := by
  have hSeries := DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs
  rw [logDeriv_apply,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi hs,
    DirichletCharacter.LFunction_eq_LSeries chi hs]
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  rw [hSequence, <- neg_div]
  exact hSeries.symm
theorem explicitFormulaIntegrand_eq_tsum
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (s : Complex) (hs : 1 < s.re) :
    explicitFormulaIntegrand chi x s =
      tsum (fun n : Nat => explicitFormulaDirichletTerm chi x n s) := by
  rw [explicitFormulaIntegrand]
  rw [show logDeriv chi.LFunction s * (-((x : Complex) ^ s / s)) =
      (-logDeriv chi.LFunction s) * ((x : Complex) ^ s / s) by ring]
  rw [neg_logDeriv_LFunction_eq_LSeries chi hs]
  rw [LSeries]
  simp only [explicitFormulaDirichletTerm]
  rw [<- tsum_mul_right]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronSeriesFunction {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) (c : Real) (t : Real) : Complex :=
  explicitFormulaDirichletTerm chi x n (c + t * Complex.I)
theorem perronSeriesFunction_continuous
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) :
    Continuous (perronSeriesFunction chi x n c) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    change Continuous (fun t : Real =>
      explicitFormulaDirichletTerm chi x 0 (c + t * Complex.I))
    simpa [explicitFormulaDirichletTerm, LSeries.term_def] using
      (continuous_const : Continuous (fun _ : Real => (0 : Complex)))
  case neg =>
    have hnC : Ne (n : Complex) 0 := by exact_mod_cast hn
    have hxC : Ne (x : Complex) 0 := by exact_mod_cast (Nat.ne_of_gt hx)
    have hsNe : forall t : Real, Ne ((c : Complex) + t * Complex.I) 0 := by
      intro t h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero, Complex.zero_re] at hre
      linarith
    have hpath : Continuous (fun t : Real =>
        (c : Complex) + t * Complex.I) := by
      fun_prop
    have hnPow : Continuous (fun t : Real =>
        (n : Complex) ^ ((c : Complex) + t * Complex.I)) :=
      hpath.const_cpow (Or.inl hnC)
    have hxPow : Continuous (fun t : Real =>
        (x : Complex) ^ ((c : Complex) + t * Complex.I)) :=
      hpath.const_cpow (Or.inl hxC)
    change Continuous (fun t : Real =>
      explicitFormulaDirichletTerm chi x n (c + t * Complex.I))
    simp only [explicitFormulaDirichletTerm, LSeries.term_def, hn, if_false]
    exact (continuous_const.div hnPow (fun _ =>
        Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))).mul
      (hxPow.div hpath hsNe)
def perronSeriesContinuousMap
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) : C(Real, Complex) :=
  ContinuousMap.mk (perronSeriesFunction chi x n c)
    (perronSeriesFunction_continuous chi hx n hc)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Set
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_perronSeriesFunction_le
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c : Real} (hc : 1 < c) (t : Real) :
    norm (perronSeriesFunction chi x n c t) <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [perronSeriesFunction, explicitFormulaDirichletTerm,
      LSeries.term_def]
  case neg =>
    have hcPos : 0 < c := lt_trans zero_lt_one hc
    have hcNe : Ne c 0 := ne_of_gt hcPos
    have hReNe : Ne (((c : Complex) + t * Complex.I).re) 0 := by
      simpa using hcNe
    have hNormLower : c <= norm ((c : Complex) + t * Complex.I) := by
      calc
        c = abs (((c : Complex) + t * Complex.I).re) := by
          simp [abs_of_pos hcPos]
        _ <= norm ((c : Complex) + t * Complex.I) :=
          Complex.abs_re_le_norm _
    simp only [perronSeriesFunction, explicitFormulaDirichletTerm,
      LSeries.term_def, hn, if_false, norm_mul, norm_div]
    rw [Complex.norm_natCast_cpow_of_re_ne_zero n hReNe,
      Complex.norm_natCast_cpow_of_re_ne_zero x hReNe,
      Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using hcNe)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
    have hNormPos : 0 < norm ((c : Complex) + t * Complex.I) :=
      lt_of_lt_of_le hcPos hNormLower
    have hxPowNonneg : 0 <= (x : Real) ^ c :=
      Real.rpow_nonneg (Nat.cast_nonneg x) c
    have hCoeffNonneg :
        0 <= norm (twistedMangoldtSequence chi n) / (n : Real) ^ c :=
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) c)
    calc
      norm (twistedMangoldtSequence chi n) / (n : Real) ^ c *
          ((x : Real) ^ c / norm ((c : Complex) + t * Complex.I)) <=
          norm (twistedMangoldtSequence chi n) / (n : Real) ^ c *
            ((x : Real) ^ c / c) := by
        gcongr
      _ = (x : Real) ^ c / c *
          (norm (twistedMangoldtSequence chi n) / (n : Real) ^ c) := by
        ring
theorem norm_restrict_perronSeriesContinuousMap_le
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    (n : Nat) {c T : Real} (hc : 1 < c) :
    norm ((perronSeriesContinuousMap chi hx n hc).restrict
      (TopologicalSpace.Compacts.mk (uIcc (-T) T) isCompact_uIcc)) <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) := by
  have hcPos : 0 < c := lt_trans zero_lt_one hc
  have hMajorantNonneg : 0 <=
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) :=
    mul_nonneg
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) c) (le_of_lt hcPos))
      (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hMajorantNonneg).mpr
  intro t
  simpa [perronSeriesContinuousMap] using
    norm_perronSeriesFunction_le chi hx n hc t.1
theorem summable_norm_restrict_perronSeriesContinuousMap
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) :
    Summable (fun n : Nat =>
      norm ((perronSeriesContinuousMap chi hx n hc).restrict
        (TopologicalSpace.Compacts.mk (uIcc (-T) T) isCompact_uIcc))) := by
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  have hLSeries : LSeriesSummable (twistedMangoldtSequence chi) (c : Complex) := by
    rw [hSequence]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi (by simpa using hc)
  have hMajorant : Summable (fun n : Nat =>
      ((x : Real) ^ c / c) *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / c)
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun n => norm_restrict_perronSeriesContinuousMap_le chi hx n hc)
    hMajorant
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem tsum_intervalIntegral_perronSeriesFunction
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) :
    tsum (fun n : Nat => intervalIntegral
      (perronSeriesFunction chi x n c) (-T) T MeasureTheory.volume) =
      intervalIntegral (fun t : Real =>
        tsum (fun n : Nat => perronSeriesFunction chi x n c t))
        (-T) T MeasureTheory.volume := by
  exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (summable_norm_restrict_perronSeriesContinuousMap chi hx hc)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem explicitFormulaVerticalIntegral_eq_tsum_VIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) :
    explicitFormulaVerticalIntegral chi x c T =
      tsum (fun n : Nat =>
        VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T) := by
  have hFunctions : (fun t : Real =>
      explicitFormulaIntegrand chi x (c + t * Complex.I)) =
      fun t : Real => tsum (fun n : Nat =>
        perronSeriesFunction chi x n c t) := by
    funext t
    apply explicitFormulaIntegrand_eq_tsum
    simpa using hc
  have hInterchange := tsum_intervalIntegral_perronSeriesFunction
    (T := T) chi hx hc
  simp only [explicitFormulaVerticalIntegral, VIntegral', VIntegral]
  rw [hFunctions]
  rw [<- hInterchange]
  rw [<- tsum_const_smul'' Complex.I]
  rw [<- tsum_const_smul'' (1 / (2 * Real.pi * Complex.I))]
  rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem explicitFormulaVerticalIntegral_eq_tsum_scalarPerronSeriesTerm
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) :
    explicitFormulaVerticalIntegral chi x c T =
      tsum (scalarPerronSeriesTerm chi x c T) := by
  calc
    explicitFormulaVerticalIntegral chi x c T =
        tsum (fun n : Nat =>
          VIntegral' (explicitFormulaDirichletTerm chi x n) c (-T) T) :=
      explicitFormulaVerticalIntegral_eq_tsum_VIntegral chi hx hc
    _ = tsum (scalarPerronSeriesTerm chi x c T) := by
      apply tsum_congr
      intro n
      exact VIntegral_explicitFormulaDirichletTerm_eq_scalarPerronSeriesTerm
        chi x n c T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
def scalarPerronStepTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x n : Nat) : Complex :=
  if n = 0 then 0 else
    twistedMangoldtSequence chi n *
      (perronStepWeight ((x : Real) / (n : Real)) : Complex)
def characterChebyshevHalfSum {N : Nat}
    (x : Nat) (chi : DirichletCharacter Complex N) : Complex :=
  (Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi)) +
    (1 / 2 : Complex) * twistedMangoldtSequence chi x
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def scalarPerronErrorTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Complex :=
  scalarPerronSeriesTerm chi x c T n - scalarPerronStepTerm chi x n
def scalarPerronErrorMajorantTerm {N : Nat}
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = 0 then 0 else
    norm (twistedMangoldtSequence chi n) *
      if (x : Real) / (n : Real) = 1 then c / (Real.pi * T)
      else ((x : Real) / (n : Real)) ^ c *
        min 1 (1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def sourcePerronErrorMajorantTerm (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = 0 then 0 else
    ArithmeticFunction.vonMangoldt n *
      if (x : Real) / (n : Real) = 1 then c / (Real.pi * T)
      else ((x : Real) / (n : Real)) ^ c *
        min 1 (1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_twistedMangoldtSequence_le_vonMangoldt
    {N : Nat} (chi : DirichletCharacter Complex N) (n : Nat) :
    norm (twistedMangoldtSequence chi n) <= ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (chi.norm_le_one n)
theorem scalarPerronErrorMajorantTerm_le_source
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    scalarPerronErrorMajorantTerm chi x c T n <=
      sourcePerronErrorMajorantTerm x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [scalarPerronErrorMajorantTerm, sourcePerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      simp only [scalarPerronErrorMajorantTerm,
        sourcePerronErrorMajorantTerm, hn, hRatio, if_false, if_true]
      apply mul_le_mul_of_nonneg_right
        (norm_twistedMangoldtSequence_le_vonMangoldt chi n)
      positivity
    case neg =>
      simp only [scalarPerronErrorMajorantTerm,
        sourcePerronErrorMajorantTerm, hn, hRatio, if_false]
      apply mul_le_mul_of_nonneg_right
        (norm_twistedMangoldtSequence_le_vonMangoldt chi n)
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
        (le_min zero_le_one hReciprocal)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def optimizedPerronLine (x : Nat) : Real :=
  1 + 1 / Real.log (x : Real)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem one_le_log_natCast {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (x : Real) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
  exact hLogThree.trans (Real.log_le_log (by norm_num) hxThree)
theorem optimizedPerronLine_gt_one {x : Nat} (hx : 2 < x) :
    1 < optimizedPerronLine x := by
  have hLogPos : 0 < Real.log (x : Real) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_natCast hx)
  have hInvPos : 0 < 1 / Real.log (x : Real) := by positivity
  unfold optimizedPerronLine
  linarith
theorem optimizedPerronLine_le_two {x : Nat} (hx : 2 < x) :
    optimizedPerronLine x <= 2 := by
  have hLog := one_le_log_natCast hx
  have hInv : 1 / Real.log (x : Real) <= 1 := by
    have h := one_div_le_one_div_of_le zero_lt_one hLog
    norm_num at h
    simpa only [one_div] using h
  unfold optimizedPerronLine
  linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rpow_optimizedPerronLine_eq {x : Nat} (hx : 2 < x) :
    (x : Real) ^ optimizedPerronLine x =
      (x : Real) * Real.exp 1 := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxNeOne : Ne (x : Real) 1 := by
    have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
    linarith
  unfold optimizedPerronLine
  rw [Real.rpow_add hxReal, Real.rpow_one, one_div]
  rw [Real.rpow_inv_log hxReal hxNeOne]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def vonMangoldtLSeriesNormSum (c : Real) : Real :=
  tsum (fun n : Nat =>
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n))
theorem LSeriesTerm_vonMangoldt_eq_ofReal
    {c : Real} (n : Nat) :
    LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n =
      ((ArithmeticFunction.vonMangoldt n / (n : Real) ^ c : Real) : Complex) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [LSeries.term_def]
  case neg =>
    rw [LSeries.term_def, if_neg hn]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) c]
    norm_cast
theorem re_LSeriesTerm_vonMangoldt_eq_norm
    {c : Real} (n : Nat) :
    (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n).re =
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) := by
  rw [LSeriesTerm_vonMangoldt_eq_ofReal]
  rw [Complex.ofReal_re, Complex.norm_real]
  apply Eq.symm
  rw [Real.norm_of_nonneg]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c)
theorem norm_LSeriesTerm_vonMangoldt_eq
    {c : Real} (n : Nat) :
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) =
      ArithmeticFunction.vonMangoldt n / (n : Real) ^ c := by
  rw [LSeriesTerm_vonMangoldt_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg]
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c)
theorem vonMangoldtLSeriesNormSum_eq_neg_logDeriv_re
    {c : Real} (hc : 1 < c) :
    vonMangoldtLSeriesNormSum c =
      (-deriv riemannZeta (c : Complex) / riemannZeta (c : Complex)).re := by
  have hSummable := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hSeries := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (c : Complex)) (by simpa using hc)
  rw [LSeries] at hSeries
  have hReal := congrArg Complex.re hSeries
  rw [Complex.re_tsum hSummable] at hReal
  have hTerms : (fun n : Nat =>
      (LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n).re) = fun n : Nat =>
      norm (LSeries.term
        (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
        (c : Complex) n) := by
    funext n
    exact re_LSeriesTerm_vonMangoldt_eq_norm n
  rw [hTerms] at hReal
  exact hReal
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem scalarPerronErrorMajorantTerm_le_summable
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (n : Nat) :
    scalarPerronErrorMajorantTerm chi x c T n <=
      (x : Real) ^ c *
          norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n) +
        if n = x then
          norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
        else 0 := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronErrorMajorantTerm, LSeries.term_def,
      (Nat.ne_of_gt hx).symm]
  case neg =>
    have hnRealNe : Ne (n : Real) 0 := by exact_mod_cast hn
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      have hxnReal : (x : Real) = (n : Real) :=
        (div_eq_one_iff_eq hnRealNe).mp hRatio
      have hxn : x = n := by exact_mod_cast hxnReal
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_pos hRatio,
        if_pos hxn.symm]
      exact le_add_of_nonneg_left (mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg x) c) (norm_nonneg _))
    case neg =>
      have hnx : Ne n x := by
        intro h
        subst n
        apply hRatio
        exact div_self (by exact_mod_cast (Nat.ne_of_gt hx))
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_neg hRatio,
        if_neg hnx]
      calc
        norm (twistedMangoldtSequence chi n) *
            (((x : Real) / (n : Real)) ^ c *
              min 1 (1 / (Real.pi * T *
                abs (Real.log ((x : Real) / (n : Real)))))) <=
            norm (twistedMangoldtSequence chi n) *
              (((x : Real) / (n : Real)) ^ c * 1) := by
          gcongr
          exact min_le_left _ _
        _ = (x : Real) ^ c *
            norm (LSeries.term (twistedMangoldtSequence chi)
              (c : Complex) n) := by
          rw [LSeries.term_def, if_neg hn, norm_div,
            Complex.norm_natCast_cpow_of_re_ne_zero n (by simpa using ne_of_gt hc),
            Real.div_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg n) c]
          simp only [Complex.ofReal_re, mul_one]
          ring
        _ = (x : Real) ^ c *
              norm (LSeries.term (twistedMangoldtSequence chi)
                (c : Complex) n) + 0 := by
          ring
theorem scalarPerronErrorMajorantTerm_nonneg
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    0 <= scalarPerronErrorMajorantTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [scalarPerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_pos hRatio]
      positivity
    case neg =>
      rw [scalarPerronErrorMajorantTerm, if_neg hn, if_neg hRatio]
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
          (le_min zero_le_one hReciprocal))
theorem summable_scalarPerronErrorMajorantTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronErrorMajorantTerm chi x c T) := by
  have hSequence : twistedMangoldtSequence chi =
      (fun n : Nat => chi n) *
        (fun n : Nat => (ArithmeticFunction.vonMangoldt n : Complex)) := by
    funext n
    rfl
  have hLSeries : LSeriesSummable (twistedMangoldtSequence chi) (c : Complex) := by
    rw [hSequence]
    exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      (x : Real) ^ c *
        norm (LSeries.term (twistedMangoldtSequence chi) (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c)
  have hEndpoint : Summable (fun n : Nat =>
      if n = x then
        norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
      else 0) := by
    have hFunction : (fun n : Nat =>
        if n = x then
          norm (twistedMangoldtSequence chi n) * (c / (Real.pi * T))
        else 0) = fun n : Nat =>
          if n = x then
            norm (twistedMangoldtSequence chi x) * (c / (Real.pi * T))
          else 0 := by
      funext n
      by_cases hnx : n = x
      case pos =>
        subst n
        rfl
      case neg =>
        simp [hnx]
    rw [hFunction]
    exact (hasSum_ite_eq x
      (norm (twistedMangoldtSequence chi x) * (c / (Real.pi * T)))).summable
  apply Summable.of_nonneg_of_le
    (fun n => scalarPerronErrorMajorantTerm_nonneg chi hx
      (lt_trans zero_lt_one hc) hT n)
    (fun n => scalarPerronErrorMajorantTerm_le_summable chi hx
      (lt_trans zero_lt_one hc) n)
    (hBase.add hEndpoint)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_twistedMangoldtSequence_one_eq (n : Nat) :
    norm (twistedMangoldtSequence (1 : DirichletCharacter Complex 1) n) =
      ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hOneFunction :
      ((fun m : Nat => (1 : DirichletCharacter Complex 1) m) : Nat -> Complex) = 1 :=
    DirichletCharacter.modOne_eq_one
  have hOneValue : (1 : DirichletCharacter Complex 1) n = 1 := by
    simpa using congrFun hOneFunction n
  rw [hOneValue, norm_one, one_mul]
theorem summable_sourcePerronErrorMajorantTerm
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (sourcePerronErrorMajorantTerm x c T) := by
  have hFunction : sourcePerronErrorMajorantTerm x c T =
      scalarPerronErrorMajorantTerm
        (1 : DirichletCharacter Complex 1) x c T := by
    funext n
    unfold sourcePerronErrorMajorantTerm
    unfold scalarPerronErrorMajorantTerm
    rw [norm_twistedMangoldtSequence_one_eq]
  rw [hFunction]
  exact summable_scalarPerronErrorMajorantTerm
    (1 : DirichletCharacter Complex 1) hx hc hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem perronStepWeight_natRatio_eq_one_of_lt
    {x n : Nat} (hn : 0 < n) (hnx : n < x) :
    perronStepWeight ((x : Real) / (n : Real)) = 1 := by
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatio : 1 < (x : Real) / (n : Real) := by
    rw [one_lt_div hnReal]
    exact hnxReal
  simp [perronStepWeight, not_lt_of_ge hRatio.le, ne_of_gt hRatio]
theorem perronStepWeight_natRatio_eq_half
    {x : Nat} (hx : 0 < x) :
    perronStepWeight ((x : Real) / (x : Real)) = 1 / 2 := by
  have hxNe : Ne (x : Real) 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  simp [hxNe, perronStepWeight]
theorem perronStepWeight_natRatio_eq_zero_of_lt
    {x n : Nat} (hn : 0 < n) (hxn : x < n) :
    perronStepWeight ((x : Real) / (n : Real)) = 0 := by
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hRatio : (x : Real) / (n : Real) < 1 := by
    rw [div_lt_one hnReal]
    exact hxnReal
  simp [perronStepWeight, hRatio]
theorem scalarPerronStepTerm_eq_coeff_of_lt
    {N x n : Nat} (chi : DirichletCharacter Complex N)
    (hn : 0 < n) (hnx : n < x) :
    scalarPerronStepTerm chi x n = twistedMangoldtSequence chi n := by
  simp [scalarPerronStepTerm, Nat.ne_of_gt hn,
    perronStepWeight_natRatio_eq_one_of_lt hn hnx]
theorem scalarPerronStepTerm_eq_half
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    scalarPerronStepTerm chi x x =
      (1 / 2 : Complex) * twistedMangoldtSequence chi x := by
  rw [scalarPerronStepTerm, if_neg (Nat.ne_of_gt hx),
    perronStepWeight_natRatio_eq_half hx]
  simpa using mul_comm (twistedMangoldtSequence chi x) (1 / 2 : Complex)
theorem scalarPerronStepTerm_eq_zero_of_lt
    {N x n : Nat} (chi : DirichletCharacter Complex N)
    (hn : 0 < n) (hxn : x < n) :
    scalarPerronStepTerm chi x n = 0 := by
  simp [scalarPerronStepTerm, Nat.ne_of_gt hn,
    perronStepWeight_natRatio_eq_zero_of_lt hn hxn]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
theorem summable_scalarPerronStepTerm
    {N x : Nat} (chi : DirichletCharacter Complex N) :
    Summable (scalarPerronStepTerm chi x) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc 1 x)
  intro n hnMem
  by_cases hnZero : n = 0
  case pos =>
    simp [scalarPerronStepTerm, hnZero]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
    have hOne : 1 <= n := hnPos
    have hNotLe : Not (n <= x) := by
      intro hnx
      exact hnMem (by simp [hOne, hnx])
    exact scalarPerronStepTerm_eq_zero_of_lt chi hnPos
      (Nat.lt_of_not_ge hNotLe)
theorem tsum_scalarPerronStepTerm_eq_characterChebyshevHalfSum
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    tsum (scalarPerronStepTerm chi x) = characterChebyshevHalfSum x chi := by
  have hTail : forall n : Nat, Not (Membership.mem (Finset.Icc 1 x) n) ->
      scalarPerronStepTerm chi x n = 0 := by
    intro n hnMem
    by_cases hnZero : n = 0
    case pos =>
      simp [scalarPerronStepTerm, hnZero]
    case neg =>
      have hnPos : 0 < n := Nat.pos_of_ne_zero hnZero
      have hOne : 1 <= n := hnPos
      have hNotLe : Not (n <= x) := by
        intro hnx
        exact hnMem (by simp [hOne, hnx])
      exact scalarPerronStepTerm_eq_zero_of_lt chi hnPos
        (Nat.lt_of_not_ge hNotLe)
  rw [tsum_eq_sum hTail]
  have hInterior :
      Finset.sum (Finset.Ico 1 x) (scalarPerronStepTerm chi x) =
        Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi) := by
    apply Finset.sum_congr rfl
    intro n hnMem
    have hnBounds := Finset.mem_Ico.mp hnMem
    exact scalarPerronStepTerm_eq_coeff_of_lt chi
      (lt_of_lt_of_le zero_lt_one hnBounds.1) hnBounds.2
  have hxMem : Membership.mem (Finset.Icc 1 x) x :=
    Finset.mem_Icc.mpr (And.intro hx (le_refl x))
  have hDecomp := Finset.sum_erase_add (Finset.Icc 1 x)
    (scalarPerronStepTerm chi x) hxMem
  rw [Finset.Icc_erase_right] at hDecomp
  rw [<- hDecomp]
  rw [scalarPerronStepTerm_eq_half chi hx]
  unfold characterChebyshevHalfSum
  rw [hInterior]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open MeasureTheory Set
namespace BombieriVinogradov.SiegelWalfisz
theorem integrableOn_rpow_Iic
    {y : Real} (hy1 : 1 < y) (c : Real) :
    IntegrableOn (fun x : Real => y ^ x) (Iic c) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  simpa [Real.rpow_def_of_pos hy] using
    integrableOn_exp_mul_Iic (Real.log_pos hy1) c
theorem integral_rpow_Iic
    {y : Real} (hy1 : 1 < y) (c : Real) :
    integral (volume.restrict (Iic c)) (fun x : Real => y ^ x) =
      y ^ c / abs (Real.log y) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [show (fun x : Real => y ^ x) =
      fun x : Real => Real.exp (Real.log y * x) by
    funext x
    exact Real.rpow_def_of_pos hy x]
  rw [integral_exp_mul_Iic (Real.log_pos hy1)]
  rw [(Real.rpow_def_of_pos hy c).symm]
  rw [abs_of_pos (Real.log_pos hy1)]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter MeasureTheory Set Topology
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_perron_left_horizontal_le
    {y t x : Real} (hy : 0 < y) (ht : 0 < abs t) :
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) <= y ^ x / abs t := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : abs t <=
      norm ((x : Complex) + (t : Complex) * Complex.I) := by
    simpa using Complex.abs_im_le_norm
      ((x : Complex) + (t : Complex) * Complex.I)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) ht hLower
theorem integrableOn_perron_horizontal_Iic
    {y c t : Real} (hy1 : 1 < y) (ht : 0 < abs t) :
    IntegrableOn
      (fun x : Real => perronKernelIntegrand y
        ((x : Complex) + (t : Complex) * Complex.I))
      (Iic c) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hDom : IntegrableOn (fun x : Real => y ^ x / abs t) (Iic c) :=
    (integrableOn_rpow_Iic hy1 c).div_const (abs t)
  apply hDom.mono'
  next =>
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Iic
    intro x _
    have hEq :
        (fun u : Real => perronKernelIntegrand y
          ((u : Complex) + (t : Complex) * Complex.I)) =
          fun u : Real =>
            Complex.exp
                ((Real.log y : Complex) *
                  ((u : Complex) + (t : Complex) * Complex.I)) /
              ((u : Complex) + (t : Complex) * Complex.I) := by
      funext u
      exact perronKernelIntegrand_eq_exp hy _
    rw [hEq]
    fun_prop (disch :=
      intro hzero
      have hImag := congrArg Complex.im hzero
      simp at hImag
      exact (ne_of_gt ht) (abs_eq_zero.mpr hImag))
  next =>
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    exact norm_perron_left_horizontal_le hy ht
def leftHorizontalIntegral (y c t : Real) : Complex :=
  integral (volume.restrict (Iic c))
    (fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))
theorem tendsto_hIntegral'_left_atTop
    {y c t : Real} (hy1 : 1 < y) (ht : 0 < abs t) :
    Tendsto
      (fun R : Real => HIntegral' (perronKernelIntegrand y) (-R) c t)
      atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c t)) := by
  have hLimit := intervalIntegral_tendsto_integral_Iic
    (f := fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) c
    (integrableOn_perron_horizontal_Iic hy1 ht)
    tendsto_neg_atTop_atBot
  simpa [HIntegral', HIntegral, leftHorizontalIntegral, smul_eq_mul] using
    hLimit.const_smul (1 / (2 * Real.pi * Complex.I) : Complex)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter MeasureTheory Set
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_integral_perron_horizontal_Iic_lt
    {y c t : Real} (hy1 : 1 < y) (hc : 0 < c) (ht : 0 < abs t) :
    norm
        (integral (volume.restrict (Iic c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <
      y ^ c / (abs t * abs (Real.log y)) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  let mu := volume.restrict (Iic c)
  let f : Real -> Real := fun x =>
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))
  let g : Real -> Real := fun x => y ^ x / abs t
  have hf : Integrable f mu := by
    dsimp [f, mu]
    exact (integrableOn_perron_horizontal_Iic hy1 ht).norm
  have hg : Integrable g mu := by
    dsimp [g, mu]
    exact (integrableOn_rpow_Iic hy1 c).div_const (abs t)
  have hfg : Filter.Eventually (fun x => f x <= g x) (ae mu) :=
    Eventually.of_forall fun x => by
      exact norm_perron_left_horizontal_le hy ht
  have hdInt : Integrable (g - f) mu := hg.sub hf
  have hdNonneg : Filter.Eventually (fun x => 0 <= (g - f) x) (ae mu) :=
    hfg.mono fun x hx => by
      simpa only [Pi.sub_apply, sub_nonneg] using hx
  have hSmallSubset : Set.Ioc (-2 : Real) (-1) <= Set.Iic c := by
    intro x hx
    change x <= c
    linarith [hx.2]
  have hSmallSupport :
      Set.Ioc (-2 : Real) (-1) <= Function.support (g - f) := by
    intro x hx
    change Ne ((g - f) x) 0
    apply ne_of_gt
    rw [Pi.sub_apply, sub_pos]
    dsimp [f, g]
    rw [norm_perronKernelIntegrand hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero]
    have hx0 : Ne x 0 := by linarith [hx.2]
    have hDenom : abs t <
        norm ((x : Complex) + (t : Complex) * Complex.I) := by
      have hStrict := (Complex.abs_im_lt_norm).2 (by
        simpa using hx0 :
          Ne (((x : Complex) + (t : Complex) * Complex.I).re) 0)
      simpa using hStrict
    exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hy x) ht hDenom
  have hSmallMeasure : 0 < mu (Set.Ioc (-2 : Real) (-1)) := by
    dsimp [mu]
    rw [Measure.restrict_apply measurableSet_Ioc]
    rw [Set.inter_eq_left.mpr hSmallSubset]
    norm_num [Real.volume_Ioc]
  have hSupportMeasure : 0 < mu (Function.support (g - f)) :=
    hSmallMeasure.trans_le (measure_mono hSmallSupport)
  have hdPos : 0 < integral mu (g - f) :=
    (integral_pos_iff_support_of_nonneg_ae hdNonneg hdInt).2 hSupportMeasure
  change 0 < integral mu (fun x => g x - f x) at hdPos
  rw [integral_sub hg hf] at hdPos
  have hStrictIntegral : integral mu f < integral mu g := by linarith
  calc
    norm
        (integral (volume.restrict (Iic c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral mu f := by
      dsimp [mu, f]
      exact norm_integral_le_integral_norm _
    _ < integral mu g := hStrictIntegral
    _ = (1 / abs t) *
        integral (volume.restrict (Iic c)) (fun x : Real => y ^ x) := by
      dsimp [mu, g]
      rw [show (fun x : Real => y ^ x / abs t) =
          fun x : Real => (1 / abs t) * y ^ x by
        funext x
        ring]
      rw [integral_const_mul]
    _ = y ^ c / (abs t * abs (Real.log y)) := by
      rw [integral_rpow_Iic hy1]
      ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronKernelRemainder (y : Real) (s : Complex) : Complex :=
  dslope (fun z : Complex =>
    Complex.exp ((Real.log y : Complex) * z)) 0 s
theorem differentiableAt_perronKernelRemainder
    (y : Real) (s : Complex) :
    DifferentiableAt Complex (perronKernelRemainder y) s := by
  let h : Complex -> Complex := fun z =>
    Complex.exp ((Real.log y : Complex) * z)
  by_cases hs : s = 0
  next =>
    subst s
    have hh : AnalyticAt Complex h 0 := by
      dsimp [h]
      fun_prop
    choose p hp using hh
    exact hp.has_fpower_series_dslope_fslope.differentiableAt
  next =>
    change DifferentiableAt Complex (dslope h 0) s
    exact (differentiableAt_dslope_of_ne hs).2 (by
      dsimp [h]
      fun_prop)
theorem perronKernelIntegrand_sub_pole_eq_remainder
    {y : Real} (hy : 0 < y) :
    Set.EqOn
      (perronKernelIntegrand y - fun s : Complex => 1 / (s - 0))
      (perronKernelRemainder y) (Set.compl ({0} : Set Complex)) := by
  intro s hs
  have hs0 : Ne s 0 := by
    intro h
    apply hs
    simp [h]
  rw [Pi.sub_apply, perronKernelIntegrand_eq_exp hy]
  rw [perronKernelRemainder, dslope_of_ne _ hs0]
  simp only [slope, sub_zero, Complex.exp_zero, mul_zero, one_div]
  simp only [vsub_eq_sub, smul_eq_mul]
  ring
theorem rectangleIntegral'_perron_eq_one
    {y : Real} (hy : 0 < y) {z w : Complex}
    (hRe : z.re <= w.re) (hIm : z.im <= w.im)
    (hZero : Membership.mem (nhds (0 : Complex)) (Complex.Rectangle z w)) :
    RectangleIntegral' (perronKernelIntegrand y) z w = 1 := by
  apply ResidueTheoremOnRectangleWithSimplePole hRe hIm hZero
    (g := perronKernelRemainder y)
  next =>
    intro s _
    exact (differentiableAt_perronKernelRemainder y s).differentiableWithinAt
  next =>
    exact (perronKernelIntegrand_sub_pole_eq_remainder hy).mono
      (Set.sdiff_subset_compl _ _)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem truncatedPerronKernel_sub_one_eq_left_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hR : 0 < R) :
    truncatedPerronKernel y c T - 1 =
      -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
        HIntegral' (perronKernelIntegrand y) (-R) c T +
          VIntegral' (perronKernelIntegrand y) (-R) (-T) T := by
  let z : Complex := ((-R : Real) : Complex) -
    Complex.I * (T : Complex)
  let w : Complex := (c : Complex) + Complex.I * (T : Complex)
  have hIm : z.im <= w.im := by
    dsimp [z, w]
    simp
    linarith
  have hRe : z.re <= w.re := by
    dsimp [z, w]
    simp
    linarith
  have hZero : Membership.mem (nhds (0 : Complex)) (Complex.Rectangle z w) := by
    rw [rectangle_mem_nhds_iff]
    simp only [Complex.mem_reProdIm, z, w, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.add_re,
      add_zero, Complex.sub_im, Complex.mul_im, one_mul, zero_add,
      zero_sub, Complex.add_im, Complex.zero_re, Complex.zero_im]
    rw [Set.uIoo_of_lt (by linarith), Set.uIoo_of_lt (by linarith)]
    exact And.intro (And.intro (by linarith) hc)
      (And.intro (by linarith) hT)
  have hResidue := rectangleIntegral'_perron_eq_one hy hRe hIm hZero
  simp only [z, w, RectangleIntegral', RectangleIntegral, smul_eq_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
    sub_zero, Complex.add_re, add_zero, Complex.sub_im, Complex.mul_im,
    one_mul, zero_add, zero_sub, Complex.add_im] at hResidue
  simp only [truncatedPerronKernel, HIntegral', VIntegral', smul_eq_mul]
  linear_combination hResidue
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter Topology
namespace BombieriVinogradov.SiegelWalfisz
private lemma norm_perron_left_vertical_integrand_le_bv420
    {y R t : Real} (hy : 0 < y) (hR : 0 < R) :
    norm (perronKernelIntegrand y
      (((-R : Real) : Complex) + (t : Complex) * Complex.I)) <=
      y ^ (-R) / R := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : R <=
      norm (((-R : Real) : Complex) + (t : Complex) * Complex.I) := by
    have hAbs := Complex.abs_re_le_norm
      (((-R : Real) : Complex) + (t : Complex) * Complex.I)
    simpa [abs_of_pos hR] using hAbs
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le (-R)) hR hLower
theorem norm_vIntegral'_perron_left_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral' (perronKernelIntegrand y) (-R) (-T) T) <=
      (T / Real.pi) * (y ^ (-R) / R) := by
  rw [VIntegral', norm_smul]
  have hRaw :
      norm (VIntegral (perronKernelIntegrand y) (-R) (-T) T) <=
        2 * T * (y ^ (-R) / R) := by
    rw [VIntegral, norm_smul]
    simp only [Complex.norm_I, one_mul]
    have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T) (b := T)
      (f := fun t : Real => perronKernelIntegrand y
        (((-R : Real) : Complex) + (t : Complex) * Complex.I))
      (C := y ^ (-R) / R)
      (fun t _ => norm_perron_left_vertical_integrand_le_bv420 hy hR)
    calc
      norm
          (intervalIntegral
            (fun t : Real => perronKernelIntegrand y
              (((-R : Real) : Complex) + (t : Complex) * Complex.I))
            (-T) T MeasureTheory.volume) <=
          (y ^ (-R) / R) * abs (T - -T) := hIntegral
      _ = 2 * T * (y ^ (-R) / R) := by
        rw [abs_of_nonneg (by linarith)]
        ring
  calc
    norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        norm (VIntegral (perronKernelIntegrand y) (-R) (-T) T) <=
        norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          (2 * T * (y ^ (-R) / R)) := by
      gcongr
    _ = (T / Real.pi) * (y ^ (-R) / R) := by
      rw [norm_div, norm_one, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      field_simp [ne_of_gt Real.pi_pos]
theorem tendsto_vIntegral'_perron_left_atTop
    {y T : Real} (hy1 : 1 < y) (hT : 0 <= T) :
    Tendsto (fun R : Real =>
      VIntegral' (perronKernelIntegrand y) (-R) (-T) T) atTop (nhds 0) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hY : Tendsto (fun R : Real => y ^ (-R)) atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one y hy1).comp tendsto_neg_atTop_atBot
  have hInv : Tendsto (fun R : Real => Inv.inv R) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hMajorant :
      Tendsto (fun R : Real => (T / Real.pi) * (y ^ (-R) / R))
        atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hY.mul hInv).const_mul (T / Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajorant
  filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
  exact norm_vIntegral'_perron_left_le hy hR hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter Topology
namespace BombieriVinogradov.SiegelWalfisz
theorem truncatedPerronKernel_sub_one_eq_leftHorizontalIntegrals
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    truncatedPerronKernel y c T - 1 =
      -(1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c (-T) +
        (1 / (2 * Real.pi * Complex.I) : Complex) *
          leftHorizontalIntegral y c T := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hMinusAbs : 0 < abs (-T) :=
    abs_pos.mpr (neg_ne_zero.mpr hT.ne')
  have hPlusAbs : 0 < abs T := abs_pos.mpr hT.ne'
  have hBottom := tendsto_hIntegral'_left_atTop
    (c := c) hy1 hMinusAbs
  have hTop := tendsto_hIntegral'_left_atTop
    (c := c) hy1 hPlusAbs
  have hLeft := tendsto_vIntegral'_perron_left_atTop hy1 hT.le
  have hCombined := (hBottom.neg.add hTop).add hLeft
  have hFinite : Filter.Eventually
      (fun R : Real => truncatedPerronKernel y c T - 1 =
        -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
          HIntegral' (perronKernelIntegrand y) (-R) c T +
            VIntegral' (perronKernelIntegrand y) (-R) (-T) T) atTop := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
    exact truncatedPerronKernel_sub_one_eq_left_rectangle_terms hy hc hT hR
  have hConst : Tendsto
      (fun _ : Real => truncatedPerronKernel y c T - 1) atTop
      (nhds
        (-(1 / (2 * Real.pi * Complex.I) : Complex) *
            leftHorizontalIntegral y c (-T) +
          (1 / (2 * Real.pi * Complex.I) : Complex) *
            leftHorizontalIntegral y c T)) := by
    have hCombined' : Tendsto
        (fun R : Real =>
          -HIntegral' (perronKernelIntegrand y) (-R) c (-T) +
            HIntegral' (perronKernelIntegrand y) (-R) c T +
              VIntegral' (perronKernelIntegrand y) (-R) (-T) T)
        atTop
        (nhds
          (-(1 / (2 * Real.pi * Complex.I) : Complex) *
              leftHorizontalIntegral y c (-T) +
            (1 / (2 * Real.pi * Complex.I) : Complex) *
              leftHorizontalIntegral y c T)) := by
      simpa using hCombined
    apply hCombined'.congr'
    filter_upwards [hFinite] with R hR
    exact hR.symm
  exact tendsto_nhds_unique tendsto_const_nhds hConst
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_sub_one_lt_log_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) <
      y ^ c / (Real.pi * T * abs (Real.log y)) := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  let B : Real := y ^ c / (T * abs (Real.log y))
  have hMinusAbs : 0 < abs (-T) :=
    abs_pos.mpr (neg_ne_zero.mpr hT.ne')
  have hPlusAbs : 0 < abs T := abs_pos.mpr hT.ne'
  have hMinus : norm (leftHorizontalIntegral y c (-T)) < B := by
    simpa [B, leftHorizontalIntegral, abs_of_pos hT] using
      (norm_integral_perron_horizontal_Iic_lt hy1 hc hMinusAbs)
  have hPlus : norm (leftHorizontalIntegral y c T) < B := by
    simpa [B, leftHorizontalIntegral, abs_of_pos hT] using
      (norm_integral_perron_horizontal_Iic_lt hy1 hc hPlusAbs)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  rw [truncatedPerronKernel_sub_one_eq_leftHorizontalIntegrals hy1 hc hT]
  change norm
      (-a * leftHorizontalIntegral y c (-T) +
        a * leftHorizontalIntegral y c T) < _
  calc
    norm
        (-a * leftHorizontalIntegral y c (-T) +
          a * leftHorizontalIntegral y c T) <=
        norm (-a * leftHorizontalIntegral y c (-T)) +
          norm (a * leftHorizontalIntegral y c T) := norm_add_le _ _
    _ = norm a * norm (leftHorizontalIntegral y c (-T)) +
          norm a * norm (leftHorizontalIntegral y c T) := by
      rw [norm_mul, norm_mul, norm_neg]
    _ < norm a * B + norm a * B := by
      exact add_lt_add (mul_lt_mul_of_pos_left hMinus hCoeffPos)
        (mul_lt_mul_of_pos_left hPlus hCoeffPos)
    _ = y ^ c / (Real.pi * T * abs (Real.log y)) := by
      rw [hCoeff]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem circleIntegral_perronKernelIntegrand_eq
    {y R : Real} (hy : 0 < y) (hR : 0 < R) :
    circleIntegral (perronKernelIntegrand y) 0 R =
      2 * Real.pi * Complex.I := by
  let h : Complex -> Complex := fun z =>
    Complex.exp ((Real.log y : Complex) * z)
  have hd : DifferentiableOn Complex h (Metric.closedBall 0 R) := by
    intro z _
    dsimp [h]
    fun_prop
  have hw : Metric.ball (0 : Complex) R 0 := Metric.mem_ball_self hR
  have hC := hd.circleIntegral_sub_inv_smul hw
  have hEq : perronKernelIntegrand y =
      fun z : Complex => Inv.inv (z - 0) * h z := by
    funext z
    rw [perronKernelIntegrand_eq_exp hy]
    dsimp [h]
    simp [div_eq_mul_inv, mul_comm]
  rw [hEq]
  simpa [smul_eq_mul, h] using hC
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronRightArcRadius (c T : Real) : Real := Real.sqrt (c ^ 2 + T ^ 2)
def perronRightArcAngle (c T : Real) : Real := Real.arctan (T / c)
def perronRightArc (c T theta : Real) : Complex :=
  circleMap 0 (perronRightArcRadius c T) theta
private lemma sqrt_one_add_div_sq_bv424
    {c T : Real} (hc : 0 < c) :
    Real.sqrt (1 + (T / c) ^ 2) = perronRightArcRadius c T / c := by
  rw [show 1 + (T / c) ^ 2 = (c ^ 2 + T ^ 2) / c ^ 2 by
    field_simp]
  rw [Real.sqrt_div (by positivity)]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rfl
theorem perronRightArc_angle
    {c T : Real} (hc : 0 < c) :
    perronRightArc c T (perronRightArcAngle c T) =
      (c : Complex) + (T : Complex) * Complex.I := by
  have hRoot := sqrt_one_add_div_sq_bv424 (T := T) hc
  apply Complex.ext
  next =>
    simp only [perronRightArc, circleMap_zero_re, perronRightArcAngle,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [Real.cos_arctan, hRoot]
    field_simp [ne_of_gt (show 0 < perronRightArcRadius c T by
      dsimp [perronRightArcRadius]
      positivity)]
  next =>
    simp only [perronRightArc, circleMap_zero_im, perronRightArcAngle,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
    rw [Real.sin_arctan, hRoot]
    field_simp [ne_of_gt (show 0 < perronRightArcRadius c T by
      dsimp [perronRightArcRadius]
      positivity)]
    ring
theorem perronRightArc_neg_angle
    {c T : Real} (hc : 0 < c) :
    perronRightArc c T (-perronRightArcAngle c T) =
      (c : Complex) - (T : Complex) * Complex.I := by
  have hPlus := perronRightArc_angle (T := T) hc
  apply Complex.ext
  next =>
    simp only [perronRightArc, circleMap_zero_re, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
    rw [Real.cos_neg]
    simpa [perronRightArc, circleMap_zero_re] using congrArg Complex.re hPlus
  next =>
    simp only [perronRightArc, circleMap_zero_im, Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, zero_sub]
    rw [Real.sin_neg]
    have hIm : perronRightArcRadius c T *
        Real.sin (perronRightArcAngle c T) = T := by
      simpa [perronRightArc, circleMap_zero_im] using congrArg Complex.im hPlus
    nlinarith
theorem perronRightArc_re_ge
    {c T theta : Real} (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (-perronRightArcAngle c T)
      (perronRightArcAngle c T) theta) :
    c <= (perronRightArc c T theta).re := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hThetaBounds :
      And (-perronRightArcAngle c T <= theta)
        (theta <= perronRightArcAngle c T) := by
    rw [Set.uIcc_of_le (by linarith :
      -perronRightArcAngle c T <= perronRightArcAngle c T)] at htheta
    change And (-perronRightArcAngle c T <= theta)
      (theta <= perronRightArcAngle c T) at htheta
    exact htheta
  have hAbs : abs theta <= perronRightArcAngle c T :=
    abs_le.mpr hThetaBounds
  have hAnglePi : perronRightArcAngle c T <= Real.pi :=
    (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])
  have hCos :
      Real.cos (perronRightArcAngle c T) <= Real.cos theta := by
    have hCosAbs := Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg theta) hAnglePi hAbs
    simpa using hCosAbs
  have hRadius : 0 <= perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hEndpointRe :
      perronRightArcRadius c T * Real.cos (perronRightArcAngle c T) = c := by
    simpa [perronRightArc, circleMap_zero_re] using
      congrArg Complex.re (perronRightArc_angle (T := T) hc)
  have hMul := mul_le_mul_of_nonneg_left hCos hRadius
  simpa [perronRightArc, circleMap_zero_re, hEndpointRe] using hMul
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronLeftArc (c T theta : Real) : Complex :=
  circleMap 0 (perronRightArcRadius c T) theta
theorem perronLeftArc_re_le
    {c T theta : Real} (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (perronRightArcAngle c T)
      (2 * Real.pi - perronRightArcAngle c T) theta) :
    (perronLeftArc c T theta).re <= c := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hOrdered : perronRightArcAngle c T <=
      2 * Real.pi - perronRightArcAngle c T := by
    linarith [Real.pi_pos]
  have hBounds :
      And (perronRightArcAngle c T <= theta)
        (theta <= 2 * Real.pi - perronRightArcAngle c T) := by
    rw [Set.uIcc_of_le hOrdered] at htheta
    exact htheta
  have hCos : Real.cos theta <= Real.cos (perronRightArcAngle c T) := by
    rcases le_total theta Real.pi with hThetaPi | hPiTheta
    next =>
      exact Real.cos_le_cos_of_nonneg_of_le_pi hAnglePos.le hThetaPi hBounds.1
    next =>
      have hPhiNonneg : 0 <= 2 * Real.pi - theta := by
        linarith [hBounds.2, hAnglePos]
      have hPhiPi : 2 * Real.pi - theta <= Real.pi := by linarith
      have hAnglePhi : perronRightArcAngle c T <=
          2 * Real.pi - theta := by linarith
      have hCosPhi := Real.cos_le_cos_of_nonneg_of_le_pi
        hAnglePos.le hPhiPi hAnglePhi
      simpa [Real.cos_two_pi_sub] using hCosPhi
  have hRadius : 0 <= perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hEndpointRe :
      perronRightArcRadius c T * Real.cos (perronRightArcAngle c T) = c := by
    simpa [perronRightArc, circleMap_zero_re] using
      congrArg Complex.re (perronRightArc_angle (T := T) hc)
  have hMul := mul_le_mul_of_nonneg_left hCos hRadius
  simpa [perronLeftArc, circleMap_zero_re, hEndpointRe] using hMul
theorem perronLeftArc_length_lt_two_pi
    {c T : Real} (hc : 0 < c) (hT : 0 < T) :
    (2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T < 2 * Real.pi := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronRightArcIntegral (y c T : Real) : Complex :=
  intervalIntegral
    (fun theta : Real =>
      (perronRightArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronRightArc c T theta))
    (-perronRightArcAngle c T) (perronRightArcAngle c T)
    MeasureTheory.volume
private lemma continuous_perron_vertical_derivative_bv426
    {y c : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun t : Real =>
        Complex.I * perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I)) := by
  have hEq :
      (fun t : Real =>
        Complex.I * perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I)) =
        fun t : Real => Complex.I *
          (Complex.exp
              ((Real.log y : Complex) *
                ((c : Complex) + (t : Complex) * Complex.I)) /
            ((c : Complex) + (t : Complex) * Complex.I)) := by
    funext t
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  fun_prop (disch :=
    intro t hzero
    have hReal := congrArg Complex.re hzero
    simp at hReal
    exact hc.ne' hReal)
private lemma continuous_perron_arc_derivative_bv426
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun theta : Real =>
        (perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) := by
  have hRadius : Ne (perronRightArcRadius c T) 0 := by
    apply ne_of_gt
    dsimp [perronRightArcRadius]
    positivity
  have hEq :
      (fun theta : Real =>
        (perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) =
        fun theta : Real =>
          (perronRightArc c T theta * Complex.I) *
            (Complex.exp
                ((Real.log y : Complex) * perronRightArc c T theta) /
              perronRightArc c T theta) := by
    funext theta
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  simp only [perronRightArc]
  fun_prop (disch :=
    intro theta hzero
    have hCircleNe : Ne (circleMap 0 (perronRightArcRadius c T) theta) 0 :=
      circleMap_ne_center hRadius
    exact hCircleNe (by simpa [perronRightArc] using hzero))
theorem vIntegral_eq_perronRightArcIntegral
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    VIntegral (perronKernelIntegrand y) c (-T) T =
      perronRightArcIntegral y c T := by
  let S : Set Complex := {z : Complex | 0 < z.re}
  have hConvex : Convex Real S := by
    simpa [S] using convex_halfSpace_re_gt (0 : Real)
  have hOpen : IsOpen S := by
    dsimp [S]
    exact isOpen_lt continuous_const Complex.continuous_re
  choose F hF using hConvex.exists_forall_hasDerivWithinAt
    (holomorphicOn_perronKernelIntegrand hy)
  let vertical : Real -> Complex :=
    fun t => (c : Complex) + (t : Complex) * Complex.I
  have hVerticalMem (t : Real) : S (vertical t) := by
    change 0 < (vertical t).re
    simp [vertical, hc]
  have hVerticalDeriv (t : Real) :
      HasDerivAt (Function.comp F vertical)
        (Complex.I * perronKernelIntegrand y (vertical t)) t := by
    have hFAt := (hF (vertical t) (hVerticalMem t)).hasDerivAt
      (hOpen.mem_nhds (hVerticalMem t))
    have hPath : HasDerivAt vertical Complex.I t := by
      simpa [vertical] using
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
          (c : Complex))
    simpa [smul_eq_mul, mul_comm] using hFAt.scomp t hPath
  have hVerticalFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -T) (b := T)
    (f := Function.comp F vertical)
    (f' := fun t : Real =>
      Complex.I * perronKernelIntegrand y (vertical t))
    (fun t _ => hVerticalDeriv t)
    (by
      simpa [vertical] using
        (continuous_perron_vertical_derivative_bv426 hy hc).intervalIntegrable (-T) T)
  have hArcMem (theta : Real)
      (htheta : Set.uIcc (-perronRightArcAngle c T)
        (perronRightArcAngle c T) theta) :
      S (perronRightArc c T theta) := by
    change 0 < (perronRightArc c T theta).re
    exact hc.trans_le (perronRightArc_re_ge hc hT htheta)
  have hArcDeriv (theta : Real)
      (htheta : Set.uIcc (-perronRightArcAngle c T)
        (perronRightArcAngle c T) theta) :
      HasDerivAt (Function.comp F (perronRightArc c T))
        ((perronRightArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronRightArc c T theta)) theta := by
    have hFAt := (hF (perronRightArc c T theta) (hArcMem theta htheta)).hasDerivAt
      (hOpen.mem_nhds (hArcMem theta htheta))
    have hPath : HasDerivAt (perronRightArc c T)
        (perronRightArc c T theta * Complex.I) theta := by
      change HasDerivAt (circleMap 0 (perronRightArcRadius c T))
        (circleMap 0 (perronRightArcRadius c T) theta * Complex.I) theta
      exact hasDerivAt_circleMap 0 (perronRightArcRadius c T) theta
    simpa [smul_eq_mul] using hFAt.scomp theta hPath
  have hArcFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -perronRightArcAngle c T) (b := perronRightArcAngle c T)
    (f := Function.comp F (perronRightArc c T))
    (f' := fun theta : Real =>
      (perronRightArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronRightArc c T theta))
    hArcDeriv
    (by
      exact (continuous_perron_arc_derivative_bv426 (T := T) hy hc).intervalIntegrable
        (-perronRightArcAngle c T) (perronRightArcAngle c T))
  rw [VIntegral, smul_eq_mul]
  have hVerticalValue :
      Complex.I * intervalIntegral
        (fun t : Real => perronKernelIntegrand y
          ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
        Function.comp F vertical T - Function.comp F vertical (-T) := by
    rw [<- intervalIntegral.integral_const_mul]
    simpa [vertical] using hVerticalFTC
  rw [hVerticalValue]
  rw [perronRightArcIntegral, hArcFTC]
  simp only [Function.comp_apply, vertical]
  rw [perronRightArc_angle hc, perronRightArc_neg_angle hc]
  have hLower :
      (c : Complex) + ((-T : Real) : Complex) * Complex.I =
        (c : Complex) - (T : Complex) * Complex.I := by
    push_cast
    ring
  rw [hLower]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronLeftArcIntegral (y c T : Real) : Complex :=
  intervalIntegral
    (fun theta : Real =>
      (perronLeftArc c T theta * Complex.I) *
        perronKernelIntegrand y (perronLeftArc c T theta))
    (perronRightArcAngle c T)
    (2 * Real.pi - perronRightArcAngle c T)
    MeasureTheory.volume
private lemma continuous_perron_circle_integrand_bv427
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    Continuous
      (fun theta : Real =>
        (perronLeftArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronLeftArc c T theta)) := by
  have hRadius : Ne (perronRightArcRadius c T) 0 := by
    apply ne_of_gt
    dsimp [perronRightArcRadius]
    positivity
  have hEq :
      (fun theta : Real =>
        (perronLeftArc c T theta * Complex.I) *
          perronKernelIntegrand y (perronLeftArc c T theta)) =
        fun theta : Real =>
          (perronLeftArc c T theta * Complex.I) *
            (Complex.exp
                ((Real.log y : Complex) * perronLeftArc c T theta) /
              perronLeftArc c T theta) := by
    funext theta
    rw [perronKernelIntegrand_eq_exp hy]
  rw [hEq]
  simp only [perronLeftArc]
  fun_prop (disch :=
    intro theta hzero
    have hCircleNe : Ne (circleMap 0 (perronRightArcRadius c T) theta) 0 :=
      circleMap_ne_center hRadius
    exact hCircleNe hzero)
theorem perronArcIntegrals_add_eq_circleIntegral
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) :
    perronRightArcIntegral y c T + perronLeftArcIntegral y c T =
      circleIntegral (perronKernelIntegrand y) 0 (perronRightArcRadius c T) := by
  let a := perronRightArcAngle c T
  let b := 2 * Real.pi - a
  let q : Real -> Complex := fun theta =>
    (perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)
  have hCont : Continuous q := by
    simpa [q] using continuous_perron_circle_integrand_bv427 (T := T) hy hc
  have hPeriodic : Function.Periodic q (2 * Real.pi) := by
    intro theta
    dsimp [q, perronLeftArc]
    have hCircle := periodic_circleMap 0 (perronRightArcRadius c T) theta
    rw [hCircle]
  have hShiftBase := intervalIntegral.integral_comp_add_right
    (f := q) (a := -a) (b := 0) (2 * Real.pi)
  have hShift :
      intervalIntegral q (-a) 0 MeasureTheory.volume =
        intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
    calc
      intervalIntegral q (-a) 0 MeasureTheory.volume =
          intervalIntegral (fun theta => q (theta + 2 * Real.pi))
            (-a) 0 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro theta _
        exact (hPeriodic theta).symm
      _ = intervalIntegral q (-a + 2 * Real.pi)
          (0 + 2 * Real.pi) MeasureTheory.volume := hShiftBase
      _ = intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
        dsimp [b]
        congr 1 <;> ring
  have hIntNegZero : IntervalIntegrable q MeasureTheory.volume (-a) 0 :=
    hCont.intervalIntegrable (-a) 0
  have hIntZeroA : IntervalIntegrable q MeasureTheory.volume 0 a :=
    hCont.intervalIntegrable 0 a
  have hIntAB : IntervalIntegrable q MeasureTheory.volume a b :=
    hCont.intervalIntegrable a b
  have hIntZeroB : IntervalIntegrable q MeasureTheory.volume 0 b :=
    hCont.intervalIntegrable 0 b
  have hIntBFull : IntervalIntegrable q MeasureTheory.volume b (2 * Real.pi) :=
    hCont.intervalIntegrable b (2 * Real.pi)
  have hRightSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntNegZero hIntZeroA
  have hMiddleSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntZeroA hIntAB
  have hFullSplit := intervalIntegral.integral_add_adjacent_intervals
    hIntZeroB hIntBFull
  rw [perronRightArcIntegral, perronLeftArcIntegral, circleIntegral]
  simp only [deriv_circleMap, smul_eq_mul, perronRightArc, perronLeftArc]
  change intervalIntegral q (-a) a MeasureTheory.volume +
      intervalIntegral q a b MeasureTheory.volume =
    intervalIntegral q 0 (2 * Real.pi) MeasureTheory.volume
  calc
    intervalIntegral q (-a) a MeasureTheory.volume +
        intervalIntegral q a b MeasureTheory.volume =
        (intervalIntegral q (-a) 0 MeasureTheory.volume +
          intervalIntegral q 0 a MeasureTheory.volume) +
            intervalIntegral q a b MeasureTheory.volume := by
      rw [hRightSplit]
    _ = (intervalIntegral q b (2 * Real.pi) MeasureTheory.volume +
          intervalIntegral q 0 a MeasureTheory.volume) +
            intervalIntegral q a b MeasureTheory.volume := by
      rw [hShift]
    _ = (intervalIntegral q 0 a MeasureTheory.volume +
          intervalIntegral q a b MeasureTheory.volume) +
            intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
      abel
    _ = intervalIntegral q 0 b MeasureTheory.volume +
          intervalIntegral q b (2 * Real.pi) MeasureTheory.volume := by
      rw [hMiddleSplit]
    _ = intervalIntegral q 0 (2 * Real.pi) MeasureTheory.volume := hFullSplit
theorem truncatedPerronKernel_sub_one_eq_neg_leftArc
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    truncatedPerronKernel y c T - 1 =
      -(1 / (2 * Real.pi * Complex.I) : Complex) *
        perronLeftArcIntegral y c T := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hRadius : 0 < perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hRaw :
      VIntegral (perronKernelIntegrand y) c (-T) T +
          perronLeftArcIntegral y c T =
        2 * Real.pi * Complex.I := by
    calc
      VIntegral (perronKernelIntegrand y) c (-T) T +
          perronLeftArcIntegral y c T =
          perronRightArcIntegral y c T +
            perronLeftArcIntegral y c T := by
        rw [vIntegral_eq_perronRightArcIntegral hy hc hT]
      _ = circleIntegral (perronKernelIntegrand y) 0
          (perronRightArcRadius c T) :=
        perronArcIntegrals_add_eq_circleIntegral hy hc
      _ = 2 * Real.pi * Complex.I :=
        circleIntegral_perronKernelIntegrand_eq hy hRadius
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hNormalize : a * (2 * Real.pi * Complex.I) = 1 := by
    dsimp [a]
    field_simp [ne_of_gt Real.pi_pos, Complex.I_ne_zero]
  rw [truncatedPerronKernel, VIntegral', smul_eq_mul]
  change a * VIntegral (perronKernelIntegrand y) c (-T) T - 1 =
    -a * perronLeftArcIntegral y c T
  rw [<- hNormalize]
  linear_combination a * hRaw
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_perronRightArc_integrand
    {y c T theta : Real} (hy : 0 < y) (hc : 0 < c) :
    norm ((perronRightArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronRightArc c T theta)) =
      y ^ (perronRightArc c T theta).re := by
  have hRadius : 0 < perronRightArcRadius c T := by
    dsimp [perronRightArcRadius]
    positivity
  have hNorm : norm (perronRightArc c T theta) = perronRightArcRadius c T := by
    rw [perronRightArc, norm_circleMap_zero, abs_of_pos hRadius]
  rw [norm_mul, norm_mul, Complex.norm_I,
    norm_perronKernelIntegrand hy, hNorm]
  field_simp
theorem norm_perronRightArc_integrand_le
    {y c T theta : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (-perronRightArcAngle c T)
      (perronRightArcAngle c T) theta) :
    norm ((perronRightArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronRightArc c T theta)) <= y ^ c := by
  rw [norm_perronRightArc_integrand hy hc]
  exact Real.rpow_le_rpow_of_exponent_ge hy hy1.le
    (perronRightArc_re_ge hc hT htheta)
theorem norm_perronRightArcIntegral_le
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (perronRightArcIntegral y c T) <=
      y ^ c * abs (perronRightArcAngle c T -
        (-perronRightArcAngle c T)) := by
  rw [perronRightArcIntegral]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun theta htheta =>
      norm_perronRightArc_integrand_le hy hy1 hc hT
        (Set.uIoc_subset_uIcc htheta))
theorem norm_perronRightArcIntegral_lt_pi_mul
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (perronRightArcIntegral y c T) < Real.pi * y ^ c := by
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 := by
    exact Real.arctan_lt_pi_div_two (T / c)
  have hLength :
      abs (perronRightArcAngle c T -
        (-perronRightArcAngle c T)) < Real.pi := by
    rw [abs_of_pos (by linarith)]
    linarith
  calc
    norm (perronRightArcIntegral y c T) <=
        y ^ c * abs (perronRightArcAngle c T -
          (-perronRightArcAngle c T)) :=
      norm_perronRightArcIntegral_le hy hy1 hc hT
    _ < y ^ c * Real.pi :=
      mul_lt_mul_of_pos_left hLength (Real.rpow_pos_of_pos hy c)
    _ = Real.pi * y ^ c := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_perronLeftArc_integrand_le
    {y c T theta : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (htheta : Set.uIcc (perronRightArcAngle c T)
      (2 * Real.pi - perronRightArcAngle c T) theta) :
    norm ((perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)) <= y ^ c := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  rw [show norm ((perronLeftArc c T theta * Complex.I) *
      perronKernelIntegrand y (perronLeftArc c T theta)) =
      y ^ (perronLeftArc c T theta).re by
    simpa [perronLeftArc, perronRightArc] using
      (norm_perronRightArc_integrand (T := T) (theta := theta) hy hc)]
  exact Real.rpow_le_rpow_of_exponent_le hy1.le
    (perronLeftArc_re_le hc hT htheta)
theorem norm_perronLeftArcIntegral_le
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (perronLeftArcIntegral y c T) <=
      y ^ c * abs ((2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T) := by
  rw [perronLeftArcIntegral]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun theta htheta =>
      norm_perronLeftArc_integrand_le hy1 hc hT
        (Set.uIoc_subset_uIcc htheta))
theorem norm_perronLeftArcIntegral_lt_two_pi_mul
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (perronLeftArcIntegral y c T) < 2 * Real.pi * y ^ c := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hAnglePos : 0 < perronRightArcAngle c T := by
    rw [perronRightArcAngle]
    exact Real.arctan_pos.mpr (div_pos hT hc)
  have hAngleLt : perronRightArcAngle c T < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hLengthPos : 0 <
      (2 * Real.pi - perronRightArcAngle c T) -
        perronRightArcAngle c T := by
    linarith [Real.pi_pos]
  have hLength := perronLeftArc_length_lt_two_pi hc hT
  calc
    norm (perronLeftArcIntegral y c T) <=
        y ^ c * abs ((2 * Real.pi - perronRightArcAngle c T) -
          perronRightArcAngle c T) :=
      norm_perronLeftArcIntegral_le hy1 hc hT
    _ = y ^ c * ((2 * Real.pi - perronRightArcAngle c T) -
          perronRightArcAngle c T) := by
      rw [abs_of_pos hLengthPos]
    _ < y ^ c * (2 * Real.pi) :=
      mul_lt_mul_of_pos_left hLength (Real.rpow_pos_of_pos hy c)
    _ = 2 * Real.pi * y ^ c := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_sub_one_lt_unit_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) < y ^ c := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  rw [truncatedPerronKernel_sub_one_eq_neg_leftArc hy1 hc hT]
  change norm (-a * perronLeftArcIntegral y c T) < _
  rw [norm_mul, norm_neg]
  calc
    norm a * norm (perronLeftArcIntegral y c T) <
        norm a * (2 * Real.pi * y ^ c) :=
      mul_lt_mul_of_pos_left
        (norm_perronLeftArcIntegral_lt_two_pi_mul hy1 hc hT) hCoeffPos
    _ = y ^ c := by
      rw [hCoeff]
      field_simp [ne_of_gt Real.pi_pos]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_sub_one_lt_min_bound
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T - 1) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hy : 0 < y := lt_trans Real.zero_lt_one hy1
  have hPowerNonneg : 0 <= y ^ c := (Real.rpow_pos_of_pos hy c).le
  rw [mul_min_of_nonneg 1 (1 / (Real.pi * T * abs (Real.log y)))
    hPowerNonneg]
  apply lt_min
  next =>
    simpa using norm_truncatedPerronKernel_sub_one_lt_unit_bound hy1 hc hT
  next =>
    simpa [div_eq_mul_inv] using
      norm_truncatedPerronKernel_sub_one_lt_log_bound hy1 hc hT
theorem norm_truncatedPerronKernel_sub_stepWeight_lt_of_one_lt
    {y c T : Real} (hy1 : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hWeight : perronStepWeight y = 1 := by
    simp [perronStepWeight, not_lt_of_ge hy1.le, ne_of_gt hy1]
  rw [hWeight, Complex.ofReal_one]
  exact norm_truncatedPerronKernel_sub_one_lt_min_bound hy1 hc hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open MeasureTheory Set
namespace BombieriVinogradov.SiegelWalfisz
theorem integrableOn_rpow_Ioi
    {y : Real} (hy : 0 < y) (hy1 : y < 1) (c : Real) :
    IntegrableOn (fun x : Real => y ^ x) (Ioi c) := by
  simpa [Real.rpow_def_of_pos hy] using
    integrableOn_exp_mul_Ioi (Real.log_neg hy hy1) c
theorem integral_rpow_Ioi
    {y : Real} (hy : 0 < y) (hy1 : y < 1) (c : Real) :
    integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x) =
      y ^ c / abs (Real.log y) := by
  rw [show (fun x : Real => y ^ x) =
      fun x : Real => Real.exp (Real.log y * x) by
    funext x
    exact Real.rpow_def_of_pos hy x]
  rw [integral_exp_mul_Ioi (Real.log_neg hy hy1)]
  rw [(Real.rpow_def_of_pos hy c).symm]
  rw [abs_of_neg (Real.log_neg hy hy1)]
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter MeasureTheory Set Topology
namespace BombieriVinogradov.SiegelWalfisz
private lemma sqrt_sq_add_sq_le_norm_add_mul_I_bv433
    {c t x : Real} (hc : 0 < c) (hcx : c <= x) :
    Real.sqrt (c ^ 2 + t ^ 2) <=
      norm ((x : Complex) + (t : Complex) * Complex.I) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  apply Real.sqrt_le_sqrt
  nlinarith
theorem norm_perron_horizontal_le
    {y c t x : Real} (hy : 0 < y) (hc : 0 < c) (hcx : c <= x) :
    norm (perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) <=
      y ^ x / Real.sqrt (c ^ 2 + t ^ 2) := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : Real.sqrt (c ^ 2 + t ^ 2) <=
      norm ((x : Complex) + (t : Complex) * Complex.I) :=
    sqrt_sq_add_sq_le_norm_add_mul_I_bv433 hc hcx
  have hD : 0 < Real.sqrt (c ^ 2 + t ^ 2) := by positivity
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) hD hLower
theorem integrableOn_perron_horizontal_Ioi
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    IntegrableOn
      (fun x : Real => perronKernelIntegrand y
        ((x : Complex) + (t : Complex) * Complex.I))
      (Ioi c) := by
  let D : Real := Real.sqrt (c ^ 2 + t ^ 2)
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hDom : IntegrableOn (fun x : Real => y ^ x / D) (Ioi c) :=
    (integrableOn_rpow_Ioi hy hy1 c).div_const D
  apply hDom.mono'
  next =>
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    have hEq :
        (fun u : Real => perronKernelIntegrand y
          ((u : Complex) + (t : Complex) * Complex.I)) =
          fun u : Real =>
            Complex.exp
                ((Real.log y : Complex) *
                  ((u : Complex) + (t : Complex) * Complex.I)) /
              ((u : Complex) + (t : Complex) * Complex.I) := by
      funext u
      exact perronKernelIntegrand_eq_exp hy _
    rw [hEq]
    have hNumerator :
        ContinuousAt
          (fun u : Real =>
            Complex.exp
              ((Real.log y : Complex) *
                ((u : Complex) + (t : Complex) * Complex.I))) x := by
      fun_prop
    have hDenominator :
        ContinuousAt
          (fun u : Real => (u : Complex) + (t : Complex) * Complex.I) x := by
      fun_prop
    have hNe : Ne ((x : Complex) + (t : Complex) * Complex.I) 0 := by
      intro hzero
      have hReal := congrArg Complex.re hzero
      simp at hReal
      change c < x at hx
      linarith
    exact (hNumerator.div hDenominator hNe).continuousWithinAt
  next =>
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_perron_horizontal_le hy hc hx.le
theorem norm_integral_perron_horizontal_Ioi_le
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    norm
        (integral (volume.restrict (Ioi c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
      y ^ c /
        (Real.sqrt (c ^ 2 + t ^ 2) * abs (Real.log y)) := by
  let D : Real := Real.sqrt (c ^ 2 + t ^ 2)
  have hDom : IntegrableOn (fun x : Real => y ^ x / D) (Ioi c) :=
    (integrableOn_rpow_Ioi hy hy1 c).div_const D
  have hNorm :
      norm
          (integral (volume.restrict (Ioi c))
            (fun x : Real => perronKernelIntegrand y
              ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x / D) := by
    apply MeasureTheory.norm_integral_le_of_norm_le hDom
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_perron_horizontal_le hy hc hx.le
  calc
    norm
        (integral (volume.restrict (Ioi c))
          (fun x : Real => perronKernelIntegrand y
            ((x : Complex) + (t : Complex) * Complex.I))) <=
        integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x / D) := hNorm
    _ = (1 / D) * integral (volume.restrict (Ioi c)) (fun x : Real => y ^ x) := by
      rw [show (fun x : Real => y ^ x / D) = fun x : Real => (1 / D) * y ^ x by
        funext x
        ring]
      rw [integral_const_mul]
    _ = y ^ c / (Real.sqrt (c ^ 2 + t ^ 2) * abs (Real.log y)) := by
      rw [integral_rpow_Ioi hy hy1]
      dsimp [D]
      ring
def rightHorizontalIntegral (y c t : Real) : Complex :=
  integral (volume.restrict (Ioi c))
    (fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I))
theorem tendsto_hIntegral'_right_atTop
    {y c t : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c) :
    Tendsto
      (fun R : Real => HIntegral' (perronKernelIntegrand y) c R t)
      atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c t)) := by
  have hLimit := intervalIntegral_tendsto_integral_Ioi
    (f := fun x : Real => perronKernelIntegrand y
      ((x : Complex) + (t : Complex) * Complex.I)) c
    (integrableOn_perron_horizontal_Ioi (t := t) hy hy1 hc) tendsto_id
  simpa [HIntegral', HIntegral, rightHorizontalIntegral, smul_eq_mul] using
    hLimit.const_smul (1 / (2 * Real.pi * Complex.I) : Complex)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem vIntegral_eq_right_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hcR : c <= R) :
    VIntegral (perronKernelIntegrand y) c (-T) T =
      HIntegral (perronKernelIntegrand y) c R (-T) -
        HIntegral (perronKernelIntegrand y) c R T +
          VIntegral (perronKernelIntegrand y) R (-T) T := by
  let z : Complex := (c : Complex) - Complex.I * (T : Complex)
  let w : Complex := (R : Complex) + Complex.I * (T : Complex)
  have hIm : z.im <= w.im := by
    dsimp [z, w]
    simp
    linarith
  have hRe : z.re <= w.re := by
    simpa [z, w] using hcR
  have hSubset : Complex.Rectangle z w <= {s : Complex | 0 < s.re} := by
    intro s hs
    have hCoords := (mem_Rect hRe hIm s).mp hs
    have hLower : c <= s.re := by
      simpa [z, w] using hCoords.1
    exact hc.trans_le hLower
  have hZero : RectangleIntegral (perronKernelIntegrand y) z w = 0 :=
    (holomorphicOn_perronKernelIntegrand hy).vanishesOnRectangle hSubset
  have hExpanded :
      HIntegral (perronKernelIntegrand y) c R (-T) -
          HIntegral (perronKernelIntegrand y) c R T +
          VIntegral (perronKernelIntegrand y) R (-T) T -
          VIntegral (perronKernelIntegrand y) c (-T) T = 0 := by
    simpa [z, w, RectangleIntegral] using hZero
  linear_combination -hExpanded
theorem truncatedPerronKernel_eq_right_rectangle_terms
    {y c T R : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hcR : c <= R) :
    truncatedPerronKernel y c T =
      HIntegral' (perronKernelIntegrand y) c R (-T) -
        HIntegral' (perronKernelIntegrand y) c R T +
          VIntegral' (perronKernelIntegrand y) R (-T) T := by
  simp only [truncatedPerronKernel, HIntegral', VIntegral']
  rw [vIntegral_eq_right_rectangle_terms hy hc hT hcR]
  module
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter Topology
namespace BombieriVinogradov.SiegelWalfisz
private lemma norm_perron_vertical_integrand_le_bv435
    {y R t : Real} (hy : 0 < y) (hR : 0 < R) :
    norm (perronKernelIntegrand y
      ((R : Complex) + (t : Complex) * Complex.I)) <= y ^ R / R := by
  rw [norm_perronKernelIntegrand hy]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hLower : R <= norm ((R : Complex) + (t : Complex) * Complex.I) := by
    simpa using Complex.re_le_norm ((R : Complex) + (t : Complex) * Complex.I)
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le R) hR hLower
theorem norm_vIntegral_perron_right_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral (perronKernelIntegrand y) R (-T) T) <=
      2 * T * (y ^ R / R) := by
  rw [VIntegral, norm_smul]
  simp only [Complex.norm_I, one_mul]
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -T) (b := T)
    (f := fun t : Real => perronKernelIntegrand y
      ((R : Complex) + (t : Complex) * Complex.I))
    (C := y ^ R / R)
    (fun t _ => norm_perron_vertical_integrand_le_bv435 hy hR)
  calc
    norm
        (intervalIntegral
          (fun t : Real => perronKernelIntegrand y
            ((R : Complex) + (t : Complex) * Complex.I))
          (-T) T MeasureTheory.volume) <=
        (y ^ R / R) * abs (T - -T) := hIntegral
    _ = 2 * T * (y ^ R / R) := by
      rw [abs_of_nonneg (by linarith)]
      ring
theorem norm_vIntegral'_perron_right_le
    {y R T : Real} (hy : 0 < y) (hR : 0 < R) (hT : 0 <= T) :
    norm (VIntegral' (perronKernelIntegrand y) R (-T) T) <=
      (T / Real.pi) * (y ^ R / R) := by
  rw [VIntegral', norm_smul]
  calc
    norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        norm (VIntegral (perronKernelIntegrand y) R (-T) T) <=
        norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          (2 * T * (y ^ R / R)) := by
      gcongr
      exact norm_vIntegral_perron_right_le hy hR hT
    _ = (T / Real.pi) * (y ^ R / R) := by
      rw [norm_div, norm_one, norm_mul, norm_mul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      field_simp [ne_of_gt Real.pi_pos]
theorem tendsto_vIntegral'_perron_right_atTop
    {y T : Real} (hy : 0 < y) (hy1 : y < 1) (hT : 0 <= T) :
    Tendsto (fun R : Real =>
      VIntegral' (perronKernelIntegrand y) R (-T) T) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hY : Tendsto (fun R : Real => y ^ R) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one y (by linarith) hy1
  have hInv : Tendsto (fun R : Real => Inv.inv R) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hMajorant :
      Tendsto (fun R : Real => (T / Real.pi) * (y ^ R / R)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (hY.mul hInv).const_mul (T / Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hMajorant
  filter_upwards [eventually_gt_atTop (0 : Real)] with R hR
  exact norm_vIntegral'_perron_right_le hy hR hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Filter Topology
namespace BombieriVinogradov.SiegelWalfisz
theorem truncatedPerronKernel_eq_rightHorizontalIntegrals
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    truncatedPerronKernel y c T =
      (1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c (-T) -
        (1 / (2 * Real.pi * Complex.I) : Complex) *
          rightHorizontalIntegral y c T := by
  have hBottom := tendsto_hIntegral'_right_atTop
    (t := -T) hy hy1 hc
  have hTop := tendsto_hIntegral'_right_atTop
    (t := T) hy hy1 hc
  have hRight := tendsto_vIntegral'_perron_right_atTop hy hy1 hT.le
  have hCombined := (hBottom.sub hTop).add hRight
  have hFinite : Filter.Eventually
      (fun R : Real => truncatedPerronKernel y c T =
        HIntegral' (perronKernelIntegrand y) c R (-T) -
          HIntegral' (perronKernelIntegrand y) c R T +
            VIntegral' (perronKernelIntegrand y) R (-T) T) atTop := by
    filter_upwards [eventually_ge_atTop c] with R hR
    exact truncatedPerronKernel_eq_right_rectangle_terms hy hc hT hR
  have hConst : Tendsto (fun _ : Real => truncatedPerronKernel y c T) atTop
      (nhds
        ((1 / (2 * Real.pi * Complex.I) : Complex) *
            rightHorizontalIntegral y c (-T) -
          (1 / (2 * Real.pi * Complex.I) : Complex) *
            rightHorizontalIntegral y c T)) := by
    have hCombined' : Tendsto
        (fun R : Real =>
          HIntegral' (perronKernelIntegrand y) c R (-T) -
            HIntegral' (perronKernelIntegrand y) c R T +
              VIntegral' (perronKernelIntegrand y) R (-T) T)
        atTop
        (nhds
          ((1 / (2 * Real.pi * Complex.I) : Complex) *
              rightHorizontalIntegral y c (-T) -
            (1 / (2 * Real.pi * Complex.I) : Complex) *
              rightHorizontalIntegral y c T)) := by
      simpa using hCombined
    apply hCombined'.congr'
    filter_upwards [hFinite] with R hR
    exact hR.symm
  exact tendsto_nhds_unique tendsto_const_nhds hConst
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_le_sqrt_log_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <=
      y ^ c /
        (Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y)) := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  let B : Real :=
    y ^ c / (Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y))
  have hMinus : norm (rightHorizontalIntegral y c (-T)) <= B := by
    simpa [B, rightHorizontalIntegral] using
      (norm_integral_perron_horizontal_Ioi_le
        (t := -T) hy hy1 hc)
  have hPlus : norm (rightHorizontalIntegral y c T) <= B := by
    simpa [B, rightHorizontalIntegral] using
      (norm_integral_perron_horizontal_Ioi_le
        (t := T) hy hy1 hc)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [truncatedPerronKernel_eq_rightHorizontalIntegrals hy hy1 hc hT]
  change norm
      (a * rightHorizontalIntegral y c (-T) -
        a * rightHorizontalIntegral y c T) <= _
  calc
    norm
        (a * rightHorizontalIntegral y c (-T) -
          a * rightHorizontalIntegral y c T) <=
        norm (a * rightHorizontalIntegral y c (-T)) +
          norm (a * rightHorizontalIntegral y c T) := norm_sub_le _ _
    _ = norm a * norm (rightHorizontalIntegral y c (-T)) +
          norm a * norm (rightHorizontalIntegral y c T) := by
      rw [norm_mul, norm_mul]
    _ <= norm a * B + norm a * B := by
      gcongr
    _ = y ^ c /
          (Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y)) := by
      rw [hCoeff]
      dsimp [B]
      field_simp [ne_of_gt Real.pi_pos]
      ring
theorem norm_truncatedPerronKernel_lt_log_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1) (hc : 0 < c)
    (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <
      y ^ c / (Real.pi * T * abs (Real.log y)) := by
  have hD : T < Real.sqrt (c ^ 2 + T ^ 2) := by
    have hSq : 0 <= c ^ 2 + T ^ 2 := by positivity
    have hSqrtSq := Real.sq_sqrt hSq
    have hSqrtNonneg := Real.sqrt_nonneg (c ^ 2 + T ^ 2)
    nlinarith [sq_pos_of_pos hc]
  have hLogAbs : 0 < abs (Real.log y) :=
    abs_pos.mpr (ne_of_lt (Real.log_neg hy hy1))
  have hNumerator : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hSmallDenom : 0 < Real.pi * T * abs (Real.log y) := by positivity
  have hDenomLt :
      Real.pi * T * abs (Real.log y) <
        Real.pi * Real.sqrt (c ^ 2 + T ^ 2) * abs (Real.log y) := by
    nlinarith [Real.pi_pos]
  exact (norm_truncatedPerronKernel_le_sqrt_log_bound hy hy1 hc hT).trans_lt
    (div_lt_div_of_pos_left hNumerator hSmallDenom hDenomLt)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_lt_unit_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) < y ^ c := by
  let a : Complex := 1 / (2 * Real.pi * Complex.I)
  have hCoeff : norm a = 1 / (2 * Real.pi) := by
    dsimp [a]
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hCoeffPos : 0 < norm a := by
    rw [hCoeff]
    positivity
  have hPowerPos : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  rw [truncatedPerronKernel, VIntegral']
  change norm (a * VIntegral (perronKernelIntegrand y) c (-T) T) < _
  rw [vIntegral_eq_perronRightArcIntegral hy hc hT, norm_mul]
  calc
    norm a * norm (perronRightArcIntegral y c T) <
        norm a * (Real.pi * y ^ c) :=
      mul_lt_mul_of_pos_left
        (norm_perronRightArcIntegral_lt_pi_mul hy hy1 hc hT) hCoeffPos
    _ = y ^ c / 2 := by
      rw [hCoeff]
      field_simp [ne_of_gt Real.pi_pos]
    _ < y ^ c := by linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_lt_min_bound
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hPowerNonneg : 0 <= y ^ c := (Real.rpow_pos_of_pos hy c).le
  rw [mul_min_of_nonneg 1 (1 / (Real.pi * T * abs (Real.log y)))
    hPowerNonneg]
  apply lt_min
  next =>
    simpa using norm_truncatedPerronKernel_lt_unit_bound hy hy1 hc hT
  next =>
    simpa [div_eq_mul_inv] using
      norm_truncatedPerronKernel_lt_log_bound hy hy1 hc hT
theorem norm_truncatedPerronKernel_sub_stepWeight_lt_of_lt_one
    {y c T : Real} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  have hWeight : perronStepWeight y = 0 := by
    simp [perronStepWeight, hy1]
  rw [hWeight, Complex.ofReal_zero, sub_zero]
  exact norm_truncatedPerronKernel_lt_min_bound hy hy1 hc hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace Real
theorem arctan_lt_self_of_pos {x : Real} (hx : 0 < x) : arctan x < x := by
  have hArctanPos : 0 < arctan x := arctan_pos.mpr hx
  have hTangent := lt_tan hArctanPos (arctan_lt_pi_div_two x)
  simpa using hTangent
end Real
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
private lemma inv_ofReal_add_ofReal_mul_I_bv441 (c t : Real) :
    Inv.inv ((c : Complex) + (t : Complex) * Complex.I) =
      ((c / (c ^ 2 + t ^ 2) : Real) : Complex) -
        ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I := by
  rw [Complex.inv_def]
  simp [Complex.normSq_apply, div_eq_mul_inv]
  ring
private lemma odd_fraction_integral_eq_zero_bv441 (c T : Real) :
    intervalIntegral (fun t : Real => t / (c ^ 2 + t ^ 2)) (-T) T
        MeasureTheory.volume = 0 := by
  let f : Real -> Real := fun t => t / (c ^ 2 + t ^ 2)
  have hOdd (t : Real) : f (-t) = -f t := by
    dsimp [f]
    ring
  have hComp := intervalIntegral.integral_comp_neg (f := f) (a := -T) (b := T)
  have hSame :
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
        intervalIntegral f (-T) T MeasureTheory.volume := by
    simpa only [neg_neg] using hComp
  have hNeg :
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
        -intervalIntegral f (-T) T MeasureTheory.volume := by
    calc
      intervalIntegral (fun t : Real => f (-t)) (-T) T MeasureTheory.volume =
          intervalIntegral (fun t : Real => -f t) (-T) T MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t _
        exact hOdd t
      _ = -intervalIntegral f (-T) T MeasureTheory.volume :=
        intervalIntegral.integral_neg
  have hZero : intervalIntegral f (-T) T MeasureTheory.volume = 0 := by
    linarith
  simpa [f] using hZero
private lemma reciprocal_vertical_integral_eq_arctan_bv441
    {c T : Real} (hc : 0 < c) :
    intervalIntegral
        (fun t : Real => Inv.inv ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
      ((2 * Real.arctan (T / c) : Real) : Complex) := by
  have hden (t : Real) : Ne (c ^ 2 + t ^ 2) 0 := by
    nlinarith [sq_nonneg t]
  have hRealContinuous : Continuous (fun t : Real => c / (c ^ 2 + t ^ 2)) := by
    fun_prop (disch := exact hden _)
  have hImagContinuous : Continuous (fun t : Real => t / (c ^ 2 + t ^ 2)) := by
    fun_prop (disch := exact hden _)
  have hRealComplexContinuous :
      Continuous (fun t : Real => ((c / (c ^ 2 + t ^ 2) : Real) : Complex)) := by
    fun_prop
  have hImagComplexContinuous :
      Continuous
        (fun t : Real =>
          ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I) := by
    fun_prop
  have hRealIntegral :
      intervalIntegral (fun t : Real => c / (c ^ 2 + t ^ 2)) (-T) T
          MeasureTheory.volume =
        2 * Real.arctan (T / c) := by
    calc
      intervalIntegral (fun t : Real => c / (c ^ 2 + t ^ 2)) (-T) T
          MeasureTheory.volume =
          Real.arctan (T / c) - Real.arctan (-T / c) := integral_div_sq_add_sq
      _ = 2 * Real.arctan (T / c) := by
        rw [neg_div, Real.arctan_neg]
        ring
  calc
    intervalIntegral
        (fun t : Real => Inv.inv ((c : Complex) + (t : Complex) * Complex.I))
        (-T) T MeasureTheory.volume =
        intervalIntegral
          (fun t : Real =>
            ((c / (c ^ 2 + t ^ 2) : Real) : Complex) -
              ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I)
          (-T) T MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t _
      exact inv_ofReal_add_ofReal_mul_I_bv441 c t
    _ = intervalIntegral
          (fun t : Real => ((c / (c ^ 2 + t ^ 2) : Real) : Complex))
          (-T) T MeasureTheory.volume -
        intervalIntegral
          (fun t : Real =>
            ((t / (c ^ 2 + t ^ 2) : Real) : Complex) * Complex.I)
          (-T) T MeasureTheory.volume := by
      exact intervalIntegral.integral_sub
        (hRealComplexContinuous.intervalIntegrable _ _)
        (hImagComplexContinuous.intervalIntegrable _ _)
    _ = ((2 * Real.arctan (T / c) : Real) : Complex) := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      rw [hRealIntegral, odd_fraction_integral_eq_zero_bv441]
      simp
theorem truncatedPerronKernel_one_eq_arctan
    {c T : Real} (hc : 0 < c) :
    truncatedPerronKernel 1 c T =
      (Real.arctan (T / c) / Real.pi : Complex) := by
  rw [truncatedPerronKernel]
  simp [perronKernelIntegrand, VIntegral', VIntegral]
  rw [reciprocal_vertical_integral_eq_arctan_bv441 hc]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_one_sub_perronStepWeight_lt
    {c T : Real} (hc : 0 < c) (hT : 0 < T) :
    norm
        (truncatedPerronKernel 1 c T -
          (perronStepWeight 1 : Complex)) <
      c / (Real.pi * T) := by
  have hRatio : 0 < T / c := div_pos hT hc
  have hInverse : Inv.inv (T / c) = c / T := by
    field_simp
  have hComplement :
      Real.pi / 2 - Real.arctan (T / c) = Real.arctan (c / T) := by
    rw [hInverse.symm]
    exact (Real.arctan_inv_of_pos hRatio).symm
  have hArctanUpper : Real.arctan (T / c) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hSmall : Real.arctan (c / T) < c / T :=
    Real.arctan_lt_self_of_pos (div_pos hc hT)
  have hDifferenceNeg :
      Real.arctan (T / c) / Real.pi - 1 / 2 < 0 := by
    have hScaledUpper :
        Real.arctan (T / c) / Real.pi < (Real.pi / 2) / Real.pi :=
      div_lt_div_of_pos_right hArctanUpper Real.pi_pos
    have hHalf : (Real.pi / 2) / Real.pi = 1 / 2 := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hHalf] at hScaledUpper
    exact sub_neg.mpr hScaledUpper
  rw [truncatedPerronKernel_one_eq_arctan hc, perronStepWeight_one]
  rw [(Complex.ofReal_div _ _).symm, (Complex.ofReal_sub _ _).symm,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_neg hDifferenceNeg]
  rw [show
      Real.arctan (T / c) / Real.pi - 1 / 2 =
        -(Real.arctan (c / T) / Real.pi) by
      rw [hComplement.symm]
      field_simp [ne_of_gt Real.pi_pos]
      ring]
  rw [neg_neg]
  have hPi : 0 < Real.pi := Real.pi_pos
  have hScaled : Real.arctan (c / T) / Real.pi < (c / T) / Real.pi :=
    div_lt_div_of_pos_right hSmall hPi
  calc
    Real.arctan (c / T) / Real.pi < (c / T) / Real.pi := hScaled
    _ = c / (Real.pi * T) := by field_simp
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_truncatedPerronKernel_sub_stepWeight_lt
    {y c T : Real} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    norm (truncatedPerronKernel y c T -
      (perronStepWeight y : Complex)) <
      if y = 1 then c / (Real.pi * T)
      else y ^ c * min 1 (1 / (Real.pi * T * abs (Real.log y))) := by
  rcases lt_trichotomy y 1 with hy1 | hyeq | hy1
  next =>
    rw [if_neg (ne_of_lt hy1)]
    exact norm_truncatedPerronKernel_sub_stepWeight_lt_of_lt_one
      hy hy1 hc hT
  next =>
    subst y
    rw [if_pos rfl]
    exact norm_truncatedPerronKernel_one_sub_perronStepWeight_lt hc hT
  next =>
    rw [if_neg (ne_of_gt hy1)]
    exact norm_truncatedPerronKernel_sub_stepWeight_lt_of_one_lt hy1 hc hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_scalarPerronErrorTerm_le_majorant
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 0 < c) (hT : 0 < T) (n : Nat) :
    norm (scalarPerronErrorTerm chi x c T n) <=
      scalarPerronErrorMajorantTerm chi x c T n := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [scalarPerronErrorTerm, scalarPerronErrorMajorantTerm,
      scalarPerronSeriesTerm, scalarPerronStepTerm]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    have hPerron := norm_truncatedPerronKernel_sub_stepWeight_lt
      hRatioPos hc hT
    rw [scalarPerronErrorTerm, scalarPerronSeriesTerm,
      scalarPerronStepTerm, if_neg hn, if_neg hn,
      scalarPerronErrorMajorantTerm, if_neg hn]
    have hFactor :
        twistedMangoldtSequence chi n *
            truncatedPerronKernel ((x : Real) / (n : Real)) c T -
          twistedMangoldtSequence chi n *
            (perronStepWeight ((x : Real) / (n : Real)) : Complex) =
        twistedMangoldtSequence chi n *
          (truncatedPerronKernel ((x : Real) / (n : Real)) c T -
            (perronStepWeight ((x : Real) / (n : Real)) : Complex)) := by
      ring
    rw [hFactor, norm_mul]
    exact mul_le_mul_of_nonneg_left hPerron.le (norm_nonneg _)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem summable_norm_scalarPerronErrorTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (fun n : Nat => norm (scalarPerronErrorTerm chi x c T n)) := by
  apply Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun n => norm_scalarPerronErrorTerm_le_majorant chi hx
      (lt_trans zero_lt_one hc) hT n)
    (summable_scalarPerronErrorMajorantTerm chi hx hc hT)
theorem summable_scalarPerronErrorTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronErrorTerm chi x c T) :=
  summable_norm_iff.mp (summable_norm_scalarPerronErrorTerm chi hx hc hT)
theorem summable_scalarPerronSeriesTerm
    {N : Nat} (chi : DirichletCharacter Complex N) {x : Nat} (hx : 0 < x)
    {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (scalarPerronSeriesTerm chi x c T) := by
  have hFunction : scalarPerronSeriesTerm chi x c T = fun n : Nat =>
      scalarPerronErrorTerm chi x c T n + scalarPerronStepTerm chi x n := by
    funext n
    unfold scalarPerronErrorTerm
    ring
  rw [hFunction]
  exact (summable_scalarPerronErrorTerm chi hx hc hT).add
    (summable_scalarPerronStepTerm chi)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (scalarPerronErrorMajorantTerm chi x c T) := by
  have hErrorNorm := summable_norm_scalarPerronErrorTerm chi hx hc hT
  have hMajorant := summable_scalarPerronErrorMajorantTerm chi hx hc hT
  have hSeries := summable_scalarPerronSeriesTerm chi hx hc hT
  have hStep := summable_scalarPerronStepTerm (x := x) chi
  rw [explicitFormulaVerticalIntegral_eq_tsum_scalarPerronSeriesTerm chi hx hc]
  rw [<- tsum_scalarPerronStepTerm_eq_characterChebyshevHalfSum chi hx]
  rw [<- hSeries.tsum_sub hStep]
  change norm (tsum (scalarPerronErrorTerm chi x c T)) <= _
  exact (norm_tsum_le_tsum_norm hErrorNorm).trans
    (hErrorNorm.tsum_le_tsum
      (fun n => norm_scalarPerronErrorTerm_le_majorant chi hx
        (lt_trans zero_lt_one hc) hT n)
      hMajorant)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (sourcePerronErrorMajorantTerm x c T) := by
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le chi hx hc hT).trans
    ((summable_scalarPerronErrorMajorantTerm chi hx hc hT).tsum_le_tsum
      (fun n => scalarPerronErrorMajorantTerm_le_source chi hx
        (lt_trans zero_lt_one hc) hT n)
      (summable_sourcePerronErrorMajorantTerm hx hc hT))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Set
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_vonMangoldtLSeriesNormSum_le_div :
    Exists fun C : Real => And (0 < C) (forall c : Real,
      1 < c -> c < 2 ->
        vonMangoldtLSeriesNormSum c <= C / (c - 1)) := by
  have hExist := ShiftZeroBound
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 1 <= C0 := hSpec.1
  have hBound : forall delta : Real, Membership.mem (Ioo 0 1) delta ->
      -(deriv riemannZeta (1 + (delta : Complex)) /
        riemannZeta (1 + (delta : Complex))).re <= 1 / delta + C0 :=
    hSpec.2
  refine Exists.intro (1 + C0) (And.intro (by linarith) ?_)
  intro c hcLower hcUpper
  have hDelta : Membership.mem (Ioo 0 1) (c - 1) := by
    exact And.intro (sub_pos.mpr hcLower) (by linarith)
  have hRaw := hBound (c - 1) hDelta
  have hPoint : (1 : Complex) + ((c - 1 : Real) : Complex) = (c : Complex) := by
    push_cast
    ring
  have hSeriesBound : vonMangoldtLSeriesNormSum c <=
      1 / (c - 1) + C0 := by
    rw [vonMangoldtLSeriesNormSum_eq_neg_logDeriv_re hcLower]
    rw [hPoint] at hRaw
    rw [neg_div, Complex.neg_re]
    exact hRaw
  have hC0Nonneg : 0 <= C0 := le_trans zero_le_one hC0
  have hDenom : Ne (c - 1) 0 := ne_of_gt hDelta.1
  have hMulDiv : C0 / (c - 1) * (c - 1) = C0 := by
    field_simp [hDenom]
  have hC0Div : C0 <= C0 / (c - 1) := by
    nlinarith [hDelta.1, hDelta.2, hC0Nonneg, hMulDiv]
  calc
    vonMangoldtLSeriesNormSum c <= 1 / (c - 1) + C0 := hSeriesBound
    _ <= 1 / (c - 1) + C0 / (c - 1) := add_le_add_right hC0Div _
    _ = (1 + C0) / (c - 1) := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_LSeriesTerm_vonMangoldt_antitone
    {c d : Real} (hcd : c <= d) (n : Nat) :
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (d : Complex) n) <=
    norm (LSeries.term
      (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
      (c : Complex) n) := by
  rw [norm_LSeriesTerm_vonMangoldt_eq,
    norm_LSeriesTerm_vonMangoldt_eq]
  by_cases hn : n = 0
  case pos =>
    subst n
    simp
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hnRealPos : 0 < (n : Real) := by exact_mod_cast hnPos
    have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hnPos
    have hPow := Real.rpow_le_rpow_of_exponent_le hnOne hcd
    have hReciprocal : 1 / (n : Real) ^ d <= 1 / (n : Real) ^ c :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnRealPos c) hPow
    calc
      ArithmeticFunction.vonMangoldt n / (n : Real) ^ d =
          ArithmeticFunction.vonMangoldt n * (1 / (n : Real) ^ d) := by ring
      _ <= ArithmeticFunction.vonMangoldt n * (1 / (n : Real) ^ c) :=
        mul_le_mul_of_nonneg_left hReciprocal
          ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n / (n : Real) ^ c := by ring
theorem vonMangoldtLSeriesNormSum_antitone
    {c d : Real} (hc : 1 < c) (hcd : c <= d) :
    vonMangoldtLSeriesNormSum d <= vonMangoldtLSeriesNormSum c := by
  have hd : 1 < d := lt_of_lt_of_le hc hcd
  have hSummableD := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (d : Complex)) (by simpa using hd)
  have hSummableC := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  unfold vonMangoldtLSeriesNormSum
  exact hSummableD.norm.tsum_le_tsum
    (norm_LSeriesTerm_vonMangoldt_antitone hcd) hSummableC.norm
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_vonMangoldtLSeriesNormSum_le_div_le_three :
    Exists fun C : Real => And (0 < C) (forall c : Real,
      1 < c -> c <= 3 ->
        vonMangoldtLSeriesNormSum c <= C / (c - 1)) := by
  have hExist := exists_vonMangoldtLSeriesNormSum_le_div
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  have hNarrow := hSpec.2
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro c hc1 hc3
  have hDenomPos : 0 < c - 1 := sub_pos.mpr hc1
  by_cases hc2 : c < 2
  case pos =>
    have hRaw := hNarrow c hc1 hc2
    calc
      vonMangoldtLSeriesNormSum c <= C0 / (c - 1) := hRaw
      _ <= (4 * C0) / (c - 1) := by
        have hUnitNonneg : 0 <= 1 / (c - 1) := by positivity
        calc
          C0 / (c - 1) = C0 * (1 / (c - 1)) := by ring
          _ <= (4 * C0) * (1 / (c - 1)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hC0]) hUnitNonneg
          _ = (4 * C0) / (c - 1) := by ring
  case neg =>
    have hcTwo : (2 : Real) <= c := le_of_not_gt hc2
    have hMono := vonMangoldtLSeriesNormSum_antitone
      (c := (3 / 2 : Real)) (d := c) (by norm_num) (by linarith)
    have hAt := hNarrow (3 / 2 : Real) (by norm_num) (by norm_num)
    have hFixed : vonMangoldtLSeriesNormSum c <= 2 * C0 := by
      calc
        vonMangoldtLSeriesNormSum c <=
            vonMangoldtLSeriesNormSum (3 / 2 : Real) := hMono
        _ <= C0 / ((3 / 2 : Real) - 1) := hAt
        _ = 2 * C0 := by ring
    have hDenomUpper : c - 1 <= 2 := by linarith
    have hReciprocal : (1 / 2 : Real) <= 1 / (c - 1) :=
      one_div_le_one_div_of_le hDenomPos hDenomUpper
    calc
      vonMangoldtLSeriesNormSum c <= 2 * C0 := hFixed
      _ = (4 * C0) * (1 / 2 : Real) := by ring
      _ <= (4 * C0) * (1 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hReciprocal (by positivity)
      _ = (4 * C0) / (c - 1) := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def endpointPerronBound (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n = x then
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T))
  else 0
theorem sourcePerronErrorMajorantTerm_self
    {x : Nat} (hx : 0 < x) (c T : Real) :
    sourcePerronErrorMajorantTerm x c T x =
      ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  have hxNe : Ne (x : Real) 0 := by exact_mod_cast Nat.ne_of_gt hx
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hx),
    if_pos (div_self hxNe)]
theorem endpointPerronBound_nonneg
    (x : Nat) {c T : Real} (hc : 0 <= c) (hT : 0 < T) (n : Nat) :
    0 <= endpointPerronBound x c T n := by
  unfold endpointPerronBound
  split
  case isTrue =>
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (div_nonneg hc (mul_nonneg Real.pi_pos.le hT.le))
  case isFalse =>
    exact le_refl 0
theorem summable_endpointPerronBound (x : Nat) (c T : Real) :
    Summable (endpointPerronBound x c T) := by
  exact (hasSum_ite_eq x
    (ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)))).summable
theorem tsum_endpointPerronBound_eq (x : Nat) (c T : Real) :
    tsum (endpointPerronBound x c T) =
      ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  exact (hasSum_ite_eq x
    (ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)))).tsum_eq
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem half_le_log_two : (1 / 2 : Real) <= Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (x := (1 : Real)) (by norm_num)
  norm_num at h
  exact le_trans (by norm_num : (1 / 2 : Real) <= 2 / 3) h
theorem half_le_abs_log_ratio_of_far
    {x n : Nat} (hx : 0 < x) (hn : 0 < n)
    (hfar : n <= x / 2 \/ 2 * x <= n) :
    (1 / 2 : Real) <= abs (Real.log ((x : Real) / (n : Real))) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  rcases hfar with hLower | hUpper
  case inl =>
    have hTwice : 2 * n <= x := by omega
    have hTwiceReal : (2 : Real) * (n : Real) <= (x : Real) := by
      exact_mod_cast hTwice
    have hRatio : (2 : Real) <= (x : Real) / (n : Real) := by
      nlinarith [hnReal, hDivMul, hTwiceReal]
    have hLog := Real.log_le_log (by norm_num : (0 : Real) < 2) hRatio
    have hLogNonneg : 0 <= Real.log ((x : Real) / (n : Real)) :=
      (Real.log_nonneg (by norm_num : (1 : Real) <= 2)).trans hLog
    rw [abs_of_nonneg hLogNonneg]
    exact half_le_log_two.trans hLog
  case inr =>
    have hTwiceReal : (2 : Real) * (x : Real) <= (n : Real) := by
      exact_mod_cast hUpper
    have hRatio : (x : Real) / (n : Real) <= (1 / 2 : Real) := by
      nlinarith [hnReal, hRatioPos, hDivMul, hTwiceReal]
    have hLog := Real.log_le_log hRatioPos hRatio
    have hHalfLog : Real.log (1 / 2 : Real) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hLogNonpos : Real.log ((x : Real) / (n : Real)) <= 0 := by
      rw [hHalfLog] at hLog
      nlinarith [half_le_log_two]
    rw [abs_of_nonpos hLogNonpos]
    rw [hHalfLog] at hLog
    nlinarith [half_le_log_two]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
theorem lower_distance_sum_eq_harmonic (x : Nat) :
    (Finset.sum (range x) (fun n : Nat =>
      1 / (((x - n : Nat) : Real)))) = (harmonic x : Real) := by
  calc
    Finset.sum (range x) (fun n : Nat =>
        1 / (((x - n : Nat) : Real))) =
      Finset.sum (range x) (fun n : Nat =>
        1 / ((((x - 1 - n) + 1 : Nat) : Real))) := by
      apply sum_congr rfl
      intro n hn
      have hnx : n < x := mem_range.mp hn
      congr 3
      omega
    _ = Finset.sum (range x) (fun k : Nat =>
        1 / (((k + 1 : Nat) : Real))) :=
      sum_range_reflect (fun k : Nat => 1 / (((k + 1 : Nat) : Real))) x
    _ = (harmonic x : Real) := by
      rw [harmonic, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
theorem upper_distance_sum_eq_harmonic (x : Nat) :
    (Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
      1 / (((n - x : Nat) : Real)))) = (harmonic x : Real) := by
  rw [sum_Ico_eq_sum_range]
  have hLength : 2 * x + 1 - (x + 1) = x := by omega
  rw [hLength]
  calc
    Finset.sum (range x) (fun k : Nat =>
        1 / (((x + 1 + k - x : Nat) : Real))) =
      Finset.sum (range x) (fun k : Nat =>
        1 / (((k + 1 : Nat) : Real))) := by
      apply sum_congr rfl
      intro k hk
      congr 3
      omega
    _ = (harmonic x : Real) := by
      rw [harmonic, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem one_le_log_two_mul {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (2 * (x : Real)) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hThree : (3 : Real) <= 2 * (x : Real) := by
    have hxThree : 3 <= x := hx
    exact_mod_cast (show 3 <= 2 * x by omega)
  exact hLogThree.trans (Real.log_le_log (by norm_num) hThree)
theorem harmonic_le_three_log_two_mul
    {x : Nat} (hx : 0 < x) :
    (harmonic x : Real) <= 3 * Real.log (2 * (x : Real)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hLogMono : Real.log (x : Real) <= Real.log (2 * (x : Real)) := by
    apply Real.log_le_log hxReal
    nlinarith [hxReal]
  have hTwoLe : (2 : Real) <= 2 * (x : Real) := by exact_mod_cast
    (show 2 <= 2 * x by omega)
  have hHalf : (1 / 2 : Real) <= Real.log (2 * (x : Real)) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hTwoLe)
  have hHarmonic : (harmonic x : Real) <= 1 + Real.log (x : Real) :=
    harmonic_le_one_add_log x
  linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem endpointPerronBoundValue_le_logSquared
    {x : Nat} (hx : 2 < x) {c T : Real}
    (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) :
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
      3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hxPos
  have hLogOne := one_le_log_two_mul hx
  have hLogNonneg : 0 <= Real.log (2 * (x : Real)) := le_trans zero_le_one hLogOne
  have hLambdaLog : ArithmeticFunction.vonMangoldt x <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hxReal (by nlinarith [hxReal]))
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hDenom : T <= Real.pi * T := by
    nlinarith [hT, hPiOne]
  have hReciprocal : 1 / (Real.pi * T) <= 1 / T :=
    one_div_le_one_div_of_le hT hDenom
  have hFactor : c / (Real.pi * T) <= 3 / T := by
    calc
      c / (Real.pi * T) = c * (1 / (Real.pi * T)) := by ring
      _ <= c * (1 / T) := mul_le_mul_of_nonneg_left hReciprocal hc0
      _ <= 3 * (1 / T) := by
        exact mul_le_mul_of_nonneg_right hc3 (by positivity)
      _ = 3 / T := by ring
  have hFirst : ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
      Real.log (2 * (x : Real)) * (3 / T) := by
    exact mul_le_mul hLambdaLog hFactor (by positivity) hLogNonneg
  have hXL : (1 : Real) <= (x : Real) * Real.log (2 * (x : Real)) := by
    calc
      (1 : Real) = 1 * 1 := by ring
      _ <= (x : Real) * Real.log (2 * (x : Real)) :=
        mul_le_mul hxOne hLogOne zero_le_one hxReal.le
  calc
    ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) <=
        Real.log (2 * (x : Real)) * (3 / T) := hFirst
    _ = (Real.log (2 * (x : Real)) * (3 / T)) * 1 := by ring
    _ <= (Real.log (2 * (x : Real)) * (3 / T)) *
        ((x : Real) * Real.log (2 * (x : Real))) :=
      mul_le_mul_of_nonneg_left hXL (mul_nonneg hLogNonneg (by positivity))
    _ = 3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
namespace BombieriVinogradov.SiegelWalfisz
def lowerNearPerronBound (x : Nat) (T : Real) (n : Nat) : Real :=
  if n < x then
    8 * (x : Real) * Real.log (2 * (x : Real)) /
      (T * ((x - n : Nat) : Real))
  else 0
def upperNearPerronBound (x : Nat) (T : Real) (n : Nat) : Real :=
  if And (x < n) (n <= 2 * x) then
    8 * (x : Real) * Real.log (2 * (x : Real)) /
      (T * ((n - x : Nat) : Real))
  else 0
theorem lowerNearPerronBound_nonneg
    {x : Nat} (hx : 0 < x) {T : Real} (hT : 0 < T) (n : Nat) :
    0 <= lowerNearPerronBound x T n := by
  unfold lowerNearPerronBound
  split
  case isTrue hnx =>
    have hDist : 0 < ((x - n : Nat) : Real) := by
      exact_mod_cast Nat.sub_pos_of_lt hnx
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    have hLog : 0 <= Real.log (2 * (x : Real)) := by
      apply Real.log_nonneg
      nlinarith [hxOne]
    positivity
  case isFalse =>
    exact le_refl 0
theorem upperNearPerronBound_nonneg
    {x : Nat} (hx : 0 < x) {T : Real} (hT : 0 < T) (n : Nat) :
    0 <= upperNearPerronBound x T n := by
  unfold upperNearPerronBound
  split
  case isTrue hnear =>
    have hDist : 0 < ((n - x : Nat) : Real) := by
      exact_mod_cast Nat.sub_pos_of_lt hnear.1
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    have hLog : 0 <= Real.log (2 * (x : Real)) := by
      apply Real.log_nonneg
      nlinarith [hxOne]
    positivity
  case isFalse =>
    exact le_refl 0
theorem summable_lowerNearPerronBound (x : Nat) (T : Real) :
    Summable (lowerNearPerronBound x T) := by
  apply summable_of_ne_finset_zero (s := range x)
  intro n hnMem
  have hnx : Not (n < x) := by
    simpa only [mem_range] using hnMem
  simp [lowerNearPerronBound, hnx]
theorem summable_upperNearPerronBound (x : Nat) (T : Real) :
    Summable (upperNearPerronBound x T) := by
  apply summable_of_ne_finset_zero (s := Ico (x + 1) (2 * x + 1))
  intro n hnMem
  by_cases hnear : And (x < n) (n <= 2 * x)
  case pos =>
    exfalso
    apply hnMem
    exact mem_Ico.mpr (And.intro
      (Nat.add_one_le_iff.mpr hnear.1) (Nat.lt_succ_iff.mpr hnear.2))
  case neg =>
    simp [upperNearPerronBound, hnear]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
theorem tsum_lowerNearPerronBound_eq (x : Nat) (T : Real) :
    tsum (lowerNearPerronBound x T) =
      (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
  have hTail : forall n : Nat, Not (Membership.mem (range x) n) ->
      lowerNearPerronBound x T n = 0 := by
    intro n hnMem
    have hnx : Not (n < x) := by
      simpa only [mem_range] using hnMem
    simp [lowerNearPerronBound, hnx]
  rw [tsum_eq_sum hTail]
  calc
    Finset.sum (range x) (lowerNearPerronBound x T) =
        Finset.sum (range x) (fun n : Nat =>
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (1 / (((x - n : Nat) : Real)))) := by
      apply sum_congr rfl
      intro n hnMem
      have hnx : n < x := mem_range.mp hnMem
      rw [lowerNearPerronBound, if_pos hnx]
      ring
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        Finset.sum (range x) (fun n : Nat =>
          1 / (((x - n : Nat) : Real))) := by
      rw [Finset.mul_sum]
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
      rw [lower_distance_sum_eq_harmonic]
theorem tsum_upperNearPerronBound_eq (x : Nat) (T : Real) :
    tsum (upperNearPerronBound x T) =
      (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
  have hTail : forall n : Nat,
      Not (Membership.mem (Ico (x + 1) (2 * x + 1)) n) ->
        upperNearPerronBound x T n = 0 := by
    intro n hnMem
    by_cases hnear : And (x < n) (n <= 2 * x)
    case pos =>
      exfalso
      apply hnMem
      exact mem_Ico.mpr (And.intro
        (Nat.add_one_le_iff.mpr hnear.1) (Nat.lt_succ_iff.mpr hnear.2))
    case neg =>
      simp [upperNearPerronBound, hnear]
  rw [tsum_eq_sum hTail]
  calc
    Finset.sum (Ico (x + 1) (2 * x + 1))
        (upperNearPerronBound x T) =
      Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
        (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (1 / (((n - x : Nat) : Real)))) := by
      apply sum_congr rfl
      intro n hnMem
      have hBounds := mem_Ico.mp hnMem
      have hnear : And (x < n) (n <= 2 * x) := by omega
      rw [upperNearPerronBound, if_pos hnear]
      ring
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        Finset.sum (Ico (x + 1) (2 * x + 1)) (fun n : Nat =>
          1 / (((n - x : Nat) : Real))) := by
      rw [Finset.mul_sum]
    _ = (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real) := by
      rw [upper_distance_sum_eq_harmonic]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sourcePerronErrorMajorantTerm_le_farBase
    {x n : Nat} (hx : 0 < x) (hn : 0 < n)
    {c T : Real} (hT : 0 < T)
    (hfar : n <= x / 2 \/ 2 * x <= n) :
    sourcePerronErrorMajorantTerm x c T n <=
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
  have hLog := half_le_abs_log_ratio_of_far hx hn hfar
  have hLogNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiTwo : (2 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : 1 <= Real.pi *
      abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      (1 : Real) = 2 * (1 / 2) := by norm_num
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
        exact mul_le_mul hPiTwo hLog (by norm_num) Real.pi_pos.le
  have hDenom : T <= Real.pi * T *
      abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T = T * 1 := by ring
      _ <= T * (Real.pi *
          abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        1 / T :=
    one_div_le_one_div_of_le hT hDenom
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    rw [hRatio, Real.log_one, abs_zero] at hLog
    norm_num at hLog
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right _ _
    _ <= ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c * (1 / T)) := by
      gcongr
    _ = ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
      rw [norm_LSeriesTerm_vonMangoldt_eq,
        Real.div_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg n) c]
      ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sourcePerronErrorMajorantTerm_nonneg
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 0 <= c) (hT : 0 < T)
    (n : Nat) :
    0 <= sourcePerronErrorMajorantTerm x c T n := by
  by_cases hn : n = 0
  case pos =>
    simp [sourcePerronErrorMajorantTerm, hn]
  case neg =>
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hRatioPos : 0 < (x : Real) / (n : Real) :=
      div_pos (by exact_mod_cast hx) (by exact_mod_cast hnPos)
    by_cases hRatio : (x : Real) / (n : Real) = 1
    case pos =>
      rw [sourcePerronErrorMajorantTerm, if_neg hn, if_pos hRatio]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (div_nonneg hc (mul_nonneg Real.pi_pos.le hT.le))
    case neg =>
      rw [sourcePerronErrorMajorantTerm, if_neg hn, if_neg hRatio]
      have hReciprocal : 0 <= 1 / (Real.pi * T *
          abs (Real.log ((x : Real) / (n : Real)))) := by
        positivity
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c)
          (le_min zero_le_one hReciprocal))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def farSourcePerronErrorTerm
    (x : Nat) (c T : Real) (n : Nat) : Real :=
  if n <= x / 2 \/ 2 * x <= n then
    sourcePerronErrorMajorantTerm x c T n
  else 0
theorem farSourcePerronErrorTerm_nonneg
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 0 <= c) (hT : 0 < T)
    (n : Nat) :
    0 <= farSourcePerronErrorTerm x c T n := by
  unfold farSourcePerronErrorTerm
  split
  case isTrue =>
    exact sourcePerronErrorMajorantTerm_nonneg hx hc hT n
  case isFalse =>
    exact le_refl 0
theorem farSourcePerronErrorTerm_le_base
    {x : Nat} (hx : 0 < x) {c T : Real} (hT : 0 < T) (n : Nat) :
    farSourcePerronErrorTerm x c T n <=
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    simp [farSourcePerronErrorTerm, sourcePerronErrorMajorantTerm,
      LSeries.term_def]
  case neg =>
    by_cases hfar : n <= x / 2 \/ 2 * x <= n
    case pos =>
      rw [farSourcePerronErrorTerm, if_pos hfar]
      exact sourcePerronErrorMajorantTerm_le_farBase hx
        (Nat.pos_of_ne_zero hn) hT hfar
    case neg =>
      rw [farSourcePerronErrorTerm, if_neg hfar]
      positivity
theorem summable_farSourcePerronErrorTerm
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    Summable (farSourcePerronErrorTerm x c T) := by
  have hLSeries := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / T)
  exact Summable.of_nonneg_of_le
    (fun n => farSourcePerronErrorTerm_nonneg hx
      (le_trans zero_lt_one.le hc.le) hT n)
    (farSourcePerronErrorTerm_le_base hx hT)
    hBase
theorem tsum_farSourcePerronErrorTerm_le
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    tsum (farSourcePerronErrorTerm x c T) <=
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c := by
  have hLSeries := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (c : Complex)) (by simpa using hc)
  have hBase : Summable (fun n : Nat =>
      ((x : Real) ^ c / T) *
        norm (LSeries.term
          (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
          (c : Complex) n)) :=
    hLSeries.norm.mul_left ((x : Real) ^ c / T)
  calc
    tsum (farSourcePerronErrorTerm x c T) <=
        tsum (fun n : Nat =>
          ((x : Real) ^ c / T) *
            norm (LSeries.term
              (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex))
              (c : Complex) n)) :=
      (summable_farSourcePerronErrorTerm hx hc hT).tsum_le_tsum
        (farSourcePerronErrorTerm_le_base hx hT) hBase
    _ = ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c := by
      rw [tsum_mul_left]
      rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem cast_sub_div_le_abs_log_ratio_of_lt
    {x n : Nat} (hn : 0 < n) (hnx : n < x) :
    ((x - n : Nat) : Real) / (x : Real) <=
      abs (Real.log ((x : Real) / (n : Real))) := by
  have hx : 0 < x := lt_trans hn hnx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (1 : Real) <= (x : Real) / (n : Real) := by
    nlinarith [hnReal, hDivMul, hnxReal]
  have hLogNonneg : 0 <= Real.log ((x : Real) / (n : Real)) :=
    Real.log_nonneg hRatioOne
  have hInverse : (x : Real) / (n : Real) =
      ((n : Real) / (x : Real)) ^ (-1 : Int) := by
    rw [zpow_neg_one]
    field_simp [ne_of_gt hxReal, ne_of_gt hnReal]
  have hLogInverse : Real.log ((x : Real) / (n : Real)) =
      -Real.log ((n : Real) / (x : Real)) := by
    rw [hInverse, zpow_neg_one, Real.log_inv]
  have hBasic := Real.log_le_sub_one_of_pos (div_pos hnReal hxReal)
  have hCastSub : ((x - n : Nat) : Real) = (x : Real) - (n : Real) := by
    rw [Nat.cast_sub hnx.le]
  have hFraction : ((x : Real) - (n : Real)) / (x : Real) =
      1 - (n : Real) / (x : Real) := by
    field_simp [ne_of_gt hxReal]
  rw [abs_of_nonneg hLogNonneg, hLogInverse, hCastSub, hFraction]
  linarith
theorem cast_sub_div_le_abs_log_ratio_of_gt
    {x n : Nat} (hx : 0 < x) (hxn : x < n) :
    ((n - x : Nat) : Real) / (n : Real) <=
      abs (Real.log ((x : Real) / (n : Real))) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hn : 0 < n := lt_trans hx hxn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (x : Real) / (n : Real) <= 1 := by
    nlinarith [hnReal, hDivMul, hxnReal]
  have hLogNonpos : Real.log ((x : Real) / (n : Real)) <= 0 :=
    Real.log_nonpos hRatioPos.le hRatioOne
  have hBasic := Real.log_le_sub_one_of_pos hRatioPos
  have hCastSub : ((n - x : Nat) : Real) = (n : Real) - (x : Real) := by
    rw [Nat.cast_sub hxn.le]
  have hFraction : ((n : Real) - (x : Real)) / (n : Real) =
      1 - (x : Real) / (n : Real) := by
    field_simp [ne_of_gt hnReal]
  rw [abs_of_nonpos hLogNonpos, hCastSub, hFraction]
  linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sourcePerronErrorMajorantTerm_le_lowerNear
    {x n : Nat} (hn : 0 < n) (hnHalf : x / 2 < n) (hnx : n < x)
    {c T : Real} (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) :
    sourcePerronErrorMajorantTerm x c T n <=
      8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((x - n : Nat) : Real)) := by
  have hx : 0 < x := lt_trans hn hnx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hnxReal : (n : Real) < (x : Real) := by exact_mod_cast hnx
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hTwice : x <= 2 * n := by omega
  have hTwiceReal : (x : Real) <= 2 * (n : Real) := by exact_mod_cast hTwice
  have hRatioTwo : (x : Real) / (n : Real) <= 2 := by
    nlinarith [hnReal, hDivMul, hTwiceReal]
  have hPow : ((x : Real) / (n : Real)) ^ c <= 8 := by
    calc
      ((x : Real) / (n : Real)) ^ c <= (2 : Real) ^ c :=
        Real.rpow_le_rpow hRatioPos.le hRatioTwo hc0
      _ <= (2 : Real) ^ (3 : Real) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc3
      _ = 8 := by norm_num
  have hnTwoX : n <= 2 * x := by omega
  have hnTwoXReal : (n : Real) <= 2 * (x : Real) := by exact_mod_cast hnTwoX
  have hLambdaLog : ArithmeticFunction.vonMangoldt n <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnReal hnTwoXReal)
  have hLogTwoXNonneg : 0 <= Real.log (2 * (x : Real)) := by
    apply Real.log_nonneg
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    nlinarith [hxOne]
  have hDistance := cast_sub_div_le_abs_log_ratio_of_lt hn hnx
  have hAbsNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : ((x - n : Nat) : Real) / (x : Real) <=
      Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      ((x - n : Nat) : Real) / (x : Real) <=
          abs (Real.log ((x : Real) / (n : Real))) := hDistance
      _ = 1 * abs (Real.log ((x : Real) / (n : Real))) := by ring
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) :=
        mul_le_mul_of_nonneg_right hPiOne hAbsNonneg
  have hDenom : T * (((x - n : Nat) : Real) / (x : Real)) <=
      Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T * (((x - n : Nat) : Real) / (x : Real)) <=
          T * (Real.pi * abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hDistPos : 0 < ((x - n : Nat) : Real) := by
    exact_mod_cast Nat.sub_pos_of_lt hnx
  have hBaseDenomPos : 0 <
      T * (((x - n : Nat) : Real) / (x : Real)) := by
    positivity
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        (x : Real) / (T * ((x - n : Nat) : Real)) := by
    calc
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
          1 / (T * (((x - n : Nat) : Real) / (x : Real))) :=
        one_div_le_one_div_of_le hBaseDenomPos hDenom
      _ = (x : Real) / (T * ((x - n : Nat) : Real)) := by
        field_simp [ne_of_gt hxReal, ne_of_gt hT, ne_of_gt hDistPos]
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    have heq := (div_eq_one_iff_eq (ne_of_gt hnReal)).mp hRatio
    nlinarith
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right (1 : Real) _
    _ <= Real.log (2 * (x : Real)) *
        (8 * ((x : Real) / (T * ((x - n : Nat) : Real)))) := by
      exact mul_le_mul hLambdaLog
        (mul_le_mul hPow hReciprocal (by positivity) (by norm_num))
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c) (by positivity))
        hLogTwoXNonneg
    _ = 8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((x - n : Nat) : Real)) := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sourcePerronErrorMajorantTerm_le_upperNear
    {x n : Nat} (hx : 0 < x) (hxn : x < n) (hnTwice : n <= 2 * x)
    {c T : Real} (hc0 : 0 <= c) (hT : 0 < T) :
    sourcePerronErrorMajorantTerm x c T n <=
      8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((n - x : Nat) : Real)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hn : 0 < n := lt_trans hx hxn
  have hnReal : 0 < (n : Real) := by exact_mod_cast hn
  have hxnReal : (x : Real) < (n : Real) := by exact_mod_cast hxn
  have hnTwiceReal : (n : Real) <= 2 * (x : Real) := by exact_mod_cast hnTwice
  have hRatioPos : 0 < (x : Real) / (n : Real) := div_pos hxReal hnReal
  have hDivMul : ((x : Real) / (n : Real)) * (n : Real) = (x : Real) := by
    field_simp [ne_of_gt hnReal]
  have hRatioOne : (x : Real) / (n : Real) <= 1 := by
    nlinarith [hnReal, hDivMul, hxnReal]
  have hPow : ((x : Real) / (n : Real)) ^ c <= 1 := by
    simpa using Real.rpow_le_rpow hRatioPos.le hRatioOne hc0
  have hLambdaLog : ArithmeticFunction.vonMangoldt n <=
      Real.log (2 * (x : Real)) := by
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hnReal hnTwiceReal)
  have hLogTwoXNonneg : 0 <= Real.log (2 * (x : Real)) := by
    apply Real.log_nonneg
    have hxOne : (1 : Real) <= (x : Real) := by exact_mod_cast hx
    nlinarith [hxOne]
  have hDistance := cast_sub_div_le_abs_log_ratio_of_gt hx hxn
  have hAbsNonneg : 0 <= abs (Real.log ((x : Real) / (n : Real))) := abs_nonneg _
  have hPiOne : (1 : Real) <= Real.pi := by
    linarith [Real.pi_gt_three]
  have hPiLog : ((n - x : Nat) : Real) / (n : Real) <=
      Real.pi * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      ((n - x : Nat) : Real) / (n : Real) <=
          abs (Real.log ((x : Real) / (n : Real))) := hDistance
      _ = 1 * abs (Real.log ((x : Real) / (n : Real))) := by ring
      _ <= Real.pi * abs (Real.log ((x : Real) / (n : Real))) :=
        mul_le_mul_of_nonneg_right hPiOne hAbsNonneg
  have hDenom : T * (((n - x : Nat) : Real) / (n : Real)) <=
      Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by
    calc
      T * (((n - x : Nat) : Real) / (n : Real)) <=
          T * (Real.pi * abs (Real.log ((x : Real) / (n : Real)))) :=
        mul_le_mul_of_nonneg_left hPiLog hT.le
      _ = Real.pi * T * abs (Real.log ((x : Real) / (n : Real))) := by ring
  have hDistPos : 0 < ((n - x : Nat) : Real) := by
    exact_mod_cast Nat.sub_pos_of_lt hxn
  have hBaseDenomPos : 0 <
      T * (((n - x : Nat) : Real) / (n : Real)) := by
    positivity
  have hReciprocal :
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
        (n : Real) / (T * ((n - x : Nat) : Real)) := by
    calc
      1 / (Real.pi * T * abs (Real.log ((x : Real) / (n : Real)))) <=
          1 / (T * (((n - x : Nat) : Real) / (n : Real))) :=
        one_div_le_one_div_of_le hBaseDenomPos hDenom
      _ = (n : Real) / (T * ((n - x : Nat) : Real)) := by
        field_simp [ne_of_gt hnReal, ne_of_gt hT, ne_of_gt hDistPos]
  have hScaled : (n : Real) / (T * ((n - x : Nat) : Real)) <=
      8 * ((x : Real) / (T * ((n - x : Nat) : Real))) := by
    have hnEight : (n : Real) <= 8 * (x : Real) := by
      nlinarith [hnTwiceReal]
    have hUnitNonneg : 0 <= 1 / (T * ((n - x : Nat) : Real)) := by
      positivity
    calc
      (n : Real) / (T * ((n - x : Nat) : Real)) =
          (n : Real) * (1 / (T * ((n - x : Nat) : Real))) := by ring
      _ <= (8 * (x : Real)) *
          (1 / (T * ((n - x : Nat) : Real))) :=
        mul_le_mul_of_nonneg_right hnEight hUnitNonneg
      _ = 8 * ((x : Real) / (T * ((n - x : Nat) : Real))) := by ring
  have hRatioNe : Ne ((x : Real) / (n : Real)) 1 := by
    intro hRatio
    have heq := (div_eq_one_iff_eq (ne_of_gt hnReal)).mp hRatio
    nlinarith
  rw [sourcePerronErrorMajorantTerm, if_neg (Nat.ne_of_gt hn), if_neg hRatioNe]
  calc
    ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          min 1 (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) <=
      ArithmeticFunction.vonMangoldt n *
        (((x : Real) / (n : Real)) ^ c *
          (1 / (Real.pi * T *
            abs (Real.log ((x : Real) / (n : Real)))))) := by
      gcongr
      exact min_le_right (1 : Real) _
    _ <= Real.log (2 * (x : Real)) *
        (1 * ((n : Real) / (T * ((n - x : Nat) : Real)))) := by
      exact mul_le_mul hLambdaLog
        (mul_le_mul hPow hReciprocal (by positivity) (by norm_num))
        (mul_nonneg (Real.rpow_nonneg hRatioPos.le c) (by positivity))
        hLogTwoXNonneg
    _ <= Real.log (2 * (x : Real)) *
        (8 * ((x : Real) / (T * ((n - x : Nat) : Real)))) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_left hScaled hLogTwoXNonneg
    _ = 8 * (x : Real) * Real.log (2 * (x : Real)) /
        (T * ((n - x : Nat) : Real)) := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sourcePerronErrorMajorantTerm_le_decomposition
    {x : Nat} (hx : 0 < x) {c T : Real}
    (hc0 : 0 <= c) (hc3 : c <= 3) (hT : 0 < T) (n : Nat) :
    sourcePerronErrorMajorantTerm x c T n <=
      farSourcePerronErrorTerm x c T n +
        lowerNearPerronBound x T n +
        endpointPerronBound x c T n +
        upperNearPerronBound x T n := by
  by_cases hfar : n <= x / 2 \/ 2 * x <= n
  case pos =>
    rw [farSourcePerronErrorTerm, if_pos hfar]
    have hLower := lowerNearPerronBound_nonneg hx hT n
    have hEndpoint := endpointPerronBound_nonneg x hc0 hT n
    have hUpper := upperNearPerronBound_nonneg hx hT n
    linarith
  case neg =>
    rw [farSourcePerronErrorTerm, if_neg hfar]
    by_cases hnZero : n = 0
    case pos =>
      subst n
      have hxNe : Ne 0 x := Ne.symm (Nat.ne_of_gt hx)
      have hLower := lowerNearPerronBound_nonneg hx hT 0
      simpa [sourcePerronErrorMajorantTerm, endpointPerronBound,
        upperNearPerronBound, hxNe] using hLower
    case neg =>
      have hn : 0 < n := Nat.pos_of_ne_zero hnZero
      rcases lt_trichotomy n x with hnx | hnx | hxn
      case inl =>
        have hnHalf : x / 2 < n := by
          by_contra hnot
          exact hfar (Or.inl (Nat.le_of_not_gt hnot))
        have hBound := sourcePerronErrorMajorantTerm_le_lowerNear
          hn hnHalf hnx hc0 hc3 hT
        have hne : Ne n x := Nat.ne_of_lt hnx
        have hnotUpper : Not (And (x < n) (n <= 2 * x)) := by
          intro h
          exact (Nat.not_lt_of_ge hnx.le) h.1
        rw [lowerNearPerronBound, if_pos hnx,
          endpointPerronBound, if_neg hne,
          upperNearPerronBound, if_neg hnotUpper]
        simpa only [zero_add, add_zero] using hBound
      case inr.inl =>
        subst n
        have hnotLower : Not (x < x) := Nat.lt_irrefl x
        have hnotUpper : Not (And (x < x) (x <= 2 * x)) := by
          intro h
          exact hnotLower h.1
        rw [lowerNearPerronBound, if_neg hnotLower,
          endpointPerronBound, if_pos rfl,
          upperNearPerronBound, if_neg hnotUpper]
        simpa only [zero_add, add_zero] using
          le_of_eq (sourcePerronErrorMajorantTerm_self hx c T)
      case inr.inr =>
        have hnTwice : n <= 2 * x := by
          by_contra hnot
          exact hfar (Or.inr (Nat.le_of_not_ge hnot))
        have hBound := sourcePerronErrorMajorantTerm_le_upperNear
          hx hxn hnTwice hc0 hT
        have hnotLower : Not (n < x) := Nat.not_lt_of_ge hxn.le
        have hne : Ne n x := Ne.symm (Nat.ne_of_lt hxn)
        have hnear : And (x < n) (n <= 2 * x) := And.intro hxn hnTwice
        rw [lowerNearPerronBound, if_neg hnotLower,
          endpointPerronBound, if_neg hne,
          upperNearPerronBound, if_pos hnear]
        simpa only [zero_add, add_zero] using hBound
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem tsum_sourcePerronErrorMajorantTerm_le_ranges
    {x : Nat} (hx : 0 < x) {c T : Real}
    (hc1 : 1 < c) (hc3 : c <= 3) (hT : 0 < T) :
    tsum (sourcePerronErrorMajorantTerm x c T) <=
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) +
        ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by
  have hSource := summable_sourcePerronErrorMajorantTerm hx hc1 hT
  have hFar := summable_farSourcePerronErrorTerm hx hc1 hT
  have hLower := summable_lowerNearPerronBound x T
  have hEndpoint := summable_endpointPerronBound x c T
  have hUpper := summable_upperNearPerronBound x T
  have hAll := ((hFar.add hLower).add hEndpoint).add hUpper
  have hDecomposition :
      tsum (sourcePerronErrorMajorantTerm x c T) <=
        tsum (farSourcePerronErrorTerm x c T) +
          tsum (lowerNearPerronBound x T) +
          tsum (endpointPerronBound x c T) +
          tsum (upperNearPerronBound x T) := by
    calc
      tsum (sourcePerronErrorMajorantTerm x c T) <=
          tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n +
              endpointPerronBound x c T n +
              upperNearPerronBound x T n) :=
        hSource.tsum_le_tsum
          (sourcePerronErrorMajorantTerm_le_decomposition hx
            (le_trans zero_lt_one.le hc1.le) hc3 hT) hAll
      _ = tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n +
              endpointPerronBound x c T n) +
            tsum (upperNearPerronBound x T) :=
        ((hFar.add hLower).add hEndpoint).tsum_add hUpper
      _ = (tsum (fun n : Nat =>
            farSourcePerronErrorTerm x c T n +
              lowerNearPerronBound x T n) +
            tsum (endpointPerronBound x c T)) +
            tsum (upperNearPerronBound x T) := by
        rw [(hFar.add hLower).tsum_add hEndpoint]
      _ = ((tsum (farSourcePerronErrorTerm x c T) +
            tsum (lowerNearPerronBound x T)) +
            tsum (endpointPerronBound x c T)) +
            tsum (upperNearPerronBound x T) := by
        rw [hFar.tsum_add hLower]
  rw [tsum_lowerNearPerronBound_eq,
    tsum_endpointPerronBound_eq, tsum_upperNearPerronBound_eq] at hDecomposition
  calc
    tsum (sourcePerronErrorMajorantTerm x c T) <=
        tsum (farSourcePerronErrorTerm x c T) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) +
          ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) := hDecomposition
    _ <= ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) +
          ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) +
          (8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
            (harmonic x : Real) := by
      gcongr
      exact tsum_farSourcePerronErrorTerm_le hx hc1 hT
    _ = ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) +
        ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_tsum_sourcePerronErrorMajorantTerm_le_scale :
    Exists fun C : Real => And (0 < C) (forall x : Nat, 2 < x ->
      forall c T : Real, 1 < c -> c <= 3 -> 0 < T ->
        tsum (sourcePerronErrorMajorantTerm x c T) <=
          C * (((x : Real) ^ c / (T * (c - 1))) +
            ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T))) := by
  have hExist := exists_vonMangoldtLSeriesNormSum_le_div_le_three
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  have hSeries := hSpec.2
  refine Exists.intro (C0 + 51) (And.intro (by linarith) ?_)
  intro x hx c T hc1 hc3 hT
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hLogOne := one_le_log_two_mul hx
  have hLogNonneg : 0 <= Real.log (2 * (x : Real)) :=
    le_trans zero_le_one hLogOne
  have hRange := tsum_sourcePerronErrorMajorantTerm_le_ranges
    hxPos hc1 hc3 hT
  have hSeriesAt := hSeries c hc1 hc3
  have hcDenom : Ne (c - 1) 0 := ne_of_gt (sub_pos.mpr hc1)
  have hFar : ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c <=
      C0 * ((x : Real) ^ c / (T * (c - 1))) := by
    calc
      ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c <=
          ((x : Real) ^ c / T) * (C0 / (c - 1)) :=
        mul_le_mul_of_nonneg_left hSeriesAt (by positivity)
      _ = C0 * ((x : Real) ^ c / (T * (c - 1))) := by
        field_simp [ne_of_gt hT, hcDenom]
  have hHarmonic := harmonic_le_three_log_two_mul hxPos
  have hNear :
      2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
        (harmonic x : Real)) <=
      48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    calc
      2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (harmonic x : Real)) <=
        2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
          (3 * Real.log (2 * (x : Real)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hHarmonic (by positivity)) (by norm_num)
      _ = 48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
        ring
  have hEndpoint := endpointPerronBoundValue_le_logSquared hx
    (le_trans zero_lt_one.le hc1.le) hc3 hT
  have hCombined : tsum (sourcePerronErrorMajorantTerm x c T) <=
      C0 * ((x : Real) ^ c / (T * (c - 1))) +
        51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    calc
      tsum (sourcePerronErrorMajorantTerm x c T) <=
          ((x : Real) ^ c / T) * vonMangoldtLSeriesNormSum c +
            2 * ((8 * (x : Real) * Real.log (2 * (x : Real)) / T) *
              (harmonic x : Real)) +
            ArithmeticFunction.vonMangoldt x * (c / (Real.pi * T)) := hRange
      _ <= C0 * ((x : Real) ^ c / (T * (c - 1))) +
            48 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) +
            3 * (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
        gcongr
      _ = C0 * ((x : Real) ^ c / (T * (c - 1))) +
          51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
  have hFirstNonneg : 0 <= (x : Real) ^ c / (T * (c - 1)) := by
    positivity
  have hSecondNonneg :
      0 <= (x : Real) * Real.log (2 * (x : Real)) ^ 2 / T := by
    positivity
  calc
    tsum (sourcePerronErrorMajorantTerm x c T) <=
        C0 * ((x : Real) ^ c / (T * (c - 1))) +
          51 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := hCombined
    _ <= (C0 + 51) * (((x : Real) ^ c / (T * (c - 1))) +
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := by
      nlinarith [mul_nonneg hC0.le hSecondNonneg,
        mul_nonneg (by norm_num : (0 : Real) <= 51) hFirstNonneg]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_scale :
    Exists fun C : Real => And (0 < C) (forall N : Nat, forall [NeZero N],
      forall chi : DirichletCharacter Complex N, forall x : Nat, 2 < x ->
      forall c T : Real, 1 < c -> c <= 3 -> 0 < T ->
        norm (explicitFormulaVerticalIntegral chi x c T -
          characterChebyshevHalfSum x chi) <=
          C * (((x : Real) ^ c / (T * (c - 1))) +
            ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T))) := by
  have hExist := exists_tsum_sourcePerronErrorMajorantTerm_le_scale
  let C : Real := hExist.choose
  have hSpec := hExist.choose_spec
  refine Exists.intro C (And.intro hSpec.1 ?_)
  intro N hNe chi x hx c T hc1 hc3 hT
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source chi
    (lt_trans zero_lt_two hx) hc1 hT).trans
      (hSpec.2 x hx c T hc1 hc3 hT)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem optimizedPerronScale_le
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T) :
    ((x : Real) ^ optimizedPerronLine x /
        (T * (optimizedPerronLine x - 1))) +
      ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) <=
    4 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hLogOne := one_le_log_natCast hx
  have hLogPos : 0 < Real.log (x : Real) := lt_of_lt_of_le zero_lt_one hLogOne
  have hLogTwoOne := one_le_log_two_mul hx
  have hLogTwoNonneg : 0 <= Real.log (2 * (x : Real)) :=
    le_trans zero_le_one hLogTwoOne
  have hLogMono : Real.log (x : Real) <=
      Real.log (2 * (x : Real)) := by
    apply Real.log_le_log hxReal
    nlinarith [hxReal]
  have hLogSquare : Real.log (x : Real) <=
      Real.log (2 * (x : Real)) ^ 2 := by
    calc
      Real.log (x : Real) <= Real.log (2 * (x : Real)) := hLogMono
      _ = Real.log (2 * (x : Real)) * 1 := by ring
      _ <= Real.log (2 * (x : Real)) *
          Real.log (2 * (x : Real)) :=
        mul_le_mul_of_nonneg_left hLogTwoOne hLogTwoNonneg
      _ = Real.log (2 * (x : Real)) ^ 2 := by ring
  have hPower := rpow_optimizedPerronLine_eq hx
  have hLineSub : optimizedPerronLine x - 1 =
      1 / Real.log (x : Real) := by
    unfold optimizedPerronLine
    ring
  have hFirstEq :
      (x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1)) =
        (x : Real) * Real.exp 1 * Real.log (x : Real) / T := by
    rw [hPower, hLineSub]
    field_simp [ne_of_gt hLogPos, ne_of_gt hT]
  have hExp : Real.exp 1 <= 3 := Real.exp_one_lt_three.le
  have hFirst :
      (x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1)) <=
        3 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by
    rw [hFirstEq]
    have hXTNonneg : 0 <= (x : Real) / T := by positivity
    calc
      (x : Real) * Real.exp 1 * Real.log (x : Real) / T =
          ((x : Real) / T) * (Real.exp 1 * Real.log (x : Real)) := by ring
      _ <= ((x : Real) / T) *
          (3 * Real.log (2 * (x : Real)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hExp hLogSquare hLogPos.le (by norm_num)) hXTNonneg
      _ = 3 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
  linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized :
    Exists fun C : Real => And (0 < C) (forall N : Nat, forall [NeZero N],
      forall chi : DirichletCharacter Complex N, forall x : Nat, 2 < x ->
      forall T : Real, 0 < T ->
        norm (explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
          characterChebyshevHalfSum x chi) <=
          C * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := by
  have hExist := exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_scale
  let C0 : Real := hExist.choose
  have hSpec := hExist.choose_spec
  have hC0 : 0 < C0 := hSpec.1
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro N hNe chi x hx T hT
  have hLineLower := optimizedPerronLine_gt_one hx
  have hLineUpper : optimizedPerronLine x <= 3 :=
    (optimizedPerronLine_le_two hx).trans (by norm_num)
  have hGeneral := hSpec.2 N chi x hx (optimizedPerronLine x) T
    hLineLower hLineUpper hT
  have hScale := optimizedPerronScale_le hx hT
  calc
    norm (explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
        characterChebyshevHalfSum x chi) <=
      C0 * (((x : Real) ^ optimizedPerronLine x /
          (T * (optimizedPerronLine x - 1))) +
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) := hGeneral
    _ <= C0 *
        (4 * ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T)) :=
      mul_le_mul_of_nonneg_left hScale hC0.le
    _ = (4 * C0) *
        ((x : Real) * Real.log (2 * (x : Real)) ^ 2 / T) := by ring
end BombieriVinogradov.SiegelWalfisz
end
end
end
end
section
open Complex Set Topology Filter
namespace Gallagher
lemma not_mem_border_of_interior {z w p : ℂ} (hp : z.Rectangle w ∈ 𝓝 p) : p ∉ RectangleBorder z w :=
  not_mem_rectangleBorder_of_rectangle_mem_nhds hp
lemma pole_continuousOn_border {z w p A : ℂ} (hp : z.Rectangle w ∈ 𝓝 p) :
    ContinuousOn (fun s => A / (s - p)) (RectangleBorder z w) := by
  apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
  intro s hs h
  apply not_mem_border_of_interior hp
  have hsp : s = p := by simpa [sub_eq_zero] using h
  rw [← hsp]; exact hs
lemma rectangleIntegral'_poles {z w : ℂ} (hzw1 : z.re ≤ w.re) (hzw2 : z.im ≤ w.im) (S : Finset ℂ)
    (A : ℂ → ℂ) (hS : ∀ p ∈ S, z.Rectangle w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => ∑ p ∈ S, A p / (s - p)) z w = ∑ p ∈ S, A p := by
  induction S using Finset.induction_on with
  | empty => simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
  | insert a S ha ih =>
    have hSa : ∀ p ∈ S, z.Rectangle w ∈ 𝓝 p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hint1 : RectangleBorderIntegrable (fun s => A a / (s - a)) z w :=
      (pole_continuousOn_border (hS a (Finset.mem_insert_self a S))).rectangleBorder_integrable
    have hint2 : RectangleBorderIntegrable (fun s => ∑ p ∈ S, A p / (s - p)) z w := by
      apply ContinuousOn.rectangleBorder_integrable
      exact continuousOn_finsetSum S fun p hp => pole_continuousOn_border (hSa p hp)
    have hsplit : (fun s => ∑ p ∈ insert a S, A p / (s - p)) =
        (fun s => A a / (s - a)) + (fun s => ∑ p ∈ S, A p / (s - p)) := by
      funext s; simp [Finset.sum_insert ha]
    rw [hsplit, RectangleIntegral', RectangleBorderIntegrable.add hint1 hint2, smul_add,
      Finset.sum_insert ha]
    have h1 := ResidueTheoremInRectangle (c := A a) hzw1 hzw2 (hS a (Finset.mem_insert_self a S))
    rw [RectangleIntegral'] at h1
    rw [h1, ← RectangleIntegral', ih hSa]
theorem rectangle_residues {f g : ℂ → ℂ} {z w : ℂ} (hzw1 : z.re ≤ w.re) (hzw2 : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ) (hS : ∀ p ∈ S, z.Rectangle w ∈ 𝓝 p)
    (hg : HolomorphicOn g (z.Rectangle w))
    (heq : Set.EqOn f (fun s => g s + ∑ p ∈ S, A p / (s - p)) (RectangleBorder z w)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by
  rw [RectangleIntegral'_congr heq]
  have hint1 : RectangleBorderIntegrable g z w := hg.rectangleBorderIntegrable
  have hint2 : RectangleBorderIntegrable (fun s => ∑ p ∈ S, A p / (s - p)) z w := by
    apply ContinuousOn.rectangleBorder_integrable
    exact continuousOn_finsetSum S fun p hp => pole_continuousOn_border (hS p hp)
  have hsplit : (fun s => g s + ∑ p ∈ S, A p / (s - p)) = g + (fun s => ∑ p ∈ S, A p / (s - p)) := rfl
  rw [hsplit, RectangleIntegral', RectangleBorderIntegrable.add hint1 hint2, smul_add,
    hg.vanishesOnRectangle (subset_refl _), smul_zero, zero_add, ← RectangleIntegral']
  exact rectangleIntegral'_poles hzw1 hzw2 S A hS
end Gallagher
end
section
open Complex Set Topology Filter MeromorphicOn
namespace Gallagher
theorem exists_zero_finset_of_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ}
    (hz₀ : f z₀ ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ Z : Finset ℂ, ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ρ ∈ K := by
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hAK : AnalyticOnNhd ℂ f K := hA.mono (subset_univ _)
  have hfin : ∀ ρ, analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ
    refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ z₀)
      (mem_univ ρ) ?_
    rw [(analyticOrderAt_eq_zero (f := f)).mpr (Or.inr hz₀)]
    exact ENat.zero_ne_top
  have hsupp := (divisor f K).finiteSupport hK
  have hsub : {ρ | f ρ = 0 ∧ ρ ∈ K} ⊆ (divisor f K).support := by
    intro ρ ⟨h0, hρ⟩
    rw [Function.mem_support, divisor_eq_order hAK hρ (hfin ρ)]
    have hpos : analyticOrderAt f ρ ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨hA ρ (mem_univ _), h0⟩
    have : analyticOrderNatAt f ρ ≠ 0 := by
      intro h
      apply hpos
      rw [← Nat.cast_analyticOrderNatAt (hfin ρ), h, Nat.cast_zero]
    exact_mod_cast this
  refine ⟨(hsupp.subset hsub).toFinset, fun ρ => ?_⟩
  rw [Set.Finite.mem_toFinset]; rfl
lemma interior_of_not_border {z w p : ℂ} (hzw1 : z.re ≤ w.re) (hzw2 : z.im ≤ w.im)
    (hp : p ∈ z.Rectangle w) (hb : p ∉ RectangleBorder z w) : z.Rectangle w ∈ 𝓝 p := by
  rw [rectangle_mem_nhds_iff, uIoo_of_le hzw1, uIoo_of_le hzw2]
  rw [mem_Rect hzw1 hzw2] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [Complex.mem_reProdIm]
  have hne : ∀ P : Prop, (P → p ∈ RectangleBorder z w) → ¬ P := fun P h hP => hb (h hP)
  refine ⟨⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩, ⟨lt_of_le_of_ne h3 ?_, lt_of_le_of_ne h4 ?_⟩⟩
  · intro h; apply hb; left; left; right
    rw [Complex.mem_reProdIm]
    refine ⟨h.symm, ?_⟩
    rw [uIcc_of_le hzw2]; exact ⟨h3, h4⟩
  · intro h; apply hb; right
    rw [Complex.mem_reProdIm]
    refine ⟨h, ?_⟩
    rw [uIcc_of_le hzw2]; exact ⟨h3, h4⟩
  · intro h; apply hb; left; left; left
    rw [Complex.mem_reProdIm]
    refine ⟨?_, h.symm⟩
    rw [uIcc_of_le hzw1]; exact ⟨h1, h2⟩
  · intro h; apply hb; left; right
    rw [Complex.mem_reProdIm]
    refine ⟨?_, h⟩
    rw [uIcc_of_le hzw1]; exact ⟨h1, h2⟩
noncomputable def phiY (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ s / s
lemma phiY_differentiableOn {y : ℝ} (hy : 0 < y) : DifferentiableOn ℂ (phiY y) {s : ℂ | 0 < s.re} :=
  BombieriVinogradov.SiegelWalfisz.holomorphicOn_perronKernelIntegrand hy
lemma isOpen_re_pos : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
lemma dslope_phiY_differentiableOn {y : ℝ} (hy : 0 < y) {p : ℂ} (hp : 0 < p.re) :
    DifferentiableOn ℂ (dslope (phiY y) p) {s : ℂ | 0 < s.re} :=
  (Complex.differentiableOn_dslope (isOpen_re_pos.mem_nhds hp)).mpr (phiY_differentiableOn hy)
theorem rect_residue_formula {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    {y : ℝ} (hy : 0 < y) {σ₁ c T' : ℝ} (hσ₁ : 0 < σ₁) (hσc : σ₁ < 1) (hc : 1 < c) (hT' : 0 < T')
    (hborder : ∀ s ∈ RectangleBorder ((σ₁ : ℂ) - T' * I) ((c : ℂ) + T' * I), Lent χ s ≠ 0) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ ρ ∈ ((σ₁ : ℂ) - T' * I).Rectangle ((c : ℂ) + T' * I)) ∧
      RectangleIntegral' (fun s => logDeriv χ.LFunction s * (-((y : ℂ) ^ s / s)))
          ((σ₁ : ℂ) - T' * I) ((c : ℂ) + T' * I) =
        (if r = 1 then (y : ℂ) else 0) -
          ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((y : ℂ) ^ ρ / ρ) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  set z : ℂ := (σ₁ : ℂ) - T' * I with hz
  set w : ℂ := (c : ℂ) + T' * I with hw
  have hzw1 : z.re ≤ w.re := by simp [hz, hw]; linarith
  have hzw2 : z.im ≤ w.im := by simp [hz, hw]; linarith
  have hLd := differentiable_Lent hr χ hχ
  obtain ⟨Z, hZ⟩ := exists_zero_finset_of_compact hLd (Lent_one_ne_zero hr χ hχ)
    (K := z.Rectangle w) (isCompact_uIcc.reProdIm isCompact_uIcc)
  refine ⟨Z, hZ, ?_⟩
  have hRect : ∀ s ∈ z.Rectangle w, σ₁ ≤ s.re ∧ s.re ≤ c ∧ -T' ≤ s.im ∧ s.im ≤ T' := by
    intro s hs
    rw [mem_Rect hzw1 hzw2] at hs
    simp only [hz, hw, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_re, Complex.sub_im, Complex.mul_im,
      Complex.add_im] at hs
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hreZ : ∀ ρ ∈ Z, 0 < ρ.re := fun ρ hρ => by
    have := (hRect ρ ((hZ ρ).mp hρ).2).1; linarith
  have hfinZ : ∀ ρ ∈ Z, analyticOrderAt (Lent χ) ρ = (analyticOrderNatAt (Lent χ) ρ : ℕ∞) := by
    intro ρ _
    refine (Nat.cast_analyticOrderNatAt ?_).symm
    have hAu : AnalyticOnNhd ℂ (Lent χ) univ := fun z _ => hLd.analyticAt z
    refine hAu.analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ 1) (mem_univ ρ) ?_
    rw [(analyticOrderAt_eq_zero (f := Lent χ)).mpr (Or.inr (Lent_one_ne_zero hr χ hχ))]
    exact ENat.zero_ne_top
  obtain ⟨G, hG, hG0, hGeq⟩ := remove_zeros (U := univ) (fun z _ => hLd.analyticAt z)
    (analyticOrderNatAt (Lent χ)) Z (fun _ _ => mem_univ _) hfinZ
  have hGne : ∀ s ∈ z.Rectangle w, G s ≠ 0 := by
    intro s hs
    by_cases hsZ : s ∈ Z
    · exact hG0 s hsZ
    · intro h0
      apply hsZ
      rw [hZ]
      exact ⟨by rw [hGeq s, h0, mul_zero], hs⟩
  have h1notZ : (1 : ℂ) ∉ Z := fun h => Lent_one_ne_zero hr χ hχ ((hZ 1).mp h).1
  set S : Finset ℂ := if r = 1 then insert 1 Z else Z with hS
  set A : ℂ → ℂ := fun p => if p = 1 then (y : ℂ) else
    -((analyticOrderNatAt (Lent χ) p : ℂ) * phiY y p) with hA
  set g : ℂ → ℂ := fun s => -(∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * dslope (phiY y) ρ s) -
    deriv G s / G s * phiY y s + (if r = 1 then dslope (phiY y) 1 s else 0) with hg
  have hRre : ∀ s ∈ z.Rectangle w, 0 < s.re := fun s hs => by
    have := (hRect s hs).1; linarith
  have hsub : z.Rectangle w ⊆ {s : ℂ | 0 < s.re} := fun s hs => hRre s hs
  have h1int : z.Rectangle w ∈ 𝓝 (1 : ℂ) := by
    rw [rectangle_mem_nhds_iff, uIoo_of_le hzw1, uIoo_of_le hzw2, Complex.mem_reProdIm]
    simp only [hz, hw, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_re, Complex.sub_im, Complex.mul_im,
      Complex.add_im, Complex.one_re, Complex.one_im, mem_Ioo]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hZint : ∀ ρ ∈ Z, z.Rectangle w ∈ 𝓝 ρ := by
    intro ρ hρ
    obtain ⟨h0, hmem⟩ := (hZ ρ).mp hρ
    exact interior_of_not_border hzw1 hzw2 hmem (fun hb => hborder ρ hb h0)
  have hSint : ∀ p ∈ S, z.Rectangle w ∈ 𝓝 p := by
    intro p hp
    simp only [hS] at hp
    split_ifs at hp
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h1int
      · exact hZint p hp
    · exact hZint p hp
  have hGd : Differentiable ℂ G := fun s => (hG s (mem_univ s)).differentiableAt
  have hdG : Differentiable ℂ (deriv G) := fun s => ((hG s (mem_univ s)).deriv).differentiableAt
  have hgh : HolomorphicOn g (z.Rectangle w) := by
    have h1 : DifferentiableOn ℂ (fun s => ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) *
        dslope (phiY y) ρ s) (z.Rectangle w) := by
      apply DifferentiableOn.fun_sum
      intro ρ hρ
      exact ((dslope_phiY_differentiableOn hy (hreZ ρ hρ)).mono hsub).const_mul _
    have h2 : DifferentiableOn ℂ (fun s => deriv G s / G s * phiY y s) (z.Rectangle w) :=
      ((hdG.differentiableOn.div hGd.differentiableOn hGne).mul
        ((phiY_differentiableOn hy).mono hsub))
    have h3 : DifferentiableOn ℂ (fun s => if r = 1 then dslope (phiY y) 1 s else 0) (z.Rectangle w) := by
      split_ifs
      · exact (dslope_phiY_differentiableOn hy (by simp)).mono hsub
      · exact differentiableOn_const _
    exact (h1.neg.sub h2).add h3
  have heq : Set.EqOn (fun s => logDeriv χ.LFunction s * (-((y : ℂ) ^ s / s)))
      (fun s => g s + ∑ p ∈ S, A p / (s - p)) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ z.Rectangle w := rectangleBorder_subset_rectangle z w hs
    have hLs : Lent χ s ≠ 0 := hborder s hs
    have hs1 : s ≠ 1 := fun h => (not_mem_border_of_interior h1int) (h ▸ hs)
    have hsZ : ∀ ρ ∈ Z, s - ρ ≠ 0 := by
      intro ρ hρ h
      apply hLs
      rw [sub_eq_zero.mp h]
      exact ((hZ ρ).mp hρ).1
    have hLf : Lfun χ s ≠ 0 := by rwa [Ne, ← Lent_zero_iff χ hs1]
    have hGs : G s ≠ 0 := hGne s hsR
    have hPs : (∏ ρ ∈ Z, (s - ρ) ^ (analyticOrderNatAt (Lent χ) ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hsZ ρ hρ)
    have hLentEq : Lent χ = fun u => (∏ ρ ∈ Z, (u - ρ) ^ (analyticOrderNatAt (Lent χ) ρ)) * G u :=
      funext hGeq
    have hlogLent : deriv (Lent χ) s / Lent χ s =
        (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ)) + deriv G s / G s := by
      have h1 : deriv (Lent χ) s / Lent χ s = logDeriv (fun u =>
          (∏ ρ ∈ Z, (u - ρ) ^ (analyticOrderNatAt (Lent χ) ρ)) * G u) s := by
        rw [← hLentEq]; rfl
      rw [h1, logDeriv_mul s hPs hGs (by fun_prop) (hGd s)]
      congr 1
      have hprod := logDeriv_prod (s := Z) (x := s)
        (f := fun ρ (u : ℂ) => (u - ρ) ^ (analyticOrderNatAt (Lent χ) ρ))
        (fun ρ hρ => pow_ne_zero _ (hsZ ρ hρ)) (fun ρ _ => by fun_prop)
      rw [hprod]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hp := logDeriv_fun_pow (f := fun u : ℂ => u - ρ) (x := s) (by fun_prop)
        (analyticOrderNatAt (Lent χ) ρ)
      rw [hp, logDeriv_apply]
      simp only [deriv_sub_const, deriv_id'']
      field_simp
    have hlogL : logDeriv χ.LFunction s =
        (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ)) + deriv G s / G s -
          (if r = 1 then 1 / (s - 1) else 0) := by
      rw [logDeriv_apply, ← Lfun_eq, ← hlogLent, logDeriv_Lent hr χ hs1 hLf]
      ring
    have hdsl : ∀ p : ℂ, s ≠ p → dslope (phiY y) p s = (phiY y s - phiY y p) / (s - p) := by
      intro p hp
      rw [dslope_of_ne _ hp, slope_def_field]
    have hphi : (y : ℂ) ^ s / s = phiY y s := rfl
    simp only [hg, hA, hS]
    rw [hlogL, hphi]
    have hZsum : ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * dslope (phiY y) ρ s =
        ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((phiY y s - phiY y ρ) / (s - ρ)) :=
      Finset.sum_congr rfl fun ρ hρ => by
        rw [hdsl ρ (fun h => hsZ ρ hρ (sub_eq_zero.mpr h))]
    have hZA : ∑ p ∈ Z, (if p = 1 then (y : ℂ) else
        -((analyticOrderNatAt (Lent χ) p : ℂ) * phiY y p)) / (s - p) =
        ∑ p ∈ Z, -((analyticOrderNatAt (Lent χ) p : ℂ) * phiY y p) / (s - p) :=
      Finset.sum_congr rfl fun p hp => by rw [if_neg (fun h => h1notZ (by rw [← h]; exact hp))]
    have hcomb : ∀ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ) * phiY y s =
        (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((phiY y s - phiY y ρ) / (s - ρ)) +
          (analyticOrderNatAt (Lent χ) ρ : ℂ) * phiY y ρ / (s - ρ) := by
      intro ρ hρ
      have := hsZ ρ hρ
      field_simp
      ring
    have hsumcomb : (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (s - ρ)) * phiY y s =
        ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((phiY y s - phiY y ρ) / (s - ρ)) +
          ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * phiY y ρ / (s - ρ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hcomb
    have hneg : ∑ p ∈ Z, -((analyticOrderNatAt (Lent χ) p : ℂ) * phiY y p) / (s - p) =
        -∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * phiY y ρ / (s - ρ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hphi1 : phiY y 1 = (y : ℂ) := by simp [phiY]
    split_ifs with hr1
    · rw [Finset.sum_insert h1notZ, if_pos rfl, hZA, hneg, hZsum, hdsl 1 hs1, hphi1]
      linear_combination (-1 : ℂ) * hsumcomb
    · rw [hZA, hneg, hZsum]
      linear_combination (-1 : ℂ) * hsumcomb
  rw [rectangle_residues hzw1 hzw2 S A hSint hgh heq]
  have hZA2 : ∑ p ∈ Z, A p = -∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((y : ℂ) ^ ρ / ρ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [hA]
    rw [if_neg (fun h => h1notZ (by rw [← h]; exact hp))]
    rfl
  simp only [hS]
  split_ifs with hr1
  · rw [Finset.sum_insert h1notZ, hZA2]
    simp only [hA, if_pos rfl]
    ring
  · rw [hZA2]; ring
end Gallagher
end
section
open Complex Set Topology Filter
namespace Gallagher
theorem exists_far_point (B : Finset ℝ) (u ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ v, u ≤ v ∧ v ≤ u + ℓ ∧ ∀ b ∈ B, ℓ / (2 * (B.card + 1)) ≤ |v - b| := by
  set N := B.card with hN
  set δ : ℝ := ℓ / (2 * (N + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set v : ℕ → ℝ := fun j => u + j * (2 * δ) with hv
  have h2δ : (N + 1 : ℝ) * (2 * δ) = ℓ := by rw [hδ]; field_simp
  by_contra hcon
  push Not at hcon
  have hblock : ∀ j ∈ Finset.range (N + 2), ∃ b ∈ B, |v j - b| < δ := by
    intro j hj
    have hj' : (j : ℝ) ≤ N + 1 := by
      have := Finset.mem_range.mp hj
      exact_mod_cast (show j ≤ N + 1 by omega)
    have hj0 : (0 : ℝ) ≤ j * (2 * δ) := by positivity
    obtain ⟨b, hb, hlt⟩ := hcon (v j) (by simp only [hv]; linarith)
      (by simp only [hv]; nlinarith)
    exact ⟨b, hb, hlt⟩
  choose! f hfB hf using hblock
  obtain ⟨j, hj, j', hj', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 2)) (t := B) (by rw [Finset.card_range]; omega) (fun a ha => hfB a ha)
  have h1 := hf j hj
  have h2 := hf j' hj'
  rw [heq] at h1
  have hdist : |v j - v j'| < 2 * δ := by
    calc |v j - v j'| = |(v j - f j') - (v j' - f j')| := by ring_nf
      _ ≤ |v j - f j'| + |v j' - f j'| := abs_sub _ _
      _ < δ + δ := add_lt_add h1 h2
      _ = 2 * δ := by ring
  have hge : 2 * δ ≤ |v j - v j'| := by
    simp only [hv]
    have : u + j * (2 * δ) - (u + j' * (2 * δ)) = ((j : ℝ) - j') * (2 * δ) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ)]
    have hjj : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - j'| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast this
    nlinarith
  linarith
lemma one_le_order_of_zero {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : Lent χ ρ = 0) : 1 ≤ analyticOrderNatAt (Lent χ) ρ := by
  have hLd := differentiable_Lent hr χ hχ
  have hAu : AnalyticOnNhd ℂ (Lent χ) univ := fun z _ => hLd.analyticAt z
  have hfin : analyticOrderAt (Lent χ) ρ ≠ ⊤ := by
    refine hAu.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1)
      (mem_univ ρ) ?_
    rw [(analyticOrderAt_eq_zero (f := Lent χ)).mpr (Or.inr (Lent_one_ne_zero hr χ hχ))]
    exact ENat.zero_ne_top
  have hpos : analyticOrderAt (Lent χ) ρ ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨hLd.analyticAt ρ, h0⟩
  by_contra hlt
  push Not at hlt
  apply hpos
  rw [← Nat.cast_analyticOrderNatAt hfin, show analyticOrderNatAt (Lent χ) ρ = 0 by omega,
    Nat.cast_zero]
lemma Mland_mono {K : ℝ} (hK : 0 ≤ K) (r : ℕ) {t t' : ℝ} (h : |t| ≤ |t'|) :
    Mland K r t ≤ Mland K r t' := by
  unfold Mland
  have h1 : 0 ≤ |t| + 5 := by positivity
  have h2 : (|t| + 5) ^ 2 ≤ (|t'| + 5) ^ 2 := pow_le_pow_left₀ h1 (by linarith) 2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
def LandauProp (K : ℝ) : Prop :=
  ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ ‖ρ - (23 / 20 + I * t)‖ ≤ R / 2) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) ≤ Real.log (Mland K r t) / Real.log 2) ∧
      ∀ z : ℂ, ‖z - (23 / 20 + I * t)‖ ≤ R / 4 → Lent χ z ≠ 0 →
        ‖deriv (Lent χ) z / Lent χ z - ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ ≤
          55 * (Real.log (Mland K r t) + 1)
theorem exists_landauProp : ∃ K : ℝ, 1 ≤ K ∧ LandauProp K := Lent_landau
theorem zero_box_card {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (hr : 1 ≤ r) (hχ : χ.IsPrimitive) {t₁ t₂ T : ℝ} (ht : t₁ ≤ t₂)
    (hT₁ : |t₁| ≤ T) (hT₂ : |t₂| ≤ T) (W : Finset ℂ)
    (hW : ∀ ρ ∈ W, Lent χ ρ = 0 ∧ 4 / 5 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ t₁ ≤ ρ.im ∧ ρ.im ≤ t₂) :
    (W.card : ℝ) ≤ (2 * (t₂ - t₁) + 2) * (Real.log (Mland K r (T + 1)) / Real.log 2) := by
  choose Rf hR1 hR2 Zf hZ hcount _ using hland r χ hr hχ
  set Kn : ℕ := ⌈2 * (t₂ - t₁)⌉₊ with hKn
  set tk : ℕ → ℝ := fun k => t₁ + k / 2 with htk
  have hsub : W ⊆ (Finset.range (Kn + 1)).biUnion (fun k => Zf (tk k)) := by
    intro ρ hρ
    obtain ⟨h0, hre1, hre2, him1, him2⟩ := hW ρ hρ
    set k : ℕ := ⌊2 * (ρ.im - t₁) + 1 / 2⌋₊ with hk
    have hx0 : 0 ≤ 2 * (ρ.im - t₁) + 1 / 2 := by linarith
    have hk1 : (k : ℝ) ≤ 2 * (ρ.im - t₁) + 1 / 2 := Nat.floor_le hx0
    have hk2 : 2 * (ρ.im - t₁) + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hc : 2 * (t₂ - t₁) ≤ (Kn : ℝ) := Nat.le_ceil _
      have : (k : ℝ) < Kn + 1 := by linarith
      exact_mod_cast this
    · rw [hZ]
      refine ⟨h0, ?_⟩
      have hd : ‖ρ - (23 / 20 + I * (tk k : ℝ))‖ ^ 2 ≤ (7 / 16) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
        have e1 : (23 / 20 : ℂ).re = 23 / 20 := by norm_num
        have e2 : (23 / 20 : ℂ).im = 0 := by norm_num
        rw [e1, e2]
        simp only [htk]
        have ha : |ρ.im - (t₁ + k / 2)| ≤ 1 / 4 := by
          rw [abs_le]; constructor <;> linarith
        have hb : |ρ.re - 23 / 20| ≤ 7 / 20 := by
          rw [abs_le]; constructor <;> linarith
        have ha2 := sq_abs (ρ.im - (t₁ + k / 2))
        have hb2 := sq_abs (ρ.re - 23 / 20)
        nlinarith [abs_nonneg (ρ.im - (t₁ + k / 2)), abs_nonneg (ρ.re - 23 / 20)]
      have hR := hR1 (tk k)
      have h716 : 7 / 16 ≤ Rf (tk k) / 2 := by linarith
      have := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 16)).mp hd
      linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMk : ∀ k ∈ Finset.range (Kn + 1), ((Zf (tk k)).card : ℝ) ≤
      Real.log (Mland K r (T + 1)) / Real.log 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ Kn := by have := Finset.mem_range.mp hk; exact_mod_cast (show k ≤ Kn by omega)
    have hc : (Kn : ℝ) < 2 * (t₂ - t₁) + 1 := Nat.ceil_lt_add_one (by linarith)
    have htkT : |tk k| ≤ |T + 1| := by
      have hT0 : 0 ≤ T := le_trans (abs_nonneg _) hT₁
      rw [abs_of_nonneg (by linarith : 0 ≤ T + 1), abs_le]
      simp only [htk]
      rw [abs_le] at hT₁ hT₂
      constructor
      · have : (0 : ℝ) ≤ k / 2 := by positivity
        linarith
      · linarith
    have h1 : ((Zf (tk k)).card : ℝ) ≤ ∑ ρ ∈ Zf (tk k), (analyticOrderNatAt (Lent χ) ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro ρ hρ
      exact_mod_cast one_le_order_of_zero hr χ hχ ((hZ (tk k) ρ).mp hρ).1
    have h2 := hcount (tk k)
    have hMp : 0 < Mland K r (tk k) := lt_of_lt_of_le one_pos (one_le_Mland hK hr _)
    have h3 : Real.log (Mland K r (tk k)) ≤ Real.log (Mland K r (T + 1)) :=
      Real.log_le_log hMp (Mland_mono (by linarith) r htkT)
    have h4 : Real.log (Mland K r (tk k)) / Real.log 2 ≤ Real.log (Mland K r (T + 1)) / Real.log 2 :=
      div_le_div_of_nonneg_right h3 hlog2.le
    linarith
  calc (W.card : ℝ) ≤ ((Finset.range (Kn + 1)).biUnion (fun k => Zf (tk k))).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (Kn + 1), ((Zf (tk k)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (Kn + 1), Real.log (Mland K r (T + 1)) / Real.log 2 :=
        Finset.sum_le_sum hMk
    _ = (Kn + 1) * (Real.log (Mland K r (T + 1)) / Real.log 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * (t₂ - t₁) + 2) * (Real.log (Mland K r (T + 1)) / Real.log 2) := by
        have hc : (Kn : ℝ) < 2 * (t₂ - t₁) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hl : 0 ≤ Real.log (Mland K r (T + 1)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (one_le_Mland hK hr _)) hlog2.le
        exact mul_le_mul_of_nonneg_right (by linarith) hl
end Gallagher
end
section
open Complex Set Topology Filter
namespace Gallagher
theorem logDeriv_bound_near {K : ℝ}
    (hland : LandauProp K)
    {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (t : ℝ) {z : ℂ}
    (hzt : |z.re - 23 / 20| ≤ 7 / 32) (hzim : z.im = t) (hzre : 97 / 100 ≤ z.re) {δ : ℝ}
    (hδ : 0 < δ)
    (hfar : ∀ ρ : ℂ, Lent χ ρ = 0 → 4 / 5 ≤ ρ.re → |ρ.im - t| ≤ 1 / 2 → δ ≤ ‖z - ρ‖) :
    Lent χ z ≠ 0 ∧ ‖deriv (Lent χ) z / Lent χ z‖ ≤
      (Real.log (Mland K r t) / Real.log 2) * (1 / δ + 6) + 55 * (Real.log (Mland K r t) + 1) := by
  obtain ⟨R, hR1, hR2, Z, hZ, hcount, hlog⟩ := hland r χ hr hχ t
  have hzd : ‖z - (23 / 20 + I * t)‖ ≤ R / 4 := by
    have e : z - (23 / 20 + I * t) = ((z.re - 23 / 20 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzim]
    rw [e, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hZfar : ∀ ρ ∈ Z, min δ (17 / 100) ≤ ‖z - ρ‖ := by
    intro ρ hρ
    obtain ⟨h0, hd⟩ := (hZ ρ).mp hρ
    have him : |ρ.im - t| ≤ 1 / 2 := by
      have := Complex.abs_im_le_norm (ρ - (23 / 20 + I * t))
      simp at this
      linarith
    by_cases hre : 4 / 5 ≤ ρ.re
    · exact (min_le_left _ _).trans (hfar ρ h0 hre him)
    · push Not at hre
      have := Complex.abs_re_le_norm (z - ρ)
      rw [Complex.sub_re] at this
      have h2 : 17 / 100 ≤ z.re - ρ.re := by linarith
      exact (min_le_right _ _).trans (h2.trans ((le_abs_self _).trans this))
  have hmin : 0 < min δ (17 / 100) := lt_min hδ (by norm_num)
  have hzne : Lent χ z ≠ 0 := by
    intro h0
    have hzZ : z ∈ Z := (hZ z).mpr ⟨h0, by linarith⟩
    have := hZfar z hzZ
    rw [sub_self, norm_zero] at this
    linarith
  refine ⟨hzne, ?_⟩
  have hE := hlog z hzd hzne
  have hsum : ‖∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ ≤
      (Real.log (Mland K r t) / Real.log 2) * (1 / δ + 6) := by
    have hinv : 1 / min δ (17 / 100) ≤ 1 / δ + 6 := by
      rcases le_total δ (17 / 100) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]
        have : 0 ≤ 1 / δ := by positivity
        have h17 : (1 : ℝ) / (17 / 100) ≤ 6 := by norm_num
        linarith
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / δ + 6) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have hρf := hZfar ρ hρ
          have hpos : 0 < ‖z - ρ‖ := lt_of_lt_of_le hmin hρf
          rw [div_le_iff₀ hpos]
          have h1 : 1 ≤ (1 / δ + 6) * ‖z - ρ‖ := by
            have h2 : 1 ≤ (1 / min δ (17 / 100)) * ‖z - ρ‖ := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀ hmin]; linarith
            nlinarith [hinv]
          have hm : (0 : ℝ) ≤ analyticOrderNatAt (Lent χ) ρ := Nat.cast_nonneg _
          nlinarith
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ)) * (1 / δ + 6) := by
          rw [Finset.sum_mul]
      _ ≤ (Real.log (Mland K r t) / Real.log 2) * (1 / δ + 6) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
  calc ‖deriv (Lent χ) z / Lent χ z‖
      = ‖(deriv (Lent χ) z / Lent χ z - ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)) +
          ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ := by ring_nf
    _ ≤ ‖deriv (Lent χ) z / Lent χ z - ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ +
          ‖∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ := norm_add_le _ _
    _ ≤ _ := by linarith
end Gallagher
end
section
open Complex Set Topology Filter
namespace Gallagher
lemma zero_re_le_one {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : Lent χ ρ = 0) : ρ.re ≤ 1 := by
  have : NeZero r := ⟨by omega⟩
  have h1 : ρ ≠ 1 := fun h => Lent_one_ne_zero hr χ hχ (h ▸ h0)
  exact (re_lt_one_of_zero χ ((Lent_zero_iff χ h1).mp h0) h1).le
lemma isCompact_box (a b c d : ℝ) : IsCompact (Icc a b ×ℂ Icc c d) :=
  isCompact_Icc.reProdIm isCompact_Icc
theorem choose_lines {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ} (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' σ₁ δh δv : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ 97 / 100 ≤ σ₁ ∧ σ₁ ≤ 98 / 100 ∧ 0 < δh ∧ 0 < δv ∧
      1 / δh ≤ 2 * (16 * (Real.log (Mland K r (T + 3)) / Real.log 2) + 1) ∧
      1 / δv ≤ 200 * ((4 * T + 10) * (Real.log (Mland K r (T + 3)) / Real.log 2) + 1) ∧
      (∀ ρ : ℂ, Lent χ ρ = 0 → 4 / 5 ≤ ρ.re → |ρ.im - T'| ≤ 1 / 2 → δh ≤ |ρ.im - T'|) ∧
      (∀ ρ : ℂ, Lent χ ρ = 0 → 4 / 5 ≤ ρ.re → |ρ.im - (-T')| ≤ 1 / 2 → δh ≤ |ρ.im - (-T')|) ∧
      (∀ ρ : ℂ, Lent χ ρ = 0 → 4 / 5 ≤ ρ.re → |ρ.im| ≤ T + 2 → δv ≤ |σ₁ - ρ.re|) := by
  have hLd := differentiable_Lent hr χ hχ
  have h1 := Lent_one_ne_zero hr χ hχ
  set L : ℝ := Real.log (Mland K r (T + 3)) / Real.log 2 with hL
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg (one_le_Mland hK hr _))
    (Real.log_nonneg (by norm_num))
  obtain ⟨Wp, hWp⟩ := exists_zero_finset_of_compact hLd h1 (isCompact_box (4 / 5) 1 (T - 1) (T + 2))
  obtain ⟨Wm, hWm⟩ := exists_zero_finset_of_compact hLd h1 (isCompact_box (4 / 5) 1 (-T - 2) (-T + 1))
  obtain ⟨Wv, hWv⟩ := exists_zero_finset_of_compact hLd h1 (isCompact_box (4 / 5) 1 (-T - 2) (T + 2))
  have hmem : ∀ {W : Finset ℂ} {a b c d : ℝ}, (∀ ρ, ρ ∈ W ↔ Lent χ ρ = 0 ∧ ρ ∈ Icc a b ×ℂ Icc c d) →
      ∀ ρ ∈ W, Lent χ ρ = 0 ∧ a ≤ ρ.re ∧ ρ.re ≤ b ∧ c ≤ ρ.im ∧ ρ.im ≤ d := by
    intro W a b c d hW ρ hρ
    obtain ⟨h0, hbox⟩ := (hW ρ).mp hρ
    rw [Complex.mem_reProdIm] at hbox
    exact ⟨h0, hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2⟩
  have hT0 : 0 ≤ T := by linarith
  have cp := zero_box_card hK hland χ hr hχ (t₁ := T - 1) (t₂ := T + 2) (T := T + 2) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) Wp (hmem hWp)
  have cm := zero_box_card hK hland χ hr hχ (t₁ := -T - 2) (t₂ := -T + 1) (T := T + 2) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) Wm (hmem hWm)
  have cv := zero_box_card hK hland χ hr hχ (t₁ := -T - 2) (t₂ := T + 2) (T := T + 2) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) Wv (hmem hWv)
  rw [show T + 2 + 1 = T + 3 by ring] at cp cm cv
  set Bh : Finset ℝ := Wp.image Complex.im ∪ Wm.image (fun ρ => -ρ.im) with hBh
  set Bv : Finset ℝ := Wv.image Complex.re with hBv
  have hcardh : (Bh.card : ℝ) ≤ 16 * L := by
    have h1' : Bh.card ≤ Wp.card + Wm.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have : (Bh.card : ℝ) ≤ Wp.card + Wm.card := by exact_mod_cast h1'
    rw [← hL] at cp cm
    linarith
  have hcardv : (Bv.card : ℝ) ≤ (4 * T + 10) * L := by
    have : (Bv.card : ℝ) ≤ Wv.card := by exact_mod_cast Finset.card_image_le
    rw [← hL] at cv
    linarith
  obtain ⟨T', hT'1, hT'2, hfarh⟩ := exists_far_point Bh T 1 one_pos
  obtain ⟨σ₁, hσ1, hσ2, hfarv⟩ := exists_far_point Bv (97 / 100) (1 / 100) (by norm_num)
  refine ⟨T', σ₁, 1 / (2 * (Bh.card + 1)), 1 / 100 / (2 * (Bv.card + 1)), hT'1, by linarith,
    hσ1, by linarith, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div_one_div]; linarith
  · rw [one_div_div]
    have : (2 * ((Bv.card : ℝ) + 1)) / (1 / 100) = 200 * (Bv.card + 1) := by field_simp; ring
    rw [this]; linarith
  · intro ρ h0 hre him
    have hρ : ρ ∈ Wp := by
      rw [hWp, Complex.mem_reProdIm]
      refine ⟨h0, ⟨hre, zero_re_le_one hr χ hχ h0⟩, ?_, ?_⟩ <;> (rw [abs_le] at him; linarith [him.1, him.2])
    have hb : ρ.im ∈ Bh := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ)
    have := hfarh _ hb
    rw [abs_sub_comm]; exact this
  · intro ρ h0 hre him
    have hρ : ρ ∈ Wm := by
      rw [hWm, Complex.mem_reProdIm]
      refine ⟨h0, ⟨hre, zero_re_le_one hr χ hχ h0⟩, ?_, ?_⟩ <;> (rw [abs_le] at him; linarith [him.1, him.2])
    have hb : -ρ.im ∈ Bh := Finset.mem_union_right _ (Finset.mem_image_of_mem (fun ρ => -ρ.im) hρ)
    have := hfarh _ hb
    have e : |ρ.im - -T'| = |T' - -ρ.im| := by
      rw [show ρ.im - -T' = T' - -ρ.im by ring]
    rw [e]; exact this
  · intro ρ h0 hre him
    have hρ : ρ ∈ Wv := by
      rw [hWv, Complex.mem_reProdIm]
      refine ⟨h0, ⟨hre, zero_re_le_one hr χ hχ h0⟩, ?_, ?_⟩ <;> (rw [abs_le] at him; linarith [him.1, him.2])
    have hb : ρ.re ∈ Bv := Finset.mem_image_of_mem _ hρ
    exact hfarv _ hb
end Gallagher
end
section
open Complex Set Topology Filter
namespace Gallagher
noncomputable def Bh (K : ℝ) (r : ℕ) (T : ℝ) : ℝ :=
  Real.log (Mland K r (T + 3)) / Real.log 2 *
      (2 * (16 * (Real.log (Mland K r (T + 3)) / Real.log 2) + 1) + 6) +
    55 * (Real.log (Mland K r (T + 3)) + 1) + 1
noncomputable def Bv (K : ℝ) (r : ℕ) (T : ℝ) : ℝ :=
  Real.log (Mland K r (T + 3)) / Real.log 2 *
      (200 * ((4 * T + 10) * (Real.log (Mland K r (T + 3)) / Real.log 2) + 1) + 6) +
    55 * (Real.log (Mland K r (T + 3)) + 1) + 50
lemma logDeriv_L_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {s : ℂ} (hs1 : s ≠ 1)
    (hL : Lent χ s ≠ 0) {B P : ℝ} (hB : ‖deriv (Lent χ) s / Lent χ s‖ ≤ B)
    (hP : r = 1 → ‖1 / (s - 1)‖ ≤ P) (hP0 : 0 ≤ P) :
    ‖logDeriv χ.LFunction s‖ ≤ B + P := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hLf : Lfun χ s ≠ 0 := by rwa [Ne, ← Lent_zero_iff χ hs1]
  have h := logDeriv_Lent hr χ hs1 hLf
  rw [logDeriv_apply, ← Lfun_eq]
  have e : deriv (Lfun χ) s / Lfun χ s = deriv (Lent χ) s / Lent χ s - (if r = 1 then 1 / (s - 1) else 0) := by
    rw [h]; ring
  rw [e]
  calc ‖deriv (Lent χ) s / Lent χ s - (if r = 1 then 1 / (s - 1) else 0)‖
      ≤ ‖deriv (Lent χ) s / Lent χ s‖ + ‖(if r = 1 then 1 / (s - 1) else 0)‖ := norm_sub_le _ _
    _ ≤ B + P := by
        apply add_le_add hB
        split_ifs with h1
        · exact hP h1
        · simpa using hP0
lemma Mland_le_T3 {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) {t T : ℝ} (hT : 0 ≤ T)
    (ht : |t| ≤ T + 1) : Real.log (Mland K r t) ≤ Real.log (Mland K r (T + 3)) :=
  Real.log_le_log (lt_of_lt_of_le one_pos (one_le_Mland hK hr t))
    (Mland_mono (by linarith) r (by rw [abs_of_nonneg (by linarith : 0 ≤ T + 3)]; linarith))
lemma norm_inv_sub_one_le_im {s : ℂ} (h : 0 < |s.im|) : ‖1 / (s - 1)‖ ≤ 1 / |s.im| := by
  rw [norm_div, norm_one]
  apply one_div_le_one_div_of_le h
  have := Complex.abs_im_le_norm (s - 1)
  simpa using this
lemma norm_inv_sub_one_le_re {s : ℂ} (h : 0 < |s.re - 1|) : ‖1 / (s - 1)‖ ≤ 1 / |s.re - 1| := by
  rw [norm_div, norm_one]
  apply one_div_le_one_div_of_le h
  have := Complex.abs_re_le_norm (s - 1)
  simpa using this
theorem horiz_bound {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {T T' δh t₀ : ℝ} (hT : 2 ≤ T)
    (hT'1 : T ≤ T') (hT'2 : T' ≤ T + 1) (hδ : 0 < δh)
    (hδb : 1 / δh ≤ 2 * (16 * (Real.log (Mland K r (T + 3)) / Real.log 2) + 1))
    (ht₀ : |t₀| = T')
    (hfar : ∀ ρ : ℂ, Lent χ ρ = 0 → 4 / 5 ≤ ρ.re → |ρ.im - t₀| ≤ 1 / 2 → δh ≤ |ρ.im - t₀|)
    {s : ℂ} (hsim : s.im = t₀) (hsre1 : 97 / 100 ≤ s.re) (hsre2 : s.re ≤ 4 / 3) :
    Lent χ s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ Bh K r T := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hzt : |s.re - 23 / 20| ≤ 7 / 32 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨hne, hb⟩ := logDeriv_bound_near hland hr χ hχ t₀ hzt hsim hsre1 hδ
    (fun ρ h0 hre him => by
      have h1 := hfar ρ h0 hre him
      have h2 := Complex.abs_im_le_norm (s - ρ)
      rw [Complex.sub_im, hsim, abs_sub_comm] at h2
      linarith)
  refine ⟨hne, ?_⟩
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hsim; simp at hsim; rw [← hsim] at ht₀; simp at ht₀; linarith
  have hlogM := Mland_le_T3 hK hr (t := t₀) (T := T) (by linarith) (by rw [ht₀]; exact hT'2)
  set L := Real.log (Mland K r (T + 3)) / Real.log 2 with hLdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt : Real.log (Mland K r t₀) / Real.log 2 ≤ L := div_le_div_of_nonneg_right hlogM hlog2.le
  have hLt0 : 0 ≤ Real.log (Mland K r t₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (one_le_Mland hK hr _)) hlog2.le
  have hδ6 : 0 ≤ 1 / δh + 6 := by positivity
  have hbound : ‖deriv (Lent χ) s / Lent χ s‖ ≤
      L * (2 * (16 * L + 1) + 6) + 55 * (Real.log (Mland K r (T + 3)) + 1) := by
    refine hb.trans ?_
    have h1 : Real.log (Mland K r t₀) / Real.log 2 * (1 / δh + 6) ≤ L * (2 * (16 * L + 1) + 6) :=
      mul_le_mul hLt (by linarith) hδ6 (le_trans hLt0 hLt)
    linarith
  have hP : r = 1 → ‖1 / (s - 1)‖ ≤ 1 := fun _ => by
    have hpos : 0 < |s.im| := by rw [hsim, ht₀]; linarith
    refine (norm_inv_sub_one_le_im hpos).trans ?_
    rw [hsim, ht₀, div_le_one (by linarith)]; linarith
  have := logDeriv_L_le χ hs1 hne hbound hP zero_le_one
  unfold Bh
  linarith
theorem left_bound {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {T T' σ₁ δv : ℝ} (hT : 2 ≤ T)
    (hT'2 : T' ≤ T + 1) (hσ1 : 97 / 100 ≤ σ₁) (hσ2 : σ₁ ≤ 98 / 100) (hδ : 0 < δv)
    (hδb : 1 / δv ≤ 200 * ((4 * T + 10) * (Real.log (Mland K r (T + 3)) / Real.log 2) + 1))
    (hfar : ∀ ρ : ℂ, Lent χ ρ = 0 → 4 / 5 ≤ ρ.re → |ρ.im| ≤ T + 2 → δv ≤ |σ₁ - ρ.re|)
    {s : ℂ} (hsre : s.re = σ₁) (hsim : |s.im| ≤ T') :
    Lent χ s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ Bv K r T := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hzt : |s.re - 23 / 20| ≤ 7 / 32 := by rw [hsre, abs_le]; constructor <;> linarith
  obtain ⟨hne, hb⟩ := logDeriv_bound_near hland hr χ hχ s.im hzt rfl (by rw [hsre]; exact hσ1) hδ
    (fun ρ h0 hre him => by
      have hρim : |ρ.im| ≤ T + 2 := by
        rw [abs_le] at him hsim ⊢; constructor <;> linarith [him.1, him.2, hsim.1, hsim.2]
      have h1 := hfar ρ h0 hre hρim
      have h2 := Complex.abs_re_le_norm (s - ρ)
      rw [Complex.sub_re, hsre] at h2
      linarith)
  refine ⟨hne, ?_⟩
  have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; linarith
  have hlogM := Mland_le_T3 hK hr (t := s.im) (T := T) (by linarith) (by linarith)
  set L := Real.log (Mland K r (T + 3)) / Real.log 2 with hLdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt : Real.log (Mland K r s.im) / Real.log 2 ≤ L := div_le_div_of_nonneg_right hlogM hlog2.le
  have hLt0 : 0 ≤ Real.log (Mland K r s.im) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (one_le_Mland hK hr _)) hlog2.le
  have hδ6 : 0 ≤ 1 / δv + 6 := by positivity
  have hbound : ‖deriv (Lent χ) s / Lent χ s‖ ≤
      L * (200 * ((4 * T + 10) * L + 1) + 6) + 55 * (Real.log (Mland K r (T + 3)) + 1) := by
    refine hb.trans ?_
    have h1 : Real.log (Mland K r s.im) / Real.log 2 * (1 / δv + 6) ≤
        L * (200 * ((4 * T + 10) * L + 1) + 6) :=
      mul_le_mul hLt (by linarith) hδ6 (le_trans hLt0 hLt)
    linarith
  have hP : r = 1 → ‖1 / (s - 1)‖ ≤ 50 := fun _ => by
    have hpos : 0 < |s.re - 1| := by rw [hsre, abs_pos]; linarith
    refine (norm_inv_sub_one_le_re hpos).trans ?_
    rw [hsre, abs_of_neg (by linarith), div_le_iff₀ (by linarith)]; linarith
  have := logDeriv_L_le χ hs1 hne hbound hP (by norm_num)
  unfold Bv
  linarith
end Gallagher
end
section
open Complex Set Topology Filter
open BombieriVinogradov.SiegelWalfisz
open scoped Interval
namespace Gallagher
lemma norm_integrand_le {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {y : ℕ} (hy : 1 ≤ y)
    {s : ℂ} (hs : s ≠ 0) {B : ℝ} (hB : ‖logDeriv χ.LFunction s‖ ≤ B) :
    ‖explicitFormulaIntegrand χ y s‖ ≤ B * (y : ℝ) ^ s.re / ‖s‖ := by
  unfold explicitFormulaIntegrand
  rw [norm_mul, norm_neg, norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hB (by positivity)
lemma three_le_log {y : ℕ} (hy : 21 ≤ y) : 3 ≤ Real.log y := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 3
  have h4 : (21 : ℝ) ≤ y := by exact_mod_cast hy
  rw [h1]; nlinarith
lemma perronLine_le {y : ℕ} (hy : 21 ≤ y) : optimizedPerronLine y ≤ 4 / 3 := by
  unfold optimizedPerronLine
  have h := three_le_log hy
  have : 1 / Real.log y ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h
  linarith
lemma perronLine_gt {y : ℕ} (hy : 21 ≤ y) : 1 < optimizedPerronLine y :=
  optimizedPerronLine_gt_one (by omega)
lemma H_bound {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {y : ℕ} (hy : 21 ≤ y)
    {σ₁ T' t₀ B : ℝ} (hσ₁ : 0 < σ₁) (hσc : σ₁ ≤ optimizedPerronLine y) (hT' : 0 < T') (ht₀ : |t₀| = T')
    (hpt : ∀ x : ℝ, σ₁ ≤ x → x ≤ optimizedPerronLine y →
      ‖logDeriv χ.LFunction ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤ B) (hB : 0 ≤ B) :
    ‖HIntegral (explicitFormulaIntegrand χ y) σ₁ (optimizedPerronLine y) t₀‖ ≤
      B * ((y : ℝ) * Real.exp 1) / T' * (optimizedPerronLine y - σ₁) := by
  set c := optimizedPerronLine y with hc
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  unfold HIntegral
  have hle : ∀ x ∈ Ι σ₁ c, ‖explicitFormulaIntegrand χ y ((x : ℂ) + (t₀ : ℂ) * I)‖ ≤
      B * ((y : ℝ) * Real.exp 1) / T' := by
    intro x hx
    rw [Set.uIoc_of_le hσc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hs0 : (x : ℂ) + (t₀ : ℂ) * I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    have h1 := norm_integrand_le χ (by omega : 1 ≤ y) hs0 (hpt x hx1.le hx2)
    refine h1.trans ?_
    have hre : ((x : ℂ) + (t₀ : ℂ) * I).re = x := by simp
    have hnorm : T' ≤ ‖(x : ℂ) + (t₀ : ℂ) * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + (t₀ : ℂ) * I)
      simp at this; rw [ht₀] at this; exact this
    rw [hre]
    have hyx : (y : ℝ) ^ x ≤ (y : ℝ) * Real.exp 1 := by
      rw [← rpow_optimizedPerronLine_eq (by omega : 2 < y), ← hc]
      exact Real.rpow_le_rpow_of_exponent_le hy1 hx2
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hyx hB) hT' hnorm
  have := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [abs_of_nonneg (by linarith)] at this
  exact this
lemma V_bound {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {y : ℕ} (hy : 21 ≤ y)
    {σ₁ T' B : ℝ} (hσ₁ : 0 < σ₁) (hT' : 0 < T')
    (hpt : ∀ t : ℝ, |t| ≤ T' → ‖logDeriv χ.LFunction ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ B) (hB : 0 ≤ B) :
    ‖VIntegral (explicitFormulaIntegrand χ y) σ₁ (-T') T'‖ ≤ B * (y : ℝ) ^ σ₁ / σ₁ * (2 * T') := by
  unfold VIntegral
  rw [norm_smul, Complex.norm_I, one_mul]
  have hle : ∀ t ∈ Ι (-T') T', ‖explicitFormulaIntegrand χ y ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      B * (y : ℝ) ^ σ₁ / σ₁ := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have hs0 : (σ₁ : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    have htT : |t| ≤ T' := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1 := norm_integrand_le χ (by omega : 1 ≤ y) hs0 (hpt t htT)
    refine h1.trans ?_
    have hre : ((σ₁ : ℂ) + (t : ℂ) * I).re = σ₁ := by simp
    have hnorm : σ₁ ≤ ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((σ₁ : ℂ) + (t : ℂ) * I)
      simp at this; rw [abs_of_pos hσ₁] at this; exact this
    rw [hre]
    exact div_le_div_of_nonneg_left (by positivity) hσ₁ hnorm
  have := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [show |T' - -T'| = 2 * T' by rw [abs_of_pos (by linarith)]; ring] at this
  exact this
end Gallagher
end
section
open Complex Set Topology Filter
open BombieriVinogradov.SiegelWalfisz
open scoped Interval
namespace Gallagher
lemma border_cases {z w s : ℂ} (hs : s ∈ RectangleBorder z w) :
    (s.im = z.im ∧ s.re ∈ [[z.re, w.re]]) ∨ (s.re = z.re ∧ s.im ∈ [[z.im, w.im]]) ∨
      (s.im = w.im ∧ s.re ∈ [[z.re, w.re]]) ∨ (s.re = w.re ∧ s.im ∈ [[z.im, w.im]]) := by
  unfold RectangleBorder at hs
  rcases hs with ((h | h) | h) | h <;> rw [Complex.mem_reProdIm] at h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2⟩))
theorem explicit_formula_at {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' σ₁ : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ 97 / 100 ≤ σ₁ ∧ σ₁ ≤ 98 / 100 ∧ ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ σ₁ ≤ ρ.re ∧ |ρ.im| ≤ T') ∧
      ∀ y : ℕ, 21 ≤ y →
        ‖explicitFormulaVerticalIntegral χ y (optimizedPerronLine y) T' -
          ((if r = 1 then (y : ℂ) else 0) -
            ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((y : ℂ) ^ ρ / ρ))‖ ≤
          Bh K r T * y / T' + Bv K r T * T' * (y : ℝ) ^ σ₁ := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  obtain ⟨T', σ₁, δh, δv, hT'1, hT'2, hσ1, hσ2, hδh, hδv, hδhb, hδvb, hfarp, hfarm, hfarv⟩ :=
    choose_lines hK hland hr χ hχ hT
  have hLd := differentiable_Lent hr χ hχ
  obtain ⟨Z, hZ⟩ := exists_zero_finset_of_compact hLd (Lent_one_ne_zero hr χ hχ)
    (isCompact_box σ₁ 1 (-T') T')
  have hZ' : ∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ σ₁ ≤ ρ.re ∧ |ρ.im| ≤ T' := by
    intro ρ
    rw [hZ, Complex.mem_reProdIm, abs_le]
    constructor
    · rintro ⟨h0, ⟨h1, _⟩, h3, h4⟩; exact ⟨h0, h1, h3, h4⟩
    · rintro ⟨h0, h1, h3, h4⟩; exact ⟨h0, ⟨h1, zero_re_le_one hr χ hχ h0⟩, h3, h4⟩
  refine ⟨T', σ₁, hT'1, hT'2, hσ1, hσ2, Z, hZ', fun y hy => ?_⟩
  set c := optimizedPerronLine y with hcdef
  have hc1 : 1 < c := perronLine_gt hy
  have hc2 : c ≤ 4 / 3 := perronLine_le hy
  have hT'0 : 0 < T' := by linarith
  have hBh0 : 0 ≤ Bh K r T := by
    unfold Bh
    have h1 := Real.log_nonneg (one_le_Mland hK hr (T + 3))
    have h2 : 0 ≤ Real.log (Mland K r (T + 3)) / Real.log 2 := div_nonneg h1 (Real.log_nonneg (by norm_num))
    positivity
  have hBv0 : 0 ≤ Bv K r T := by
    unfold Bv
    have h1 := Real.log_nonneg (one_le_Mland hK hr (T + 3))
    have h2 : 0 ≤ Real.log (Mland K r (T + 3)) / Real.log 2 := div_nonneg h1 (Real.log_nonneg (by norm_num))
    have : 0 ≤ T := by linarith
    positivity
  have hp : ∀ x : ℝ, σ₁ ≤ x → x ≤ c →
      Lent χ ((x : ℂ) + (T' : ℂ) * I) ≠ 0 ∧ ‖logDeriv χ.LFunction ((x : ℂ) + (T' : ℂ) * I)‖ ≤ Bh K r T :=
    fun x hx1 hx2 => horiz_bound hK hland χ hχ hT hT'1 hT'2 hδh hδhb (abs_of_pos hT'0) hfarp
      (by simp) (by simp; linarith) (by simp; linarith)
  have hm : ∀ x : ℝ, σ₁ ≤ x → x ≤ c →
      Lent χ ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) ≠ 0 ∧
        ‖logDeriv χ.LFunction ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)‖ ≤ Bh K r T :=
    fun x hx1 hx2 => horiz_bound hK hland χ hχ hT hT'1 hT'2 hδh hδhb
      (by rw [abs_neg, abs_of_pos hT'0]) hfarm (by simp) (by simp; linarith) (by simp; linarith)
  have hv : ∀ t : ℝ, |t| ≤ T' →
      Lent χ ((σ₁ : ℂ) + (t : ℂ) * I) ≠ 0 ∧ ‖logDeriv χ.LFunction ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ Bv K r T :=
    fun t ht => left_bound hK hland χ hχ hT hT'2 hσ1 hσ2 hδv hδvb hfarv (by simp) (by simpa using ht)
  set z : ℂ := (σ₁ : ℂ) - T' * I with hzdef
  set w : ℂ := (c : ℂ) + T' * I with hwdef
  have hzre : z.re = σ₁ := by simp [hzdef]
  have hzim : z.im = -T' := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hwim : w.im = T' := by simp [hwdef]
  have hσc : σ₁ ≤ c := by linarith
  have hborder : ∀ s ∈ RectangleBorder z w, Lent χ s ≠ 0 := by
    intro s hs
    rcases border_cases hs with ⟨him, hre⟩ | ⟨hre, him⟩ | ⟨him, hre⟩ | ⟨hre, him⟩
    · rw [hzim] at him; rw [hzre, hwre, uIcc_of_le hσc] at hre
      have hs' : s = (s.re : ℂ) + ((-T' : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [him]
      rw [hs']; exact (hm s.re hre.1 hre.2).1
    · rw [hzre] at hre; rw [hzim, hwim, uIcc_of_le (by linarith)] at him
      have hs' : s = (σ₁ : ℂ) + (s.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
      rw [hs']; exact (hv s.im (abs_le.mpr ⟨him.1, him.2⟩)).1
    · rw [hwim] at him; rw [hzre, hwre, uIcc_of_le hσc] at hre
      have hs' : s = (s.re : ℂ) + (T' : ℂ) * I := by apply Complex.ext <;> simp [him]
      rw [hs']; exact (hp s.re hre.1 hre.2).1
    · rw [hwre] at hre
      have hs1 : s ≠ 1 := fun h => by rw [h] at hre; simp at hre; linarith
      rw [Ne, Lent_zero_iff χ hs1, Lfun_eq]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) (by linarith)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  obtain ⟨Z', hZ'', hres⟩ := rect_residue_formula χ hχ hy0 (by linarith : 0 < σ₁)
    (by linarith : σ₁ < 1) hc1 hT'0 hborder
  have hZeq : Z' = Z := by
    ext ρ
    rw [hZ'', hZ', mem_Rect (by rw [hzre, hwre]; exact hσc) (by rw [hzim, hwim]; linarith),
      hzre, hwre, hzim, hwim, abs_le]
    constructor
    · rintro ⟨h0, h1, _, h3, h4⟩; exact ⟨h0, h1, h3, h4⟩
    · rintro ⟨h0, h1, h3, h4⟩
      exact ⟨h0, h1, by linarith [zero_re_le_one hr χ hχ h0], h3, h4⟩
  rw [hZeq] at hres
  simp only [Complex.ofReal_natCast] at hres
  have hf : (fun s => logDeriv χ.LFunction s * (-((y : ℂ) ^ s / s))) = explicitFormulaIntegrand χ y :=
    rfl
  rw [hf] at hres
  have hdecomp : explicitFormulaVerticalIntegral χ y c T' -
      RectangleIntegral' (explicitFormulaIntegrand χ y) z w =
      (1 / (2 * Real.pi * I)) • (HIntegral (explicitFormulaIntegrand χ y) σ₁ c T' -
        HIntegral (explicitFormulaIntegrand χ y) σ₁ c (-T') +
          VIntegral (explicitFormulaIntegrand χ y) σ₁ (-T') T') := by
    unfold explicitFormulaVerticalIntegral VIntegral' RectangleIntegral' RectangleIntegral
    rw [hzre, hzim, hwre, hwim, ← smul_sub]
    congr 1
    ring
  rw [← hres, hdecomp, norm_smul]
  have hk : ‖(1 / (2 * Real.pi * I) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    norm_num
  rw [hk]
  have hH1 := H_bound χ hy (by linarith : 0 < σ₁) hσc hT'0 (abs_of_pos hT'0)
    (fun x hx1 hx2 => (hp x hx1 hx2).2) hBh0
  have hH2 := H_bound χ hy (by linarith : 0 < σ₁) hσc hT'0 (t₀ := -T') (by rw [abs_neg, abs_of_pos hT'0])
    (fun x hx1 hx2 => (hm x hx1 hx2).2) hBh0
  have hV := V_bound χ hy (by linarith : 0 < σ₁) hT'0 (fun t ht => (hv t ht).2) hBv0
  have htri : ‖HIntegral (explicitFormulaIntegrand χ y) σ₁ c T' -
      HIntegral (explicitFormulaIntegrand χ y) σ₁ c (-T') +
        VIntegral (explicitFormulaIntegrand χ y) σ₁ (-T') T'‖ ≤
      ‖HIntegral (explicitFormulaIntegrand χ y) σ₁ c T'‖ +
        ‖HIntegral (explicitFormulaIntegrand χ y) σ₁ c (-T')‖ +
          ‖VIntegral (explicitFormulaIntegrand χ y) σ₁ (-T') T'‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hyσ : 0 ≤ (y : ℝ) ^ σ₁ := by positivity
  set A := Bh K r T * ((y : ℝ) * Real.exp 1) / T' * (c - σ₁) with hA
  set Bq := Bv K r T * (y : ℝ) ^ σ₁ / σ₁ * (2 * T') with hBq
  have hA' : A ≤ Real.pi * (Bh K r T * y / T') := by
    have hcs : c - σ₁ ≤ 37 / 100 := by linarith
    have hcs0 : 0 ≤ c - σ₁ := by linarith
    have h1 : 0 ≤ Bh K r T * y / T' := by positivity
    have e : A = (Bh K r T * y / T') * (Real.exp 1 * (c - σ₁)) := by rw [hA]; ring
    rw [e]
    have h2 : Real.exp 1 * (c - σ₁) ≤ Real.pi := by nlinarith [Real.exp_pos 1]
    calc (Bh K r T * y / T') * (Real.exp 1 * (c - σ₁)) ≤ (Bh K r T * y / T') * Real.pi :=
          mul_le_mul_of_nonneg_left h2 h1
      _ = Real.pi * (Bh K r T * y / T') := by ring
  have hBq' : Bq ≤ 2 * Real.pi * (Bv K r T * T' * (y : ℝ) ^ σ₁) := by
    have e : Bq = (Bv K r T * T' * (y : ℝ) ^ σ₁) * (2 / σ₁) := by rw [hBq]; field_simp
    rw [e]
    have h1 : 0 ≤ Bv K r T * T' * (y : ℝ) ^ σ₁ := by positivity
    have h2 : 2 / σ₁ ≤ 2 * Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc (Bv K r T * T' * (y : ℝ) ^ σ₁) * (2 / σ₁) ≤ (Bv K r T * T' * (y : ℝ) ^ σ₁) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left h2 h1
      _ = 2 * Real.pi * (Bv K r T * T' * (y : ℝ) ^ σ₁) := by ring
  have hsum : ‖HIntegral (explicitFormulaIntegrand χ y) σ₁ c T' -
      HIntegral (explicitFormulaIntegrand χ y) σ₁ c (-T') +
        VIntegral (explicitFormulaIntegrand χ y) σ₁ (-T') T'‖ ≤
      2 * Real.pi * (Bh K r T * y / T' + Bv K r T * T' * (y : ℝ) ^ σ₁) := by
    linarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith
end Gallagher
end
section
open Complex Set Topology Filter
open scoped Interval
namespace Gallagher
theorem norm_cpow_sub_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ : ℂ} (hβ0 : 0 < ρ.re)
    (hβ1 : ρ.re ≤ 1) :
    ‖((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ (b - a) ^ ρ.re / ρ.re := by
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hβ0; simp at hβ0
  have hint : (∫ u : ℝ in a..b, (u : ℂ) ^ (ρ - 1)) = ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ := by
    rw [integral_cpow (Or.inl (by simp; linarith))]
    simp
  rw [← hint]
  have hnorm : ∀ u ∈ uIcc a b, ‖(u : ℂ) ^ (ρ - 1)‖ = u ^ (ρ.re - 1) := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
    simp
  calc ‖∫ u : ℝ in a..b, (u : ℂ) ^ (ρ - 1)‖
      ≤ ∫ u : ℝ in a..b, ‖(u : ℂ) ^ (ρ - 1)‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ u : ℝ in a..b, u ^ (ρ.re - 1) := intervalIntegral.integral_congr hnorm
    _ = (b ^ ρ.re - a ^ ρ.re) / ρ.re := by
        rw [integral_rpow (Or.inl (by linarith))]
        simp
    _ ≤ (b - a) ^ ρ.re / ρ.re := by
        apply div_le_div_of_nonneg_right _ hβ0.le
        have h := Real.rpow_add_le_add_rpow (show 0 ≤ a by linarith) (show 0 ≤ b - a by linarith)
          hβ0.le hβ1
        rw [show a + (b - a) = b by ring] at h
        linarith
theorem diff_le_decay {a b H x : ℝ} (hab : 0 ≤ b - a) (hH : b - a ≤ H) (hx : 1 ≤ x)
    (hHx : x ^ (1 / 2 : ℝ) ≤ H) {β : ℝ} (hβ0 : 97 / 100 ≤ β) (hβ1 : β ≤ 1) :
    (b - a) ^ β / β ≤ 100 / 97 * (H * x ^ (-(1 - β) / 2)) := by
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hHx
  have h1 : (b - a) ^ β ≤ H ^ β := Real.rpow_le_rpow hab hH (by linarith)
  have h2 : H ^ β = H * H ^ (β - 1) := by
    rw [Real.rpow_sub hHpos, Real.rpow_one]; field_simp
  have h3 : H ^ (β - 1) ≤ (x ^ (1 / 2 : ℝ)) ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) hHx (by linarith)
  have h4 : (x ^ (1 / 2 : ℝ)) ^ (β - 1) = x ^ (-(1 - β) / 2) := by
    rw [← Real.rpow_mul (by linarith)]; congr 1; ring
  have h5 : (b - a) ^ β ≤ H * x ^ (-(1 - β) / 2) := by
    rw [← h4]
    calc (b - a) ^ β ≤ H ^ β := h1
      _ = H * H ^ (β - 1) := h2
      _ ≤ H * (x ^ (1 / 2 : ℝ)) ^ (β - 1) := mul_le_mul_of_nonneg_left h3 hHpos.le
  have h6 : 0 ≤ H * x ^ (-(1 - β) / 2) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith
end Gallagher
end
section
open Complex Set Topology Filter
open BombieriVinogradov.SiegelWalfisz
namespace Gallagher
noncomputable def aχ {r : ℕ} (χ : DirichletCharacter ℂ r) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod r) - (if r = 1 then 1 else 0)
lemma shortSum_eq_Ico {r : ℕ} (χ : DirichletCharacter ℂ r) (x H m : ℕ) :
    shortSum (aχ χ) x H m = ∑ n ∈ Finset.Ico (max (m + 1 - H) 1) (min (m + 1) x), aχ χ n := by
  unfold shortSum
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨max_le (by omega) h1, lt_min (by omega) h2⟩
  · rintro ⟨h1, h2⟩
    have := le_of_max_le_left h1
    have := le_of_max_le_right h1
    have := lt_of_lt_of_le h2 (min_le_left _ _)
    have := lt_of_lt_of_le h2 (min_le_right _ _)
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
lemma norm_aχ_le {r : ℕ} (χ : DirichletCharacter ℂ r) (n : ℕ) :
    ‖aχ χ n‖ ≤ ArithmeticFunction.vonMangoldt n + 1 := by
  unfold aχ
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h1 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [h1]
  have h2 := χ.norm_le_one (n : ZMod r)
  have h3 : ‖(if r = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have h4 : ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod r)‖ ≤ ArithmeticFunction.vonMangoldt n :=
    mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg h2
  linarith
lemma vonMangoldt_le_log (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
  ArithmeticFunction.vonMangoldt_le_log
lemma norm_Ico_sum_small {r : ℕ} (χ : DirichletCharacter ℂ r) {A B : ℕ} (hA : 1 ≤ A) (hB : B ≤ 21) :
    ‖∑ n ∈ Finset.Ico A B, aχ χ n‖ ≤ 100 := by
  have hlog : Real.log 21 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [h4]; norm_num at h5 ⊢; linarith
  calc ‖∑ n ∈ Finset.Ico A B, aχ χ n‖ ≤ ∑ n ∈ Finset.Ico A B, ‖aχ χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico A B, (5 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn21 : n < 21 := by have := (Finset.mem_Ico.mp hn).2; omega
        refine (norm_aχ_le χ n).trans ?_
        have h1 := vonMangoldt_le_log n
        have h2 : Real.log n ≤ Real.log 21 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp; positivity
          · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hn21.le)
        linarith
    _ = (Finset.Ico A B).card * 5 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 20 * 5 := by
        have : (Finset.Ico A B).card ≤ 20 := by rw [Nat.card_Ico]; omega
        have : ((Finset.Ico A B).card : ℝ) ≤ 20 := by exact_mod_cast this
        linarith
    _ = 100 := by norm_num
lemma P_eq_halfSum {r : ℕ} (χ : DirichletCharacter ℂ r) {u : ℕ} (hu : 1 ≤ u) :
    ∑ n ∈ Finset.Ico 1 u, aχ χ n = characterChebyshevHalfSum u χ -
      (1 / 2 : ℂ) * twistedMangoldtSequence χ u - (if r = 1 then (1 : ℂ) else 0) * ((u : ℂ) - 1) := by
  unfold characterChebyshevHalfSum aχ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have h1 : ∑ x ∈ Finset.Ico 1 u, (ArithmeticFunction.vonMangoldt x : ℂ) * χ (x : ZMod r) =
      ∑ x ∈ Finset.Ico 1 u, twistedMangoldtSequence χ x := by
    apply Finset.sum_congr rfl; intro n _; unfold twistedMangoldtSequence; ring
  rw [h1]
  push_cast [Nat.cast_sub hu]
  ring
end Gallagher
end
section
open Complex Set Topology Filter
open BombieriVinogradov.SiegelWalfisz
namespace Gallagher
theorem P_formula {Cp : ℝ}
    (hCp : ∀ N : ℕ, ∀ [NeZero N], ∀ chi : DirichletCharacter ℂ N, ∀ x : ℕ, 2 < x → ∀ T : ℝ, 0 < T →
      ‖explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
        characterChebyshevHalfSum x chi‖ ≤ Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T))
    {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ∃ T' σ₁ : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧ 97 / 100 ≤ σ₁ ∧ σ₁ ≤ 98 / 100 ∧ ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ σ₁ ≤ ρ.re ∧ |ρ.im| ≤ T') ∧
      ∀ u : ℕ, 21 ≤ u →
        ‖∑ n ∈ Finset.Ico 1 u, aχ χ n -
          (-(∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) +
            (if r = 1 then (1 : ℂ) else 0) - (1 / 2 : ℂ) * twistedMangoldtSequence χ u)‖ ≤
          Cp * ((u : ℝ) * Real.log (2 * (u : ℝ)) ^ 2 / T') + (Bh K r T * u / T' +
            Bv K r T * T' * (u : ℝ) ^ σ₁) := by
  obtain ⟨T', σ₁, hT'1, hT'2, hσ1, hσ2, Z, hZ, hef⟩ := explicit_formula_at hK hland χ hχ hT
  refine ⟨T', σ₁, hT'1, hT'2, hσ1, hσ2, Z, hZ, fun u hu => ?_⟩
  have hper := hCp r χ u (by omega) T' (by linarith)
  have hE := hef u hu
  rw [P_eq_halfSum χ (by omega : 1 ≤ u)]
  set S := ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)
  set δ : ℂ := if r = 1 then (1 : ℂ) else 0 with hδ
  have e : characterChebyshevHalfSum u χ - (1 / 2 : ℂ) * twistedMangoldtSequence χ u -
      δ * ((u : ℂ) - 1) - (-S + δ - (1 / 2 : ℂ) * twistedMangoldtSequence χ u) =
      (characterChebyshevHalfSum u χ - explicitFormulaVerticalIntegral χ u (optimizedPerronLine u) T') +
      (explicitFormulaVerticalIntegral χ u (optimizedPerronLine u) T' -
        ((if r = 1 then (u : ℂ) else 0) - S)) := by
    have hδu : (if r = 1 then (u : ℂ) else 0) = δ * u := by rw [hδ]; split_ifs <;> simp
    rw [hδu]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hE)
  rw [norm_sub_rev]; exact hper
end Gallagher
end
section
open Complex Set Topology Filter
open BombieriVinogradov.SiegelWalfisz
namespace Gallagher
lemma Bh_nonneg {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) (T : ℝ) : 0 ≤ Bh K r T := by
  unfold Bh
  have h1 := Real.log_nonneg (one_le_Mland hK hr (T + 3))
  have h2 : 0 ≤ Real.log (Mland K r (T + 3)) / Real.log 2 := div_nonneg h1 (Real.log_nonneg (by norm_num))
  positivity
lemma Bv_nonneg {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ Bv K r T := by
  unfold Bv
  have h1 := Real.log_nonneg (one_le_Mland hK hr (T + 3))
  have h2 : 0 ≤ Real.log (Mland K r (T + 3)) / Real.log 2 := div_nonneg h1 (Real.log_nonneg (by norm_num))
  positivity
lemma norm_twisted_le {r : ℕ} (χ : DirichletCharacter ℂ r) {u x : ℕ} (hux : u ≤ x) :
    ‖twistedMangoldtSequence χ u‖ ≤ Real.log x := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have h1 := χ.norm_le_one (u : ZMod r)
  have h2 := vonMangoldt_le_log u
  have h3 : Real.log u ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simp; exact Real.log_natCast_nonneg x
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hux)
  nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := u), norm_nonneg (χ (u : ZMod r))]
lemma u_log_mono {u x : ℝ} (hu : 1 ≤ u) (hux : u ≤ x) :
    u * Real.log (2 * u) ^ 2 ≤ x * Real.log (2 * x) ^ 2 := by
  have h1 : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 * u) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (2 * u) ^ 2 ≤ Real.log (2 * x) ^ 2 := pow_le_pow_left₀ h1 h2 2
  exact mul_le_mul hux h3 (by positivity) (by linarith)
theorem core_diff {Cp K T T' σ₁ : ℝ} (hCp : 0 ≤ Cp) (hK : 1 ≤ K) {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hT : 2 ≤ T) (hT'1 : T ≤ T') (hσ1 : 97 / 100 ≤ σ₁)
    {Z : Finset ℂ} (hZre : ∀ ρ ∈ Z, σ₁ ≤ ρ.re ∧ ρ.re ≤ 1)
    (hP : ∀ u : ℕ, 21 ≤ u →
        ‖∑ n ∈ Finset.Ico 1 u, aχ χ n -
          (-(∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) +
            (if r = 1 then (1 : ℂ) else 0) - (1 / 2 : ℂ) * twistedMangoldtSequence χ u)‖ ≤
          Cp * ((u : ℝ) * Real.log (2 * (u : ℝ)) ^ 2 / T') + (Bh K r T * u / T' +
            Bv K r T * T' * (u : ℝ) ^ σ₁))
    {x H A B : ℕ} (hA : 21 ≤ A) (hAB : A ≤ B) (hBx : B ≤ x) (hBA : B - A ≤ H)
    (hH : (x : ℝ) ^ (1 / 2 : ℝ) ≤ H) :
    ‖∑ n ∈ Finset.Ico A B, aχ χ n‖ ≤
      100 / 97 * ((H : ℝ) * ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2)) +
        2 * (Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T') + (Bh K r T * x / T' +
          Bv K r T * T' * (x : ℝ) ^ σ₁)) + Real.log x := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hT'0 : 0 < T' := by linarith
  have hsplit : ∑ n ∈ Finset.Ico A B, aχ χ n =
      ∑ n ∈ Finset.Ico 1 B, aχ χ n - ∑ n ∈ Finset.Ico 1 A, aχ χ n := by
    rw [← Finset.sum_Ico_consecutive (aχ χ) (show 1 ≤ A by omega) hAB]; ring
  rw [hsplit]
  set S : ℕ → ℂ := fun u => ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) with hS
  set D : ℕ → ℂ := fun u => ∑ n ∈ Finset.Ico 1 u, aχ χ n -
    (-(S u) + (if r = 1 then (1 : ℂ) else 0) - (1 / 2 : ℂ) * twistedMangoldtSequence χ u) with hD
  have e : ∑ n ∈ Finset.Ico 1 B, aχ χ n - ∑ n ∈ Finset.Ico 1 A, aχ χ n =
      -(S B - S A) - (1 / 2 : ℂ) * (twistedMangoldtSequence χ B - twistedMangoldtSequence χ A) +
        (D B - D A) := by
    simp only [hD]; ring
  rw [e]
  have hxR : (21 : ℝ) ≤ x := by exact_mod_cast (le_trans hA (hAB.trans hBx))
  have hSdiff : ‖S B - S A‖ ≤
      100 / 97 * ((H : ℝ) * ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2)) := by
    have e2 : S B - S A = ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) *
        (((B : ℂ) ^ ρ - (A : ℂ) ^ ρ) / ρ) := by
      simp only [hS]; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ρ _; ring
    rw [e2, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    obtain ⟨hre1, hre2⟩ := hZre ρ hρ
    rw [norm_mul, Complex.norm_natCast]
    have hAR : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    have hABR : (A : ℝ) ≤ B := by exact_mod_cast hAB
    have h1 := norm_cpow_sub_div_le hAR hABR (ρ := ρ) (by linarith) hre2
    simp only [Complex.ofReal_natCast] at h1
    have hdiff : (B : ℝ) - A ≤ H := by
      have : B - A ≤ H := hBA
      have h' : ((B - A : ℕ) : ℝ) = (B : ℝ) - A := by push_cast [Nat.cast_sub hAB]; ring
      rw [← h']; exact_mod_cast this
    have h2 := diff_le_decay (by linarith) hdiff (by linarith) hH (by linarith) hre2
    have hm0 : (0 : ℝ) ≤ analyticOrderNatAt (Lent χ) ρ := Nat.cast_nonneg _
    calc (analyticOrderNatAt (Lent χ) ρ : ℝ) * ‖((B : ℂ) ^ ρ - (A : ℂ) ^ ρ) / ρ‖
        ≤ (analyticOrderNatAt (Lent χ) ρ : ℝ) * (100 / 97 * ((H : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hm0
      _ = 100 / 97 * ((H : ℝ) * ((analyticOrderNatAt (Lent χ) ρ : ℝ) *
            (x : ℝ) ^ (-(1 - ρ.re) / 2))) := by ring
  have htw : ‖(1 / 2 : ℂ) * (twistedMangoldtSequence χ B - twistedMangoldtSequence χ A)‖ ≤
      Real.log x := by
    rw [norm_mul]
    have h1 := norm_twisted_le χ hBx
    have h2 := norm_twisted_le χ (hAB.trans hBx)
    have h3 := norm_sub_le (twistedMangoldtSequence χ B) (twistedMangoldtSequence χ A)
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith
  have hDu : ∀ u : ℕ, 21 ≤ u → u ≤ x → ‖D u‖ ≤
      Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T') + (Bh K r T * x / T' +
        Bv K r T * T' * (x : ℝ) ^ σ₁) := by
    intro u hu hux
    refine (hP u hu).trans ?_
    have huR : (21 : ℝ) ≤ u := by exact_mod_cast hu
    have huxR : (u : ℝ) ≤ x := by exact_mod_cast hux
    have h1 : Cp * ((u : ℝ) * Real.log (2 * (u : ℝ)) ^ 2 / T') ≤
        Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T') :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (u_log_mono (by linarith) huxR)
        hT'0.le) hCp
    have h2 : Bh K r T * u / T' ≤ Bh K r T * x / T' :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huxR (Bh_nonneg hK hr T)) hT'0.le
    have h3 : Bv K r T * T' * (u : ℝ) ^ σ₁ ≤ Bv K r T * T' * (x : ℝ) ^ σ₁ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) huxR (by linarith))
        (mul_nonneg (Bv_nonneg hK hr (by linarith)) hT'0.le)
    linarith
  have hDB := hDu B (le_trans hA hAB) hBx
  have hDA := hDu A hA (hAB.trans hBx)
  calc ‖-(S B - S A) - (1 / 2 : ℂ) * (twistedMangoldtSequence χ B - twistedMangoldtSequence χ A) +
        (D B - D A)‖
      ≤ ‖S B - S A‖ + ‖(1 / 2 : ℂ) * (twistedMangoldtSequence χ B - twistedMangoldtSequence χ A)‖ +
          (‖D B‖ + ‖D A‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by rw [norm_neg])) (norm_sub_le _ _))
    _ ≤ _ := by linarith
lemma shortSum_le {r : ℕ} (χ : DirichletCharacter ℂ r) {x H : ℕ} {G : ℝ} (hG : 0 ≤ G)
    (hcore : ∀ A B : ℕ, 21 ≤ A → A ≤ B → B ≤ x → B - A ≤ H → ‖∑ n ∈ Finset.Ico A B, aχ χ n‖ ≤ G)
    (m : ℕ) : ‖shortSum (aχ χ) x H m‖ ≤ G + 100 := by
  rw [shortSum_eq_Ico]
  set A := max (m + 1 - H) 1 with hA
  set B := min (m + 1) x with hB
  have hA1 : 1 ≤ A := le_max_right _ _
  have hBA : B - A ≤ H := by omega
  have hBx : B ≤ x := min_le_right _ _
  rcases le_or_gt B A with h | h
  · rw [Finset.Ico_eq_empty_of_le h]; simp only [Finset.sum_empty, norm_zero]; linarith
  rcases le_or_gt B 21 with h2 | h2
  · have := norm_Ico_sum_small χ hA1 h2; linarith
  rcases le_or_gt 21 A with h3 | h3
  · have := hcore A B h3 h.le hBx hBA; linarith
  · rw [← Finset.sum_Ico_consecutive (aχ χ) h3.le h2.le]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_Ico_sum_small χ hA1 (le_refl 21)
    have h5 := hcore 21 B le_rfl h2.le hBx (by omega)
    linarith
lemma shortErr_le_of {r : ℕ} (χ : DirichletCharacter ℂ r) {x H : ℕ} (hH : 0 < H) {G : ℝ}
    (hG : 0 ≤ G)
    (hcore : ∀ A B : ℕ, 21 ≤ A → A ≤ B → B ≤ x → B - A ≤ H → ‖∑ n ∈ Finset.Ico A B, aχ χ n‖ ≤ G) :
    shortErr x H r χ ≤ (G + 100) / H := by
  unfold shortErr
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  rw [one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hHR.le
  apply Finset.sup'_le
  intro m _
  exact shortSum_le χ hG hcore m
lemma orderNat_le_zmult {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt (Lent χ) ρ ≤ zmult χ ρ := by
  unfold analyticOrderNatAt zmult
  rw [order_Lent hr χ hρ]
  exact le_max_right _ _
theorem shortErr_char {Cp : ℝ} (hCp0 : 0 ≤ Cp)
    (hCp : ∀ N : ℕ, ∀ [NeZero N], ∀ chi : DirichletCharacter ℂ N, ∀ x : ℕ, 2 < x → ∀ T : ℝ, 0 < T →
      ‖explicitFormulaVerticalIntegral chi x (optimizedPerronLine x) T -
        characterChebyshevHalfSum x chi‖ ≤ Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T))
    {K : ℝ} (hK : 1 ≤ K) (hland : LandauProp K) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) {x H : ℕ} (hx : 21 ≤ x)
    (hH : (x : ℝ) ^ (1 / 2 : ℝ) ≤ H) :
    ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun χ ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ T + 1) ∧
      shortErr x H r χ ≤ 2 * ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) +
        (2 * (Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) + (Bh K r T * x / T +
          Bv K r T * (T + 1) * (x : ℝ) ^ (98 / 100 : ℝ))) + Real.log x + 100) / H := by
  obtain ⟨T', σ₁, hT'1, hT'2, hσ1, hσ2, Z, hZ, hP⟩ := P_formula hCp hK hland χ hχ hT
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hZre : ∀ ρ ∈ Z, σ₁ ≤ ρ.re ∧ ρ.re ≤ 1 := fun ρ hρ =>
    ⟨((hZ ρ).mp hρ).2.1, zero_re_le_one hr χ hχ ((hZ ρ).mp hρ).1⟩
  have hρ1 : ∀ ρ ∈ Z, ρ ≠ 1 := fun ρ hρ h => Lent_one_ne_zero hr χ hχ (h ▸ ((hZ ρ).mp hρ).1)
  refine ⟨Z, fun ρ hρ => ?_, ?_⟩
  · obtain ⟨h0, hre, him⟩ := (hZ ρ).mp hρ
    exact ⟨(Lent_zero_iff χ (hρ1 ρ hρ)).mp h0, hρ1 ρ hρ, by linarith, by linarith⟩
  have hxR : (21 : ℝ) ≤ x := by exact_mod_cast hx
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hH
  have hT'0 : 0 < T' := by linarith
  set S0 := ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) with hS0
  have hS00 : 0 ≤ S0 := Finset.sum_nonneg fun ρ _ => by positivity
  have hBh := Bh_nonneg hK hr T
  have hBv := Bv_nonneg hK hr (by linarith : 0 ≤ T)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set EX := Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T') + (Bh K r T * x / T' +
    Bv K r T * T' * (x : ℝ) ^ σ₁) with hEX
  have hEX0 : 0 ≤ EX := by
    have : 0 ≤ (x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T' := by positivity
    have : 0 ≤ Bh K r T * x / T' := by positivity
    have : 0 ≤ Bv K r T * T' * (x : ℝ) ^ σ₁ := by positivity
    have : 0 ≤ Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T') := by positivity
    linarith
  set G := 100 / 97 * ((H : ℝ) * S0) + 2 * EX + Real.log x with hGdef
  have hG : 0 ≤ G := by
    have : 0 ≤ (H : ℝ) * S0 := mul_nonneg hHpos.le hS00
    linarith
  have hbound := shortErr_le_of χ (x := x) (H := H) (by exact_mod_cast hHpos) hG
    (fun A B hA hAB hBx hBA => core_diff hCp0 hK χ hT hT'1 hσ1 hZre hP hA hAB hBx hBA hH)
  have e : (G + 100) / H = 100 / 97 * S0 + (2 * EX + Real.log x + 100) / H := by
    rw [hGdef]; field_simp; ring
  rw [e] at hbound
  refine hbound.trans (add_le_add ?_ ?_)
  · rw [hS0, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro ρ hρ
    have h1 : (analyticOrderNatAt (Lent χ) ρ : ℝ) ≤ zmult χ ρ := by
      exact_mod_cast orderNat_le_zmult hr χ (hρ1 ρ hρ)
    have h2 : 0 ≤ (x : ℝ) ^ (-(1 - ρ.re) / 2) := by positivity
    have h3 : (0 : ℝ) ≤ analyticOrderNatAt (Lent χ) ρ := Nat.cast_nonneg _
    nlinarith
  · apply div_le_div_of_nonneg_right _ hHpos.le
    have h1 : Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T') ≤
        Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by linarith) hT'1) hCp0
    have h2 : Bh K r T * x / T' ≤ Bh K r T * x / T :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hT'1
    have h3 : Bv K r T * T' * (x : ℝ) ^ σ₁ ≤ Bv K r T * (T + 1) * (x : ℝ) ^ (98 / 100 : ℝ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hT'2 hBv)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2) (by positivity) (by positivity)
    linarith
end Gallagher
end
section
open Complex Set Topology Filter
open BombieriVinogradov.SiegelWalfisz
namespace Gallagher
lemma log_Mland_le_log {K : ℝ} (hK : 1 ≤ K) {r x : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x) {T : ℝ}
    (hT : 0 ≤ T) (hTx : T ≤ x) (hx : 21 ≤ x) :
    Real.log (Mland K r (T + 3)) ≤ (Real.log K + 6) * Real.log x := by
  have hxR : (21 : ℝ) ≤ x := by exact_mod_cast hx
  have hrxR : (r : ℝ) ≤ x := by exact_mod_cast hrx
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlx : 3 ≤ Real.log x := three_le_log hx
  have hM : Mland K r (T + 3) ≤ K * (x : ℝ) ^ 6 := by
    unfold Mland
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + 3)]
    have h1 : (r : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hrxR 2
    have h2 : T + 3 + 5 ≤ (x : ℝ) ^ 2 := by nlinarith
    have h3 : (T + 3 + 5) ^ 2 ≤ ((x : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    have hK0 : 0 ≤ K := by linarith
    calc K * (r : ℝ) ^ 2 * (T + 3 + 5) ^ 2 ≤ K * (x : ℝ) ^ 2 * ((x : ℝ) ^ 2) ^ 2 := by gcongr
      _ = K * (x : ℝ) ^ 6 := by ring
  have hpos := one_le_Mland hK hr (T + 3)
  have hlK := Real.log_nonneg hK
  calc Real.log (Mland K r (T + 3)) ≤ Real.log (K * (x : ℝ) ^ 6) :=
        Real.log_le_log (by linarith) hM
    _ = Real.log K + 6 * Real.log x := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ (Real.log K + 6) * Real.log x := by nlinarith
lemma alg_Bh {v L a ℓ : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ a * ℓ) (hL0 : 0 ≤ L) (hL : L ≤ 2 * (a * ℓ))
    (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) :
    L * (2 * (16 * L + 1) + 6) + 55 * (v + 1) + 1 ≤ 255 * a ^ 2 * ℓ ^ 2 := by
  have h2 : 1 ≤ a * ℓ := one_le_mul_of_one_le_of_one_le ha hℓ
  have h1 : L ^ 2 ≤ 4 * (a * ℓ) ^ 2 := by nlinarith
  have h3 : a * ℓ ≤ (a * ℓ) ^ 2 := by nlinarith
  have h4 : (a * ℓ) ^ 2 = a ^ 2 * ℓ ^ 2 := by ring
  nlinarith
lemma alg_Bv {v L a ℓ T : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ a * ℓ) (hL0 : 0 ≤ L) (hL : L ≤ 2 * (a * ℓ))
    (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) (hT : 2 ≤ T) :
    L * (200 * ((4 * T + 10) * L + 1) + 6) + 55 * (v + 1) + 50 ≤ 8000 * a ^ 2 * ℓ ^ 2 * T := by
  have h2 : 1 ≤ a * ℓ := one_le_mul_of_one_le_of_one_le ha hℓ
  have h1 : L ^ 2 ≤ 4 * (a * ℓ) ^ 2 := by nlinarith
  have h3 : a * ℓ ≤ (a * ℓ) ^ 2 := by nlinarith
  have h4 : (a * ℓ) ^ 2 = a ^ 2 * ℓ ^ 2 := by ring
  have h5 : T * L ^ 2 ≤ T * (4 * (a * ℓ) ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h6 : 2 * (a * ℓ) ^ 2 ≤ T * (a * ℓ) ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have e : L * (200 * ((4 * T + 10) * L + 1) + 6) + 55 * (v + 1) + 50 =
      800 * (T * L ^ 2) + 2000 * L ^ 2 + 206 * L + 55 * v + 105 := by ring
  have e2 : 8000 * a ^ 2 * ℓ ^ 2 * T = 8000 * (T * (a * ℓ) ^ 2) := by ring
  rw [e, e2]
  nlinarith
lemma Bh_le_log {K : ℝ} (hK : 1 ≤ K) {r x : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x) {T : ℝ} (hT : 2 ≤ T)
    (hTx : T ≤ x) (hx : 21 ≤ x) :
    Bh K r T ≤ 255 * (Real.log K + 6) ^ 2 * Real.log x ^ 2 := by
  have hv0 : 0 ≤ Real.log (Mland K r (T + 3)) := Real.log_nonneg (one_le_Mland hK hr _)
  have hv := log_Mland_le_log hK hr hrx (by linarith) hTx hx
  have hl2 := Real.log_two_gt_d9
  have hL : Real.log (Mland K r (T + 3)) / Real.log 2 ≤ 2 * ((Real.log K + 6) * Real.log x) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hL0 : 0 ≤ Real.log (Mland K r (T + 3)) / Real.log 2 := div_nonneg hv0 (by linarith)
  have hlx : 3 ≤ Real.log x := three_le_log hx
  unfold Bh
  exact alg_Bh hv0 hv hL0 hL (by linarith [Real.log_nonneg hK]) (by linarith)
lemma Bv_le_log {K : ℝ} (hK : 1 ≤ K) {r x : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x) {T : ℝ} (hT : 2 ≤ T)
    (hTx : T ≤ x) (hx : 21 ≤ x) :
    Bv K r T ≤ 8000 * (Real.log K + 6) ^ 2 * Real.log x ^ 2 * T := by
  have hv0 : 0 ≤ Real.log (Mland K r (T + 3)) := Real.log_nonneg (one_le_Mland hK hr _)
  have hv := log_Mland_le_log hK hr hrx (by linarith) hTx hx
  have hl2 := Real.log_two_gt_d9
  have hL : Real.log (Mland K r (T + 3)) / Real.log 2 ≤ 2 * ((Real.log K + 6) * Real.log x) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hL0 : 0 ≤ Real.log (Mland K r (T + 3)) / Real.log 2 := div_nonneg hv0 (by linarith)
  have hlx : 3 ≤ Real.log x := three_le_log hx
  unfold Bv
  exact alg_Bv hv0 hv hL0 hL (by linarith [Real.log_nonneg hK]) (by linarith) hT
lemma log_sq_le_rpow {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 40000 * x ^ (1 / 100 : ℝ) := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 200)
  have h0 := Real.log_nonneg hx
  have h2 : Real.log x ≤ 200 * x ^ (1 / 200 : ℝ) := by
    have : x ^ (1 / 200 : ℝ) / (1 / 200) = 200 * x ^ (1 / 200 : ℝ) := by field_simp
    linarith
  have h3 : (x ^ (1 / 200 : ℝ)) ^ 2 = x ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  calc Real.log x ^ 2 ≤ (200 * x ^ (1 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ = 40000 * x ^ (1 / 100 : ℝ) := by rw [mul_pow, h3]; norm_num
lemma log_le_rpow99 {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * x ^ (99 / 100 : ℝ) := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 99 / 100)
  have h0 : 0 ≤ x ^ (99 / 100 : ℝ) := by positivity
  have : x ^ (99 / 100 : ℝ) / (99 / 100) = 100 / 99 * x ^ (99 / 100 : ℝ) := by field_simp
  linarith
lemma err_le {Cp K : ℝ} (hCp0 : 0 ≤ Cp) (hK : 1 ≤ K) {r x : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x) {T : ℝ}
    (hT : 2 ≤ T) (hTx : T ≤ x) (hx : 21 ≤ x) :
    2 * (Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) + (Bh K r T * x / T +
          Bv K r T * (T + 1) * (x : ℝ) ^ (98 / 100 : ℝ))) + Real.log x + 100 ≤
      (8 * Cp + 2 * 10 ^ 9 * (Real.log K + 6) ^ 2 + 102) *
        (Real.log x ^ 2 * x / T + (x : ℝ) ^ (99 / 100 : ℝ) * T ^ 2) := by
  have hxR : (21 : ℝ) ≤ x := by exact_mod_cast hx
  have hlx : 3 ≤ Real.log x := three_le_log hx
  set a2 := (Real.log K + 6) ^ 2 with ha2
  have ha20 : 0 ≤ a2 := sq_nonneg _
  set q := (x : ℝ) / T with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  set P := Real.log x ^ 2 * x / T with hP
  have hPq : P = Real.log x ^ 2 * q := by rw [hP, hq]; ring
  have hP0 : 0 ≤ P := by rw [hPq]; positivity
  set Q := (x : ℝ) ^ (99 / 100 : ℝ) * T ^ 2 with hQ
  have hx99 : 1 ≤ (x : ℝ) ^ (99 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hT2 : 4 ≤ T ^ 2 := by nlinarith
  have hQ1 : (x : ℝ) ^ (99 / 100 : ℝ) ≤ Q := by rw [hQ]; nlinarith
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : Cp * ((x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T) ≤ 4 * (Cp * P) := by
    have hl2x : Real.log (2 * (x : ℝ)) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ x)
      linarith
    have hl2x0 : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg (by linarith)
    have hsq : Real.log (2 * (x : ℝ)) ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
    have e : (x : ℝ) * Real.log (2 * (x : ℝ)) ^ 2 / T = Real.log (2 * (x : ℝ)) ^ 2 * q := by
      rw [hq]; ring
    rw [e, hPq]
    have : Real.log (2 * (x : ℝ)) ^ 2 * q ≤ 4 * Real.log x ^ 2 * q :=
      mul_le_mul_of_nonneg_right hsq hq0
    nlinarith
  have h2 : Bh K r T * x / T ≤ 255 * a2 * P := by
    have hB := Bh_le_log hK hr hrx hT hTx hx
    have e : Bh K r T * x / T = Bh K r T * q := by rw [hq]; ring
    rw [e, hPq]
    have := mul_le_mul_of_nonneg_right hB hq0
    rw [ha2]; nlinarith
  have h3 : Bv K r T * (T + 1) * (x : ℝ) ^ (98 / 100 : ℝ) ≤ 640000000 * (a2 * Q) := by
    have hB := Bv_le_log hK hr hrx hT hTx hx
    have hls := log_sq_le_rpow (by linarith : (1 : ℝ) ≤ x)
    have hx98 : 0 ≤ (x : ℝ) ^ (98 / 100 : ℝ) := by positivity
    have hx1 : 0 ≤ (x : ℝ) ^ (1 / 100 : ℝ) := by positivity
    have hadd : (x : ℝ) ^ (1 / 100 : ℝ) * (x : ℝ) ^ (98 / 100 : ℝ) = (x : ℝ) ^ (99 / 100 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hBv0 := Bv_nonneg hK hr (by linarith : (0 : ℝ) ≤ T)
    have s1 : Bv K r T * (T + 1) ≤ 8000 * a2 * Real.log x ^ 2 * T * (2 * T) :=
      mul_le_mul hB (by linarith) (by linarith) (by rw [ha2]; positivity)
    have s2 : 8000 * a2 * Real.log x ^ 2 * T * (2 * T) ≤ 8000 * a2 * (40000 * (x : ℝ) ^ (1 / 100 : ℝ)) * T * (2 * T) := by
      have : 0 ≤ 8000 * a2 := by positivity
      have hT0 : 0 ≤ T * (2 * T) := by nlinarith
      have := mul_le_mul_of_nonneg_left hls this
      nlinarith
    calc Bv K r T * (T + 1) * (x : ℝ) ^ (98 / 100 : ℝ)
        ≤ 8000 * a2 * (40000 * (x : ℝ) ^ (1 / 100 : ℝ)) * T * (2 * T) * (x : ℝ) ^ (98 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right (s1.trans s2) hx98
      _ = 640000000 * (a2 * ((x : ℝ) ^ (1 / 100 : ℝ) * (x : ℝ) ^ (98 / 100 : ℝ) * T ^ 2)) := by ring
      _ = 640000000 * (a2 * Q) := by rw [hadd]
  have h4 : Real.log x + 100 ≤ 102 * Q := by
    have := log_le_rpow99 (by linarith : (1 : ℝ) ≤ x)
    linarith
  have hCQ : 0 ≤ Cp * Q := mul_nonneg hCp0 hQ0
  have haP : 0 ≤ a2 * P := mul_nonneg ha20 hP0
  have haQ : 0 ≤ a2 * Q := mul_nonneg ha20 hQ0
  have e : (8 * Cp + 2 * 10 ^ 9 * a2 + 102) * (P + Q) =
      8 * (Cp * P) + 8 * (Cp * Q) + 2 * 10 ^ 9 * (a2 * P) + 2 * 10 ^ 9 * (a2 * Q) + 102 * P +
        102 * Q := by ring
  rw [e]
  have e2 : 255 * a2 * P = 255 * (a2 * P) := by ring
  rw [e2] at h2
  linarith
theorem explicitShort : ExplicitShortStmt := by
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized
  obtain ⟨K, hK, hland⟩ := exists_landauProp
  refine ⟨8 * Cp + 2 * 10 ^ 9 * (Real.log K + 6) ^ 2 + 102, 2, by positivity, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 21] with x hx
  intro r χ T H hχ hr hrx hT hTx hH _
  have : NeZero r := ⟨by omega⟩
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTxR : (T : ℝ) ≤ x := by exact_mod_cast hTx
  have hxR : (21 : ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨Z, hZ, hb⟩ := shortErr_char hCp0.le hCp hK hland χ hχ hTR hx hH
  refine ⟨Z, hZ, hb.trans (add_le_add le_rfl ?_)⟩
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hH
  have he := err_le hCp0.le hK hr hrx hTR hTxR hx
  rw [Real.rpow_two]
  calc _ ≤ (8 * Cp + 2 * 10 ^ 9 * (Real.log K + 6) ^ 2 + 102) *
        (Real.log x ^ 2 * x / T + (x : ℝ) ^ (99 / 100 : ℝ) * (T : ℝ) ^ 2) / H :=
        div_le_div_of_nonneg_right he hHpos.le
    _ = _ := by
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        field_simp
end Gallagher
end

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2.H1 :=
  Gallagher.explicitShort
