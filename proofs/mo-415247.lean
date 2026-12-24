import OMAStatements.S_mo_415247
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

namespace MO415247

open OMA.S_mo_415247 Set Filter Metric Complex MeasureTheory
open scoped Topology Real

/-! ### Section 1: The Klein bottle `K^2`, its product `K^2 x K^2`, and explicit foliations -/

/-- Sign `(-1)^n` as an integer. -/
def zSign (n : ℤ) : ℤ := if Even n then 1 else -1

lemma zSign_zero : zSign 0 = 1 := by simp [zSign]

lemma zSign_one : zSign 1 = -1 := by simp [zSign]

lemma zSign_even {n : ℤ} (h : Even n) : zSign n = 1 := if_pos h

lemma zSign_odd {n : ℤ} (h : ¬ Even n) : zSign n = -1 := if_neg h

lemma zSign_add (a b : ℤ) : zSign (a + b) = zSign a * zSign b := by
  by_cases ha : Even a <;> by_cases hb : Even b
  · simp [zSign, ha, hb, ha.add hb]
  · have hab : ¬ Even (a + b) := fun h => hb (by
      have := h.sub ha; rwa [add_sub_cancel_left] at this)
    simp [zSign, ha, hb, hab]
  · have hab : ¬ Even (a + b) := fun h => ha (by
      have := h.sub hb; rwa [add_sub_cancel_right] at this)
    simp [zSign, ha, hb, hab]
  · have hab : Even (a + b) := Int.even_add.mpr (iff_of_false ha hb)
    simp [zSign, ha, hb, hab]

lemma zSign_neg (n : ℤ) : zSign (-n) = zSign n := by
  simp [zSign, even_neg]

lemma zSign_sq (n : ℤ) : zSign n * zSign n = 1 := by
  by_cases h : Even n <;> simp [zSign, h]

/-- Horizontal reflection `x + i y |-> -x + i y` on `C`. -/
noncomputable def hRefl (z : ℂ) : ℂ := -starRingEnd ℂ z

lemma hRefl_re (z : ℂ) : (hRefl z).re = -z.re := by simp [hRefl]
lemma hRefl_im (z : ℂ) : (hRefl z).im = z.im := by simp [hRefl]

lemma hRefl_hRefl (z : ℂ) : hRefl (hRefl z) = z := by
  apply Complex.ext <;> simp [hRefl]

lemma hRefl_add (z w : ℂ) : hRefl (z + w) = hRefl z + hRefl w := by
  apply Complex.ext <;> simp [hRefl] <;> ring

lemma hRefl_sub (z w : ℂ) : hRefl (z - w) = hRefl z - hRefl w := by
  apply Complex.ext <;> simp [hRefl] <;> ring

lemma hRefl_smul (r : ℝ) (z : ℂ) : hRefl (r • z) = r • hRefl z := by
  apply Complex.ext <;> simp [hRefl]

lemma norm_hRefl (z : ℂ) : ‖hRefl z‖ = ‖z‖ := by
  simp [hRefl]

lemma contDiff_hRefl {k : WithTop ℕ∞} : ContDiff ℝ k hRefl :=
  Complex.conjCLE.contDiff.neg

/-- Conditional reflection `hRefl^n`. -/
noncomputable def linAct (n : ℤ) (z : ℂ) : ℂ :=
  if Even n then z else hRefl z

lemma linAct_re (n : ℤ) (z : ℂ) : (linAct n z).re = (zSign n : ℝ) * z.re := by
  by_cases h : Even n <;> simp [linAct, zSign, h, hRefl_re]

lemma linAct_im (n : ℤ) (z : ℂ) : (linAct n z).im = z.im := by
  by_cases h : Even n <;> simp [linAct, h, hRefl_im]

lemma linAct_add (n : ℤ) (z w : ℂ) : linAct n (z + w) = linAct n z + linAct n w := by
  apply Complex.ext <;> simp [linAct_re, linAct_im, mul_add]

lemma linAct_comp (n₁ n₂ : ℤ) (z : ℂ) : linAct n₁ (linAct n₂ z) = linAct (n₁ + n₂) z := by
  apply Complex.ext
  · simp [linAct_re, zSign_add, mul_assoc]
  · simp [linAct_im]

lemma norm_linAct (n : ℤ) (z : ℂ) : ‖linAct n z‖ = ‖z‖ := by
  by_cases h : Even n <;> simp [linAct, h, norm_hRefl]

lemma contDiff_linAct (n : ℤ) {k : WithTop ℕ∞} : ContDiff ℝ k (linAct n) := by
  by_cases h : Even n
  · have he : linAct n = id := funext fun z => if_pos h
    rw [he]; exact contDiff_id
  · have he : linAct n = hRefl := funext fun z => if_neg h
    rw [he]; exact contDiff_hRefl

/-- Deck transformation group action `g_{m, n}(x + i y) = ((-1)^n x + m) + i (y + n)` on `C`. -/
noncomputable def kleinAct (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  linAct p.2 z + ((p.1 : ℂ) + (p.2 : ℂ) * I)

lemma kleinAct_re (p : ℤ × ℤ) (z : ℂ) :
    (kleinAct p z).re = (zSign p.2 : ℝ) * z.re + (p.1 : ℝ) := by
  simp [kleinAct, linAct_re]

lemma kleinAct_im (p : ℤ × ℤ) (z : ℂ) :
    (kleinAct p z).im = z.im + (p.2 : ℝ) := by
  simp [kleinAct, linAct_im]

/-- Group multiplication on `Gamma = Z rtimes Z`. -/
def kleinMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + zSign p.2 * q.1, p.2 + q.2)

/-- Group inverse on `Gamma = Z rtimes Z`. -/
def kleinInv (p : ℤ × ℤ) : ℤ × ℤ :=
  (-(zSign p.2 * p.1), -p.2)

lemma kleinAct_zero (z : ℂ) : kleinAct (0, 0) z = z := by
  apply Complex.ext <;> simp [kleinAct_re, kleinAct_im, zSign_zero]

lemma kleinAct_comp (p q : ℤ × ℤ) (z : ℂ) :
    kleinAct p (kleinAct q z) = kleinAct (kleinMul p q) z := by
  apply Complex.ext
  · simp only [kleinAct_re, kleinMul, zSign_add, Int.cast_add, Int.cast_mul]
    ring
  · simp only [kleinAct_im, kleinMul, Int.cast_add]
    ring

lemma kleinMul_left_inv (p : ℤ × ℤ) : kleinMul (kleinInv p) p = (0, 0) := by
  refine Prod.ext ?_ (by simp [kleinMul, kleinInv])
  simp only [kleinMul, kleinInv, zSign_neg]
  exact neg_add_cancel _

lemma kleinMul_right_inv (p : ℤ × ℤ) : kleinMul p (kleinInv p) = (0, 0) := by
  ext
  · simp only [kleinMul, kleinInv]
    have h := zSign_sq p.2
    calc p.1 + zSign p.2 * -(zSign p.2 * p.1)
        = p.1 - (zSign p.2 * zSign p.2) * p.1 := by ring
      _ = 0 := by rw [h, one_mul, sub_self]
  · simp [kleinMul, kleinInv]

lemma kleinAct_left_inv (p : ℤ × ℤ) (z : ℂ) : kleinAct (kleinInv p) (kleinAct p z) = z := by
  rw [kleinAct_comp, kleinMul_left_inv, kleinAct_zero]

lemma kleinAct_right_inv (p : ℤ × ℤ) (z : ℂ) : kleinAct p (kleinAct (kleinInv p) z) = z := by
  rw [kleinAct_comp, kleinMul_right_inv, kleinAct_zero]

lemma contDiff_kleinAct (p : ℤ × ℤ) {k : WithTop ℕ∞} : ContDiff ℝ k (kleinAct p) :=
  (contDiff_linAct p.2).add contDiff_const

lemma dist_kleinAct (p : ℤ × ℤ) (z w : ℂ) :
    dist (kleinAct p z) (kleinAct p w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : kleinAct p z - kleinAct p w = linAct p.2 (z - w) := by
    apply Complex.ext <;> simp [kleinAct_re, kleinAct_im, linAct_re, linAct_im, mul_sub]
  rw [h, norm_linAct]

noncomputable def homeomorph_kleinAct (p : ℤ × ℤ) : Homeomorph ℂ ℂ where
  toFun := kleinAct p
  invFun := kleinAct (kleinInv p)
  left_inv := kleinAct_left_inv p
  right_inv := kleinAct_right_inv p
  continuous_toFun := (contDiff_kleinAct (k := ⊤) p).continuous
  continuous_invFun := (contDiff_kleinAct (k := ⊤) (kleinInv p)).continuous

/-- Uniform separation of distinct points in any `Gamma`-orbit: `>= 1`. -/
lemma kleinAct_sep {p : ℤ × ℤ} (hp : p ≠ (0, 0)) (z : ℂ) :
    (1 : ℝ) ≤ dist (kleinAct p z) z := by
  rw [dist_eq_norm]
  by_cases hn : p.2 ≠ 0
  · have h1 : (1 : ℤ) ≤ |p.2| := Int.one_le_abs hn
    have h1r : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast h1
    have him : (kleinAct p z - z).im = (p.2 : ℝ) := by simp [kleinAct_im]
    exact le_trans h1r (by rw [← him]; exact Complex.abs_im_le_norm _)
  · push Not at hn
    have hm : p.1 ≠ 0 := fun h => hp (Prod.ext h hn)
    have h1 : (1 : ℤ) ≤ |p.1| := Int.one_le_abs hm
    have h1r : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast h1
    have hre : (kleinAct p z - z).re = (p.1 : ℝ) := by
      simp [kleinAct_re, hn, zSign_zero]
    exact le_trans h1r (by rw [← hre]; exact Complex.abs_re_le_norm _)

/-- Orbit equivalence relation of `Gamma` on `C`. -/
def kleinSetoid : Setoid ℂ where
  r z w := ∃ p : ℤ × ℤ, w = kleinAct p z
  iseqv :=
    ⟨fun z => ⟨(0, 0), (kleinAct_zero z).symm⟩,
     fun ⟨p, hp⟩ => ⟨kleinInv p, by rw [hp, kleinAct_left_inv]⟩,
     fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨kleinMul q p, by rw [hq, hp, kleinAct_comp]⟩⟩

/-- The Klein bottle `K^2 = C / Gamma`. -/
def KleinM : Type := Quotient kleinSetoid

instance : TopologicalSpace KleinM := inferInstanceAs (TopologicalSpace (Quotient kleinSetoid))

/-- Covering projection `pi : C -> K^2`. -/
def kleinPi : ℂ → KleinM := Quotient.mk kleinSetoid

lemma continuous_kleinPi : Continuous kleinPi := continuous_quot_mk

lemma kleinPi_surjective : Function.Surjective kleinPi := Quotient.mk_surjective

lemma kleinPi_eq_iff {z w : ℂ} : kleinPi z = kleinPi w ↔ ∃ p : ℤ × ℤ, w = kleinAct p z :=
  Quotient.eq

lemma kleinPi_kleinAct (p : ℤ × ℤ) (z : ℂ) : kleinPi (kleinAct p z) = kleinPi z :=
  (kleinPi_eq_iff.mpr ⟨p, rfl⟩).symm

lemma isOpenMap_kleinPi : IsOpenMap kleinPi := by
  intro U hU
  change IsOpen (kleinPi ⁻¹' (kleinPi '' U))
  have hpre : kleinPi ⁻¹' (kleinPi '' U) = ⋃ p : ℤ × ℤ, kleinAct p '' U := by
    ext w
    simp only [mem_preimage, mem_image, mem_iUnion, kleinPi_eq_iff]
    constructor
    · rintro ⟨z, hz, p, rfl⟩; exact ⟨p, z, hz, rfl⟩
    · rintro ⟨p, z, hz, rfl⟩; exact ⟨z, hz, p, rfl⟩
  rw [hpre]
  exact isOpen_iUnion fun p => (homeomorph_kleinAct p).isOpenMap U hU

lemma kleinPi_injOn_ball (z₀ : ℂ) : InjOn kleinPi (ball z₀ (1 / 3 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ h
  obtain ⟨p, rfl⟩ := kleinPi_eq_iff.mp h
  by_contra hne
  have h1 : (1 : ℝ) ≤ dist (kleinAct p z₁) z₁ :=
    kleinAct_sep (fun hp => hne (by rw [hp, kleinAct_zero])) z₁
  have h2 : dist (kleinAct p z₁) z₁ < 2 / 3 :=
    calc dist (kleinAct p z₁) z₁
        ≤ dist (kleinAct p z₁) z₀ + dist z₀ z₁ := dist_triangle _ _ _
      _ = dist (kleinAct p z₁) z₀ + dist z₁ z₀ := by rw [dist_comm z₀ z₁]
      _ < 1 / 3 + 1 / 3 := add_lt_add hz₂ hz₁
      _ = 2 / 3 := by ring
  linarith

instance : T2Space KleinM := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  obtain ⟨z₁, rfl⟩ := kleinPi_surjective q₁
  obtain ⟨z₂, rfl⟩ := kleinPi_surjective q₂
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (⌊z₂.re - |z₁.re|⌋ - 2) (⌈z₂.re + |z₁.re|⌉ + 2)) ×ˢ
    (Finset.Icc (⌊z₂.im - z₁.im⌋ - 2) (⌈z₂.im - z₁.im⌉ + 2))
  have hout : ∀ p : ℤ × ℤ, p ∉ S → (1 : ℝ) ≤ dist (kleinAct p z₁) z₂ := by
    intro p hp
    rw [dist_eq_norm]
    by_contra hlt
    push Not at hlt
    have hre : |(kleinAct p z₁ - z₂).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
    have him : |(kleinAct p z₁ - z₂).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hlt
    simp only [sub_re, sub_im, kleinAct_re, kleinAct_im, abs_lt] at hre him
    have hsz : |(zSign p.2 : ℝ) * z₁.re| ≤ |z₁.re| := by
      rw [abs_mul]
      have : |(zSign p.2 : ℝ)| = 1 := by by_cases he : Even p.2 <;> simp [zSign, he]
      rw [this, one_mul]
    have hsz' := abs_le.mp hsz
    have hm1 : (⌊z₂.re - |z₁.re|⌋ - 2 : ℤ) ≤ p.1 := by
      have : ((⌊z₂.re - |z₁.re|⌋ - 2 : ℤ) : ℝ) < (p.1 : ℝ) := by
        push_cast; linarith [Int.floor_le (z₂.re - |z₁.re|)]
      exact le_of_lt (by exact_mod_cast this)
    have hm2 : p.1 ≤ ⌈z₂.re + |z₁.re|⌉ + 2 := by
      have : (p.1 : ℝ) < ((⌈z₂.re + |z₁.re|⌉ + 2 : ℤ) : ℝ) := by
        push_cast; linarith [Int.le_ceil (z₂.re + |z₁.re|)]
      exact le_of_lt (by exact_mod_cast this)
    have hn1 : (⌊z₂.im - z₁.im⌋ - 2 : ℤ) ≤ p.2 := by
      have : ((⌊z₂.im - z₁.im⌋ - 2 : ℤ) : ℝ) < (p.2 : ℝ) := by
        push_cast; linarith [Int.floor_le (z₂.im - z₁.im)]
      exact le_of_lt (by exact_mod_cast this)
    have hn2 : p.2 ≤ ⌈z₂.im - z₁.im⌉ + 2 := by
      have : (p.2 : ℝ) < ((⌈z₂.im - z₁.im⌉ + 2 : ℤ) : ℝ) := by
        push_cast; linarith [Int.le_ceil (z₂.im - z₁.im)]
      exact le_of_lt (by exact_mod_cast this)
    exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm2⟩,
      Finset.mem_Icc.mpr ⟨hn1, hn2⟩⟩)
  have hpos_all : ∀ p : ℤ × ℤ, 0 < dist (kleinAct p z₁) z₂ := fun p =>
    dist_pos.mpr fun heq => hne (by rw [← heq, kleinPi_kleinAct])
  obtain ⟨r, hr, hrle⟩ : ∃ r : ℝ, 0 < r ∧ ∀ p : ℤ × ℤ, 2 * r ≤ dist (kleinAct p z₁) z₂ := by
    by_cases hSe : S.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p => dist (kleinAct p z₁) z₂) hSe
      refine ⟨min (1 / 3) (dist (kleinAct p₀ z₁) z₂ / 3),
        lt_min (by norm_num) (by linarith [hpos_all p₀]), fun p => ?_⟩
      by_cases hpS : p ∈ S
      · have h1 := hmin p hpS
        have h2 : min (1 / 3) (dist (kleinAct p₀ z₁) z₂ / 3) ≤ dist (kleinAct p₀ z₁) z₂ / 3 :=
          min_le_right _ _
        have h3 := hpos_all p₀
        linarith
      · have h1 := hout p hpS
        have h2 : min (1 / 3) (dist (kleinAct p₀ z₁) z₂ / 3) ≤ 1 / 3 := min_le_left _ _
        linarith
    · refine ⟨1 / 3, by norm_num, fun p => ?_⟩
      have hpS : p ∉ S := fun h => hSe ⟨p, h⟩
      linarith [hout p hpS]
  refine ⟨kleinPi '' ball z₁ r, kleinPi '' ball z₂ r,
    isOpenMap_kleinPi _ isOpen_ball, isOpenMap_kleinPi _ isOpen_ball,
    mem_image_of_mem _ (mem_ball_self hr), mem_image_of_mem _ (mem_ball_self hr),
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  obtain ⟨p, rfl⟩ := kleinPi_eq_iff.mp heq.symm
  have hd1 : dist (kleinAct p w₁) (kleinAct p z₁) < r := by rwa [dist_kleinAct]
  have hd : dist (kleinAct p z₁) z₂ < 2 * r :=
    calc dist (kleinAct p z₁) z₂
        ≤ dist (kleinAct p z₁) (kleinAct p w₁) + dist (kleinAct p w₁) z₂ := dist_triangle _ _ _
      _ = dist (kleinAct p w₁) (kleinAct p z₁) + dist (kleinAct p w₁) z₂ := by rw [dist_comm]
      _ < r + r := add_lt_add hd1 hw₂
      _ = 2 * r := by ring
  linarith [hrle p]

instance : SecondCountableTopology KleinM := by
  let B := TopologicalSpace.countableBasis ℂ
  have hbasis : TopologicalSpace.IsTopologicalBasis ((fun U => kleinPi '' U) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact isOpenMap_kleinPi U (TopologicalSpace.isOpen_of_mem_countableBasis hU)
    · intro q W hq hW
      obtain ⟨z, rfl⟩ := kleinPi_surjective q
      obtain ⟨U, hUB, hzU, hUW⟩ :=
        (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hq
          (hW.preimage continuous_kleinPi)
      exact ⟨kleinPi '' U, ⟨U, hUB, rfl⟩, mem_image_of_mem _ hzU, image_subset_iff.mpr hUW⟩
  exact ⟨⟨(fun U => kleinPi '' U) '' B,
    (TopologicalSpace.countable_countableBasis ℂ).image _, hbasis.eq_generateFrom⟩⟩

instance : CompactSpace KleinM := by
  refine ⟨?_⟩
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc 0 1 ×ˢ Icc 0 1)
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hcov : (univ : Set KleinM) = kleinPi '' K := by
    ext q
    simp only [mem_univ, true_iff]
    obtain ⟨z, rfl⟩ := kleinPi_surjective q
    let n : ℤ := -⌊z.im⌋
    let x₁ : ℝ := (zSign n : ℝ) * z.re
    let m : ℤ := -⌊x₁⌋
    let w : ℂ := kleinAct (m, n) z
    refine ⟨w, ⟨(w.re, w.im), ⟨?_, ?_⟩, by simp⟩, kleinPi_kleinAct (m, n) z⟩
    · simp only [w, kleinAct_re, m, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le x₁], by linarith [Int.lt_floor_add_one x₁]⟩
    · simp only [w, kleinAct_im, n, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le z.im], by linarith [Int.lt_floor_add_one z.im]⟩
  rw [hcov]
  exact hKc.image continuous_kleinPi

instance : ConnectedSpace KleinM where
  toNonempty := ⟨kleinPi 0⟩
  isPreconnected_univ := by
    have h := isPreconnected_univ.image kleinPi continuous_kleinPi.continuousOn
    rwa [image_univ, kleinPi_surjective.range_eq] at h

/-! #### Coordinate charts and smooth atlas on `K^2` -/

/-- `C` to `Fin 2 -> R`. -/
def cToFin2 (z : ℂ) : Fin 2 → ℝ := fun i => if i.1 = 0 then z.re else z.im

/-- `(Fin 2 -> R)` to `C`. -/
noncomputable def fin2ToC (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * I

lemma fin2ToC_cToFin2 (z : ℂ) : fin2ToC (cToFin2 z) = z := by
  apply Complex.ext <;> simp [fin2ToC, cToFin2]

lemma cToFin2_fin2ToC (v : Fin 2 → ℝ) : cToFin2 (fin2ToC v) = v := by
  ext i; fin_cases i <;> simp [cToFin2, fin2ToC]

lemma contDiff_cToFin2 {k : WithTop ℕ∞} : ContDiff ℝ k cToFin2 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

lemma contDiff_fin2ToC {k : WithTop ℕ∞} : ContDiff ℝ k fin2ToC := by
  unfold fin2ToC
  have h0 : ContDiff ℝ k (fun v : Fin 2 → ℝ => (v 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)
  have h1 : ContDiff ℝ k (fun v : Fin 2 → ℝ => (v 1 : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const
  exact h0.add h1

noncomputable def homeomorph_cToFin2 : Homeomorph ℂ (Fin 2 → ℝ) where
  toFun := cToFin2
  invFun := fin2ToC
  left_inv := fin2ToC_cToFin2
  right_inv := cToFin2_fin2ToC
  continuous_toFun := (contDiff_cToFin2 (k := ⊤)).continuous
  continuous_invFun := (contDiff_fin2ToC (k := ⊤)).continuous

/-- Local inverse of `kleinPi` on `kleinPi '' ball z₀ (1/3)`. -/
noncomputable def kleinLocInv (z₀ : ℂ) (q : KleinM) : ℂ := by
  classical
  exact if h : ∃ z ∈ ball z₀ (1 / 3 : ℝ), kleinPi z = q then Classical.choose h else z₀

lemma kleinLocInv_eq (z₀ : ℂ) {z : ℂ} (hz : z ∈ ball z₀ (1 / 3 : ℝ)) :
    kleinLocInv z₀ (kleinPi z) = z := by
  classical
  have hex : ∃ w ∈ ball z₀ (1 / 3 : ℝ), kleinPi w = kleinPi z := ⟨z, hz, rfl⟩
  simp only [kleinLocInv, dif_pos hex]
  obtain ⟨hw, hpeq⟩ := Classical.choose_spec hex
  exact kleinPi_injOn_ball z₀ hw hz hpeq

/-- Coordinate chart `kleinPi '' ball z₀ (1/3) -> Fin 2 -> R` on `K^2`. -/
noncomputable def kleinChart (z₀ : ℂ) : OpenPartialHomeomorph KleinM (Fin 2 → ℝ) where
  toFun q := cToFin2 (kleinLocInv z₀ q)
  invFun v := kleinPi (fin2ToC v)
  source := kleinPi '' ball z₀ (1 / 3 : ℝ)
  target := fin2ToC ⁻¹' ball z₀ (1 / 3 : ℝ)
  map_source' := by
    rintro _ ⟨z, hz, rfl⟩
    change fin2ToC (cToFin2 (kleinLocInv z₀ (kleinPi z))) ∈ ball z₀ (1 / 3 : ℝ)
    rwa [kleinLocInv_eq z₀ hz, fin2ToC_cToFin2]
  map_target' v hv := ⟨fin2ToC v, hv, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    simp [kleinLocInv_eq z₀ hz, fin2ToC_cToFin2]
  right_inv' v hv := by
    simp [kleinLocInv_eq z₀ hv, cToFin2_fin2ToC]
  open_source := isOpenMap_kleinPi _ isOpen_ball
  open_target := isOpen_ball.preimage homeomorph_cToFin2.symm.continuous
  continuousOn_toFun := by
    rw [_root_.continuousOn_iff]
    rintro _ ⟨z, hz, rfl⟩ V hV hmem
    simp only [kleinLocInv_eq z₀ hz] at hmem
    let W := ball z₀ (1 / 3 : ℝ) ∩ cToFin2 ⁻¹' V
    have hWo : IsOpen W := isOpen_ball.inter (hV.preimage homeomorph_cToFin2.continuous)
    refine ⟨kleinPi '' W, isOpenMap_kleinPi _ hWo, mem_image_of_mem _ ⟨hz, hmem⟩, ?_⟩
    rintro _ ⟨⟨w, ⟨hw1, hw2⟩, rfl⟩, _⟩
    simpa [kleinLocInv_eq z₀ hw1] using hw2
  continuousOn_invFun := (continuous_kleinPi.comp homeomorph_cToFin2.symm.continuous).continuousOn

lemma mem_kleinChart_source (z₀ : ℂ) : kleinPi z₀ ∈ (kleinChart z₀).source :=
  mem_image_of_mem _ (mem_ball_self (by norm_num))

lemma kleinChart_apply (z₀ : ℂ) {z : ℂ} (hz : z ∈ ball z₀ (1 / 3 : ℝ)) :
    kleinChart z₀ (kleinPi z) = cToFin2 z := by
  change cToFin2 (kleinLocInv z₀ (kleinPi z)) = cToFin2 z
  rw [kleinLocInv_eq z₀ hz]

/-- Local deck shift lemma: if `kleinPi z ∈ kleinPi '' ball z₂ (1/3)`, then near `z`,
`kleinLocInv z₂ ∘ kleinPi = kleinAct p` for a single `p : Z x Z`. -/
lemma local_deck_eq {z z₂ : ℂ} (h : kleinPi z ∈ kleinPi '' ball z₂ (1 / 3 : ℝ)) :
    ∃ (p : ℤ × ℤ) (r : ℝ), 0 < r ∧
      ∀ w ∈ ball z r, kleinAct p w ∈ ball z₂ (1 / 3 : ℝ) ∧
        kleinLocInv z₂ (kleinPi w) = kleinAct p w := by
  obtain ⟨u, hu, heq⟩ := h
  obtain ⟨p, rfl⟩ := kleinPi_eq_iff.mp heq.symm
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage (homeomorph_kleinAct p).continuous) z hu
  refine ⟨p, r, hr, fun w hw => ?_⟩
  have hpw : kleinAct p w ∈ ball z₂ (1 / 3 : ℝ) := hsub hw
  refine ⟨hpw, ?_⟩
  rw [← kleinPi_kleinAct p w, kleinLocInv_eq z₂ hpw]

/-- The standard smooth atlas on the Klein bottle `K^2`. -/
noncomputable def kleinAtlas : SmoothAtlas 2 KleinM where
  Idx := ℂ
  chart := kleinChart
  covers q := by obtain ⟨z, rfl⟩ := kleinPi_surjective q; exact ⟨z, mem_kleinChart_source z⟩
  smooth_transition z₁ z₂ := by
    intro v ⟨hv1, hv2⟩
    obtain ⟨p, r, hr, hloc⟩ := local_deck_eq (z := fin2ToC v) (z₂ := z₂) hv2
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : Fin 2 → ℝ => cToFin2 (kleinAct p (fin2ToC u))) v :=
      ((contDiff_cToFin2.comp (contDiff_kleinAct p)).comp contDiff_fin2ToC).contDiffAt
    refine (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_ball.preimage homeomorph_cToFin2.symm.continuous).mem_nhds
      (mem_ball_self hr)] with u hu
    change cToFin2 (kleinLocInv z₂ (kleinPi (fin2ToC u))) = _
    rw [(hloc (fin2ToC u) hu).2]

/-! #### Explicit non-trivial smooth `1`-foliation on `K^2` (vertical foliation) -/

/-- `(im z, re z)` coordinate map `C <-> (Fin 1 -> R) x (Fin 1 -> R)`. -/
def cToFoli2 (z : ℂ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => z.im, fun _ => z.re)

noncomputable def foli2ToC (w : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℂ :=
  (w.2 0 : ℂ) + (w.1 0 : ℂ) * I

lemma foli2ToC_cToFoli2 (z : ℂ) : foli2ToC (cToFoli2 z) = z := by
  apply Complex.ext <;> simp [foli2ToC, cToFoli2]

lemma cToFoli2_foli2ToC (w : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : cToFoli2 (foli2ToC w) = w := by
  refine Prod.ext (by ext a; fin_cases a; simp [cToFoli2, foli2ToC])
    (by ext a; fin_cases a; simp [cToFoli2, foli2ToC])

lemma contDiff_cToFoli2 {k : WithTop ℕ∞} : ContDiff ℝ k cToFoli2 :=
  (contDiff_pi.mpr fun _ => Complex.imCLM.contDiff).prodMk
    (contDiff_pi.mpr fun _ => Complex.reCLM.contDiff)

lemma contDiff_foli2ToC {k : WithTop ℕ∞} : ContDiff ℝ k foli2ToC := by
  unfold foli2ToC
  have h1 : ContDiff ℝ k (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (w.2 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)
  have h2 : ContDiff ℝ k (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (w.1 0 : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_fst)).mul contDiff_const
  exact h1.add h2

noncomputable def kleinVertChart (z₀ : ℂ) :
    OpenPartialHomeomorph KleinM ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  (kleinChart z₀).trans
    { toFun := fun v => cToFoli2 (fin2ToC v)
      invFun := fun w => cToFin2 (foli2ToC w)
      source := univ
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => trivial
      left_inv' := fun v _ => by rw [foli2ToC_cToFoli2, cToFin2_fin2ToC]
      right_inv' := fun w _ => by rw [fin2ToC_cToFin2, cToFoli2_foli2ToC]
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := ((contDiff_cToFoli2 (k := ⊤)).comp contDiff_fin2ToC).continuous.continuousOn
      continuousOn_invFun := ((contDiff_cToFin2 (k := ⊤)).comp contDiff_foli2ToC).continuous.continuousOn }

/-- Explicit non-trivial smooth `1`-foliation on `K^2` witnessing non-vacuity. -/
noncomputable def kleinVertFoliation : SmoothFoliation kleinAtlas 1 where
  Idx := ℂ
  chart := kleinVertChart
  covers q := by
    obtain ⟨z, rfl⟩ := kleinPi_surjective q
    exact ⟨z, mem_kleinChart_source z, trivial⟩
  smooth_from_atlas z₂ z₁ := by
    have htr := kleinAtlas.smooth_transition z₁ z₂
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 2 → ℝ => cToFoli2 (fin2ToC v)) :=
      contDiff_cToFoli2.comp contDiff_fin2ToC
    exact (hf.comp_contDiffOn htr).mono fun v ⟨hv1, hv2⟩ => ⟨hv1, hv2.1⟩
  smooth_to_atlas z₁ z₂ := by
    have htr := kleinAtlas.smooth_transition z₁ z₂
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) => cToFin2 (foli2ToC w)) :=
      contDiff_cToFin2.comp contDiff_foli2ToC
    exact htr.comp hg.contDiffOn fun w ⟨hw1, hw2⟩ => ⟨hw1.2, hw2⟩
  leaf_preserving z₁ z₂ w hw1 hw2 := by
    have hw1' : foli2ToC w ∈ ball z₁ (1 / 3 : ℝ) := by
      have h : fin2ToC (cToFin2 (foli2ToC w)) ∈ ball z₁ (1 / 3 : ℝ) := hw1.2
      rwa [fin2ToC_cToFin2] at h
    have hw2' : kleinPi (foli2ToC w) ∈ kleinPi '' ball z₂ (1 / 3 : ℝ) := by
      have h : kleinPi (fin2ToC (cToFin2 (foli2ToC w))) ∈ kleinPi '' ball z₂ (1 / 3 : ℝ) := hw2.1
      rwa [fin2ToC_cToFin2] at h
    obtain ⟨p, r, hr, hloc⟩ := local_deck_eq hw2'
    let S : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      foli2ToC ⁻¹' (ball z₁ (1 / 3 : ℝ) ∩ ball (foli2ToC w) r)
    have hSo : IsOpen S := (isOpen_ball.inter isOpen_ball).preimage
      (contDiff_foli2ToC (k := ⊤)).continuous
    have hwS : w ∈ S := ⟨hw1', mem_ball_self hr⟩
    obtain ⟨U, V, hUo, hVo, hwU, hwV, hUV⟩ := isOpen_prod_iff.mp hSo w.1 w.2 hwS
    refine ⟨U, V, hUo, hVo, hwU, hwV, fun u hu => ?_, fun x₁ hx₁ x₂ hx₂ y hy => ?_⟩
    · obtain ⟨hu1, hu2⟩ := hUV hu
      refine ⟨⟨trivial, ?_⟩, ⟨?_, trivial⟩⟩
      · change fin2ToC (cToFin2 (foli2ToC u)) ∈ ball z₁ (1 / 3 : ℝ)
        rwa [fin2ToC_cToFin2]
      · change kleinPi (fin2ToC (cToFin2 (foli2ToC u))) ∈ kleinPi '' ball z₂ (1 / 3 : ℝ)
        rw [fin2ToC_cToFin2]
        exact ⟨kleinAct p (foli2ToC u), (hloc _ hu2).1, kleinPi_kleinAct _ _⟩
    · have eval_v : ∀ x ∈ U,
          (kleinVertChart z₂ ((kleinVertChart z₁).symm (x, y))).2 =
            fun _ => (zSign p.2 : ℝ) * y 0 + (p.1 : ℝ) := fun x hx => by
        have h1 := (hloc (foli2ToC (x, y)) (hUV ⟨hx, hy⟩).2).2
        change (cToFoli2 (fin2ToC (cToFin2 (kleinLocInv z₂
          (kleinPi (fin2ToC (cToFin2 (foli2ToC (x, y))))))))).2 = _
        rw [fin2ToC_cToFin2, fin2ToC_cToFin2, h1]
        ext a; change (kleinAct p (foli2ToC (x, y))).re = _
        simp [kleinAct_re, foli2ToC]
      rw [eval_v x₁ hx₁, eval_v x₂ hx₂]

/-! #### Product smooth atlas and irrational `1`-foliation without compact leaves on `K^2 x K^2` -/

lemma finSplit_finCombine {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    finSplit (finCombine u v) = (u, v) := by
  refine Prod.ext (by ext a; simp [finSplit, finCombine])
    (by ext b; simp [finSplit, finCombine])

lemma finCombine_finSplit {m n : ℕ} (w : Fin (m + n) → ℝ) :
    finCombine (finSplit w).1 (finSplit w).2 = w := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [finCombine, finSplit]

lemma contDiff_finCombine {m n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × (Fin n → ℝ) => finCombine p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have h : (fun x : (Fin m → ℝ) × (Fin n → ℝ) => finCombine x.1 x.2 (Fin.castAdd n a)) =
        fun x => x.1 a := funext fun x => by simp [finCombine]
    rw [h]; exact (contDiff_apply ℝ ℝ a).comp contDiff_fst
  · have h : (fun x : (Fin m → ℝ) × (Fin n → ℝ) => finCombine x.1 x.2 (Fin.natAdd m b)) =
        fun x => x.2 b := funext fun x => by simp [finCombine]
    rw [h]; exact (contDiff_apply ℝ ℝ b).comp contDiff_snd

lemma contDiff_finSplit {m n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (finSplit (m := m) (n := n)) :=
  (contDiff_pi.mpr fun a => contDiff_apply ℝ ℝ (Fin.castAdd n a)).prodMk
    (contDiff_pi.mpr fun b => contDiff_apply ℝ ℝ (Fin.natAdd m b))

/-- Product chart on `K^2 x K^2`. -/
noncomputable def kleinProdChart (p : ℂ × ℂ) : OpenPartialHomeomorph (KleinM × KleinM) (Fin 4 → ℝ) where
  toFun q := finCombine (kleinChart p.1 q.1) (kleinChart p.2 q.2)
  invFun w := ((kleinChart p.1).symm (finSplit (m := 2) (n := 2) w).1,
    (kleinChart p.2).symm (finSplit (m := 2) (n := 2) w).2)
  source := (kleinChart p.1).source ×ˢ (kleinChart p.2).source
  target := {w : Fin 4 → ℝ |
    (finSplit (m := 2) (n := 2) w).1 ∈ (kleinChart p.1).target ∧
    (finSplit (m := 2) (n := 2) w).2 ∈ (kleinChart p.2).target}
  map_source' := fun _ ⟨h1, h2⟩ => by
    change (finSplit (m := 2) (n := 2) (finCombine _ _)).1 ∈ _ ∧
      (finSplit (m := 2) (n := 2) (finCombine _ _)).2 ∈ _
    rw [finSplit_finCombine]
    exact ⟨(kleinChart p.1).map_source h1, (kleinChart p.2).map_source h2⟩
  map_target' := fun _ ⟨h1, h2⟩ =>
    ⟨(kleinChart p.1).map_target h1, (kleinChart p.2).map_target h2⟩
  left_inv' := fun q ⟨h1, h2⟩ => by
    rw [finSplit_finCombine, (kleinChart p.1).left_inv h1, (kleinChart p.2).left_inv h2]
  right_inv' := fun w ⟨h1, h2⟩ => by
    rw [(kleinChart p.1).right_inv h1, (kleinChart p.2).right_inv h2,
      finCombine_finSplit (m := 2) (n := 2)]
  open_source := (kleinChart p.1).open_source.prod (kleinChart p.2).open_source
  open_target := by
    have hc : Continuous (finSplit (m := 2) (n := 2)) := (contDiff_finSplit (k := ⊤)).continuous
    exact ((kleinChart p.1).open_target.preimage (continuous_fst.comp hc)).inter
      ((kleinChart p.2).open_target.preimage (continuous_snd.comp hc))
  continuousOn_toFun := by
    have hc : Continuous (fun uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) => finCombine uv.1 uv.2) :=
      (contDiff_finCombine (k := ⊤)).continuous
    exact hc.comp_continuousOn
      (((kleinChart p.1).continuousOn.comp continuous_fst.continuousOn fun _ h => h.1).prodMk
       ((kleinChart p.2).continuousOn.comp continuous_snd.continuousOn fun _ h => h.2))
  continuousOn_invFun := by
    have hc : Continuous (finSplit (m := 2) (n := 2)) := (contDiff_finSplit (k := ⊤)).continuous
    exact ((kleinChart p.1).continuousOn_symm.comp
        (continuous_fst.comp hc).continuousOn fun _ h => h.1).prodMk
      ((kleinChart p.2).continuousOn_symm.comp
        (continuous_snd.comp hc).continuousOn fun _ h => h.2)

/-- Canonical product smooth atlas on `K^2 x K^2`. -/
noncomputable def kleinProdAtlas : SmoothAtlas 4 (KleinM × KleinM) where
  Idx := ℂ × ℂ
  chart := kleinProdChart
  covers q := by
    obtain ⟨z₁, hz₁⟩ := kleinPi_surjective q.1
    obtain ⟨z₂, hz₂⟩ := kleinPi_surjective q.2
    exact ⟨(z₁, z₂), hz₁ ▸ mem_kleinChart_source z₁, hz₂ ▸ mem_kleinChart_source z₂⟩
  smooth_transition p q := by
    have h1 := kleinAtlas.smooth_transition p.1 q.1
    have h2 := kleinAtlas.smooth_transition p.2 q.2
    have hf1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Fin 4 → ℝ => kleinChart q.1 ((kleinChart p.1).symm (finSplit (m := 2) (n := 2) w).1))
        ((kleinProdChart p).target ∩ (kleinProdChart p).symm ⁻¹' (kleinProdChart q).source) :=
      h1.comp (contDiff_fst.comp (contDiff_finSplit (m := 2) (n := 2))).contDiffOn
        fun w ⟨hw1, hw2⟩ => ⟨hw1.1, hw2.1⟩
    have hf2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Fin 4 → ℝ => kleinChart q.2 ((kleinChart p.2).symm (finSplit (m := 2) (n := 2) w).2))
        ((kleinProdChart p).target ∩ (kleinProdChart p).symm ⁻¹' (kleinProdChart q).source) :=
      h2.comp (contDiff_snd.comp (contDiff_finSplit (m := 2) (n := 2))).contDiffOn
        fun w ⟨hw1, hw2⟩ => ⟨hw1.2, hw2.2⟩
    exact contDiff_finCombine.comp_contDiffOn (hf1.prodMk hf2)

lemma isProductAtlas_kleinProdAtlas :
    IsProductAtlas kleinAtlas kleinAtlas kleinProdAtlas := fun i j l =>
  ⟨kleinProdAtlas.smooth_transition (i, j) l, kleinProdAtlas.smooth_transition l (i, j)⟩

/-- Linear isomorphism `C x C <-> (Fin 1 -> R) x (Fin 3 -> R)` straightening the irrational
vector field `(i, sqrt(2) * i)` on `C x C`. -/
noncomputable def prodToFoli (z : ℂ × ℂ) : (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
  (fun _ => z.1.im,
   fun k => if k.1 = 0 then z.1.re else if k.1 = 1 then z.2.re else z.2.im - √2 * z.1.im)

noncomputable def foliToProd (w : (Fin 1 → ℝ) × (Fin 3 → ℝ)) : ℂ × ℂ :=
  ((w.2 0 : ℂ) + (w.1 0 : ℂ) * I,
   (w.2 1 : ℂ) + ((w.2 2 + √2 * w.1 0 : ℝ) : ℂ) * I)

lemma foliToProd_prodToFoli (z : ℂ × ℂ) : foliToProd (prodToFoli z) = z := by
  ext <;> simp [foliToProd, prodToFoli]

lemma prodToFoli_foliToProd (w : (Fin 1 → ℝ) × (Fin 3 → ℝ)) : prodToFoli (foliToProd w) = w := by
  refine Prod.ext (by ext a; fin_cases a; simp [prodToFoli, foliToProd])
    (by ext k; fin_cases k <;> simp [prodToFoli, foliToProd])

lemma contDiff_prodToFoli {k : WithTop ℕ∞} : ContDiff ℝ k prodToFoli := by
  refine (contDiff_pi.mpr fun _ => Complex.imCLM.contDiff.comp contDiff_fst).prodMk ?_
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact (Complex.imCLM.contDiff.comp contDiff_snd).sub
      (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst))

lemma contDiff_foliToProd {k : WithTop ℕ∞} : ContDiff ℝ k foliToProd := by
  unfold foliToProd
  have ht : ContDiff ℝ k (fun w : (Fin 1 → ℝ) × (Fin 3 → ℝ) => w.1 0) :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_fst
  have hu : ∀ j : Fin 3, ContDiff ℝ k (fun w : (Fin 1 → ℝ) × (Fin 3 → ℝ) => w.2 j) :=
    fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd
  have hc1 : ContDiff ℝ k (fun w : (Fin 1 → ℝ) × (Fin 3 → ℝ) => (w.2 0 : ℂ) + (w.1 0 : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp (hu 0)).add
      ((Complex.ofRealCLM.contDiff.comp ht).mul contDiff_const)
  have hc2 : ContDiff ℝ k (fun w : (Fin 1 → ℝ) × (Fin 3 → ℝ) =>
      (w.2 1 : ℂ) + ((w.2 2 + √2 * w.1 0 : ℝ) : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp (hu 1)).add
      ((Complex.ofRealCLM.contDiff.comp ((hu 2).add (contDiff_const.mul ht))).mul contDiff_const)
  exact hc1.prodMk hc2

noncomputable def fin4ToC2 (w : Fin 4 → ℝ) : ℂ × ℂ :=
  (fin2ToC (finSplit (m := 2) (n := 2) w).1, fin2ToC (finSplit (m := 2) (n := 2) w).2)

def c2ToFin4 (z : ℂ × ℂ) : Fin 4 → ℝ :=
  finCombine (cToFin2 z.1) (cToFin2 z.2)

lemma fin4ToC2_c2ToFin4 (z : ℂ × ℂ) : fin4ToC2 (c2ToFin4 z) = z := by
  simp [fin4ToC2, c2ToFin4, finSplit_finCombine, fin2ToC_cToFin2]

lemma c2ToFin4_fin4ToC2 (w : Fin 4 → ℝ) : c2ToFin4 (fin4ToC2 w) = w := by
  simp [fin4ToC2, c2ToFin4, cToFin2_fin2ToC, finCombine_finSplit (m := 2) (n := 2)]

lemma contDiff_fin4ToC2 {k : WithTop ℕ∞} : ContDiff ℝ k fin4ToC2 :=
  (contDiff_fin2ToC.comp (contDiff_fst.comp (contDiff_finSplit (m := 2) (n := 2)))).prodMk
    (contDiff_fin2ToC.comp (contDiff_snd.comp (contDiff_finSplit (m := 2) (n := 2))))

lemma contDiff_c2ToFin4 {k : WithTop ℕ∞} : ContDiff ℝ k c2ToFin4 :=
  (contDiff_finCombine (m := 2) (n := 2)).comp
    ((contDiff_cToFin2.comp contDiff_fst).prodMk (contDiff_cToFin2.comp contDiff_snd))

/-- Foliated chart on `K^2 x K^2` for the irrational Kronecker-lift `1`-foliation. -/
noncomputable def kleinIrrChart (p : ℂ × ℂ) :
    OpenPartialHomeomorph (KleinM × KleinM) ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
  (kleinProdChart p).trans
    { toFun := fun w => prodToFoli (fin4ToC2 w)
      invFun := fun u => c2ToFin4 (foliToProd u)
      source := univ
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => trivial
      left_inv' := fun w _ => by rw [foliToProd_prodToFoli, c2ToFin4_fin4ToC2]
      right_inv' := fun u _ => by rw [fin4ToC2_c2ToFin4, prodToFoli_foliToProd]
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := ((contDiff_prodToFoli (k := ⊤)).comp contDiff_fin4ToC2).continuous.continuousOn
      continuousOn_invFun := ((contDiff_c2ToFin4 (k := ⊤)).comp contDiff_foliToProd).continuous.continuousOn }

lemma kleinIrrChart_symm (p : ℂ × ℂ) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    (kleinIrrChart p).symm u = (kleinPi (foliToProd u).1, kleinPi (foliToProd u).2) := by
  change ((kleinChart p.1).symm (finSplit (m := 2) (n := 2) (c2ToFin4 (foliToProd u))).1,
    (kleinChart p.2).symm (finSplit (m := 2) (n := 2) (c2ToFin4 (foliToProd u))).2) = _
  simp only [c2ToFin4, finSplit_finCombine]
  change (kleinPi (fin2ToC (cToFin2 _)), kleinPi (fin2ToC (cToFin2 _))) = _
  rw [fin2ToC_cToFin2, fin2ToC_cToFin2]

lemma mem_kleinIrrChart_target (p : ℂ × ℂ) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    u ∈ (kleinIrrChart p).target ↔
      (foliToProd u).1 ∈ ball p.1 (1 / 3 : ℝ) ∧ (foliToProd u).2 ∈ ball p.2 (1 / 3 : ℝ) := by
  change True ∧
    (fin2ToC (finSplit (m := 2) (n := 2) (c2ToFin4 (foliToProd u))).1 ∈ ball p.1 (1 / 3 : ℝ) ∧
     fin2ToC (finSplit (m := 2) (n := 2) (c2ToFin4 (foliToProd u))).2 ∈ ball p.2 (1 / 3 : ℝ)) ↔ _
  simp only [true_and, c2ToFin4, finSplit_finCombine, fin2ToC_cToFin2]

/-- Smooth `1`-foliation on `K^2 x K^2` along `(i, sqrt(2) * i)`. -/
noncomputable def kleinIrrFoliation : SmoothFoliation kleinProdAtlas 1 where
  Idx := ℂ × ℂ
  chart := kleinIrrChart
  covers q := by
    obtain ⟨p, hp⟩ := kleinProdAtlas.covers q
    exact ⟨p, hp, trivial⟩
  smooth_from_atlas q p :=
    ((contDiff_prodToFoli.comp contDiff_fin4ToC2).comp_contDiffOn
      (kleinProdAtlas.smooth_transition p q)).mono fun w ⟨hw1, hw2⟩ => ⟨hw1, hw2.1⟩
  smooth_to_atlas p q :=
    (kleinProdAtlas.smooth_transition p q).comp
      (contDiff_c2ToFin4.comp contDiff_foliToProd).contDiffOn
      fun u ⟨hu1, hu2⟩ => ⟨hu1.2, hu2⟩
  leaf_preserving p q w hw1 hw2 := by
    obtain ⟨hb1, hb2⟩ := (mem_kleinIrrChart_target p w).mp hw1
    rw [kleinIrrChart_symm] at hw2
    obtain ⟨⟨hq1, hq2⟩, _⟩ := hw2
    obtain ⟨g₁, r₁, hr₁, hloc₁⟩ := local_deck_eq hq1
    obtain ⟨g₂, r₂, hr₂, hloc₂⟩ := local_deck_eq hq2
    let S : Set ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
      foliToProd ⁻¹'
        ((ball p.1 (1 / 3 : ℝ) ∩ ball (foliToProd w).1 r₁) ×ˢ
         (ball p.2 (1 / 3 : ℝ) ∩ ball (foliToProd w).2 r₂))
    have hSo : IsOpen S :=
      ((isOpen_ball.inter isOpen_ball).prod (isOpen_ball.inter isOpen_ball)).preimage
        (contDiff_foliToProd (k := ⊤)).continuous
    have hwS : w ∈ S := ⟨⟨hb1, mem_ball_self hr₁⟩, ⟨hb2, mem_ball_self hr₂⟩⟩
    obtain ⟨U, V, hUo, hVo, hwU, hwV, hUV⟩ := isOpen_prod_iff.mp hSo w.1 w.2 hwS
    refine ⟨U, V, hUo, hVo, hwU, hwV, fun u hu => ?_, fun x₁ hx₁ x₂ hx₂ y hy => ?_⟩
    · obtain ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩ := hUV hu
      refine ⟨(mem_kleinIrrChart_target p u).mpr ⟨hu1a, hu2a⟩, ?_⟩
      rw [mem_preimage, kleinIrrChart_symm]
      exact ⟨⟨⟨kleinAct g₁ (foliToProd u).1, (hloc₁ _ hu1b).1, kleinPi_kleinAct _ _⟩,
        ⟨kleinAct g₂ (foliToProd u).2, (hloc₂ _ hu2b).1, kleinPi_kleinAct _ _⟩⟩, trivial⟩
    · have eval_snd : ∀ x ∈ U,
          (kleinIrrChart q ((kleinIrrChart p).symm (x, y))).2 =
            fun k : Fin 3 =>
              if k.1 = 0 then (zSign g₁.2 : ℝ) * y 0 + (g₁.1 : ℝ)
              else if k.1 = 1 then (zSign g₂.2 : ℝ) * y 1 + (g₂.1 : ℝ)
              else y 2 + (g₂.2 : ℝ) - √2 * (g₁.2 : ℝ) := fun x hx => by
        have hmem_xy : (x, y) ∈ U ×ˢ V := ⟨hx, hy⟩
        obtain ⟨⟨_, h1b⟩, ⟨_, h2b⟩⟩ := hUV hmem_xy
        have e1 := (hloc₁ (foliToProd (x, y)).1 h1b).2
        have e2 := (hloc₂ (foliToProd (x, y)).2 h2b).2
        rw [kleinIrrChart_symm]
        change (prodToFoli (fin4ToC2 (finCombine (cToFin2 (kleinLocInv q.1 _))
          (cToFin2 (kleinLocInv q.2 _))))).2 = _
        simp only [e1, e2, fin4ToC2, finSplit_finCombine, fin2ToC_cToFin2]
        ext k
        fin_cases k
        · simp [prodToFoli, kleinAct_re, foliToProd]
        · simp [prodToFoli, kleinAct_re, foliToProd]
        · simp only [prodToFoli, OfNat.ofNat_ne_zero, ↓reduceIte,
            (by norm_num : (2 : ℕ) ≠ 1), kleinAct_im, foliToProd]
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          ring
      rw [eval_snd x₁ hx₁, eval_snd x₂ hx₂]

/-- The irrational orbit in `K^2 x K^2` through `(kleinPi z₁, kleinPi z₂)`. -/
def irrOrbit (z₁ z₂ : ℂ) : Set (KleinM × KleinM) :=
  {q | ∃ t : ℝ, q = (kleinPi (z₁ + (t : ℂ) * I), kleinPi (z₂ + ((√2 * t : ℝ) : ℂ) * I))}

lemma irrOrbit_eq_leaf (z₁ z₂ : ℂ) :
    {q | PlaqueConnected kleinIrrFoliation (kleinPi z₁, kleinPi z₂) q} = irrOrbit z₁ z₂ := by
  have plaque_step : ∀ (w₁ w₂ : ℂ) (t : ℝ), |t| < 1 / 6 →
      ∃ P : Set (KleinM × KleinM), IsPlaque kleinIrrFoliation P ∧
        (kleinPi w₁, kleinPi w₂) ∈ P ∧
        (kleinPi (w₁ + (t : ℂ) * I), kleinPi (w₂ + ((√2 * t : ℝ) : ℂ) * I)) ∈ P := by
    intro w₁ w₂ t ht
    let p : ℂ × ℂ := (w₁, w₂)
    let c : Fin 3 → ℝ := (prodToFoli p).2
    let U : Set (Fin 1 → ℝ) := {x | |x 0 - w₁.im| < 1 / 6}
    have hUo : IsOpen U :=
      isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const
    have hUc : IsConnected U := by
      refine ⟨⟨fun _ => w₁.im, by simp [U]⟩, ?_⟩
      have hconv : Convex ℝ U := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        change |a * x₁ 0 + b * x₂ 0 - w₁.im| < 1 / 6
        have heq : a * x₁ 0 + b * x₂ 0 - w₁.im = a * (x₁ 0 - w₁.im) + b * (x₂ 0 - w₁.im) := by
          linear_combination w₁.im * hab
        rw [heq]
        calc |a * (x₁ 0 - w₁.im) + b * (x₂ 0 - w₁.im)|
            ≤ |a * (x₁ 0 - w₁.im)| + |b * (x₂ 0 - w₁.im)| := abs_add_le _ _
          _ = a * |x₁ 0 - w₁.im| + b * |x₂ 0 - w₁.im| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ < a * (1 / 6) + b * (1 / 6) := by
              by_cases ha0 : a = 0
              · subst ha0; have hb1 : b = 1 := by linarith
                subst hb1; linarith [show |x₂ 0 - w₁.im| < 1 / 6 from hx₂]
              · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                have h1 : a * |x₁ 0 - w₁.im| < a * (1 / 6) :=
                  mul_lt_mul_of_pos_left hx₁ hap
                have h2 : b * |x₂ 0 - w₁.im| ≤ b * (1 / 6) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hx₂) hb
                linarith
          _ = 1 / 6 := by linear_combination (1 / 6 : ℝ) * hab
      exact hconv.isPreconnected
    have hsub : U ×ˢ ({c} : Set (Fin 3 → ℝ)) ⊆ (kleinIrrChart p).target := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      rw [mem_singleton_iff.mp hy, mem_kleinIrrChart_target]
      have hx' : |x 0 - w₁.im| < 1 / 6 := hx
      have hs2 : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hs2_nn : 0 ≤ √2 := Real.sqrt_nonneg 2
      have he1 : (foliToProd (x, c)).1 - w₁ = ((x 0 - w₁.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [foliToProd, c, prodToFoli, p]
      have he2 : (foliToProd (x, c)).2 - w₂ = ((√2 * (x 0 - w₁.im) : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [foliToProd, c, prodToFoli, p]
        · simp [foliToProd, c, prodToFoli, p]; ring
      constructor
      · rw [mem_ball, dist_eq_norm, he1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]; linarith
      · rw [mem_ball, dist_eq_norm, he2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hs2_nn]; nlinarith
    refine ⟨(kleinIrrChart p).symm '' (U ×ˢ {c}),
      ⟨p, U, c, hUo, hUc, hsub, rfl⟩, ?_, ?_⟩
    · refine ⟨(fun _ => w₁.im, c), ⟨by simp [U], rfl⟩, ?_⟩
      rw [kleinIrrChart_symm]
      have : foliToProd (fun _ => w₁.im, c) = (w₁, w₂) := foliToProd_prodToFoli (w₁, w₂)
      rw [this]
    · refine ⟨(fun _ => w₁.im + t, c), ⟨by simpa [U] using ht, rfl⟩, ?_⟩
      rw [kleinIrrChart_symm]
      have h1 : (foliToProd (fun _ => w₁.im + t, c)).1 = w₁ + (t : ℂ) * I := by
        apply Complex.ext <;> simp [foliToProd, c, prodToFoli, p]
      have h2 : (foliToProd (fun _ => w₁.im + t, c)).2 = w₂ + ((√2 * t : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [foliToProd, c, prodToFoli, p]
        · simp [foliToProd, c, prodToFoli, p]; ring
      rw [h1, h2]
  have pc_trans : ∀ a b d, PlaqueConnected kleinIrrFoliation a b →
      PlaqueConnected kleinIrrFoliation b d → PlaqueConnected kleinIrrFoliation a d := by
    rintro a b d ⟨r₁, P₁, hP₁, ha, hb, hch₁⟩ ⟨r₂, P₂, hP₂, hb', hd, hch₂⟩
    let Q : Fin (r₁ + 1 + r₂ + 1) → Set (KleinM × KleinM) := fun s =>
      if h : s.1 < r₁ + 1 then P₁ ⟨s.1, h⟩ else P₂ ⟨s.1 - (r₁ + 1), by omega⟩
    refine ⟨r₁ + 1 + r₂, Q, fun s => ?_, ?_, ?_, fun s => ?_⟩
    · dsimp only [Q]; split_ifs with h; exact hP₁ _; exact hP₂ _
    · simpa [Q] using ha
    · have hlt : ¬ (r₁ + 1 + r₂ < r₁ + 1) := by omega
      have he : (⟨r₁ + 1 + r₂ - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) = Fin.last r₂ := by
        ext; simp
      dsimp only [Q, Fin.last]; rw [dif_neg hlt, he]; exact hd
    · by_cases hs : s.1 < r₁
      · have h1 : s.1 < r₁ + 1 := by omega
        have h2 : s.1 + 1 < r₁ + 1 := by omega
        dsimp only [Q, Fin.val_castSucc, Fin.val_succ]
        rw [dif_pos h1, dif_pos h2]; exact hch₁ ⟨s.1, hs⟩
      · by_cases hse : s.1 = r₁
        · have h1 : s.1 < r₁ + 1 := by omega
          have h2 : ¬ (s.1 + 1 < r₁ + 1) := by omega
          dsimp only [Q, Fin.val_castSucc, Fin.val_succ]
          rw [dif_pos h1, dif_neg h2]
          have e1 : (⟨s.1, h1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by ext; exact hse
          have e2 : (⟨s.1 + 1 - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) = 0 := by ext; simp [hse]
          rw [e1, e2]; exact ⟨b, hb, hb'⟩
        · have h1 : ¬ (s.1 < r₁ + 1) := by omega
          have h2 : ¬ (s.1 + 1 < r₁ + 1) := by omega
          dsimp only [Q, Fin.val_castSucc, Fin.val_succ]
          rw [dif_neg h1, dif_neg h2]
          have hj : s.1 - (r₁ + 1) < r₂ := by omega
          have e2 : (⟨s.1 + 1 - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) =
              (⟨s.1 - (r₁ + 1), hj⟩ : Fin r₂).succ := by ext; simp; omega
          rw [e2]; exact hch₂ ⟨s.1 - (r₁ + 1), hj⟩
  ext q
  constructor
  · rintro ⟨r, P, hP, h0, hlast, hch⟩
    have plaque_sat : ∀ Q : Set (KleinM × KleinM), IsPlaque kleinIrrFoliation Q →
        ∀ a ∈ Q, a ∈ irrOrbit z₁ z₂ → ∀ b ∈ Q, b ∈ irrOrbit z₁ z₂ := by
      rintro Q ⟨p, U, c, _, _, _, rfl⟩ _ ⟨⟨x₁, y₁⟩, ⟨_, hy₁⟩, rfl⟩ ⟨t₁, ht₁⟩
        _ ⟨⟨x₂, y₂⟩, ⟨_, hy₂⟩, rfl⟩
      dsimp only at hy₁ hy₂
      have hp' : ℂ × ℂ := p
      rw [mem_singleton_iff.mp hy₁] at ht₁
      rw [mem_singleton_iff.mp hy₂]
      change (kleinIrrChart hp').symm (x₁, c) = _ at ht₁
      change (kleinIrrChart hp').symm (x₂, c) ∈ _
      simp only [kleinIrrChart_symm] at ht₁ ⊢
      obtain ⟨h1eq, h2eq⟩ := Prod.mk.inj ht₁
      obtain ⟨g₁, hg₁⟩ := kleinPi_eq_iff.mp h1eq.symm
      obtain ⟨g₂, hg₂⟩ := kleinPi_eq_iff.mp h2eq.symm
      refine ⟨t₁ + (x₂ 0 - x₁ 0), ?_⟩
      have he1 : (foliToProd (x₂, c)).1 =
          kleinAct g₁ (z₁ + ((t₁ + (x₂ 0 - x₁ 0) : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · have := congrArg Complex.re hg₁
          simpa [foliToProd, kleinAct_re] using this
        · have := congrArg Complex.im hg₁
          simp only [foliToProd, kleinAct_im, add_im, ofReal_im, mul_im, ofReal_re, I_im,
            mul_one, I_re, mul_zero, add_zero, zero_add] at this ⊢
          linarith
      have he2 : (foliToProd (x₂, c)).2 =
          kleinAct g₂ (z₂ + ((√2 * (t₁ + (x₂ 0 - x₁ 0)) : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · have := congrArg Complex.re hg₂
          simpa [foliToProd, kleinAct_re] using this
        · have := congrArg Complex.im hg₂
          simp only [foliToProd, kleinAct_im, add_im, ofReal_im, mul_im, ofReal_re, I_im,
            mul_one, I_re, mul_zero, add_zero, zero_add] at this ⊢
          linarith
      rw [he1, he2, kleinPi_kleinAct, kleinPi_kleinAct]
    have hall : ∀ k : ℕ, (hk : k < r + 1) → ∀ b ∈ P ⟨k, hk⟩, b ∈ irrOrbit z₁ z₂ := by
      intro k
      induction k with
      | zero =>
        intro hk b hb
        exact plaque_sat (P 0) (hP 0) (kleinPi z₁, kleinPi z₂) h0
          ⟨0, by simp⟩ b hb
      | succ k ih =>
        intro hk b hb
        obtain ⟨x, hx1, hx2⟩ := hch ⟨k, by omega⟩
        exact plaque_sat (P ⟨k + 1, hk⟩) (hP ⟨k + 1, hk⟩) x hx2
          (ih (by omega) x hx1) b hb
    exact hall r (Nat.lt_succ_self r) q hlast
  · rintro ⟨t, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (6 * |t|)
    have hNp : 0 < N := by
      have : (0 : ℝ) ≤ 6 * |t| := by positivity
      have : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt this hN
      exact_mod_cast this
    let δ : ℝ := t / (N : ℝ)
    have hδ : |δ| < 1 / 6 := by
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
      rw [abs_div, abs_of_pos hNr, div_lt_iff₀ hNr]; linarith
    have hind : ∀ k : ℕ, PlaqueConnected kleinIrrFoliation (kleinPi z₁, kleinPi z₂)
        (kleinPi (z₁ + (((k : ℝ) * δ : ℝ) : ℂ) * I),
         kleinPi (z₂ + ((√2 * ((k : ℝ) * δ) : ℝ) : ℂ) * I)) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨P, hP, h1, _⟩ := plaque_step z₁ z₂ 0 (by norm_num)
        refine ⟨0, fun _ => P, fun _ => hP, h1, by simpa using h1, fun s => Fin.elim0 s⟩
      | succ k ih =>
        obtain ⟨P, hP, h1, h2⟩ := plaque_step
          (z₁ + (((k : ℝ) * δ : ℝ) : ℂ) * I)
          (z₂ + ((√2 * ((k : ℝ) * δ) : ℝ) : ℂ) * I) δ hδ
        have hstep : PlaqueConnected kleinIrrFoliation
            (kleinPi (z₁ + (((k : ℝ) * δ : ℝ) : ℂ) * I),
             kleinPi (z₂ + ((√2 * ((k : ℝ) * δ) : ℝ) : ℂ) * I))
            (kleinPi (z₁ + ((((k + 1 : ℕ) : ℝ) * δ : ℝ) : ℂ) * I),
             kleinPi (z₂ + ((√2 * (((k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) * I)) := by
          refine ⟨0, fun _ => P, fun _ => hP, h1, ?_, fun s => Fin.elim0 s⟩
          have e1 : z₁ + (((k : ℝ) * δ : ℝ) : ℂ) * I + (δ : ℂ) * I =
              z₁ + ((((k + 1 : ℕ) : ℝ) * δ : ℝ) : ℂ) * I := by push_cast; ring
          have e2 : z₂ + ((√2 * ((k : ℝ) * δ) : ℝ) : ℂ) * I + ((√2 * δ : ℝ) : ℂ) * I =
              z₂ + ((√2 * (((k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ) * I := by push_cast; ring
          rwa [← e1, ← e2]
        exact pc_trans _ _ _ ih hstep
    have hNd : (N : ℝ) * δ = t := mul_div_cancel₀ t (by exact_mod_cast hNp.ne')
    simpa [hNd] using hind N

/-- Vertical circle projection `K^2 -> C`, `kleinPi z |-> exp(2 * pi * i * z.im)`. -/
noncomputable def kleinCircle : KleinM → ℂ :=
  Quotient.lift (fun z : ℂ => exp (2 * ↑π * I * (z.im : ℂ))) fun z w ⟨p, hp⟩ => by
    rw [hp, kleinAct_im]
    push_cast
    have : 2 * (π : ℂ) * I * ((z.im : ℂ) + (p.2 : ℂ)) =
        2 * (π : ℂ) * I * (z.im : ℂ) + (p.2 : ℂ) * (2 * (π : ℂ) * I) := by ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma continuous_kleinCircle : Continuous kleinCircle :=
  continuous_quot_lift _ (by fun_prop)

/-- Elementary irrationality of `sqrt(2)`. -/
lemma sqrt2_ne_int_div (a b : ℤ) (hb : b ≠ 0) : √2 ≠ (a : ℝ) / (b : ℝ) := by
  have nat_aux : ∀ m : ℕ, m ≠ 0 → ∀ n : ℕ, n * n ≠ 2 * (m * m) := fun m => by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm n h
      have hev : Even n := by
        have h2 : Even (n * n) := ⟨m * m, by omega⟩
        simpa [Nat.even_mul] using h2
      obtain ⟨k, rfl⟩ := hev
      have hk : m * m = 2 * (k * k) := by nlinarith
      have hkm : k < m := by nlinarith [Nat.pos_of_ne_zero hm]
      have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; exact hm hk
      exact ih k hkm hk0 m hk
  intro heq
  have hbr : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hsq : ((a : ℝ)) ^ 2 = 2 * ((b : ℝ)) ^ 2 := by
    have h1 : √2 * (b : ℝ) = (a : ℝ) := (eq_div_iff hbr).mp heq
    have h2 : (√2 * (b : ℝ)) ^ 2 = (a : ℝ) ^ 2 := congrArg (· ^ 2) h1
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2
    exact h2.symm
  have hsq_z : a * a = 2 * (b * b) := by
    have : ((a * a : ℤ) : ℝ) = ((2 * (b * b) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hsq_n : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    zify; simpa [Int.natAbs_mul_self] using hsq_z
  exact nat_aux b.natAbs (Int.natAbs_ne_zero.mpr hb) a.natAbs hsq_n

/-- Dirichlet approximation of `1/2` modulo `Z` by integer multiples of `sqrt(2)`. -/
lemma approx_half_by_int_sqrt2 {η : ℝ} (hη : 0 < η) :
    ∃ (m l : ℤ), |√2 * (m : ℝ) - (l : ℝ) - 1 / 2| < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNp : 0 < N := by
    have h0 : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hη) hN
    exact_mod_cast h0
  have hNinv : (1 : ℝ) / (N : ℝ) < η := by
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hη).mp hN
    linarith
  let f : Fin (N + 1) → Fin N := fun k =>
    let fr : ℝ := Int.fract (√2 * (k.1 : ℝ))
    ⟨⌊(N : ℝ) * fr⌋.toNat, by
      have hfr0 : 0 ≤ fr := Int.fract_nonneg _
      have hfr1 : fr < 1 := Int.fract_lt_one _
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
      have hnn : (0 : ℤ) ≤ ⌊(N : ℝ) * fr⌋ := Int.floor_nonneg.mpr (by positivity)
      have hlt : ⌊(N : ℝ) * fr⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by rw [Int.cast_natCast]; nlinarith)
      omega⟩
  obtain ⟨k₁, k₂, hne, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hdiff : |Int.fract (√2 * (k₂.1 : ℝ)) - Int.fract (√2 * (k₁.1 : ℝ))| < 1 / (N : ℝ) := by
    set a₁ := Int.fract (√2 * (k₁.1 : ℝ))
    set a₂ := Int.fract (√2 * (k₂.1 : ℝ))
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
    have hnn1 : (0 : ℤ) ≤ ⌊(N : ℝ) * a₁⌋ := Int.floor_nonneg.mpr (mul_nonneg hNr.le (Int.fract_nonneg _))
    have hnn2 : (0 : ℤ) ≤ ⌊(N : ℝ) * a₂⌋ := Int.floor_nonneg.mpr (mul_nonneg hNr.le (Int.fract_nonneg _))
    have heq_n : ⌊(N : ℝ) * a₁⌋.toNat = ⌊(N : ℝ) * a₂⌋.toNat := congrArg Fin.val hfeq
    have heq_z : ⌊(N : ℝ) * a₁⌋ = ⌊(N : ℝ) * a₂⌋ := by omega
    rw [abs_lt]
    have l1 := Int.floor_le ((N : ℝ) * a₁)
    have u1 := Int.lt_floor_add_one ((N : ℝ) * a₁)
    have l2 := Int.floor_le ((N : ℝ) * a₂)
    have u2 := Int.lt_floor_add_one ((N : ℝ) * a₂)
    rw [heq_z] at l1 u1
    exact ⟨by rw [neg_div', div_lt_iff₀ hNr]; linarith, by rw [lt_div_iff₀ hNr]; linarith⟩
  let d0 : ℤ := (k₂.1 : ℤ) - (k₁.1 : ℤ)
  have hd0 : d0 ≠ 0 := by
    intro h0; apply hne; ext; omega
  let q0 : ℤ := ⌊√2 * (k₂.1 : ℝ)⌋ - ⌊√2 * (k₁.1 : ℝ)⌋
  let s0 : ℝ := √2 * (d0 : ℝ) - (q0 : ℝ)
  have hs0_eq : s0 = Int.fract (√2 * (k₂.1 : ℝ)) - Int.fract (√2 * (k₁.1 : ℝ)) := by
    simp only [s0, d0, q0, Int.fract, Int.cast_sub, Int.cast_natCast]; ring
  have hs0_lt : |s0| < η := by rw [hs0_eq]; exact lt_trans hdiff hNinv
  have hs0_ne : s0 ≠ 0 := by
    intro h0
    have hrat : √2 = (q0 : ℝ) / (d0 : ℝ) := by
      have hdr : (d0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      rw [eq_div_iff hdr]; linarith [show √2 * (d0 : ℝ) - (q0 : ℝ) = 0 from h0]
    exact sqrt2_ne_int_div q0 d0 hd0 hrat
  obtain ⟨d, q, hpos, hlt⟩ : ∃ (d q : ℤ), 0 < √2 * (d : ℝ) - (q : ℝ) ∧
      √2 * (d : ℝ) - (q : ℝ) < η := by
    rcases lt_or_gt_of_ne hs0_ne with hneg | hpos
    · refine ⟨-d0, -q0, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith [(abs_lt.mp hs0_lt).1]
    · exact ⟨d0, q0, hpos, (abs_lt.mp hs0_lt).2⟩
  set step := √2 * (d : ℝ) - (q : ℝ)
  let r : ℤ := ⌊(1 / 2 : ℝ) / step⌋
  refine ⟨r * d, r * q, ?_⟩
  have heq : √2 * ((r * d : ℤ) : ℝ) - ((r * q : ℤ) : ℝ) - 1 / 2 = (r : ℝ) * step - 1 / 2 := by
    push_cast; ring
  rw [heq, abs_lt]
  have h1 : (r : ℝ) * step ≤ 1 / 2 := (le_div_iff₀ hpos).mp (Int.floor_le _)
  have h2 : 1 / 2 < ((r : ℝ) + 1) * step := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)
  constructor <;> linarith

/-- Every leaf of `kleinIrrFoliation` on `K^2 x K^2` is non-compact. -/
theorem kleinIrrFoliation_no_compact_leaf :
    ∀ L : Set (KleinM × KleinM), IsLeaf kleinIrrFoliation L → ¬ IsCompact L := by
  rintro L ⟨q₀, rfl⟩ hcomp
  obtain ⟨z₁, hz₁⟩ := kleinPi_surjective q₀.1
  obtain ⟨z₂, hz₂⟩ := kleinPi_surjective q₀.2
  have hq₀ : q₀ = (kleinPi z₁, kleinPi z₂) := Prod.ext hz₁.symm hz₂.symm
  rw [hq₀, irrOrbit_eq_leaf] at hcomp
  let Θ : KleinM × KleinM → ℂ × ℂ := fun q => (kleinCircle q.1, kleinCircle q.2)
  have hΘc : Continuous Θ :=
    (continuous_kleinCircle.comp continuous_fst).prodMk
      (continuous_kleinCircle.comp continuous_snd)
  have hclosed : IsClosed (Θ '' irrOrbit z₁ z₂) := (hcomp.image hΘc).isClosed
  let target : ℂ × ℂ :=
    (exp (2 * ↑π * I * (z₁.im : ℂ)), exp (2 * ↑π * I * ((z₂.im + 1 / 2 : ℝ) : ℂ)))
  have hnot_mem : target ∉ Θ '' irrOrbit z₁ z₂ := by
    rintro ⟨_, ⟨t, rfl⟩, heq⟩
    obtain ⟨he1, he2⟩ := Prod.mk.inj heq
    have h1 : exp (2 * ↑π * I * (t : ℂ)) = 1 := by
      change exp (2 * ↑π * I * ((z₁ + (t : ℂ) * I).im : ℂ)) =
        exp (2 * ↑π * I * (z₁.im : ℂ)) at he1
      have : exp (2 * ↑π * I * (z₁.im : ℂ)) * exp (2 * ↑π * I * (t : ℂ)) =
          exp (2 * ↑π * I * (z₁.im : ℂ)) * 1 := by
        rw [mul_one, ← exp_add, ← he1]
        congr 1; simp; ring
      exact mul_left_cancel₀ (exp_ne_zero _) this
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have htm : t = (m : ℝ) := by
      have hpi : (2 : ℂ) * ↑π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (t : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi (by linear_combination hm)
      exact_mod_cast this
    have h2 : exp (2 * ↑π * I * ((√2 * (m : ℝ) - 1 / 2 : ℝ) : ℂ)) = 1 := by
      change exp (2 * ↑π * I * ((z₂ + ((√2 * t : ℝ) : ℂ) * I).im : ℂ)) =
        exp (2 * ↑π * I * ((z₂.im + 1 / 2 : ℝ) : ℂ)) at he2
      have : exp (2 * ↑π * I * ((z₂.im + 1 / 2 : ℝ) : ℂ)) *
          exp (2 * ↑π * I * ((√2 * (m : ℝ) - 1 / 2 : ℝ) : ℂ)) =
          exp (2 * ↑π * I * ((z₂.im + 1 / 2 : ℝ) : ℂ)) * 1 := by
        rw [mul_one, ← exp_add, ← he2, htm]
        congr 1; simp; ring
      exact mul_left_cancel₀ (exp_ne_zero _) this
    rw [Complex.exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have hrel : √2 * (m : ℝ) - 1 / 2 = (n : ℝ) := by
      have hpi : (2 : ℂ) * ↑π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : ((√2 * (m : ℝ) - 1 / 2 : ℝ) : ℂ) = (n : ℂ) :=
        mul_left_cancel₀ hpi (by linear_combination hn)
      exact_mod_cast this
    by_cases hm0 : m = 0
    · simp only [hm0, Int.cast_zero, mul_zero, zero_sub] at hrel
      have : (2 * n : ℤ) = -1 := by
        have : ((2 * n : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · have hmr : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      have hrat : √2 = ((2 * n + 1 : ℤ) : ℝ) / ((2 * m : ℤ) : ℝ) := by
        rw [eq_div_iff (by push_cast; exact mul_ne_zero two_ne_zero hmr)]
        push_cast; linarith
      exact sqrt2_ne_int_div (2 * n + 1) (2 * m) (by omega) hrat
  have hcl : target ∈ closure (Θ '' irrOrbit z₁ z₂) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpi : 0 < Real.pi := Real.pi_pos
    have hη : 0 < min (1 / 4) (ε / (8 * Real.pi)) :=
      lt_min (by norm_num) (div_pos hε (by positivity))
    obtain ⟨m, l, hml⟩ := approx_half_by_int_sqrt2 hη
    refine ⟨Θ (kleinPi (z₁ + ((m : ℝ) : ℂ) * I),
        kleinPi (z₂ + ((√2 * (m : ℝ) : ℝ) : ℂ) * I)),
      mem_image_of_mem Θ ⟨(m : ℝ), rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · have he1 : kleinCircle (kleinPi (z₁ + ((m : ℝ) : ℂ) * I)) = target.1 := by
        change exp (2 * ↑π * I * ((z₁ + ((m : ℝ) : ℂ) * I).im : ℂ)) = _
        simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        push_cast
        have : 2 * (π : ℂ) * I * ((z₁.im : ℂ) + (m : ℂ)) =
            2 * (π : ℂ) * I * (z₁.im : ℂ) + (m : ℂ) * (2 * (π : ℂ) * I) := by ring
        rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only [Θ]; rw [dist_comm, he1, dist_self]; exact hε
    · set δ : ℝ := √2 * (m : ℝ) - (l : ℝ) - 1 / 2
      have hδ2 : |δ| < ε / (8 * Real.pi) := lt_of_lt_of_le hml (min_le_right _ _)
      have he2 : kleinCircle (kleinPi (z₂ + ((√2 * (m : ℝ) : ℝ) : ℂ) * I)) =
          target.2 * exp (2 * ↑π * I * (δ : ℂ)) := by
        change exp (2 * ↑π * I * ((z₂ + ((√2 * (m : ℝ) : ℝ) : ℂ) * I).im : ℂ)) = _
        simp only [target, δ, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero, ← exp_add]
        have : 2 * (π : ℂ) * I * ((z₂.im + √2 * (m : ℝ) : ℝ) : ℂ) =
            (2 * (π : ℂ) * I * ((z₂.im + 1 / 2 : ℝ) : ℂ) +
              2 * (π : ℂ) * I * ((√2 * (m : ℝ) - (l : ℝ) - 1 / 2 : ℝ) : ℂ)) +
              (l : ℂ) * (2 * (π : ℂ) * I) := by push_cast; ring
        rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only [Θ]; rw [dist_comm, he2, dist_eq_norm]
      have hsub : target.2 * exp (2 * ↑π * I * (δ : ℂ)) - target.2 =
          target.2 * (exp (2 * ↑π * I * (δ : ℂ)) - 1) := by ring
      rw [hsub, norm_mul]
      have hnt : ‖target.2‖ = 1 := by
        dsimp only [target]
        have he : 2 * (π : ℂ) * I * ((z₂.im + 1 / 2 : ℝ) : ℂ) =
            ((2 * π * (z₂.im + 1 / 2) : ℝ) : ℂ) * I := by push_cast; ring
        rw [he, norm_exp_ofReal_mul_I]
      rw [hnt, one_mul]
      have hlip : ∀ θ : ℝ, ‖exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := fun θ => by
        have h1 : ‖exp ((θ : ℂ) * I) - exp ((0 : ℂ) * I)‖ ≤ (1 : ℝ) * ‖θ - 0‖ :=
          convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun t _ => (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp).differentiableAt)
            (fun t _ => by
              have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
              change ‖deriv (fun s : ℝ => exp ((s : ℂ) * I)) t‖ ≤ 1
              have hd' : HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I))
                  (exp ((t : ℂ) * I) * ((1 : ℂ) * I)) t := hd
              rw [hd'.deriv]; simp [norm_exp_ofReal_mul_I])
            trivial trivial
        simpa [Real.norm_eq_abs] using h1
      have heq_θ : 2 * (π : ℂ) * I * (δ : ℂ) = ((2 * π * δ : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq_θ]
      calc ‖exp (((2 * π * δ : ℝ) : ℂ) * I) - 1‖
          ≤ |2 * π * δ| := hlip _
        _ = 2 * π * |δ| := by rw [abs_mul, abs_of_pos (by positivity)]
        _ < 2 * π * (ε / (8 * π)) := by nlinarith
        _ = ε / 4 := by field_simp; ring
        _ < ε := by linarith
  exact hnot_mem (hclosed.closure_eq ▸ hcl)

/-! ### Section 2: Lifting any `1`-foliation of `K^2` to a `C^1` unit vector field and global flow -/

/-- The unit leaf tangent direction `((fun _ => 1), 0)` in `(Fin 1 -> R) x (Fin 1 -> R)`. -/
def leafDir1 : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => 1, 0)

/-- Raw local tangent vector field near `z₀` in chart `α` of `F : SmoothFoliation kleinAtlas 1`. -/
noncomputable def rawChartVec (F : SmoothFoliation kleinAtlas 1) (α : F.Idx) (z₀ z : ℂ) : ℂ :=
  fderiv ℝ (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) => fin2ToC (kleinChart z₀ ((F.chart α).symm w)))
    (F.chart α (kleinPi z)) leafDir1

/-- Smoothness of `u |-> F.chart α (kleinPi u)` on `ball z₀ (1/3) ∩ kleinPi ⁻¹' source`. -/
lemma contDiffOn_foliChart_pi (F : SmoothFoliation kleinAtlas 1) (α : F.Idx) (z₀ : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℂ => F.chart α (kleinPi u))
      (ball z₀ (1 / 3 : ℝ) ∩ kleinPi ⁻¹' (F.chart α).source) := by
  have h1 := (F.smooth_from_atlas α z₀).comp contDiff_cToFin2.contDiffOn
    (s := ball z₀ (1 / 3 : ℝ) ∩ kleinPi ⁻¹' (F.chart α).source)
    fun u hu => ⟨by change fin2ToC (cToFin2 u) ∈ ball z₀ (1 / 3 : ℝ); rw [fin2ToC_cToFin2]; exact hu.1,
      by change kleinPi (fin2ToC (cToFin2 u)) ∈ (F.chart α).source; rw [fin2ToC_cToFin2]; exact hu.2⟩
  refine h1.congr fun u _ => ?_
  change F.chart α (kleinPi u) = F.chart α (kleinPi (fin2ToC (cToFin2 u)))
  rw [fin2ToC_cToFin2]

lemma differentiableAt_foliChart_pi (F : SmoothFoliation kleinAtlas 1) (α : F.Idx) {z : ℂ}
    (hz : kleinPi z ∈ (F.chart α).source) :
    DifferentiableAt ℝ (fun u : ℂ => F.chart α (kleinPi u)) z :=
  ((contDiffOn_foliChart_pi F α z).differentiableOn (by simp)).differentiableAt
    ((isOpen_ball.inter ((F.chart α).open_source.preimage continuous_kleinPi)).mem_nhds
      ⟨mem_ball_self (by norm_num), hz⟩)

lemma eq_zero_of_eq_neg_c {w : ℂ} (h : w = -w) : w = 0 := by
  apply Complex.ext
  · have hr : w.re = -w.re := by simpa using congrArg Complex.re h
    simp only [zero_re]; linarith
  · have hi : w.im = -w.im := by simpa using congrArg Complex.im h
    simp only [zero_im]; linarith

lemma rawChartVec_local (F : SmoothFoliation kleinAtlas 1) (z₀ : ℂ) :
    ∃ (α : F.Idx) (r : ℝ), 0 < r ∧ r ≤ 1 / 3 ∧
      (∀ z ∈ ball z₀ r, kleinPi z ∈ (F.chart α).source) ∧
      ContDiffOn ℝ 1 (rawChartVec F α z₀) (ball z₀ r) ∧
      (∀ z ∈ ball z₀ r, rawChartVec F α z₀ z ≠ 0) ∧
      ∀ z ∈ ball z₀ r,
        fderiv ℝ (fun u : ℂ => F.chart α (kleinPi u)) z (rawChartVec F α z₀ z) = leafDir1 := by
  obtain ⟨α, hα⟩ := F.covers (kleinPi z₀)
  let φ := F.chart α
  let S : Set ℂ := ball z₀ (1 / 3 : ℝ) ∩ kleinPi ⁻¹' φ.source
  have hSo : IsOpen S := isOpen_ball.inter (φ.open_source.preimage continuous_kleinPi)
  have hz₀S : z₀ ∈ S := ⟨mem_ball_self (by norm_num), hα⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hSo z₀ hz₀S
  have hr3 : min r (1 / 3) ≤ 1 / 3 := min_le_right _ _
  have hrp : 0 < min r (1 / 3) := lt_min hr (by norm_num)
  set ρ := min r (1 / 3)
  have hρS : ball z₀ ρ ⊆ S := (ball_subset_ball (min_le_left _ _)).trans hrsub
  let ψ : ℂ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun u => φ (kleinPi u)
  have hψ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ (ball z₀ ρ) :=
    (contDiffOn_foliChart_pi F α z₀).mono hρS
  let W : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    φ.target ∩ φ.symm ⁻¹' (kleinChart z₀).source
  have hWo : IsOpen W :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (kleinChart z₀).open_source
  let χ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℂ := fun w => fin2ToC (kleinChart z₀ (φ.symm w))
  have hχ_sm : ContDiffOn ℝ (⊤ : ℕ∞) χ W :=
    contDiff_fin2ToC.comp_contDiffOn (F.smooth_to_atlas α z₀)
  have hψ_mem : ∀ z ∈ ball z₀ ρ, ψ z ∈ W := fun z hz =>
    ⟨φ.map_source (hρS hz).2, by
      rw [mem_preimage, φ.left_inv (hρS hz).2]
      exact mem_image_of_mem kleinPi (hρS hz).1⟩
  have hχ_fderiv_sm : ContDiffOn ℝ 1 (fun w => fderiv ℝ χ w leafDir1) W := by
    have h2 : ContDiffOn ℝ (2 : ℕ∞) χ W := hχ_sm.of_le (WithTop.coe_le_coe.mpr le_top)
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ χ) W :=
      h2.fderiv_of_isOpen hWo (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℂ leafDir1).contDiff.comp_contDiffOn hfd
  have hraw_sm : ContDiffOn ℝ 1 (rawChartVec F α z₀) (ball z₀ ρ) :=
    hχ_fderiv_sm.comp (hψ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hψ_mem
  have hcomp_id : ∀ z ∈ ball z₀ ρ,
      fderiv ℝ ψ z (rawChartVec F α z₀ z) = leafDir1 := fun z hz => by
    have hdχ : DifferentiableAt ℝ χ (ψ z) :=
      (hχ_sm.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds (hψ_mem z hz))
    have hdψ : DifferentiableAt ℝ ψ z :=
      (hψ_sm.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hχψ : χ (ψ z) = z := by
      dsimp [χ, ψ]; rw [φ.left_inv (hρS hz).2, kleinChart_apply z₀ (hρS hz).1, fin2ToC_cToFin2]
    have hdψ' : DifferentiableAt ℝ ψ (χ (ψ z)) := by rwa [hχψ]
    have hev : ψ ∘ χ =ᶠ[nhds (ψ z)] id := by
      have hW' : IsOpen (φ.target ∩ φ.symm ⁻¹' (kleinPi '' ball z₀ ρ)) :=
        φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (isOpenMap_kleinPi _ isOpen_ball)
      have hmem' : ψ z ∈ φ.target ∩ φ.symm ⁻¹' (kleinPi '' ball z₀ ρ) :=
        ⟨φ.map_source (hρS hz).2, by
          rw [mem_preimage, φ.left_inv (hρS hz).2]; exact mem_image_of_mem kleinPi hz⟩
      filter_upwards [hW'.mem_nhds hmem'] with w ⟨hw1, u, hu, hwu⟩
      dsimp [Function.comp, ψ, χ]
      rw [← hwu, kleinChart_apply z₀ (hρS hu).1, fin2ToC_cToFin2, hwu, φ.right_inv hw1]
    have hfc : fderiv ℝ (ψ ∘ χ) (ψ z) = ContinuousLinearMap.id ℝ _ :=
      (Filter.EventuallyEq.fderiv_eq hev).trans fderiv_id
    rw [fderiv_comp (ψ z) hdψ' hdχ, hχψ] at hfc
    exact congrArg (fun L => L leafDir1) hfc
  refine ⟨α, ρ, hrp, hr3, fun z hz => (hρS hz).2, hraw_sm, fun z hz h0 => ?_, hcomp_id⟩
  have h := hcomp_id z hz
  rw [h0, map_zero] at h
  have : (0 : ℝ) = 1 := congrArg (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0) h
  norm_num at this

/-- Normalization `v |-> (1 / ‖v‖) • v` is `C^1` away from `0` on `C`. -/
lemma contDiffAt_normalize_c {v : ℂ} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w) v := by
  have hnsq : ContDiff ℝ 1 (fun w : ℂ => w.re * w.re + w.im * w.im) :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hvpos : v.re * v.re + v.im * v.im ≠ 0 := by
    have h1 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    exact ne_of_gt h1
  have hnorm : ContDiffAt ℝ 1 (fun w : ℂ => ‖w‖) v := by
    have heq : (fun w : ℂ => ‖w‖) = fun w : ℂ => √(w.re * w.re + w.im * w.im) := by
      ext w; rw [Complex.norm_def, Complex.normSq_apply]
    rw [heq]
    exact hnsq.contDiffAt.sqrt hvpos
  have hinv : ContDiffAt ℝ 1 (fun w : ℂ => (‖w‖)⁻¹) v :=
    hnorm.inv (norm_ne_zero_iff.mpr hv)
  exact hinv.smul contDiffAt_id

/-- Local `C^1` unit tangent field data at each `z₀ ∈ C` for `F : SmoothFoliation kleinAtlas 1`. -/
lemma local_unit_vec (F : SmoothFoliation kleinAtlas 1) (z₀ : ℂ) :
    ∃ (α : F.Idx) (r : ℝ) (u : ℂ → ℂ),
      0 < r ∧ r ≤ 1 / 3 ∧
      (∀ z ∈ ball z₀ r, kleinPi z ∈ (F.chart α).source) ∧
      ContDiffOn ℝ 1 u (ball z₀ r) ∧
      (∀ z ∈ ball z₀ r, ‖u z‖ = 1) ∧
      ∀ z ∈ ball z₀ r, ∃ c : ℝ, 0 < c ∧
        fderiv ℝ (fun w : ℂ => F.chart α (kleinPi w)) z (u z) = c • leafDir1 := by
  obtain ⟨α, r, hr, hr3, hsrc, hsm, hne, hfd⟩ := rawChartVec_local F z₀
  let u : ℂ → ℂ := fun z => (‖rawChartVec F α z₀ z‖⁻¹ : ℝ) • rawChartVec F α z₀ z
  refine ⟨α, r, u, hr, hr3, hsrc, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact (contDiffAt_normalize_c (hne z hz)).comp_contDiffWithinAt z (hsm z hz)
  · change ‖(‖rawChartVec F α z₀ z‖⁻¹ : ℝ) • rawChartVec F α z₀ z‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne z hz))]
  · refine ⟨‖rawChartVec F α z₀ z‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr (hne z hz)), ?_⟩
    change fderiv ℝ (fun w : ℂ => F.chart α (kleinPi w)) z
      ((‖rawChartVec F α z₀ z‖⁻¹ : ℝ) • rawChartVec F α z₀ z) = _
    rw [map_smul, hfd z hz]

/-- Any vector tangent to a foliated chart `α` kills the transverse derivative of every chart `β`. -/
lemma foli_chart_snd_zero (F : SmoothFoliation kleinAtlas 1) (β : F.Idx) (z : ℂ)
    (hzβ : kleinPi z ∈ (F.chart β).source) (v : ℂ)
    {α : F.Idx} (hzα : kleinPi z ∈ (F.chart α).source) {c : ℝ}
    (hv : fderiv ℝ (fun w : ℂ => F.chart α (kleinPi w)) z v = c • leafDir1) :
    (fderiv ℝ (fun w : ℂ => F.chart β (kleinPi w)) z v).2 = 0 := by
  let φα := F.chart α
  let φβ := F.chart β
  have hsm : ∀ γ : F.Idx, kleinPi z ∈ (F.chart γ).source →
      DifferentiableAt ℝ (fun w : ℂ => F.chart γ (kleinPi w)) z :=
    fun γ hγ => differentiableAt_foliChart_pi F γ hγ
  let w₀ := φα (kleinPi z)
  have hw₀ : w₀ ∈ φα.target := φα.map_source hzα
  have hw₀β : φα.symm w₀ ∈ φβ.source := by rw [φα.left_inv hzα]; exact hzβ
  have hTd : DifferentiableAt ℝ (φβ ∘ φα.symm) w₀ := by
    let W₁ := φα.target ∩ φα.symm ⁻¹' (kleinChart z).source
    have hW₁o : IsOpen W₁ :=
      φα.continuousOn_invFun.isOpen_inter_preimage φα.open_target (kleinChart z).open_source
    have hw₀1 : w₀ ∈ W₁ :=
      ⟨hw₀, by rw [mem_preimage, φα.left_inv hzα]; exact mem_kleinChart_source z⟩
    have hd1 : DifferentiableAt ℝ ((kleinChart z) ∘ φα.symm) w₀ :=
      ((F.smooth_to_atlas α z).differentiableOn (by simp)).differentiableAt (hW₁o.mem_nhds hw₀1)
    let W₂ := (kleinChart z).target ∩ (kleinChart z).symm ⁻¹' φβ.source
    have hW₂o : IsOpen W₂ :=
      (kleinChart z).continuousOn_invFun.isOpen_inter_preimage (kleinChart z).open_target
        φβ.open_source
    have hv₀ : ((kleinChart z) ∘ φα.symm) w₀ ∈ W₂ := by
      dsimp only [Function.comp]; rw [φα.left_inv hzα]
      exact ⟨(kleinChart z).map_source (mem_kleinChart_source z),
        by rw [mem_preimage, (kleinChart z).left_inv (mem_kleinChart_source z)]; exact hzβ⟩
    have hd2 : DifferentiableAt ℝ (φβ ∘ (kleinChart z).symm) (((kleinChart z) ∘ φα.symm) w₀) :=
      ((F.smooth_from_atlas β z).differentiableOn (by simp)).differentiableAt (hW₂o.mem_nhds hv₀)
    refine (hd2.comp w₀ hd1).congr_of_eventuallyEq ?_
    filter_upwards [hW₁o.mem_nhds hw₀1] with w ⟨_, hw2⟩
    dsimp [Function.comp]; rw [(kleinChart z).left_inv hw2]
  have hev : (fun w : ℂ => φβ (kleinPi w)) =ᶠ[nhds z]
      (φβ ∘ φα.symm) ∘ (fun w : ℂ => φα (kleinPi w)) := by
    filter_upwards [(φα.open_source.preimage continuous_kleinPi).mem_nhds hzα] with w hw
    dsimp [Function.comp]; rw [φα.left_inv hw]
  have hfc : fderiv ℝ (fun w : ℂ => φβ (kleinPi w)) z v =
      fderiv ℝ (φβ ∘ φα.symm) w₀ (fderiv ℝ (fun w : ℂ => φα (kleinPi w)) z v) := by
    rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_comp z hTd (hsm α hzα)]; rfl
  rw [hfc, hv, map_smul]
  obtain ⟨U, V, hUo, _, hwU, hwV, _, hconst⟩ := F.leaf_preserving α β w₀ hw₀ hw₀β
  have hins : HasDerivAt (fun t : ℝ => w₀ + t • leafDir1) leafDir1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const leafDir1).const_add w₀
  have hcomp : HasDerivAt (fun t : ℝ => ((φβ ∘ φα.symm) (w₀ + t • leafDir1)).2)
      ((fderiv ℝ (φβ ∘ φα.symm) w₀ leafDir1).2) 0 := by
    have hd0 : HasFDerivAt (fun w => ((φβ ∘ φα.symm) w).2)
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp (fderiv ℝ (φβ ∘ φα.symm) w₀))
        (w₀ + (0 : ℝ) • leafDir1) := by
      simp only [zero_smul, add_zero]
      exact (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).hasFDerivAt.comp w₀ hTd.hasFDerivAt
    simpa [Function.comp_def] using hd0.comp_hasDerivAt 0 hins
  have hc_ev : (fun t : ℝ => ((φβ ∘ φα.symm) (w₀ + t • leafDir1)).2) =ᶠ[nhds 0]
      fun _ => ((φβ ∘ φα.symm) w₀).2 := by
    have hcont : Continuous (fun t : ℝ => w₀.1 + t • (fun _ : Fin 1 => (1 : ℝ))) := by fun_prop
    have h0mem : (0 : ℝ) ∈ (fun t : ℝ => w₀.1 + t • (fun _ : Fin 1 => (1 : ℝ))) ⁻¹' U := by
      simpa using hwU
    filter_upwards [(hUo.preimage hcont).mem_nhds h0mem] with t ht
    have hpair : w₀ + t • leafDir1 = (w₀.1 + t • (fun _ : Fin 1 => (1 : ℝ)), w₀.2) := by
      refine Prod.ext rfl (by simp [leafDir1])
    rw [hpair]
    exact hconst _ ht w₀.1 hwU w₀.2 hwV
  have h0 : (fderiv ℝ (φβ ∘ φα.symm) w₀ leafDir1).2 = 0 :=
    ((hasDerivAt_const (0 : ℝ) ((φβ ∘ φα.symm) w₀).2).congr_of_eventuallyEq hc_ev).unique hcomp |>.symm
  simp [h0]

/-- Two unit tangent vectors to `F` at the same point `z ∈ C` agree up to sign `±1`. -/
lemma unit_tangent_eq_or_neg (F : SmoothFoliation kleinAtlas 1) (z : ℂ)
    {α₁ α₂ : F.Idx} (h1 : kleinPi z ∈ (F.chart α₁).source)
    (h2 : kleinPi z ∈ (F.chart α₂).source)
    {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hf₁ : fderiv ℝ (fun w : ℂ => F.chart α₁ (kleinPi w)) z u₁ = c₁ • leafDir1)
    (hf₂ : fderiv ℝ (fun w : ℂ => F.chart α₂ (kleinPi w)) z u₂ = c₂ • leafDir1) :
    u₁ = u₂ ∨ u₁ = -u₂ := by
  let L := fderiv ℝ (fun w : ℂ => F.chart α₁ (kleinPi w)) z
  have h2_snd : (L u₂).2 = 0 := foli_chart_snd_zero F α₁ z h1 u₂ h2 hf₂
  let a : ℝ := (L u₂).1 0 / c₁
  have hL_eq : L u₂ = L (a • u₁) := by
    rw [map_smul, hf₁]
    refine Prod.ext (by ext i; fin_cases i; simp [leafDir1, a, div_mul_cancel₀ _ hc₁.ne'])
      (by rw [h2_snd]; simp [leafDir1])
  have hinj : u₂ = a • u₁ := by
    let φα₁ := F.chart α₁
    let S := ball z (1 / 3 : ℝ) ∩ kleinPi ⁻¹' φα₁.source
    have hSo : IsOpen S := isOpen_ball.inter (φα₁.open_source.preimage continuous_kleinPi)
    have hzS : z ∈ S := ⟨mem_ball_self (by norm_num), h1⟩
    have hdψ : DifferentiableAt ℝ (fun w : ℂ => φα₁ (kleinPi w)) z :=
      differentiableAt_foliChart_pi F α₁ h1
    let W := φα₁.target ∩ φα₁.symm ⁻¹' (kleinChart z).source
    have hWo : IsOpen W :=
      φα₁.continuousOn_invFun.isOpen_inter_preimage φα₁.open_target (kleinChart z).open_source
    have hwW : φα₁ (kleinPi z) ∈ W :=
      ⟨φα₁.map_source h1, by rw [mem_preimage, φα₁.left_inv h1]; exact mem_kleinChart_source z⟩
    let χ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℂ := fun w => fin2ToC (kleinChart z (φα₁.symm w))
    have hdχ : DifferentiableAt ℝ χ (φα₁ (kleinPi z)) :=
      ((contDiff_fin2ToC.comp_contDiffOn (F.smooth_to_atlas α₁ z)).differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hwW)
    have hev : χ ∘ (fun w : ℂ => φα₁ (kleinPi w)) =ᶠ[nhds z] id := by
      filter_upwards [hSo.mem_nhds hzS] with w ⟨hw1, hw2⟩
      dsimp [Function.comp, χ]
      rw [φα₁.left_inv hw2, kleinChart_apply z hw1, fin2ToC_cToFin2]
    have hfc : (fderiv ℝ χ (φα₁ (kleinPi z))).comp L = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z hdχ hdψ, Filter.EventuallyEq.fderiv_eq hev, fderiv_id]
    have h1' : fderiv ℝ χ (φα₁ (kleinPi z)) (L u₂) = u₂ :=
      congrArg (fun M : ℂ →L[ℝ] ℂ => M u₂) hfc
    have h2' : fderiv ℝ χ (φα₁ (kleinPi z)) (L (a • u₁)) = a • u₁ :=
      congrArg (fun M : ℂ →L[ℝ] ℂ => M (a • u₁)) hfc
    rw [← h1', hL_eq, h2']
  have hna : |a| = 1 := by
    have := congrArg norm hinj
    rw [hu₂, norm_smul, Real.norm_eq_abs, hu₁, mul_one] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq hna with ha1 | ha1
  · left; rw [hinj, ha1, one_smul]
  · right; rw [hinj, ha1, neg_one_smul, neg_neg]

/-- Two continuous nowhere-vanishing vector fields agreeing up to `±1` on a preconnected set agree
with a constant sign `±1`. -/
lemma const_sign_on_preconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hgnz : ∀ x ∈ S, g x ≠ 0)
    (hpm : ∀ x ∈ S, f x = g x ∨ f x = -g x) {x₀ : X} (hx₀ : x₀ ∈ S) :
    (∀ x ∈ S, f x = g x) ∨ (∀ x ∈ S, f x = -g x) := by
  let U := {x : X | ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ S ∩ W, f y = g y}
  let V := {x : X | ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ S ∩ W, f y = -g y}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun x ⟨W, hWo, hxW, hW⟩ =>
    Filter.mem_of_superset (hWo.mem_nhds hxW) fun z hz => ⟨W, hWo, hz, hW⟩
  have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun x ⟨W, hWo, hxW, hW⟩ =>
    Filter.mem_of_superset (hWo.mem_nhds hxW) fun z hz => ⟨W, hWo, hz, hW⟩
  have hmemU : ∀ x ∈ S, f x = g x → x ∈ U := fun x hx hfg => by
    have hne : f x + g x ≠ 0 := fun h =>
      hgnz x hx (eq_zero_of_eq_neg_c (hfg.symm.trans (eq_neg_of_add_eq_zero_left h)))
    obtain ⟨W, hWo, hxW, hW⟩ :=
      _root_.continuousOn_iff.mp (hf.add hg) x hx ({0}ᶜ) isOpen_compl_singleton hne
    refine ⟨W, hWo, hxW, fun y ⟨hyS, hyW⟩ => ?_⟩
    rcases hpm y hyS with h | h
    · exact h
    · exfalso; have : f y + g y ≠ 0 := hW ⟨hyW, hyS⟩; simp [h] at this
  have hmemV : ∀ x ∈ S, f x = -g x → x ∈ V := fun x hx hfg => by
    have hne : f x - g x ≠ 0 := fun h =>
      hgnz x hx (eq_zero_of_eq_neg_c ((sub_eq_zero.mp h).symm.trans hfg))
    obtain ⟨W, hWo, hxW, hW⟩ :=
      _root_.continuousOn_iff.mp (hf.sub hg) x hx ({0}ᶜ) isOpen_compl_singleton hne
    refine ⟨W, hWo, hxW, fun y ⟨hyS, hyW⟩ => ?_⟩
    rcases hpm y hyS with h | h
    · exfalso; have : f y - g y ≠ 0 := hW ⟨hyW, hyS⟩; simp [h] at this
    · exact h
  have hcov : S ⊆ U ∪ V := fun x hx =>
    (hpm x hx).imp (hmemU x hx) (hmemV x hx)
  have hdisj : ¬ (S ∩ (U ∩ V)).Nonempty := by
    rintro ⟨x, hxS, ⟨W₁, _, hx1, h1⟩, ⟨W₂, _, hx2, h2⟩⟩
    exact hgnz x hxS (eq_zero_of_eq_neg_c ((h1 x ⟨hxS, hx1⟩).symm.trans (h2 x ⟨hxS, hx2⟩)))
  rcases hpm x₀ hx₀ with h0 | h0
  · left; intro x hx
    exact (hpm x hx).resolve_right fun hb =>
      hdisj (hS U V hUo hVo hcov ⟨x₀, hx₀, hmemU x₀ hx₀ h0⟩ ⟨x, hx, hmemV x hx hb⟩)
  · right; intro x hx
    exact (hpm x hx).resolve_left fun ha =>
      hdisj (hS U V hUo hVo hcov ⟨x, hx, hmemU x hx ha⟩ ⟨x₀, hx₀, hmemV x₀ hx₀ h0⟩)

/-- Global `C^1` unit vector field `U : C -> C` tangent to any `F : SmoothFoliation kleinAtlas 1`,
built by continuous sign propagation along rays `t |-> t • z` from `0`. -/
theorem exists_global_unit_vec (F : SmoothFoliation kleinAtlas 1) :
    ∃ (U : ℂ → ℂ) (εa εb L : ℝ),
      ContDiff ℝ 1 U ∧
      (∀ z : ℂ, ‖U z‖ = 1) ∧
      (εa = 1 ∨ εa = -1) ∧
      (εb = 1 ∨ εb = -1) ∧
      (∀ z : ℂ, U (z + 1) = εa • U z) ∧
      (∀ z : ℂ, U (hRefl z + I) = εb • hRefl (U z)) ∧
      (∀ z : ℂ, U (z + 2) = U z) ∧
      (∀ z : ℂ, U (z + 2 * I) = U z) ∧
      0 < L ∧
      (∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      ∀ z : ℂ, ∃ α : F.Idx, kleinPi z ∈ (F.chart α).source ∧
        ∃ c : ℝ, c ≠ 0 ∧
          fderiv ℝ (fun w : ℂ => F.chart α (kleinPi w)) z (U z) = c • leafDir1 := by
  choose αF rF uF hrF _ hsrcF hsmF hnormF htanF using local_unit_vec F
  have hpm : ∀ z₁ z₂ w, w ∈ ball z₁ (rF z₁) → w ∈ ball z₂ (rF z₂) →
      uF z₁ w = uF z₂ w ∨ uF z₁ w = -uF z₂ w := fun z₁ z₂ w hw1 hw2 => by
    obtain ⟨c₁, hc₁, hf₁⟩ := htanF z₁ w hw1
    obtain ⟨c₂, _, hf₂⟩ := htanF z₂ w hw2
    exact unit_tangent_eq_or_neg F w (hsrcF z₁ w hw1) (hsrcF z₂ w hw2)
      (hnormF z₁ w hw1) (hnormF z₂ w hw2) hc₁ hf₁ hf₂
  have hneF : ∀ z w, w ∈ ball z (rF z) → uF z w ≠ 0 := fun z w hw =>
    norm_ne_zero_iff.mp (by rw [hnormF z w hw]; exact one_ne_zero)
  have path_lift : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → γ 0 = 0 →
      ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ g 0 = uF 0 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, g t = uF (γ t) (γ t) ∨ g t = -uF (γ t) (γ t) := by
    intro γ hγ hγ0
    have hopen_loc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δ → γ s ∈ ball (γ t) (rF (γ t)) := fun t ht => by
      obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hγ t ht) (rF (γ t)) (hrF (γ t))
      exact ⟨δ, hδ, fun s hs hst => h hs hst⟩
    choose δt hδt hδmem using hopen_loc
    classical
    obtain ⟨T, hTcov⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Icc (0 : ℝ) 1 => ball (t : ℝ) (δt t.1 t.2 / 2))
      (fun _ => isOpen_ball)
      (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (half_pos (hδt t ht))⟩)
    have hTne : T.Nonempty := by
      obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hTcov ⟨le_rfl, zero_le_one⟩); exact ⟨t, ht⟩
    obtain ⟨t₀, ht₀, htmin⟩ := T.exists_min_image (fun t : Icc (0 : ℝ) 1 => δt t.1 t.2 / 2) hTne
    let η : ℝ := δt t₀.1 t₀.2 / 2
    have hη : 0 < η := half_pos (hδt t₀.1 t₀.2)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    have hNp : 0 < N := by
      exact_mod_cast lt_trans (one_div_pos.mpr hη) hN
    have hstep_ball : ∀ k : ℕ, k < N → ∃ z_k : ℂ,
        ∀ s ∈ Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          γ s ∈ ball z_k (rF z_k) := fun k hk => by
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
      have hkI : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hk.le)⟩
      obtain ⟨t, htT, hkt⟩ := mem_iUnion₂.mp (hTcov hkI)
      refine ⟨γ t, fun s hs => hδmem t t.2 s ⟨le_trans hkI.1 hs.1,
        le_trans hs.2 ((div_le_one hNr).mpr (by exact_mod_cast hk))⟩ ?_⟩
      have h1 : |(k : ℝ) / (N : ℝ) - (t : ℝ)| < δt t.1 t.2 / 2 := by simpa [Real.dist_eq] using hkt
      have h2 : s - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp; ring
        linarith [hs.2]
      have h3 : (1 : ℝ) / (N : ℝ) < η := by
        rw [div_lt_iff₀ hNr]; have := (div_lt_iff₀ hη).mp hN; linarith
      have h4 : η ≤ δt t.1 t.2 / 2 := htmin t htT
      rw [abs_lt] at h1 ⊢
      constructor <;> linarith [hs.1]
    have hind : ∀ m : ℕ, m ≤ N → ∃ g : ℝ → ℂ,
        ContinuousOn g (Icc 0 ((m : ℝ) / (N : ℝ))) ∧ g 0 = uF 0 0 ∧
        ∀ t ∈ Icc (0 : ℝ) ((m : ℝ) / (N : ℝ)),
          g t = uF (γ t) (γ t) ∨ g t = -uF (γ t) (γ t) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun _ => uF 0 0, continuousOn_const, rfl, fun t ht => ?_⟩
        simp only [Nat.cast_zero, zero_div] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0; left; simp [hγ0]
      | succ m ih =>
        intro hm
        have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp
        obtain ⟨g₀, hg₀c, hg₀0, hg₀pm⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨z_m, hzm⟩ := hstep_ball m (Nat.lt_of_succ_le hm)
        let a : ℝ := (m : ℝ) / (N : ℝ)
        let b : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
        have ha0 : 0 ≤ a := by positivity
        have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hNr.le
        have hb1 : b ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hm)
        have ha_mem : γ a ∈ ball z_m (rF z_m) := hzm a ⟨le_rfl, hab⟩
        have hga_pm : g₀ a = uF z_m (γ a) ∨ g₀ a = -uF z_m (γ a) := by
          have h1 := hg₀pm a ⟨ha0, le_rfl⟩
          have h2 := hpm (γ a) z_m (γ a) (mem_ball_self (hrF (γ a))) ha_mem
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · left; rw [h1, h2]
          · right; rw [h1, h2]
          · right; rw [h1, h2]
          · left; rw [h1, h2, neg_neg]
        let sgn : ℝ := if g₀ a = uF z_m (γ a) then 1 else -1
        have hsgn_eq : sgn • uF z_m (γ a) = g₀ a := by
          rcases hga_pm with h | h
          · simp [sgn, h]
          · have hne : g₀ a ≠ uF z_m (γ a) := fun h' =>
              hneF z_m (γ a) ha_mem (eq_zero_of_eq_neg_c (h'.symm.trans h))
            rw [show sgn = -1 from if_neg hne, neg_one_smul, h]
        have hsgn_pm : sgn = 1 ∨ sgn = -1 := by
          dsimp [sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        let g₁ : ℝ → ℂ := fun t => if t ≤ a then g₀ t else sgn • uF z_m (γ t)
        have hpiece : ContinuousOn (fun t => sgn • uF z_m (γ t)) (Icc a b) :=
          ContinuousOn.smul (continuousOn_const (c := sgn))
            ((hsmF z_m).continuousOn.comp (f := γ) (hγ.mono (Icc_subset_Icc ha0 hb1)) hzm)
        refine ⟨g₁, fun t ht => ?_, by simp [g₁, ha0, hg₀0], fun t ht => ?_⟩
        · rcases lt_trichotomy t a with hlt | rfl | hgt
          · have hmem : Icc (0 : ℝ) b ∩ Iio a ∈ nhdsWithin t (Icc 0 b) :=
              inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))
            refine ((hg₀c t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
              (by filter_upwards [hmem] with s hs; exact if_pos hs.2.le) (if_pos hlt.le)
            filter_upwards [hmem] with s hs; exact ⟨hs.1.1, hs.2.le⟩
          · rw [Metric.continuousWithinAt_iff]
            intro ε hε
            obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousWithinAt_iff.mp (hg₀c a ⟨ha0, le_rfl⟩) ε hε
            obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousWithinAt_iff.mp (hpiece a ⟨le_rfl, hab⟩) ε hε
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hds => ?_⟩
            by_cases hsa : s ≤ a
            · simpa [g₁, hsa] using hc1 ⟨hs.1, hsa⟩ (lt_of_lt_of_le hds (min_le_left _ _))
            · push Not at hsa
              simpa [g₁, not_le.mpr hsa, hsgn_eq] using
                hc2 ⟨hsa.le, hs.2⟩ (lt_of_lt_of_le hds (min_le_right _ _))
          · have hmem : Icc (0 : ℝ) b ∩ Ioi a ∈ nhdsWithin t (Icc 0 b) :=
              inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))
            refine ((hpiece t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
              (by filter_upwards [hmem] with s hs; exact if_neg (not_le.mpr hs.2))
              (if_neg (not_le.mpr hgt))
            filter_upwards [hmem] with s hs; exact ⟨hs.2.le, hs.1.2⟩
        · by_cases hta : t ≤ a
          · simpa [g₁, hta] using hg₀pm t ⟨ht.1, hta⟩
          · push Not at hta
            have h2 := hpm z_m (γ t) (γ t) (hzm t ⟨hta.le, ht.2⟩) (mem_ball_self (hrF (γ t)))
            simp only [g₁, if_neg (not_le.mpr hta)]
            rcases hsgn_pm with hs | hs <;> rcases h2 with h2 | h2 <;> simp [hs, h2]
    obtain ⟨g, hgc, hg0, hgpm⟩ := hind N le_rfl
    have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (by exact_mod_cast hNp.ne')
    exact ⟨g, by simpa [hNN] using hgc, hg0, by simpa [hNN] using hgpm⟩
  let rayLift : ℂ → ℝ → ℂ := fun z =>
    Classical.choose (path_lift (fun t : ℝ => (t : ℝ) • z) (by fun_prop) (by simp))
  have hray_spec : ∀ z : ℂ, ContinuousOn (rayLift z) (Icc 0 1) ∧ rayLift z 0 = uF 0 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        rayLift z t = uF (t • z) (t • z) ∨ rayLift z t = -uF (t • z) (t • z) :=
    fun z => Classical.choose_spec (path_lift (fun t : ℝ => (t : ℝ) • z) (by fun_prop) (by simp))
  let U : ℂ → ℂ := fun z => rayLift z 1
  have hU_loc : ∀ z₀ : ℂ,
      (∀ z ∈ ball z₀ (rF z₀), U z = uF z₀ z) ∨ (∀ z ∈ ball z₀ (rF z₀), U z = -uF z₀ z) := by
    intro z₀
    have hpm0 : ∀ z ∈ ball z₀ (rF z₀), U z = uF z₀ z ∨ U z = -uF z₀ z := fun z hz => by
      have h1 : U z = uF z z ∨ U z = -uF z z := by
        simpa [U] using (hray_spec z).2.2 1 ⟨zero_le_one, le_rfl⟩
      have h2 := hpm z z₀ z (mem_ball_self (hrF z)) hz
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · left; exact h1.trans h2
      · right; exact h1.trans h2
      · right; rw [h1, h2]
      · left; rw [h1, h2, neg_neg]
    have hsame : ∀ z ∈ ball z₀ (rF z₀),
        (U z₀ = uF z₀ z₀ → U z = uF z₀ z) ∧ (U z₀ = -uF z₀ z₀ → U z = -uF z₀ z) := by
      intro z hz
      let γs : ℝ → ℂ := fun s => (1 - s) • z₀ + s • z
      have hγs_mem : ∀ s ∈ Icc (0 : ℝ) 1, γs s ∈ ball z₀ (rF z₀) := fun s hs =>
        (convex_ball z₀ (rF z₀)) (mem_ball_self (hrF z₀)) hz (by linarith [hs.2]) hs.1 (by ring)
      have hloc_const : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
          ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| < δ →
            (U (γs s₀) = uF z₀ (γs s₀) ↔ U (γs s) = uF z₀ (γs s)) := by
        intro s₀ hs₀
        have ht_open : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧
            ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| < ρ →
              τ • γs s₀ ∈ ball (t • γs s₀) (rF (t • γs s₀) / 2) := fun t ht => by
          have hc : Continuous (fun τ : ℝ => τ • γs s₀) := by fun_prop
          obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.mp hc.continuousAt
            (rF (t • γs s₀) / 2) (half_pos (hrF _))
          exact ⟨ρ, hρ, fun τ _ hτ => h hτ⟩
        choose ρt hρt hρmem using ht_open
        classical
        obtain ⟨T, hTcov⟩ := isCompact_Icc.elim_finite_subcover
          (fun t : Icc (0 : ℝ) 1 => ball (t : ℝ) (ρt t.1 t.2))
          (fun _ => isOpen_ball)
          (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hρt t ht)⟩)
        have hTne : T.Nonempty := by
          obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hTcov ⟨le_rfl, zero_le_one⟩); exact ⟨t, ht⟩
        obtain ⟨t₁, ht₁, htmin⟩ := T.exists_min_image (fun t : Icc (0 : ℝ) 1 => rF ((t : ℝ) • γs s₀) / 2) hTne
        let ε₀ : ℝ := rF ((t₁ : ℝ) • γs s₀) / 2
        have hε₀ : 0 < ε₀ := half_pos (hrF _)
        let δ : ℝ := ε₀ / (‖z - z₀‖ + 1)
        have hδ : 0 < δ := div_pos hε₀ (by positivity)
        refine ⟨δ, hδ, fun s hs hds1 => ?_⟩
        obtain ⟨σ, hσ, has, ha0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            U (γs s) = σ • uF z₀ (γs s) ∧ U (γs s₀) = σ • uF z₀ (γs s₀) := by
          let Good : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 |
            ∀ p : ℂ, τ • γs s₀ ∈ ball p (rF p) → τ • γs s ∈ ball p (rF p) →
              ((rayLift (γs s) τ = uF p (τ • γs s) ∧ rayLift (γs s₀) τ = uF p (τ • γs s₀)) ∨
               (rayLift (γs s) τ = -uF p (τ • γs s) ∧ rayLift (γs s₀) τ = -uF p (τ • γs s₀)))}
          have hpm_p : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p : ℂ,
              (τ • γs s₀ ∈ ball p (rF p) →
                rayLift (γs s₀) τ = uF p (τ • γs s₀) ∨ rayLift (γs s₀) τ = -uF p (τ • γs s₀)) ∧
              (τ • γs s ∈ ball p (rF p) →
                rayLift (γs s) τ = uF p (τ • γs s) ∨ rayLift (γs s) τ = -uF p (τ • γs s)) := by
            intro τ hτ p; constructor
            · intro hm
              rcases (hray_spec (γs s₀)).2.2 τ hτ with a | a <;>
                rcases hpm (τ • γs s₀) p (τ • γs s₀) (mem_ball_self (hrF _)) hm with b | b
              · left; exact a.trans b
              · right; exact a.trans b
              · right; rw [a, b]
              · left; rw [a, b, neg_neg]
            · intro hm
              rcases (hray_spec (γs s)).2.2 τ hτ with a | a <;>
                rcases hpm (τ • γs s) p (τ • γs s) (mem_ball_self (hrF _)) hm with b | b
              · left; exact a.trans b
              · right; exact a.trans b
              · right; rw [a, b]
              · left; rw [a, b, neg_neg]
          have hex_p : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ p : ℂ,
              τ • γs s₀ ∈ ball p (rF p) ∧ τ • γs s ∈ ball p (rF p) := fun τ hτ => by
            obtain ⟨t, htT, hτt⟩ := mem_iUnion₂.mp (hTcov hτ)
            let p := (t : ℝ) • γs s₀
            have h0m : τ • γs s₀ ∈ ball p (rF p / 2) := hρmem t t.2 τ hτ hτt
            have hds' : dist (τ • γs s) (τ • γs s₀) < rF p / 2 := by
              rw [dist_eq_norm]
              have heq : τ • γs s - τ • γs s₀ = (τ * (s - s₀)) • (z - z₀) := by
                simp only [γs]; module
              rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ.1]
              have h1 : |s - s₀| * (‖z - z₀‖ + 1) < ε₀ := (lt_div_iff₀ (by positivity)).mp hds1
              have h2 : ε₀ ≤ rF p / 2 := htmin t htT
              have h3 : τ * (|s - s₀| * ‖z - z₀‖) ≤ 1 * (|s - s₀| * (‖z - z₀‖ + 1)) :=
                mul_le_mul hτ.2 (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
                  (by positivity) zero_le_one
              linarith
            exact ⟨p, ball_subset_ball (half_le_self (hrF p).le) h0m,
              by rw [mem_ball]; linarith [dist_triangle (τ • γs s) (τ • γs s₀) p,
                show dist (τ • γs s₀) p < rF p / 2 from h0m]⟩
          have hindep_p : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p₁ p₂ : ℂ,
              τ • γs s₀ ∈ ball p₁ (rF p₁) → τ • γs s ∈ ball p₁ (rF p₁) →
              τ • γs s₀ ∈ ball p₂ (rF p₂) → τ • γs s ∈ ball p₂ (rF p₂) →
              ((rayLift (γs s) τ = uF p₁ (τ • γs s) ∧ rayLift (γs s₀) τ = uF p₁ (τ • γs s₀)) ∨
               (rayLift (γs s) τ = -uF p₁ (τ • γs s) ∧ rayLift (γs s₀) τ = -uF p₁ (τ • γs s₀))) →
              ((rayLift (γs s) τ = uF p₂ (τ • γs s) ∧ rayLift (γs s₀) τ = uF p₂ (τ • γs s₀)) ∨
               (rayLift (γs s) τ = -uF p₂ (τ • γs s) ∧ rayLift (γs s₀) τ = -uF p₂ (τ • γs s₀))) := by
            intro τ _ p₁ p₂ h10 h1s h20 h2s h12
            rcases const_sign_on_preconnected
              ((convex_ball p₁ (rF p₁)).inter (convex_ball p₂ (rF p₂))).isPreconnected
              ((hsmF p₁).continuousOn.mono inter_subset_left)
              ((hsmF p₂).continuousOn.mono inter_subset_right)
              (fun w hw => hneF p₂ w hw.2)
              (fun w hw => hpm p₁ p₂ w hw.1 hw.2) (x₀ := τ • γs s₀) ⟨h10, h20⟩ with heq | hneg
            · rcases h12 with ⟨a, b⟩ | ⟨a, b⟩
              · left; exact ⟨a.trans (heq _ ⟨h1s, h2s⟩), b.trans (heq _ ⟨h10, h20⟩)⟩
              · right; exact ⟨by rw [a, heq _ ⟨h1s, h2s⟩], by rw [b, heq _ ⟨h10, h20⟩]⟩
            · rcases h12 with ⟨a, b⟩ | ⟨a, b⟩
              · right; exact ⟨a.trans (hneg _ ⟨h1s, h2s⟩), b.trans (hneg _ ⟨h10, h20⟩)⟩
              · left; exact ⟨by rw [a, hneg _ ⟨h1s, h2s⟩, neg_neg], by rw [b, hneg _ ⟨h10, h20⟩, neg_neg]⟩
          have eq_zero_of_neg : ∀ w : ℂ, w = -w → w = 0 := fun _ h => eq_zero_of_eq_neg_c h
          have hloc_τ : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∃ ν : ℝ, 0 < ν ∧
              ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₀| < ν → (τ₀ ∈ Good ↔ τ ∈ Good) := by
            intro τ₀ hτ₀
            obtain ⟨p, hp0, hps⟩ := hex_p τ₀ hτ₀
            let O := (fun τ : ℝ => τ • γs s₀) ⁻¹' ball p (rF p) ∩
              (fun τ : ℝ => τ • γs s) ⁻¹' ball p (rF p)
            have hOo : IsOpen O := (isOpen_ball.preimage (by fun_prop)).inter
              (isOpen_ball.preimage (by fun_prop))
            obtain ⟨ν, hν, hνO⟩ := Metric.isOpen_iff.mp hOo τ₀ ⟨hp0, hps⟩
            let Iν := Icc (0 : ℝ) 1 ∩ ball τ₀ ν
            have hIνc : IsPreconnected Iν :=
              ((convex_Icc (0 : ℝ) 1).inter (convex_ball τ₀ ν)).isPreconnected
            have hc0 := const_sign_on_preconnected hIνc
              ((hray_spec (γs s₀)).1.mono inter_subset_left)
              ((hsmF p).continuousOn.comp (by fun_prop) fun τ hτ => (hνO hτ.2).1)
              (fun τ hτ => hneF p _ (hνO hτ.2).1)
              (fun τ hτ => (hpm_p τ hτ.1 p).1 (hνO hτ.2).1) (x₀ := τ₀) ⟨hτ₀, mem_ball_self hν⟩
            have hcs := const_sign_on_preconnected hIνc
              ((hray_spec (γs s)).1.mono inter_subset_left)
              ((hsmF p).continuousOn.comp (by fun_prop) fun τ hτ => (hνO hτ.2).2)
              (fun τ hτ => hneF p _ (hνO hτ.2).2)
              (fun τ hτ => (hpm_p τ hτ.1 p).2 (hνO hτ.2).2) (x₀ := τ₀) ⟨hτ₀, mem_ball_self hν⟩
            refine ⟨ν, hν, fun τ hτ hdτ => ?_⟩
            have hτI : τ ∈ Iν := ⟨hτ, hdτ⟩
            have hτ₀I : τ₀ ∈ Iν := ⟨hτ₀, mem_ball_self hν⟩
            have hiff_p :
                ((rayLift (γs s) τ₀ = uF p (τ₀ • γs s) ∧ rayLift (γs s₀) τ₀ = uF p (τ₀ • γs s₀)) ∨
                 (rayLift (γs s) τ₀ = -uF p (τ₀ • γs s) ∧ rayLift (γs s₀) τ₀ = -uF p (τ₀ • γs s₀))) ↔
                ((rayLift (γs s) τ = uF p (τ • γs s) ∧ rayLift (γs s₀) τ = uF p (τ • γs s₀)) ∨
                 (rayLift (γs s) τ = -uF p (τ • γs s) ∧ rayLift (γs s₀) τ = -uF p (τ • γs s₀))) := by
              rcases hcs with es | es <;> rcases hc0 with e0 | e0
              · exact iff_of_true (Or.inl ⟨es τ₀ hτ₀I, e0 τ₀ hτ₀I⟩) (Or.inl ⟨es τ hτI, e0 τ hτI⟩)
              · exact iff_of_false
                  (by rintro (⟨_, b⟩ | ⟨a, _⟩)
                      · exact hneF p _ hp0 (eq_zero_of_neg _ (b.symm.trans (e0 τ₀ hτ₀I)))
                      · exact hneF p _ hps (eq_zero_of_neg _ ((es τ₀ hτ₀I).symm.trans a)))
                  (by rintro (⟨_, b⟩ | ⟨a, _⟩)
                      · exact hneF p _ (hνO hτI.2).1 (eq_zero_of_neg _ (b.symm.trans (e0 τ hτI)))
                      · exact hneF p _ (hνO hτI.2).2 (eq_zero_of_neg _ ((es τ hτI).symm.trans a)))
              · exact iff_of_false
                  (by rintro (⟨a, _⟩ | ⟨_, b⟩)
                      · exact hneF p _ hps (eq_zero_of_neg _ (a.symm.trans (es τ₀ hτ₀I)))
                      · exact hneF p _ hp0 (eq_zero_of_neg _ ((e0 τ₀ hτ₀I).symm.trans b)))
                  (by rintro (⟨a, _⟩ | ⟨_, b⟩)
                      · exact hneF p _ (hνO hτI.2).2 (eq_zero_of_neg _ (a.symm.trans (es τ hτI)))
                      · exact hneF p _ (hνO hτI.2).1 (eq_zero_of_neg _ ((e0 τ hτI).symm.trans b)))
              · exact iff_of_true (Or.inr ⟨es τ₀ hτ₀I, e0 τ₀ hτ₀I⟩) (Or.inr ⟨es τ hτI, e0 τ hτI⟩)
            exact ⟨fun hg => ⟨hτ, fun q hq0 hqs =>
                hindep_p τ hτ p q (hνO hτI.2).1 (hνO hτI.2).2 hq0 hqs (hiff_p.mp (hg.2 p hp0 hps))⟩,
              fun hg => ⟨hτ₀, fun q hq0 hqs =>
                hindep_p τ₀ hτ₀ p q hp0 hps hq0 hqs (hiff_p.mpr (hg.2 p (hνO hτI.2).1 (hνO hτI.2).2))⟩⟩
          have h0Good : (0 : ℝ) ∈ Good := by
            refine ⟨⟨le_rfl, zero_le_one⟩, fun p hp0 _ => ?_⟩
            simp only [zero_smul] at hp0 ⊢
            rw [(hray_spec (γs s)).2.1, (hray_spec (γs s₀)).2.1]
            rcases hpm 0 p 0 (mem_ball_self (hrF 0)) hp0 with h | h
            · exact Or.inl ⟨h, h⟩
            · exact Or.inr ⟨h, h⟩
          have h1Good : (1 : ℝ) ∈ Good := by
            let U₁ := {θ : ℝ | ∃ ν > 0, ∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < ν → θ' ∈ Good}
            let U₂ := {θ : ℝ | ∃ ν > 0, ∀ θ' ∈ Icc (0 : ℝ) 1, |θ' - θ| < ν → θ' ∉ Good}
            have hU₁o : IsOpen U₁ := Metric.isOpen_iff.mpr fun θ ⟨ν, hν, h⟩ =>
              ⟨ν / 2, half_pos hν, fun w hw => ⟨ν / 2, half_pos hν, fun θ' hθ' hd =>
                h θ' hθ' (by rw [mem_ball, Real.dist_eq] at hw; rw [abs_lt] at hw hd ⊢; constructor <;> linarith)⟩⟩
            have hU₂o : IsOpen U₂ := Metric.isOpen_iff.mpr fun θ ⟨ν, hν, h⟩ =>
              ⟨ν / 2, half_pos hν, fun w hw => ⟨ν / 2, half_pos hν, fun θ' hθ' hd =>
                h θ' hθ' (by rw [mem_ball, Real.dist_eq] at hw; rw [abs_lt] at hw hd ⊢; constructor <;> linarith)⟩⟩
            have hcov : Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun θ hθ => by
              obtain ⟨ν, hν, hiff⟩ := hloc_τ θ hθ
              by_cases hg : θ ∈ Good
              · exact Or.inl ⟨ν, hν, fun θ' hθ' hd => (hiff θ' hθ' hd).mp hg⟩
              · exact Or.inr ⟨ν, hν, fun θ' hθ' hd h' => hg ((hiff θ' hθ' hd).mpr h')⟩
            by_contra hnot
            obtain ⟨ν₀, hν₀, h0i⟩ := hloc_τ 0 ⟨le_rfl, zero_le_one⟩
            obtain ⟨ν₁, hν₁, h1i⟩ := hloc_τ 1 ⟨zero_le_one, le_rfl⟩
            obtain ⟨w, hwI, ⟨_, hνa, ha⟩, ⟨_, hνb, hb⟩⟩ := isPreconnected_Icc U₁ U₂ hU₁o hU₂o hcov
              ⟨0, ⟨le_rfl, zero_le_one⟩, ν₀, hν₀, fun θ' hθ' hd => (h0i θ' hθ' hd).mp h0Good⟩
              ⟨1, ⟨zero_le_one, le_rfl⟩, ν₁, hν₁, fun θ' hθ' hd h' => hnot ((h1i θ' hθ' hd).mpr h')⟩
            exact hb w hwI (by simp [hνb]) (ha w hwI (by simp [hνa]))
          have h10 : (1 : ℝ) • γs s₀ ∈ ball z₀ (rF z₀) := by simpa using hγs_mem s₀ hs₀
          have h1s : (1 : ℝ) • γs s ∈ ball z₀ (rF z₀) := by simpa using hγs_mem s hs
          rcases h1Good.2 z₀ h10 h1s with ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨1, Or.inl rfl, by simpa using a, by simpa using b⟩
          · exact ⟨-1, Or.inr rfl, by simpa using a, by simpa using b⟩
        rcases hσ with rfl | rfl
        · simp [has, ha0]
        · refine iff_of_false
            (fun h => hneF z₀ _ (hγs_mem s₀ hs₀) (eq_zero_of_eq_neg_c (h.symm.trans (by simpa using ha0))))
            (fun h => hneF z₀ _ (hγs_mem s hs) (eq_zero_of_eq_neg_c (h.symm.trans (by simpa using has))))
      have hiff01 : U (γs 0) = uF z₀ (γs 0) ↔ U (γs 1) = uF z₀ (γs 1) := by
        let S₁ := {s : ℝ | ∃ δ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < δ → U (γs s') = uF z₀ (γs s')}
        let S₂ := {s : ℝ | ∃ δ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < δ → U (γs s') ≠ uF z₀ (γs s')}
        have hS₁o : IsOpen S₁ := Metric.isOpen_iff.mpr fun s ⟨δ, hδ, h⟩ =>
          ⟨δ / 2, half_pos hδ, fun w hw => ⟨δ / 2, half_pos hδ, fun s' hs' hd =>
            h s' hs' (by rw [mem_ball, Real.dist_eq] at hw; rw [abs_lt] at hw hd ⊢; constructor <;> linarith)⟩⟩
        have hS₂o : IsOpen S₂ := Metric.isOpen_iff.mpr fun s ⟨δ, hδ, h⟩ =>
          ⟨δ / 2, half_pos hδ, fun w hw => ⟨δ / 2, half_pos hδ, fun s' hs' hd =>
            h s' hs' (by rw [mem_ball, Real.dist_eq] at hw; rw [abs_lt] at hw hd ⊢; constructor <;> linarith)⟩⟩
        have hcov : Icc (0 : ℝ) 1 ⊆ S₁ ∪ S₂ := fun s hs => by
          obtain ⟨δ, hδ, hiff⟩ := hloc_const s hs
          by_cases he : U (γs s) = uF z₀ (γs s)
          · exact Or.inl ⟨δ, hδ, fun s' hs' hd => (hiff s' hs' hd).mp he⟩
          · exact Or.inr ⟨δ, hδ, fun s' hs' hd h' => he ((hiff s' hs' hd).mpr h')⟩
        obtain ⟨δ₀, hδ₀, hi0⟩ := hloc_const 0 ⟨le_rfl, zero_le_one⟩
        obtain ⟨δ₁, hδ₁, hi1⟩ := hloc_const 1 ⟨zero_le_one, le_rfl⟩
        constructor
        · intro h0; by_contra h1
          obtain ⟨w, hw, ⟨_, ha, hwa⟩, ⟨_, hb, hwb⟩⟩ := isPreconnected_Icc S₁ S₂ hS₁o hS₂o hcov
            ⟨0, ⟨le_rfl, zero_le_one⟩, δ₀, hδ₀, fun s' hs' hd => (hi0 s' hs' hd).mp h0⟩
            ⟨1, ⟨zero_le_one, le_rfl⟩, δ₁, hδ₁, fun s' hs' hd h' => h1 ((hi1 s' hs' hd).mpr h')⟩
          exact hwb w hw (by simp [hb]) (hwa w hw (by simp [ha]))
        · intro h1; by_contra h0
          obtain ⟨w, hw, ⟨_, ha, hwa⟩, ⟨_, hb, hwb⟩⟩ := isPreconnected_Icc S₁ S₂ hS₁o hS₂o hcov
            ⟨1, ⟨zero_le_one, le_rfl⟩, δ₁, hδ₁, fun s' hs' hd => (hi1 s' hs' hd).mp h1⟩
            ⟨0, ⟨le_rfl, zero_le_one⟩, δ₀, hδ₀, fun s' hs' hd h' => h0 ((hi0 s' hs' hd).mpr h')⟩
          exact hwb w hw (by simp [hb]) (hwa w hw (by simp [ha]))
      have hg0 : γs 0 = z₀ := by simp [γs]
      have hg1 : γs 1 = z := by simp [γs]
      change U (γs 0) = uF z₀ (γs 0) ↔ U (γs 1) = uF z₀ (γs 1) at hiff01
      rw [hg0, hg1] at hiff01
      refine ⟨hiff01.mp, fun hneg => ?_⟩
      rcases hpm0 z hz with hpos | hn
      · exfalso
        exact hneF z₀ z₀ (mem_ball_self (hrF z₀))
          (eq_zero_of_eq_neg_c ((hiff01.mpr hpos).symm.trans hneg))
      · exact hn
    rcases hpm0 z₀ (mem_ball_self (hrF z₀)) with h0 | h0
    · exact Or.inl fun z hz => (hsame z hz).1 h0
    · exact Or.inr fun z hz => (hsame z hz).2 h0
  have hU_cd : ContDiff ℝ 1 U := contDiff_iff_contDiffAt.mpr fun z₀ => by
    rcases hU_loc z₀ with heq | hneg
    · exact ((hsmF z₀).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hrF z₀)))).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hrF z₀))] with z hz; exact heq z hz)
    · exact ((hsmF z₀).neg.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hrF z₀)))).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hrF z₀))] with z hz; exact hneg z hz)
  have hU_norm : ∀ z : ℂ, ‖U z‖ = 1 := fun z => by
    rcases hU_loc z with heq | hneg
    · rw [heq z (mem_ball_self (hrF z))]; exact hnormF z z (mem_ball_self (hrF z))
    · rw [hneg z (mem_ball_self (hrF z)), norm_neg]; exact hnormF z z (mem_ball_self (hrF z))
  have hU_tan : ∀ z : ℂ, ∃ α : F.Idx, kleinPi z ∈ (F.chart α).source ∧
      ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ (fun w : ℂ => F.chart α (kleinPi w)) z (U z) = c • leafDir1 := fun z => by
    obtain ⟨c, hc, hfd⟩ := htanF z z (mem_ball_self (hrF z))
    refine ⟨αF z, hsrcF z z (mem_ball_self (hrF z)), ?_⟩
    rcases hU_loc z with heq | hneg
    · exact ⟨c, hc.ne', by rw [heq z (mem_ball_self (hrF z))]; exact hfd⟩
    · exact ⟨-c, neg_ne_zero.mpr hc.ne',
        by rw [hneg z (mem_ball_self (hrF z)), map_neg, hfd, neg_smul]⟩
  have hU_deck : ∀ p : ℤ × ℤ, ∃ εp : ℝ, (εp = 1 ∨ εp = -1) ∧
      ∀ z : ℂ, U (kleinAct p z) = εp • linAct p.2 (U z) := fun p => by
    have hpm_d : ∀ z : ℂ,
        U (kleinAct p z) = linAct p.2 (U z) ∨ U (kleinAct p z) = -linAct p.2 (U z) := fun z => by
      obtain ⟨α₁, hsrc₁, c₁, hc₁, hfd₁⟩ := hU_tan (kleinAct p z)
      obtain ⟨α₂, hsrc₂, c₂, hc₂, hfd₂⟩ := hU_tan z
      have hsrc₂' : kleinPi (kleinAct p z) ∈ (F.chart α₂).source := by
        rwa [kleinPi_kleinAct]
      have hd_inv : HasFDerivAt (kleinAct (kleinInv p))
          (fderiv ℝ (kleinAct (kleinInv p)) (kleinAct p z)) (kleinAct p z) :=
        ((contDiff_kleinAct (k := 1) (kleinInv p)).differentiable (by simp)
          (kleinAct p z)).hasFDerivAt
      have hfd₂' : fderiv ℝ (fun w : ℂ => F.chart α₂ (kleinPi w)) (kleinAct p z)
          (linAct p.2 (U z)) = c₂ • leafDir1 := by
        have hcomp_eq : (fun w : ℂ => F.chart α₂ (kleinPi w)) =
            (fun w : ℂ => F.chart α₂ (kleinPi w)) ∘ kleinAct (kleinInv p) := by
          funext w; dsimp only [Function.comp]; rw [kleinPi_kleinAct]
        have hdψ : DifferentiableAt ℝ (fun w : ℂ => F.chart α₂ (kleinPi w)) z :=
          differentiableAt_foliChart_pi F α₂ hsrc₂
        have hdψ' : DifferentiableAt ℝ (fun w : ℂ => F.chart α₂ (kleinPi w))
            (kleinAct (kleinInv p) (kleinAct p z)) := by rwa [kleinAct_left_inv]
        have hfe : fderiv ℝ (fun w : ℂ => F.chart α₂ (kleinPi w)) (kleinAct p z) =
            (fderiv ℝ (fun w : ℂ => F.chart α₂ (kleinPi w)) z).comp
              (fderiv ℝ (kleinAct (kleinInv p)) (kleinAct p z)) := by
          have h1 := fderiv_comp (kleinAct p z) hdψ' hd_inv.differentiableAt
          rw [← hcomp_eq] at h1; simpa only [kleinAct_left_inv] using h1
        rw [hfe]; dsimp only [ContinuousLinearMap.comp_apply]
        have hinv_v : fderiv ℝ (kleinAct (kleinInv p)) (kleinAct p z) (linAct p.2 (U z)) = U z := by
          let L : ℂ →L[ℝ] ℂ :=
            { toLinearMap :=
                { toFun := linAct p.2
                  map_add' := linAct_add p.2
                  map_smul' := fun r w => by
                    apply Complex.ext
                    · simp [linAct_re]; ring
                    · simp [linAct_im] }
              cont := (contDiff_linAct (k := ⊤) p.2).continuous }
          have hdp : HasFDerivAt (kleinAct p) L z := L.hasFDerivAt.add_const _
          have hcomp_d : HasFDerivAt ((kleinAct (kleinInv p)) ∘ (kleinAct p))
              ((fderiv ℝ (kleinAct (kleinInv p)) (kleinAct p z)).comp L) z :=
            hd_inv.comp z hdp
          have hid : (kleinAct (kleinInv p)) ∘ (kleinAct p) = id := funext (kleinAct_left_inv p)
          rw [hid] at hcomp_d
          have hfeq : (fderiv ℝ (kleinAct (kleinInv p)) (kleinAct p z)).comp L = ContinuousLinearMap.id ℝ ℂ :=
            hcomp_d.fderiv.symm.trans fderiv_id
          exact congrArg (fun M : ℂ →L[ℝ] ℂ => M (U z)) hfeq
        rw [hinv_v, hfd₂]
      rcases lt_or_gt_of_ne hc₁ with hneg1 | hpos1
      · have hfd₁' : fderiv ℝ (fun w : ℂ => F.chart α₁ (kleinPi w)) (kleinAct p z)
            (-U (kleinAct p z)) = (-c₁) • leafDir1 := by rw [map_neg, hfd₁, neg_smul]
        rcases unit_tangent_eq_or_neg F (kleinAct p z) hsrc₁ hsrc₂'
          (by rw [norm_neg, hU_norm]) (by rw [norm_linAct, hU_norm]) (neg_pos.mpr hneg1)
          hfd₁' hfd₂' with h | h
        · right; exact neg_eq_iff_eq_neg.mp h
        · left; exact neg_inj.mp h
      · exact unit_tangent_eq_or_neg F (kleinAct p z) hsrc₁ hsrc₂'
          (hU_norm _) (by rw [norm_linAct, hU_norm]) hpos1 hfd₁ hfd₂'
    rcases const_sign_on_preconnected isPreconnected_univ
      (hU_cd.continuous.comp (contDiff_kleinAct (k := ⊤) p).continuous).continuousOn
      ((contDiff_linAct (k := ⊤) p.2).continuous.comp hU_cd.continuous).continuousOn
      (fun z _ => norm_ne_zero_iff.mp (by rw [Function.comp_apply, norm_linAct, hU_norm]; exact one_ne_zero))
      (fun z _ => hpm_d z) (mem_univ 0) with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun z => by simpa using hpos z trivial⟩
    · exact ⟨-1, Or.inr rfl, fun z => by simpa using hneg z trivial⟩
  obtain ⟨εa, hεa, hUa⟩ := hU_deck (1, 0)
  obtain ⟨εb, hεb, hUb⟩ := hU_deck (0, 1)
  have hUa' : ∀ z : ℂ, U (z + 1) = εa • U z := fun z => by
    have := hUa z
    have h1 : kleinAct (1, 0) z = z + 1 := by simp [kleinAct, linAct]
    have h2 : linAct 0 (U z) = U z := by simp [linAct]
    rwa [h1, h2] at this
  have hUb' : ∀ z : ℂ, U (hRefl z + I) = εb • hRefl (U z) := fun z => by
    have := hUb z
    have h1 : kleinAct (0, 1) z = hRefl z + I := by simp [kleinAct, linAct]
    have h2 : linAct 1 (U z) = hRefl (U z) := by simp [linAct]
    rwa [h1, h2] at this
  have hεa_sq : εa * εa = 1 := by rcases hεa with rfl | rfl <;> norm_num
  have hεb_sq : εb * εb = 1 := by rcases hεb with rfl | rfl <;> norm_num
  have hU_per2x : ∀ z : ℂ, U (z + 2) = U z := fun z => by
    have : z + 2 = (z + 1) + 1 := by ring
    rw [this, hUa', hUa', smul_smul, hεa_sq, one_smul]
  have hU_per2y : ∀ z : ℂ, U (z + 2 * I) = U z := fun z => by
    have : z + 2 * I = hRefl (hRefl z + I) + I := by
      rw [hRefl_add, hRefl_hRefl]
      have hI : hRefl I = I := by apply Complex.ext <;> simp [hRefl]
      rw [hI]; ring
    rw [this, hUb', hUb', hRefl_smul, hRefl_hRefl, smul_smul, hεb_sq, one_smul]
  let Q : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc 0 2 ×ˢ Icc 0 2)
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hfd_cont : Continuous (fun z : ℂ => ‖fderiv ℝ U z‖) :=
    continuous_norm.comp (hU_cd.continuous_fderiv (by simp))
  obtain ⟨z_max, _, hzmax⟩ := hQc.exists_isMaxOn ⟨0, ⟨(0, 0), ⟨by norm_num, by norm_num⟩, by simp⟩⟩
    hfd_cont.continuousOn
  let L : ℝ := ‖fderiv ℝ U z_max‖ + 1
  have hLp : 0 < L := by linarith [norm_nonneg (fderiv ℝ U z_max)]
  have hU_per : ∀ (m n : ℤ) (z : ℂ), U (z + 2 * (m : ℂ) + 2 * (n : ℂ) * I) = U z := by
    have hnat : ∀ {d : ℂ}, (∀ z, U (z + d) = U z) → ∀ (m : ℤ) (z : ℂ), U (z + (m : ℂ) * d) = U z := by
      intro d hd m
      have hp : ∀ k : ℕ, ∀ z : ℂ, U (z + (k : ℂ) * d) = U z := fun k => by
        induction k with
        | zero => intro z; simp
        | succ k ih => intro z; rw [Nat.cast_succ, show z + ((k : ℂ) + 1) * d = (z + (k : ℂ) * d) + d by ring, hd, ih]
      cases m with
      | ofNat k => intro z; simpa using hp k z
      | negSucc k =>
        intro z
        have h1 := hp (k + 1) (z + (Int.negSucc k : ℂ) * d)
        have he : z + (Int.negSucc k : ℂ) * d + ((k + 1 : ℕ) : ℂ) * d = z := by
          rw [Int.cast_negSucc]; push_cast; ring
        rw [he] at h1; exact h1.symm
    have hx : ∀ (m : ℤ) (z : ℂ), U (z + 2 * (m : ℂ)) = U z := fun m z => by
      simpa [mul_comm] using hnat hU_per2x m z
    have hy : ∀ (n : ℤ) (z : ℂ), U (z + 2 * (n : ℂ) * I) = U z := fun n z => by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hnat hU_per2y n z
    intro m n z
    rw [show z + 2 * (m : ℂ) + 2 * (n : ℂ) * I = (z + 2 * (m : ℂ)) + 2 * (n : ℂ) * I from rfl,
      hy, hx]
  have hfd_bound : ∀ z : ℂ, ‖fderiv ℝ U z‖ ≤ L := fun z => by
    let m : ℤ := -⌊z.re / 2⌋
    let n : ℤ := -⌊z.im / 2⌋
    let c : ℂ := 2 * (m : ℂ) + 2 * (n : ℂ) * I
    have hshift : (fun w : ℂ => U (w + c)) = U := funext fun w => by
      have : w + c = w + 2 * (m : ℂ) + 2 * (n : ℂ) * I := by simp [c, add_assoc]
      rw [this, hU_per]
    have hfeq : fderiv ℝ U (z + c) = fderiv ℝ U z := by
      have h1 : fderiv ℝ (fun w : ℂ => U (w + c)) z = fderiv ℝ U z := by rw [hshift]
      have h2 : fderiv ℝ (fun w : ℂ => U (w + c)) z = fderiv ℝ U (z + c) := by
        have hd1 : HasFDerivAt U (fderiv ℝ U (z + c)) (z + c) :=
          (hU_cd.differentiable (by simp) (z + c)).hasFDerivAt
        have hd2 : HasFDerivAt (fun w : ℂ => w + c) (ContinuousLinearMap.id ℝ ℂ) z :=
          (hasFDerivAt_id z).add_const c
        have hcomp : HasFDerivAt (fun w : ℂ => U (w + c)) (fderiv ℝ U (z + c)) z :=
          by simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hd1.comp z hd2
        exact hcomp.fderiv
      exact h2.symm.trans h1
    have hmemQ : z + c ∈ Q := by
      refine ⟨((z + c).re, (z + c).im), ⟨?_, ?_⟩, by apply Complex.ext <;> simp⟩
      · have h1 := Int.floor_le (z.re / 2)
        have h2 := Int.lt_floor_add_one (z.re / 2)
        have he : (z + c).re = z.re - 2 * (⌊z.re / 2⌋ : ℝ) := by
          dsimp only [c, m]; push_cast; simp; ring
        rw [he]; constructor <;> linarith
      · have h1 := Int.floor_le (z.im / 2)
        have h2 := Int.lt_floor_add_one (z.im / 2)
        have he : (z + c).im = z.im - 2 * (⌊z.im / 2⌋ : ℝ) := by
          dsimp only [c, n]; push_cast; simp; ring
        rw [he]; constructor <;> linarith
    have hle : ‖fderiv ℝ U (z + c)‖ ≤ ‖fderiv ℝ U z_max‖ := hzmax hmemQ
    rw [hfeq] at hle; linarith
  have hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖ := fun z₁ z₂ =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hU_cd.differentiable (by simp) z) (fun z _ => hfd_bound z) trivial trivial
  exact ⟨U, εa, εb, L, hU_cd, hU_norm, hεa, hεb, hUa', hUb', hU_per2x, hU_per2y, hLp, hLip, hU_tan⟩

/-! #### Elementary global ODE flow and Gronwall uniqueness for bounded globally Lipschitz `U` -/

/-- Gronwall bound for two integral curves of a globally `L`-Lipschitz vector field `U : C -> C`. -/
lemma gronwall_ode {U : ℂ → ℂ} {L : ℝ} (_hL : 0 < L)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ}
    (hd₁ : ∀ t ∈ Icc a b, HasDerivAt γ₁ (U (γ₁ t)) t)
    (hd₂ : ∀ t ∈ Icc a b, HasDerivAt γ₂ (U (γ₂ t)) t) :
    ∀ t ∈ Icc a b, ‖γ₁ t - γ₂ t‖ ≤ Real.exp (L * (t - a)) * ‖γ₁ a - γ₂ a‖ := by
  intro t ht
  let w : ℝ → ℂ := fun s => γ₁ s - γ₂ s
  let g : ℝ → ℝ := fun s => Real.exp (-2 * L * (s - a)) * ((w s).re ^ 2 + (w s).im ^ 2)
  have hnsq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hgd : ∀ s ∈ Icc a t, HasDerivAt g
      (Real.exp (-2 * L * (s - a)) *
        (2 * ((w s).re * (U (γ₁ s) - U (γ₂ s)).re + (w s).im * (U (γ₁ s) - U (γ₂ s)).im) -
          2 * L * ((w s).re ^ 2 + (w s).im ^ 2))) s := by
    intro s hs
    have hs' : s ∈ Icc a b := ⟨hs.1, le_trans hs.2 ht.2⟩
    have hwd : HasDerivAt w (U (γ₁ s) - U (γ₂ s)) s := (hd₁ s hs').sub (hd₂ s hs')
    have hre : HasDerivAt (fun τ => (w τ).re) (U (γ₁ s) - U (γ₂ s)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hwd
    have him : HasDerivAt (fun τ => (w τ).im) (U (γ₁ s) - U (γ₂ s)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hwd
    have hq : HasDerivAt (fun τ => (w τ).re ^ 2 + (w τ).im ^ 2)
        (2 * ((w s).re * (U (γ₁ s) - U (γ₂ s)).re + (w s).im * (U (γ₁ s) - U (γ₂ s)).im)) s := by
      have h1 : HasDerivAt (fun τ => (w τ).re * (w τ).re + (w τ).im * (w τ).im)
          (((U (γ₁ s) - U (γ₂ s)).re * (w s).re + (w s).re * (U (γ₁ s) - U (γ₂ s)).re) +
           ((U (γ₁ s) - U (γ₂ s)).im * (w s).im + (w s).im * (U (γ₁ s) - U (γ₂ s)).im)) s :=
        (hre.mul hre).add (him.mul him)
      simpa only [sq] using h1.congr_deriv (by ring)
    have he : HasDerivAt (fun τ => Real.exp (-2 * L * (τ - a)))
        (Real.exp (-2 * L * (s - a)) * (-2 * L)) s := by
      have hlin : HasDerivAt (fun τ => -2 * L * (τ - a)) (-2 * L) s := by
        simpa using ((hasDerivAt_id' s).sub_const a).const_mul (-2 * L)
      exact hlin.exp
    exact (he.mul hq).congr_deriv (by ring)
  have hgnp : ∀ s ∈ Icc a t,
      Real.exp (-2 * L * (s - a)) *
        (2 * ((w s).re * (U (γ₁ s) - U (γ₂ s)).re + (w s).im * (U (γ₁ s) - U (γ₂ s)).im) -
          2 * L * ((w s).re ^ 2 + (w s).im ^ 2)) ≤ 0 := by
    intro s _
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    set d := U (γ₁ s) - U (γ₂ s)
    have hcs : (w s).re * d.re + (w s).im * d.im ≤ ‖w s‖ * ‖d‖ := by
      have heq : (w s).re * d.re + (w s).im * d.im = (starRingEnd ℂ (w s) * d).re := by
        simp
      rw [heq]
      exact le_trans (Complex.re_le_norm _) (by rw [norm_mul, RCLike.norm_conj])
    have hdl : ‖d‖ ≤ L * ‖w s‖ := hLip (γ₁ s) (γ₂ s)
    rw [hnsq]
    nlinarith [norm_nonneg (w s), _hL]
  have hgle : g t ≤ g a := by
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a t)
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hgd s (interior_subset hs)).deriv]; exact hgnp s (interior_subset hs))
    exact hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp only [g] at hgle
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, hnsq, hnsq] at hgle
  have hsq : ‖w t‖ ^ 2 ≤ (Real.exp (L * (t - a)) * ‖w a‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h1 := mul_le_mul_of_nonneg_left hgle (Real.exp_pos (2 * L * (t - a))).le
    rw [← mul_assoc, ← Real.exp_add] at h1
    have he0 : 2 * L * (t - a) + -2 * L * (t - a) = 0 := by ring
    have he2 : (2 : ℕ) * (L * (t - a)) = 2 * L * (t - a) := by push_cast; ring
    rw [he0, Real.exp_zero, one_mul] at h1
    rwa [he2]
  exact le_of_sq_le_sq hsq (by positivity)

lemma hasDerivAt_comp_neg {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (h : HasDerivAt f v (-s)) :
    HasDerivAt (fun τ : ℝ => f (-τ)) (-v) s := by
  simpa [Function.comp_def] using h.scomp s (hasDerivAt_neg s)

lemma hasDerivAt_comp_add_r {f : ℝ → ℂ} {v : ℂ} {t c : ℝ} (h : HasDerivAt f v (t + c)) :
    HasDerivAt (fun τ : ℝ => f (τ + c)) v t := by
  simpa [Function.comp_def] using h.scomp t ((hasDerivAt_id' t).add_const c)

lemma hasDerivAt_comp_neg_add_r {f : ℝ → ℂ} {v : ℂ} {t c : ℝ} (h : HasDerivAt f v (-t + c)) :
    HasDerivAt (fun τ : ℝ => f (-τ + c)) (-v) t := by
  simpa [Function.comp_def] using h.scomp t ((hasDerivAt_neg t).add_const c)

/-- Global ODE uniqueness on `R` for globally Lipschitz `U : C -> C`. -/
lemma ode_unique_global {U : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    {γ₁ γ₂ : ℝ → ℂ} (hd₁ : ∀ t : ℝ, HasDerivAt γ₁ (U (γ₁ t)) t)
    (hd₂ : ∀ t : ℝ, HasDerivAt γ₂ (U (γ₂ t)) t) (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t : ℝ, γ₁ t = γ₂ t := by
  intro t
  by_cases ht : 0 ≤ t
  · have h := gronwall_ode hL hLip (a := 0) (b := t) (fun s _ => hd₁ s) (fun s _ => hd₂ s)
      t ⟨ht, le_rfl⟩
    rw [h0, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  · push Not at ht
    have hLip' : ∀ z₁ z₂ : ℂ, ‖(-U z₁) - (-U z₂)‖ ≤ L * ‖z₁ - z₂‖ := fun z₁ z₂ => by
      have : -U z₁ - -U z₂ = -(U z₁ - U z₂) := by ring
      rw [this, norm_neg]; exact hLip z₁ z₂
    have h := gronwall_ode hL hLip' (γ₁ := fun s => γ₁ (-s)) (γ₂ := fun s => γ₂ (-s))
      (a := 0) (b := -t)
      (fun s _ => hasDerivAt_comp_neg (hd₁ (-s)))
      (fun s _ => hasDerivAt_comp_neg (hd₂ (-s)))
      (-t) ⟨by linarith, le_rfl⟩
    simp only [neg_zero, h0, sub_self, norm_zero, mul_zero, neg_neg] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Global smooth ODE flow `Φ : R -> C -> C` of a globally `L`-Lipschitz vector field `U : C -> C`. -/
theorem exists_global_flow {U : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hUc : Continuous U)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖) :
    ∃ Φ : ℝ → ℂ → ℂ,
      (∀ z : ℂ, Φ 0 z = z) ∧
      (∀ (t : ℝ) (z : ℂ), HasDerivAt (fun s => Φ s z) (U (Φ t z)) t) ∧
      (∀ (t s : ℝ) (z : ℂ), Φ (t + s) z = Φ t (Φ s z)) ∧
      (∀ (t : ℝ) (z₁ z₂ : ℂ), ‖Φ t z₁ - Φ t z₂‖ ≤ Real.exp (L * |t|) * ‖z₁ - z₂‖) ∧
      Continuous (fun p : ℝ × ℂ => Φ p.1 p.2) := by
  let h : ℝ := 1 / (4 * L)
  have hh : 0 < h := div_pos one_pos (by positivity)
  have step_sol : ∀ z₀ : ℂ, ∃ γ : ℝ → ℂ, γ 0 = z₀ ∧
      ∀ t ∈ Ioo (-2 * h) (2 * h), HasDerivAt γ (U (γ t)) t := by
    intro z₀
    let δ : ℝ := 2 * h
    have hδ : 0 < δ := by positivity
    have hLδ : L * δ = 1 / 2 := by dsimp [δ, h]; field_simp; ring
    let pic : ℕ → ℝ → ℂ := fun n =>
      Nat.rec (fun _ => z₀) (fun _ f t => z₀ + ∫ s in (0 : ℝ)..t, U (f s)) n
    have hpic_c : ∀ n : ℕ, Continuous (pic n) := fun n => by
      induction n with
      | zero => exact continuous_const
      | succ n ih =>
        exact continuous_const.add
          (intervalIntegral.continuous_primitive
            (fun a b => (hUc.comp ih).intervalIntegrable a b) 0)
    let M₀ : ℝ := ‖U z₀‖ * δ
    have hM₀ : 0 ≤ M₀ := by positivity
    have hdiff : ∀ n : ℕ, ∀ t ∈ Icc (-δ) δ,
        ‖pic (n + 1) t - pic n t‖ ≤ M₀ * (1 / 2 : ℝ) ^ n := fun n => by
      induction n with
      | zero =>
        intro t ht
        change ‖(z₀ + ∫ s in (0 : ℝ)..t, U z₀) - z₀‖ ≤ M₀ * (1 / 2 : ℝ) ^ 0
        simp only [pow_zero, mul_one, add_sub_cancel_left, intervalIntegral.integral_const,
          sub_zero, norm_smul, Real.norm_eq_abs, mul_comm (|t|)]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (norm_nonneg _)
      | succ n ih =>
        intro t ht
        have hsub : pic (n + 2) t - pic (n + 1) t =
            ∫ s in (0 : ℝ)..t, (U (pic (n + 1) s) - U (pic n s)) := by
          change (z₀ + ∫ s in (0 : ℝ)..t, U (pic (n + 1) s)) -
            (z₀ + ∫ s in (0 : ℝ)..t, U (pic n s)) = _
          have hi1 : IntervalIntegrable (fun s => U (pic (n + 1) s)) volume 0 t :=
            (hUc.comp (hpic_c (n + 1))).intervalIntegrable 0 t
          have hi2 : IntervalIntegrable (fun s => U (pic n s)) volume 0 t :=
            (hUc.comp (hpic_c n)).intervalIntegrable 0 t
          rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2]
        rw [hsub]
        have hbd : ∀ s ∈ Set.uIoc 0 t,
            ‖U (pic (n + 1) s) - U (pic n s)‖ ≤ L * (M₀ * (1 / 2 : ℝ) ^ n) := fun s hs => by
          have hsI : s ∈ Icc (-δ) δ :=
            uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht (Set.uIoc_subset_uIcc hs)
          exact le_trans (hLip _ _) (mul_le_mul_of_nonneg_left (ih s hsI) hL.le)
        calc ‖∫ s in (0 : ℝ)..t, (U (pic (n + 1) s) - U (pic n s))‖
            ≤ L * (M₀ * (1 / 2 : ℝ) ^ n) * |t - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ ≤ L * (M₀ * (1 / 2 : ℝ) ^ n) * δ := by
              rw [sub_zero]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
          _ = M₀ * (1 / 2 : ℝ) ^ n * (L * δ) := by ring
          _ = M₀ * (1 / 2 : ℝ) ^ (n + 1) := by rw [hLδ, pow_succ]; ring
    have hgeom : ∀ n k : ℕ, ∀ t ∈ Icc (-δ) δ,
        ‖pic (n + k) t - pic n t‖ ≤ 2 * M₀ * (1 / 2 : ℝ) ^ n := fun n k t ht => by
      have htel : ∀ r : ℕ, ‖pic (n + r) t - pic n t‖ ≤
          M₀ * (1 / 2 : ℝ) ^ n * (2 - 2 * (1 / 2 : ℝ) ^ r) := fun r => by
        induction r with
        | zero => simp
        | succ r ihr =>
          calc ‖pic (n + r + 1) t - pic n t‖
              ≤ ‖pic (n + r + 1) t - pic (n + r) t‖ + ‖pic (n + r) t - pic n t‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ M₀ * (1 / 2 : ℝ) ^ (n + r) +
                M₀ * (1 / 2 : ℝ) ^ n * (2 - 2 * (1 / 2 : ℝ) ^ r) :=
                add_le_add (hdiff (n + r) t ht) ihr
            _ = M₀ * (1 / 2 : ℝ) ^ n * (2 - 2 * (1 / 2 : ℝ) ^ (r + 1)) := by
                rw [pow_add, pow_succ]; ring
      have h1 := htel k
      have h2 : 0 ≤ (M₀ * (1 / 2 : ℝ) ^ n) * (2 * (1 / 2 : ℝ) ^ k) := by positivity
      linarith
    have hcau : ∀ t ∈ Icc (-δ) δ, CauchySeq (fun n => pic n t) := fun t ht => by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < 2 * M₀ + 1)))).exists
      have hN' : (1 / 2 : ℝ) ^ N * (2 * M₀ + 1) < ε := (lt_div_iff₀ (by positivity)).mp hN
      refine ⟨N, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hba
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [dist_eq_norm, norm_sub_rev]
        have h2 : 2 * M₀ * (1 / 2 : ℝ) ^ a ≤ 2 * M₀ * (1 / 2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha) (by positivity)
        have h3 : 2 * M₀ * (1 / 2 : ℝ) ^ N < ε := by
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ N by positivity, hN']
        linarith [hgeom a k t ht]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
        rw [dist_eq_norm]
        have h2 : 2 * M₀ * (1 / 2 : ℝ) ^ b ≤ 2 * M₀ * (1 / 2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) (by positivity)
        have h3 : 2 * M₀ * (1 / 2 : ℝ) ^ N < ε := by
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ N by positivity, hN']
        linarith [hgeom b k t ht]
    let γ : ℝ → ℂ := fun t =>
      if t ∈ Icc (-δ) δ then limUnder atTop (fun n => pic n t) else z₀
    have hlim : ∀ t ∈ Icc (-δ) δ, Tendsto (fun n => pic n t) atTop (nhds (γ t)) := fun t ht => by
      simp only [γ, if_pos ht]; exact (hcau t ht).tendsto_limUnder
    have hunif : ∀ n : ℕ, ∀ t ∈ Icc (-δ) δ, ‖γ t - pic n t‖ ≤ 2 * M₀ * (1 / 2 : ℝ) ^ n :=
      fun n t ht => le_of_tendsto'
        ((((hlim t ht).comp (tendsto_add_atTop_nat n)).sub_const _).norm)
        (fun k => by dsimp only [Function.comp_apply]; rw [add_comm]; exact hgeom n k t ht)
    have hγc : ContinuousOn γ (Icc (-δ) δ) := Metric.continuousOn_iff.mpr fun t ht ε hε => by
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < 6 * M₀ + 3)))).exists
      have hn' : 2 * M₀ * (1 / 2 : ℝ) ^ n < ε / 3 := by
        have := (lt_div_iff₀ (by positivity)).mp hn
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
      obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.mp (hpic_c n).continuousAt (ε / 3) (div_pos hε (by norm_num))
      refine ⟨η, hη, fun s hs hst => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (γ s) (pic n s) (γ t)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (pic n s) (pic n t) (γ t)
      have h3 : ‖pic n s - pic n t‖ < ε / 3 := by simpa [dist_eq_norm] using hc hst
      have h4 : ‖pic n t - γ t‖ ≤ 2 * M₀ * (1 / 2 : ℝ) ^ n := by
        rw [norm_sub_rev]; exact hunif n t ht
      linarith [hunif n s hs]
    have hUγ : ContinuousOn (fun s => U (γ s)) (Icc (-δ) δ) := hUc.comp_continuousOn hγc
    have hint_eq : ∀ t ∈ Icc (-δ) δ, γ t = z₀ + ∫ s in (0 : ℝ)..t, U (γ s) := fun t ht => by
      have hsub_I : Set.uIcc 0 t ⊆ Icc (-δ) δ :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht
      have hrt : Tendsto (fun n => z₀ + ∫ s in (0 : ℝ)..t, U (pic n s)) atTop
          (nhds (z₀ + ∫ s in (0 : ℝ)..t, U (γ s))) := by
        refine tendsto_const_nhds.add (Metric.tendsto_atTop.mpr fun ε hε => ?_)
        obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < 2 * L * M₀ * δ + 1)))).exists
        have hN' := (lt_div_iff₀ (by positivity)).mp hN
        refine ⟨N, fun n hn => ?_⟩
        have hi1 : IntervalIntegrable (fun s => U (pic n s)) volume 0 t :=
          (hUc.comp (hpic_c n)).intervalIntegrable 0 t
        rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1
          ((hUγ.mono hsub_I).intervalIntegrable)]
        have hbd : ∀ s ∈ Set.uIoc 0 t,
            ‖U (pic n s) - U (γ s)‖ ≤ L * (2 * M₀ * (1 / 2 : ℝ) ^ n) := fun s hs => by
          have hsI := hsub_I (Set.uIoc_subset_uIcc hs)
          refine le_trans (hLip _ _) (mul_le_mul_of_nonneg_left ?_ hL.le)
          rw [norm_sub_rev]; exact hunif n s hsI
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        have ht' : |t - 0| ≤ δ := by rw [sub_zero]; exact abs_le.mpr ht
        have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have h3 : L * (2 * M₀ * (1 / 2 : ℝ) ^ n) * |t - 0| ≤
            L * (2 * M₀ * (1 / 2 : ℝ) ^ n) * δ :=
          mul_le_mul_of_nonneg_left ht' (by positivity)
        have h4 : L * (2 * M₀ * (1 / 2 : ℝ) ^ n) * δ ≤
            (2 * L * M₀ * δ) * (1 / 2 : ℝ) ^ N := by
          have : 0 ≤ 2 * L * M₀ * δ := by positivity
          nlinarith
        nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ N by positivity]
      exact tendsto_nhds_unique ((hlim t ht).comp (tendsto_add_atTop_nat 1)) hrt
    refine ⟨γ, by simpa using hint_eq 0 ⟨by linarith, by linarith⟩, fun t ht => ?_⟩
    have ht' : t ∈ Ioo (-δ) δ := ⟨by dsimp [δ]; linarith [ht.1], by dsimp [δ]; linarith [ht.2]⟩
    have hmem : Icc (-δ) δ ∈ nhds t := Icc_mem_nhds ht'.1 ht'.2
    have hint : IntervalIntegrable (fun s => U (γ s)) volume 0 t :=
      (hUγ.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨ht'.1.le, ht'.2.le⟩)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (fun s => U (γ s)) (nhds t) volume := by
      let fext : ℝ → ℂ := fun s => U (γ (max (-δ) (min δ s)))
      have hfc : Continuous fext := hUc.comp (hγc.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun s => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
      refine ⟨Icc (-δ) δ, hmem, (hfc.aestronglyMeasurable.restrict).congr ?_⟩
      exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
        dsimp [fext]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hftc := (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hUγ.continuousAt hmem)).const_add z₀
    exact hftc.congr_of_eventuallyEq (by filter_upwards [hmem] with s hs; exact hint_eq s hs)
  choose locSol hloc0 hlocd using step_sol
  have hloc_add : ∀ (z : ℂ) (s t : ℝ), |s| ≤ h → |t| < h →
      locSol (locSol z s) t = locSol z (t + s) := by
    intro z s t hs ht
    rw [abs_le] at hs; rw [abs_lt] at ht
    by_cases ht0 : 0 ≤ t
    · have h1 := gronwall_ode hL hLip (γ₁ := locSol (locSol z s))
        (γ₂ := fun τ => locSol z (τ + s)) (a := 0) (b := t)
        (fun τ hτ => hlocd _ τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        (fun τ hτ => hasDerivAt_comp_add_r
          (hlocd z (τ + s) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
        t ⟨ht0, le_rfl⟩
      simp only [hloc0, zero_add, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    · push Not at ht0
      have hLip' : ∀ z₁ z₂ : ℂ, ‖(-U z₁) - (-U z₂)‖ ≤ L * ‖z₁ - z₂‖ := fun z₁ z₂ => by
        have : -U z₁ - -U z₂ = -(U z₁ - U z₂) := by ring
        rw [this, norm_neg]; exact hLip z₁ z₂
      have h1 := gronwall_ode hL hLip'
        (γ₁ := fun τ => locSol (locSol z s) (-τ))
        (γ₂ := fun τ => locSol z (-τ + s)) (a := 0) (b := -t)
        (fun τ hτ => hasDerivAt_comp_neg
          (hlocd _ (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
        (fun τ hτ => hasDerivAt_comp_neg_add_r
          (hlocd z (-τ + s) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
        (-t) ⟨by linarith, le_rfl⟩
      simp only [neg_zero, hloc0, zero_add, sub_self, norm_zero, mul_zero, neg_neg] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  let stepPos : ℕ → ℂ → ℂ := fun n z => Nat.rec z (fun _ w => locSol w h) n
  let stepNeg : ℕ → ℂ → ℂ := fun n z => Nat.rec z (fun _ w => locSol w (-h)) n
  let stepZ : ℤ → ℂ → ℂ := fun k z =>
    match k with
    | Int.ofNat n => stepPos n z
    | Int.negSucc n => stepNeg (n + 1) z
  have hpn : ∀ z : ℂ, locSol (locSol z h) (-h) = z := fun z => by
    calc locSol (locSol z h) (-h)
        = locSol (locSol (locSol z h) (-h / 2)) (-h / 2) := by
          symm; rw [hloc_add _ (-h / 2) (-h / 2) (by rw [abs_le]; constructor <;> linarith)
            (by rw [abs_lt]; constructor <;> linarith)]; ring_nf
      _ = locSol (locSol z (h / 2)) (-h / 2) := by
          congr 1
          rw [hloc_add z h (-h / 2) (by rw [abs_of_pos hh])
            (by rw [abs_lt]; constructor <;> linarith)]; ring_nf
      _ = locSol z 0 := by
          rw [hloc_add z (h / 2) (-h / 2) (by rw [abs_le]; constructor <;> linarith)
            (by rw [abs_lt]; constructor <;> linarith)]; ring_nf
      _ = z := hloc0 z
  have hnp : ∀ z : ℂ, locSol (locSol z (-h)) h = z := fun z => by
    calc locSol (locSol z (-h)) h
        = locSol (locSol (locSol z (-h)) (h / 2)) (h / 2) := by
          symm; rw [hloc_add _ (h / 2) (h / 2) (by rw [abs_le]; constructor <;> linarith)
            (by rw [abs_lt]; constructor <;> linarith)]; ring_nf
      _ = locSol (locSol z (-h / 2)) (h / 2) := by
          congr 1
          rw [hloc_add z (-h) (h / 2) (by rw [abs_neg, abs_of_pos hh])
            (by rw [abs_lt]; constructor <;> linarith)]; ring_nf
      _ = locSol z 0 := by
          rw [hloc_add z (-h / 2) (h / 2) (by rw [abs_le]; constructor <;> linarith)
            (by rw [abs_lt]; constructor <;> linarith)]; ring_nf
      _ = z := hloc0 z
  have hstep_succ : ∀ (k : ℤ) (z : ℂ), stepZ (k + 1) z = locSol (stepZ k z) h := fun k z => by
    cases k with
    | ofNat n => rfl
    | negSucc n =>
      cases n with
      | zero => change z = locSol (locSol z (-h)) h; exact (hnp z).symm
      | succ m =>
        have : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
        rw [this]
        change stepNeg (m + 1) z = locSol (locSol (stepNeg (m + 1) z) (-h)) h
        exact (hnp _).symm
  let Φ : ℝ → ℂ → ℂ := fun t z =>
    let k : ℤ := ⌊t / h⌋
    locSol (stepZ k z) (t - (k : ℝ) * h)
  have hΦ_loc : ∀ (k : ℤ) (t : ℝ) (z : ℂ),
      |t - (k : ℝ) * h| < h → Φ t z = locSol (stepZ k z) (t - (k : ℝ) * h) := by
    intro k t z htk
    let m : ℤ := ⌊t / h⌋
    have hm1 : (m : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le _)
    have hm2 : t < ((m : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
    rw [abs_lt] at htk
    have hkm : m = k ∨ m = k - 1 := by
      have c1 : ((m - k : ℤ) : ℝ) < 1 := by
        have : ((m - k : ℤ) : ℝ) * h < 1 * h := by push_cast; linarith
        exact lt_of_mul_lt_mul_right this hh.le
      have c2 : (-2 : ℝ) < ((m - k : ℤ) : ℝ) := by
        have : (-2 : ℝ) * h < ((m - k : ℤ) : ℝ) * h := by push_cast; linarith
        exact lt_of_mul_lt_mul_right this hh.le
      have d1 : m - k < 1 := by exact_mod_cast c1
      have d2 : (-2 : ℤ) < m - k := by exact_mod_cast c2
      omega
    change locSol (stepZ m z) (t - (m : ℝ) * h) = _
    rcases hkm with rfl | hmk
    · rfl
    · have hk_eq : k = m + 1 := by omega
      have htk_l : -h < t - ((m + 1 : ℤ) : ℝ) * h := by rw [← hk_eq]; exact htk.1
      rw [hk_eq, hstep_succ, hloc_add (stepZ m z) h (t - ((m + 1 : ℤ) : ℝ) * h)
        (by rw [abs_of_pos hh])
        (by rw [abs_lt]; refine ⟨htk_l, ?_⟩; push_cast; linarith)]
      congr 1; push_cast; ring
  have _ := hpn
  have hΦ0 : ∀ z : ℂ, Φ 0 z = z := fun z => by
    simp [Φ, stepZ, stepPos, hloc0]
  have hΦd : ∀ (t : ℝ) (z : ℂ), HasDerivAt (fun s => Φ s z) (U (Φ t z)) t := fun t z => by
    let k : ℤ := ⌊t / h + 1 / 2⌋
    have htk : |t - (k : ℝ) * h| ≤ h / 2 := by
      have l1 := Int.floor_le (t / h + 1 / 2)
      have l2 := Int.lt_floor_add_one (t / h + 1 / 2)
      rw [abs_le]
      have a1 : (k : ℝ) * h ≤ (t / h + 1 / 2) * h := mul_le_mul_of_nonneg_right l1 hh.le
      have a2 : (t / h + 1 / 2) * h < ((k : ℝ) + 1) * h := mul_lt_mul_of_pos_right l2 hh
      rw [add_mul, div_mul_cancel₀ _ hh.ne'] at a1 a2
      constructor <;> linarith
    have hev : (fun s => Φ s z) =ᶠ[nhds t] fun s => locSol (stepZ k z) (s - (k : ℝ) * h) := by
      filter_upwards [Metric.ball_mem_nhds t (by linarith : 0 < h / 2)] with s hs
      rw [mem_ball, Real.dist_eq] at hs
      refine hΦ_loc k s z ?_
      rw [abs_lt] at hs ⊢; rw [abs_le] at htk; constructor <;> linarith
    have hd : HasDerivAt (fun s => locSol (stepZ k z) (s - (k : ℝ) * h))
        (U (locSol (stepZ k z) (t - (k : ℝ) * h))) t := by
      have hmem : t - (k : ℝ) * h ∈ Ioo (-2 * h) (2 * h) := by
        rw [abs_le] at htk; constructor <;> linarith
      simpa [sub_eq_add_neg] using hasDerivAt_comp_add_r (c := -((k : ℝ) * h))
        (by simpa [sub_eq_add_neg] using hlocd (stepZ k z) (t - (k : ℝ) * h) hmem)
    rw [hΦ_loc k t z (by linarith)]
    exact hd.congr_of_eventuallyEq hev
  have hΦ_add : ∀ (t s : ℝ) (z : ℂ), Φ (t + s) z = Φ t (Φ s z) := fun t s z =>
    ode_unique_global hL hLip (γ₁ := fun τ => Φ (τ + s) z) (γ₂ := fun τ => Φ τ (Φ s z))
      (fun τ => hasDerivAt_comp_add_r (hΦd (τ + s) z))
      (fun τ => hΦd τ (Φ s z)) (by simp [hΦ0]) t
  have hΦ_gron : ∀ (t : ℝ) (z₁ z₂ : ℂ),
      ‖Φ t z₁ - Φ t z₂‖ ≤ Real.exp (L * |t|) * ‖z₁ - z₂‖ := fun t z₁ z₂ => by
    by_cases ht : 0 ≤ t
    · simpa [abs_of_nonneg ht, hΦ0] using gronwall_ode hL hLip
        (γ₁ := fun s => Φ s z₁) (γ₂ := fun s => Φ s z₂) (a := 0) (b := t)
        (fun s _ => hΦd s z₁) (fun s _ => hΦd s z₂) t ⟨ht, le_rfl⟩
    · push Not at ht
      have hLip' : ∀ a b : ℂ, ‖(-U a) - (-U b)‖ ≤ L * ‖a - b‖ := fun a b => by
        have : -U a - -U b = -(U a - U b) := by ring
        rw [this, norm_neg]; exact hLip a b
      simpa [abs_of_neg ht, hΦ0] using gronwall_ode hL hLip'
        (γ₁ := fun s => Φ (-s) z₁) (γ₂ := fun s => Φ (-s) z₂) (a := 0) (b := -t)
        (fun s _ => hasDerivAt_comp_neg (hΦd (-s) z₁))
        (fun s _ => hasDerivAt_comp_neg (hΦd (-s) z₂))
        (-t) ⟨by linarith, le_rfl⟩
  have hΦ_cont : Continuous (fun p : ℝ × ℂ => Φ p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun ⟨t₀, z₀⟩ => Metric.continuousAt_iff.mpr fun ε hε => by
      obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousAt_iff.mp (hΦd t₀ z₀).continuousAt
        (ε / 2) (half_pos hε)
      let C : ℝ := Real.exp (L * (|t₀| + 1))
      have hCp : 0 < C := Real.exp_pos _
      refine ⟨min (min δ₁ 1) ((ε / 2) / C),
        lt_min (lt_min hδ₁ one_pos) (div_pos (half_pos hε) hCp), fun ⟨t, z⟩ hd => ?_⟩
      rw [Prod.dist_eq] at hd
      have hdt : dist t t₀ < min δ₁ 1 :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
      have hdz : ‖z - z₀‖ < (ε / 2) / C := by
        rw [← dist_eq_norm]
        exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
      rw [dist_eq_norm]
      have h1 : ‖Φ t z - Φ t z₀‖ ≤ C * ‖z - z₀‖ := by
        refine le_trans (hΦ_gron t z z₀) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (norm_nonneg _))
        have : |t| ≤ |t₀| + 1 := by
          have : |t - t₀| < 1 := by
            simpa [Real.dist_eq] using lt_of_lt_of_le hdt (min_le_right _ _)
          rw [abs_lt] at this; rw [abs_le]
          constructor <;> linarith [neg_abs_le t₀, le_abs_self t₀]
        exact mul_le_mul_of_nonneg_left this hL.le
      have h2 : C * ‖z - z₀‖ < ε / 2 := by
        have := (lt_div_iff₀ hCp).mp hdz; linarith
      have h3 : ‖Φ t z₀ - Φ t₀ z₀‖ < ε / 2 := by
        simpa [dist_eq_norm] using hc1 (lt_of_lt_of_le hdt (min_le_left _ _))
      linarith [norm_sub_le_norm_sub_add_norm_sub (Φ t z) (Φ t z₀) (Φ t₀ z₀)]
  exact ⟨Φ, hΦ0, hΦd, hΦ_add, hΦ_gron, hΦ_cont⟩

/-- Any `T^2`-periodic (or `K^2`-periodic) orbit of `Φ` produces a compact leaf of `F` on `K^2`. -/
theorem compact_leaf_of_periodic (F : SmoothFoliation kleinAtlas 1)
    {U : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hUtan : ∀ z : ℂ, ∃ α : F.Idx, kleinPi z ∈ (F.chart α).source ∧
      ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ (fun w : ℂ => F.chart α (kleinPi w)) z (U z) = c • leafDir1)
    {εa εb : ℝ} (hεa : εa = 1 ∨ εa = -1) (hεb : εb = 1 ∨ εb = -1)
    (hUa : ∀ z : ℂ, U (z + 1) = εa • U z)
    (hUb : ∀ z : ℂ, U (hRefl z + I) = εb • hRefl (U z))
    {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦd : ∀ t z, HasDerivAt (fun s => Φ s z) (U (Φ t z)) t)
    (hΦadd : ∀ t s z, Φ (t + s) z = Φ t (Φ s z))
    {z₀ : ℂ} {T : ℝ} (hT : 0 < T) {m n : ℤ}
    (hper : Φ T z₀ = z₀ + 2 * (m : ℂ) + 2 * (n : ℂ) * I) :
    ∃ Lf : Set KleinM, IsLeaf F Lf ∧ IsCompact Lf := by
  have hU_deck : ∀ p : ℤ × ℤ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z : ℂ, U (kleinAct p z) = σ • linAct p.2 (U z) := by
    have hxm_nat : ∀ k : ℕ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : ℂ, U (z + (k : ℂ)) = σ • U z := by
      intro k; induction k with
      | zero => exact ⟨1, Or.inl rfl, fun z => by simp⟩
      | succ k ih =>
        obtain ⟨σ, hσ, hk⟩ := ih
        refine ⟨εa * σ, by rcases hεa with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp, fun z => ?_⟩
        rw [Nat.cast_succ, ← add_assoc, hUa, hk, smul_smul]
    have hxm : ∀ k : ℤ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z : ℂ, U (z + (k : ℂ)) = σ • U z := fun k => by
      cases k with
      | ofNat n => simpa using hxm_nat n
      | negSucc n =>
        obtain ⟨σ, hσ, hn⟩ := hxm_nat (n + 1)
        have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        refine ⟨σ, hσ, fun z => ?_⟩
        have h1 := hn (z + (Int.negSucc n : ℂ))
        have he : z + (Int.negSucc n : ℂ) + ((n + 1 : ℕ) : ℂ) = z := by
          rw [Int.cast_negSucc]; push_cast; ring
        rw [he] at h1
        have h2 := congrArg (fun w => σ • w) h1
        rw [smul_smul, hsq, one_smul] at h2
        exact h2.symm
    have hyn_nat : ∀ k : ℕ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ z : ℂ, U (linAct (k : ℤ) z + (k : ℂ) * I) = σ • linAct (k : ℤ) (U z) := by
      intro k; induction k with
      | zero => exact ⟨1, Or.inl rfl, fun z => by simp [linAct]⟩
      | succ k ih =>
        obtain ⟨σ, hσ, hk⟩ := ih
        refine ⟨εb * σ, by rcases hεb with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp, fun z => ?_⟩
        have hl1 : linAct ((k + 1 : ℕ) : ℤ) z = hRefl (linAct (k : ℤ) z) := by
          have h1 := linAct_comp 1 (k : ℤ) z
          rw [Nat.cast_succ, add_comm, ← h1]; simp [linAct, Int.not_even_one]
        have hl2 : hRefl (linAct (k : ℤ) (U z)) = linAct ((k + 1 : ℕ) : ℤ) (U z) := by
          have h1 := linAct_comp 1 (k : ℤ) (U z)
          rw [Nat.cast_succ, add_comm, ← h1]; simp [linAct, Int.not_even_one]
        have hi : hRefl ((k : ℂ) * I) = (k : ℂ) * I := by apply Complex.ext <;> simp [hRefl]
        have he : linAct ((k + 1 : ℕ) : ℤ) z + ((k + 1 : ℕ) : ℂ) * I =
            hRefl (linAct (k : ℤ) z + (k : ℂ) * I) + I := by
          rw [hl1, hRefl_add, hi, Nat.cast_succ]; ring
        rw [he, hUb, hk, hRefl_smul, hl2, smul_smul]
    have hyn : ∀ k : ℤ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ z : ℂ, U (linAct k z + (k : ℂ) * I) = σ • linAct k (U z) := fun k => by
      cases k with
      | ofNat n => simpa using hyn_nat n
      | negSucc n =>
        obtain ⟨σ, hσ, hn⟩ := hyn_nat (n + 1)
        have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        refine ⟨σ, hσ, fun z => ?_⟩
        set j : ℤ := Int.negSucc n
        have hjadd : ((n + 1 : ℕ) : ℤ) + j = 0 := by dsimp [j]; omega
        have h1 := hn (linAct j z + (j : ℂ) * I)
        have he1 : linAct ((n + 1 : ℕ) : ℤ) (linAct j z + (j : ℂ) * I) + ((n + 1 : ℕ) : ℂ) * I = z := by
          rw [linAct_add, linAct_comp, hjadd]
          have h0 : linAct 0 z = z := by simp [linAct]
          have hi : linAct ((n + 1 : ℕ) : ℤ) ((j : ℂ) * I) = (j : ℂ) * I := by
            apply Complex.ext <;> simp [linAct_re, linAct_im]
          rw [h0, hi]
          have hc : (j : ℂ) + ((n + 1 : ℕ) : ℂ) = 0 := by
            exact_mod_cast (show j + ((n + 1 : ℕ) : ℤ) = 0 by omega)
          linear_combination I * hc
        rw [he1] at h1
        have h2 := congrArg (fun w => σ • linAct j w) h1
        have hlin_smul : ∀ (r : ℝ) (w : ℂ), linAct j (r • w) = r • linAct j w := fun r w => by
          apply Complex.ext
          · simp [linAct_re]; ring
          · simp [linAct_im]
        rw [hlin_smul, linAct_comp, show j + ((n + 1 : ℕ) : ℤ) = 0 by omega,
          show linAct 0 (U (linAct j z + (j : ℂ) * I)) = U (linAct j z + (j : ℂ) * I) by simp [linAct],
          smul_smul, hsq, one_smul] at h2
        exact h2.symm
    intro ⟨a, b⟩
    obtain ⟨σ₁, hσ₁, h1⟩ := hxm a
    obtain ⟨σ₂, hσ₂, h2⟩ := hyn b
    refine ⟨σ₁ * σ₂, ?_, fun z => ?_⟩
    · rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp
    · have : kleinAct (a, b) z = (linAct b z + (b : ℂ) * I) + (a : ℂ) := by
        simp [kleinAct]; ring
      rw [this, h1, h2, smul_smul]
  have hΦ_deck : ∀ (p : ℤ × ℤ), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ (t : ℝ) (z : ℂ), Φ t (kleinAct p z) = kleinAct p (Φ (σ * t) z) := fun p => by
    obtain ⟨σ, hσ, hUp⟩ := hU_deck p
    refine ⟨σ, hσ, fun t z => ?_⟩
    refine ode_unique_global hL hLip
      (γ₁ := fun s => Φ s (kleinAct p z))
      (γ₂ := fun s => kleinAct p (Φ (σ * s) z))
      (fun s => hΦd s _) (fun s => ?_) (by simp [hΦ0]) t
    let L_lin : ℂ →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := linAct p.2
            map_add' := linAct_add p.2
            map_smul' := fun r w => by
              apply Complex.ext
              · simp [linAct_re]; ring
              · simp [linAct_im] }
        cont := (contDiff_linAct (k := ⊤) p.2).continuous }
    have hdk : HasFDerivAt (kleinAct p) L_lin (Φ (σ * s) z) :=
      L_lin.hasFDerivAt.add_const _
    have hinner : HasDerivAt (fun τ => Φ (σ * τ) z) (σ • U (Φ (σ * s) z)) s :=
      (hΦd (σ * s) z).scomp s (by simpa using (hasDerivAt_id' s).const_mul σ)
    have hc := hdk.comp_hasDerivAt s hinner
    have heq : L_lin (σ • U (Φ (σ * s) z)) = U (kleinAct p (Φ (σ * s) z)) := by
      rw [map_smul, hUp]; rfl
    rwa [heq] at hc
  have hΦ_shift2 : ∀ (t : ℝ) (z : ℂ),
      Φ t (z + 2 * (m : ℂ) + 2 * (n : ℂ) * I) = Φ t z + 2 * (m : ℂ) + 2 * (n : ℂ) * I := by
    let c : ℂ := 2 * (m : ℂ) + 2 * (n : ℂ) * I
    have hU2x : ∀ w : ℂ, U (w + 2) = U w := fun w => by
      have hsq : εa * εa = 1 := by rcases hεa with rfl | rfl <;> norm_num
      rw [show w + 2 = (w + 1) + 1 by ring, hUa, hUa, smul_smul, hsq, one_smul]
    have hU2y : ∀ w : ℂ, U (w + 2 * I) = U w := fun w => by
      have hsq : εb * εb = 1 := by rcases hεb with rfl | rfl <;> norm_num
      have hi : hRefl I = I := by apply Complex.ext <;> simp [hRefl]
      rw [show w + 2 * I = hRefl (hRefl w + I) + I by rw [hRefl_add, hRefl_hRefl, hi]; ring,
        hUb, hUb, hRefl_smul, hRefl_hRefl, smul_smul, hsq, one_smul]
    have hper_z : ∀ {d : ℂ}, (∀ u, U (u + d) = U u) → ∀ (k : ℤ) (u : ℂ), U (u + (k : ℂ) * d) = U u := by
      intro d hd k
      have hp : ∀ r : ℕ, ∀ u : ℂ, U (u + (r : ℂ) * d) = U u := fun r => by
        induction r with
        | zero => intro u; simp
        | succ r ih => intro u; rw [Nat.cast_succ, show u + ((r : ℂ) + 1) * d = (u + (r : ℂ) * d) + d by ring, hd, ih]
      cases k with
      | ofNat r => intro u; simpa using hp r u
      | negSucc r =>
        intro u; have h1 := hp (r + 1) (u + (Int.negSucc r : ℂ) * d)
        rw [show u + (Int.negSucc r : ℂ) * d + ((r + 1 : ℕ) : ℂ) * d = u by rw [Int.cast_negSucc]; push_cast; ring] at h1
        exact h1.symm
    have hUc : ∀ w : ℂ, U (w + c) = U w := fun w => by
      rw [show w + c = (w + (m : ℂ) * 2) + (n : ℂ) * (2 * I) by dsimp [c]; ring,
        hper_z hU2y, hper_z hU2x]
    intro t z
    have := ode_unique_global hL hLip (γ₁ := fun s => Φ s (z + c)) (γ₂ := fun s => Φ s z + c)
      (fun s => hΦd s _) (fun s => by simpa [hUc] using (hΦd s z).add_const c)
      (by simp [hΦ0]) t
    simpa [c, add_assoc] using this
  let S : Set KleinM := {q | ∃ t : ℝ, q = kleinPi (Φ t z₀)}
  have hpi_per : ∀ t : ℝ, kleinPi (Φ (t + T) z₀) = kleinPi (Φ t z₀) := fun t => by
    rw [hΦadd, hper, hΦ_shift2]
    have hkl : Φ t z₀ + 2 * (m : ℂ) + 2 * (n : ℂ) * I = kleinAct (2 * m, 2 * n) (Φ t z₀) := by
      simp [kleinAct, linAct]; ring
    rw [hkl, kleinPi_kleinAct]
  have hpi_perZ : ∀ (k : ℤ) (t : ℝ), kleinPi (Φ (t + (k : ℝ) * T) z₀) = kleinPi (Φ t z₀) := by
    have hp : ∀ r : ℕ, ∀ t : ℝ, kleinPi (Φ (t + (r : ℝ) * T) z₀) = kleinPi (Φ t z₀) := fun r => by
      induction r with
      | zero => intro t; simp
      | succ r ih => intro t; rw [Nat.cast_succ, show t + ((r : ℝ) + 1) * T = (t + (r : ℝ) * T) + T by ring, hpi_per, ih]
    intro k; cases k with
    | ofNat r => intro t; simpa using hp r t
    | negSucc r =>
      intro t; have h1 := hp (r + 1) (t + (Int.negSucc r : ℝ) * T)
      rw [show t + (Int.negSucc r : ℝ) * T + ((r + 1 : ℕ) : ℝ) * T = t by rw [Int.cast_negSucc]; push_cast; ring] at h1
      exact h1.symm
  have hS_eq : S = (fun t : ℝ => kleinPi (Φ t z₀)) '' Icc 0 T := by
    ext q; constructor
    · rintro ⟨t, rfl⟩
      let k : ℤ := ⌊t / T⌋
      refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, ?_⟩
      · linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
      · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
      · have h1 := hpi_perZ k (t - (k : ℝ) * T); simpa using h1.symm
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    have hc : Continuous (fun t : ℝ => kleinPi (Φ t z₀)) :=
      continuous_kleinPi.comp (continuous_iff_continuousAt.mpr fun t => (hΦd t z₀).continuousAt)
    exact isCompact_Icc.image hc
  have chart_flow : ∀ (α : F.Idx) (z : ℂ), kleinPi z ∈ (F.chart α).source →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ s ∈ Icc (-δ) δ, kleinPi (Φ s z) ∈ (F.chart α).source) ∧
        (∀ s ∈ Icc (-δ) δ, (F.chart α (kleinPi (Φ s z))).2 = (F.chart α (kleinPi z)).2) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 1 → ℝ, |x 0 - (F.chart α (kleinPi z)).1 0| < η →
          ∃ s ∈ Icc (-δ) δ, F.chart α (kleinPi (Φ s z)) = (x, (F.chart α (kleinPi z)).2) := by
    intro α z hz
    let φ := F.chart α
    have hcont_orb : Continuous (fun s : ℝ => Φ s z) :=
      continuous_iff_continuousAt.mpr fun s => (hΦd s z).continuousAt
    let O : Set ℝ := (fun s : ℝ => kleinPi (Φ s z)) ⁻¹' φ.source
    have hOo : IsOpen O := φ.open_source.preimage (continuous_kleinPi.comp hcont_orb)
    have h0O : (0 : ℝ) ∈ O := by simpa [O, hΦ0] using hz
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hOo 0 h0O
    set ρ := δ / 2
    have hρ : 0 < ρ := half_pos hδ
    have hρ_src : ∀ s ∈ Icc (-ρ) ρ, kleinPi (Φ s z) ∈ φ.source := fun s hs =>
      hδO (by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; have : ρ = δ / 2 := rfl; constructor <;> linarith [hs.1, hs.2])
    have hψ_diff : ∀ w : ℂ, kleinPi w ∈ φ.source →
        DifferentiableAt ℝ (fun u : ℂ => φ (kleinPi u)) w :=
      fun w hw => differentiableAt_foliChart_pi F α hw
    have hsnd_d : ∀ s ∈ Icc (-ρ) ρ,
        HasDerivAt (fun τ => (φ (kleinPi (Φ τ z))).2) 0 s := fun s hs => by
      have hd1 : HasFDerivAt (fun u : ℂ => (φ (kleinPi u)).2)
          ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
            (fderiv ℝ (fun u : ℂ => φ (kleinPi u)) (Φ s z))) (Φ s z) :=
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).hasFDerivAt.comp (Φ s z)
          (hψ_diff (Φ s z) (hρ_src s hs)).hasFDerivAt
      obtain ⟨β, hβ, c, _, hfc⟩ := hUtan (Φ s z)
      have hz0 := foli_chart_snd_zero F α (Φ s z) (hρ_src s hs) (U (Φ s z)) hβ hfc
      have hc1 := hd1.comp_hasDerivAt s (hΦd s z)
      change HasDerivAt (fun τ => (φ (kleinPi (Φ τ z))).2)
        ((fderiv ℝ (fun u => φ (kleinPi u)) (Φ s z) (U (Φ s z))).2) s at hc1
      rwa [hz0] at hc1
    have hsnd_const : ∀ s ∈ Icc (-ρ) ρ, (φ (kleinPi (Φ s z))).2 = (φ (kleinPi z)).2 := by
      intro s hs
      have h0 := is_const_of_deriv_eq_zero (f := fun τ => (φ (kleinPi (Φ τ z))).2)
      have _ := h0
      have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (-ρ) ρ)
        (f := fun τ => (φ (kleinPi (Φ τ z))).2)
        (fun τ hτ => (hsnd_d τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc (by linarith) τ hτ)
            (hsnd_d τ hτ).differentiableAt]
          rw [(hsnd_d τ hτ).hasFDerivAt.fderiv]; simp)
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (-ρ) ρ) hs
      simpa [hΦ0] using hc.symm
    let f : ℝ → ℝ := fun τ => (φ (kleinPi (Φ τ z))).1 0
    have hfd0 : HasDerivAt f ((fderiv ℝ (fun u : ℂ => φ (kleinPi u)) z (U z)).1 0) 0 := by
      let proj : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
      have hd1 : HasFDerivAt (fun u : ℂ => (φ (kleinPi u)).1 0)
          (proj.comp (fderiv ℝ (fun u : ℂ => φ (kleinPi u)) (Φ 0 z))) (Φ 0 z) :=
        proj.hasFDerivAt.comp (Φ 0 z) (hψ_diff (Φ 0 z) (by rw [hΦ0]; exact hz)).hasFDerivAt
      have hc1 := hd1.comp_hasDerivAt 0 (hΦd 0 z)
      simpa [f, proj, Function.comp_def, hΦ0] using hc1
    have hf'ne : (fderiv ℝ (fun u : ℂ => φ (kleinPi u)) z (U z)).1 0 ≠ 0 := by
      intro h0
      have hs0 : (fderiv ℝ (fun u : ℂ => φ (kleinPi u)) z (U z)).2 = 0 := by
        obtain ⟨β, hβ, c, _, hfc⟩ := hUtan z
        exact foli_chart_snd_zero F α z hz (U z) hβ hfc
      have hfull : fderiv ℝ (fun u : ℂ => φ (kleinPi u)) z (U z) = 0 :=
        Prod.ext (by ext i; fin_cases i; exact h0) hs0
      let W := φ.target ∩ φ.symm ⁻¹' (kleinChart z).source
      have hWo : IsOpen W :=
        φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (kleinChart z).open_source
      have hwW : φ (kleinPi z) ∈ W :=
        ⟨φ.map_source hz, by rw [mem_preimage, φ.left_inv hz]; exact mem_kleinChart_source z⟩
      let χ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℂ := fun w => fin2ToC (kleinChart z (φ.symm w))
      have hdχ : DifferentiableAt ℝ χ (φ (kleinPi z)) :=
        ((contDiff_fin2ToC.comp_contDiffOn (F.smooth_to_atlas α z)).differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hwW)
      have hev : χ ∘ (fun u : ℂ => φ (kleinPi u)) =ᶠ[nhds z] id := by
        filter_upwards [(isOpen_ball.inter (φ.open_source.preimage continuous_kleinPi)).mem_nhds
          ⟨mem_ball_self (by norm_num : (0 : ℝ) < 1 / 3), hz⟩] with u ⟨hu1, hu2⟩
        dsimp [Function.comp, χ]; rw [φ.left_inv hu2, kleinChart_apply z hu1, fin2ToC_cToFin2]
      have hU0 : U z = 0 := by
        have h1 := congrArg (fun M => M (U z))
          ((Filter.EventuallyEq.fderiv_eq hev).trans (hasFDerivAt_id (𝕜 := ℝ) z).fderiv)
        rw [fderiv_comp z hdχ (hψ_diff z hz)] at h1
        simpa [hfull] using h1.symm
      obtain ⟨β, _, c, hc, hfc⟩ := hUtan z
      rw [hU0, map_zero] at hfc
      exact hc (by simpa [leafDir1] using congrArg (fun p => p.1 0) hfc.symm)
    set d0 := (fderiv ℝ (fun u : ℂ => φ (kleinPi u)) z (U z)).1 0
    have hdpos : 0 < |d0| / 2 := half_pos (abs_pos.mpr hf'ne)
    rw [hasDerivAt_iff_tendsto_slope_zero] at hfd0
    obtain ⟨r₁, hr₁, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp hfd0 (|d0| / 2) hdpos
    let s₁ : ℝ := min ρ (r₁ / 2)
    have hs₁ : 0 < s₁ := lt_min hρ (half_pos hr₁)
    have hs₁ρ : s₁ ≤ ρ := min_le_left _ _
    have hfp : |(f s₁ - f 0) / s₁ - d0| < |d0| / 2 := by
      have := hsl (mem_singleton_iff.not.mpr hs₁.ne')
        (show dist s₁ 0 < r₁ by rw [Real.dist_eq, sub_zero, abs_of_pos hs₁]; linarith [min_le_right ρ (r₁ / 2)])
      simpa [Real.dist_eq, smul_eq_mul, inv_mul_eq_div] using this
    have hfm : |(f 0 - f (-s₁)) / s₁ - d0| < |d0| / 2 := by
      have hne : -s₁ ≠ 0 := neg_ne_zero.mpr hs₁.ne'
      have h0' := hsl (mem_singleton_iff.not.mpr hne)
        (show dist (-s₁) 0 < r₁ by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs₁]; linarith [min_le_right ρ (r₁ / 2)])
      rw [Real.dist_eq] at h0'
      have he : (-s₁)⁻¹ • (f (0 + -s₁) - f 0) = (f 0 - f (-s₁)) / s₁ := by
        simp only [zero_add, smul_eq_mul]; field_simp; ring
      rwa [he] at h0'
    have hfc_on : ContinuousOn f (Icc (-s₁) s₁) := by
      have hp : ContinuousOn (fun τ => φ (kleinPi (Φ τ z))) (Icc (-s₁) s₁) :=
        φ.continuousOn.comp (continuous_kleinPi.comp hcont_orb).continuousOn
          fun τ hτ => hρ_src τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact ((continuous_apply 0).comp continuous_fst).comp_continuousOn hp
    let η : ℝ := s₁ * (|d0| / 2)
    have hη : 0 < η := mul_pos hs₁ hdpos
    refine ⟨ρ, hρ, hρ_src, hsnd_const, η, hη, fun x hx => ?_⟩
    have hf0 : f 0 = (φ (kleinPi z)).1 0 := by simp [f, hΦ0]
    rw [← hf0, abs_lt] at hx
    have hsurj : x 0 ∈ f '' Icc (-s₁) s₁ := by
      rcases lt_or_gt_of_ne hf'ne with hdn | hdp
      · have hdabs : |d0| = -d0 := abs_of_neg hdn
        have h1 : f s₁ < f 0 - η := by
          have hq : (f s₁ - f 0) / s₁ < d0 + |d0| / 2 := by linarith [(abs_lt.mp hfp).2]
          have hm : f s₁ - f 0 < (d0 + |d0| / 2) * s₁ := (div_lt_iff₀ hs₁).mp hq
          have hηe : η = s₁ * (-d0 / 2) := by dsimp [η]; rw [hdabs]
          rw [hdabs] at hm; linarith
        have h2 : f 0 + η < f (-s₁) := by
          have hq : (f 0 - f (-s₁)) / s₁ < d0 + |d0| / 2 := by linarith [(abs_lt.mp hfm).2]
          have hm : f 0 - f (-s₁) < (d0 + |d0| / 2) * s₁ := (div_lt_iff₀ hs₁).mp hq
          have hηe : η = s₁ * (-d0 / 2) := by dsimp [η]; rw [hdabs]
          rw [hdabs] at hm; linarith
        exact intermediate_value_Icc' (by linarith) hfc_on ⟨by linarith, by linarith⟩
      · have hdabs : |d0| = d0 := abs_of_pos hdp
        have h1 : f 0 + η < f s₁ := by
          have hq : d0 - |d0| / 2 < (f s₁ - f 0) / s₁ := by linarith [(abs_lt.mp hfp).1]
          have hm : (d0 - |d0| / 2) * s₁ < f s₁ - f 0 := (lt_div_iff₀ hs₁).mp hq
          have hηe : η = s₁ * (d0 / 2) := by dsimp [η]; rw [hdabs]
          rw [hdabs] at hm; linarith
        have h2 : f (-s₁) < f 0 - η := by
          have hq : d0 - |d0| / 2 < (f 0 - f (-s₁)) / s₁ := by linarith [(abs_lt.mp hfm).1]
          have hm : (d0 - |d0| / 2) * s₁ < f 0 - f (-s₁) := (lt_div_iff₀ hs₁).mp hq
          have hηe : η = s₁ * (d0 / 2) := by dsimp [η]; rw [hdabs]
          rw [hdabs] at hm; linarith
        exact intermediate_value_Icc (by linarith) hfc_on ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hfs⟩ := hsurj
    have hsρ : s ∈ Icc (-ρ) ρ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨s, hsρ, Prod.ext (by ext i; fin_cases i; exact hfs) (hsnd_const s hsρ)⟩
  refine ⟨{q | PlaqueConnected F (kleinPi z₀) q}, ⟨kleinPi z₀, rfl⟩, ?_⟩
  suffices heq : {q | PlaqueConnected F (kleinPi z₀) q} = S by rwa [heq]
  have hS_flow : ∀ (z : ℂ) (s : ℝ), kleinPi z ∈ S ↔ kleinPi (Φ s z) ∈ S := by
    have step : ∀ (z : ℂ) (s : ℝ), kleinPi z ∈ S → kleinPi (Φ s z) ∈ S := by
      rintro z s ⟨t, ht⟩
      obtain ⟨p, hp⟩ := kleinPi_eq_iff.mp ht.symm
      obtain ⟨σ, _, hd⟩ := hΦ_deck p
      exact ⟨σ * s + t, by rw [hp, hd, hΦadd, kleinPi_kleinAct]⟩
    exact fun z s => ⟨step z s, fun h => by
      have := step (Φ s z) (-s) h; rwa [← hΦadd, neg_add_cancel, hΦ0] at this⟩
  have hS_sat : ∀ P : Set KleinM, IsPlaque F P → ∀ a ∈ P, a ∈ S → ∀ b ∈ P, b ∈ S := by
    rintro P ⟨α, W, c, hWo, hWc, hWsub, rfl⟩ _ ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩ haS
      _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩
    dsimp only at hx₀ hy₀ hx₁ hy₁
    rw [mem_singleton_iff.mp hy₀] at haS
    rw [mem_singleton_iff.mp hy₁]
    let φ := F.chart α
    let U₁ := {x : Fin 1 → ℝ | x ∈ W ∧ φ.symm (x, c) ∈ S}
    let U₂ := {x : Fin 1 → ℝ | x ∈ W ∧ φ.symm (x, c) ∉ S}
    have hloc_W : ∀ x ∈ W, ∃ η > 0, ∀ x' ∈ W, |x' 0 - x 0| < η →
        (φ.symm (x, c) ∈ S ↔ φ.symm (x', c) ∈ S) := fun x hx => by
      obtain ⟨z, hz⟩ := kleinPi_surjective (φ.symm (x, c))
      have hsrc : kleinPi z ∈ φ.source := by
        rw [hz]; exact φ.map_target (hWsub ⟨hx, rfl⟩)
      have hφz : φ (kleinPi z) = (x, c) := by
        rw [hz]; exact φ.right_inv (hWsub ⟨hx, rfl⟩)
      obtain ⟨δ, _, hδsrc, _, η, hη, hhit⟩ := chart_flow α z hsrc
      refine ⟨η, hη, fun x' _ hx' => ?_⟩
      rw [hφz] at hhit
      obtain ⟨s, hs, hfs⟩ := hhit x' hx'
      have hsym : φ.symm (x', c) = kleinPi (Φ s z) := by
        rw [← hfs, φ.left_inv (hδsrc s hs)]
      rw [← hz, hsym]; exact hS_flow z s
    have hopen1 : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun x ⟨hxW, hxS⟩ => by
      obtain ⟨η, hη, hiff⟩ := hloc_W x hxW
      have ho : IsOpen (W ∩ {x' : Fin 1 → ℝ | |x' 0 - x 0| < η}) :=
        hWo.inter (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const)
      filter_upwards [ho.mem_nhds ⟨hxW, by simp [hη]⟩] with x' ⟨h1, h2⟩
      exact ⟨h1, (hiff x' h1 h2).mp hxS⟩
    have hopen2 : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun x ⟨hxW, hxS⟩ => by
      obtain ⟨η, hη, hiff⟩ := hloc_W x hxW
      have ho : IsOpen (W ∩ {x' : Fin 1 → ℝ | |x' 0 - x 0| < η}) :=
        hWo.inter (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const)
      filter_upwards [ho.mem_nhds ⟨hxW, by simp [hη]⟩] with x' ⟨h1, h2⟩
      exact ⟨h1, fun h => hxS ((hiff x' h1 h2).mpr h)⟩
    by_contra hnot
    obtain ⟨w, _, hw1, hw2⟩ := hWc.isPreconnected U₁ U₂ hopen1 hopen2
      (fun x hx => (em (φ.symm (x, c) ∈ S)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩))
      ⟨x₀, hx₀, ⟨hx₀, haS⟩⟩ ⟨x₁, hx₁, ⟨hx₁, hnot⟩⟩
    exact hw2.2 hw1.2
  have hloc_plaque : ∀ t : ℝ, ∃ ν > 0, ∀ s : ℝ, |s - t| < ν →
      ∃ P : Set KleinM, IsPlaque F P ∧ kleinPi (Φ t z₀) ∈ P ∧ kleinPi (Φ s z₀) ∈ P := by
    intro t
    obtain ⟨α, hsrc⟩ := F.covers (kleinPi (Φ t z₀))
    let φ := F.chart α
    obtain ⟨δ, hδ, hδsrc, hsnd, _, _, _⟩ := chart_flow α (Φ t z₀) hsrc
    let w₀ := φ (kleinPi (Φ t z₀))
    have hw₀ : w₀ ∈ φ.target := φ.map_source hsrc
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp φ.open_target w₀ hw₀
    let W : Set (Fin 1 → ℝ) := ball w₀.1 ε
    have hWo : IsOpen W := isOpen_ball
    have hWc : IsConnected W := ⟨⟨w₀.1, mem_ball_self hε⟩, (convex_ball w₀.1 ε).isPreconnected⟩
    have hWsub : W ×ˢ ({w₀.2} : Set (Fin 1 → ℝ)) ⊆ φ.target := fun ⟨x, y⟩ ⟨hx, hy⟩ => by
      dsimp only at hx hy
      rw [mem_singleton_iff.mp hy]
      exact hεsub (by rw [mem_ball, Prod.dist_eq]; exact max_lt hx (by simpa using hε))
    have hcont : ContinuousAt (fun s : ℝ => (φ (kleinPi (Φ s z₀))).1) t := by
      have hc1 : ContinuousAt (fun s : ℝ => kleinPi (Φ s z₀)) t :=
        continuous_kleinPi.continuousAt.comp (hΦd t z₀).continuousAt
      have hc2 : ContinuousAt (fun s : ℝ => φ (kleinPi (Φ s z₀))) t :=
        ContinuousAt.comp (g := φ) (φ.continuousOn.continuousAt (φ.open_source.mem_nhds hsrc)) hc1
      exact ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt hc2
    obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨min δ δ₂, lt_min hδ hδ₂, fun s hs => ?_⟩
    refine ⟨φ.symm '' (W ×ˢ {w₀.2}), ⟨α, W, w₀.2, hWo, hWc, hWsub, rfl⟩,
      ⟨w₀, ⟨mem_ball_self hε, rfl⟩, φ.left_inv hsrc⟩, ?_⟩
    have hd1 : |s - t| ≤ δ := (lt_of_lt_of_le hs (min_le_left _ _)).le
    have hd2 : |s - t| < δ₂ := lt_of_lt_of_le hs (min_le_right _ _)
    have hΦeq : Φ s z₀ = Φ (s - t) (Φ t z₀) := by rw [← hΦadd, sub_add_cancel]
    have hmem_d : s - t ∈ Icc (-δ) δ := abs_le.mp hd1
    refine ⟨((φ (kleinPi (Φ s z₀))).1, w₀.2), ⟨hc2 hd2, rfl⟩, ?_⟩
    have hsnd_s : (φ (kleinPi (Φ s z₀))).2 = w₀.2 := by rw [hΦeq]; exact hsnd (s - t) hmem_d
    have hsrc_s : kleinPi (Φ s z₀) ∈ φ.source := by rw [hΦeq]; exact hδsrc (s - t) hmem_d
    rw [← hsnd_s, Prod.mk.eta, φ.left_inv hsrc_s]
  have pc_trans : ∀ a b d, PlaqueConnected F a b → PlaqueConnected F b d →
      PlaqueConnected F a d := by
    rintro a b d ⟨r₁, P₁, hP₁, ha, hb, hch₁⟩ ⟨r₂, P₂, hP₂, hb', hd, hch₂⟩
    let Q : Fin (r₁ + 1 + r₂ + 1) → Set KleinM := fun s =>
      if h : s.1 < r₁ + 1 then P₁ ⟨s.1, h⟩ else P₂ ⟨s.1 - (r₁ + 1), by omega⟩
    refine ⟨r₁ + 1 + r₂, Q, fun s => by dsimp [Q]; split_ifs <;> [exact hP₁ _; exact hP₂ _],
      by simpa [Q] using ha, ?_, fun s => ?_⟩
    · have hlt : ¬ (r₁ + 1 + r₂ < r₁ + 1) := by omega
      have he : (⟨r₁ + 1 + r₂ - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) = Fin.last r₂ := by ext; simp
      dsimp only [Q, Fin.last]; rw [dif_neg hlt, he]; exact hd
    · by_cases hs : s.1 < r₁
      · dsimp only [Q, Fin.val_castSucc, Fin.val_succ]
        rw [dif_pos (by omega), dif_pos (by omega)]; exact hch₁ ⟨s.1, hs⟩
      · by_cases hse : s.1 = r₁
        · have h1 : s.1 < r₁ + 1 := by omega
          have h2 : ¬ (s.1 + 1 < r₁ + 1) := by omega
          dsimp only [Q, Fin.val_castSucc, Fin.val_succ]; rw [dif_pos h1, dif_neg h2]
          have e1 : (⟨s.1, h1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by ext; exact hse
          have e2 : (⟨s.1 + 1 - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) = 0 := by ext; simp [hse]
          rw [e1, e2]; exact ⟨b, hb, hb'⟩
        · dsimp only [Q, Fin.val_castSucc, Fin.val_succ]
          rw [dif_neg (by omega), dif_neg (by omega)]
          have hj : s.1 - (r₁ + 1) < r₂ := by omega
          have e2 : (⟨s.1 + 1 - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) =
              (⟨s.1 - (r₁ + 1), hj⟩ : Fin r₂).succ := by ext; simp; omega
          rw [e2]; exact hch₂ ⟨s.1 - (r₁ + 1), hj⟩
  ext q; constructor
  · rintro ⟨r, P, hP, h0, hlast, hch⟩
    have hall : ∀ k : ℕ, (hk : k < r + 1) → ∀ b ∈ P ⟨k, hk⟩, b ∈ S := fun k => by
      induction k with
      | zero => intro _ b hb; exact hS_sat (P 0) (hP 0) _ h0 ⟨0, by simp [hΦ0]⟩ b hb
      | succ k ih =>
        intro hk b hb
        obtain ⟨x, hx1, hx2⟩ := hch ⟨k, by omega⟩
        exact hS_sat (P ⟨k + 1, hk⟩) (hP ⟨k + 1, hk⟩) x hx2 (ih (by omega) x hx1) b hb
    exact hall r (Nat.lt_succ_self r) q hlast
  · intro hqS
    rw [hS_eq] at hqS
    obtain ⟨t, ht, rfl⟩ := hqS
    let Conn : Set ℝ := {s : ℝ | PlaqueConnected F (kleinPi z₀) (kleinPi (Φ s z₀))}
    have h0C : (0 : ℝ) ∈ Conn := by
      obtain ⟨ν, hν, h⟩ := hloc_plaque 0
      obtain ⟨P, hP, h1, _⟩ := h 0 (by simp [hν])
      exact ⟨0, fun _ => P, fun _ => hP, by simpa [hΦ0] using h1, h1, fun s => Fin.elim0 s⟩
    have hCo : IsOpen Conn := Metric.isOpen_iff.mpr fun s hs => by
      obtain ⟨ν, hν, h⟩ := hloc_plaque s
      refine ⟨ν, hν, fun s' hs' => ?_⟩
      obtain ⟨P, hP, h1, h2⟩ := h s' (by simpa [Real.dist_eq] using hs')
      exact pc_trans _ _ _ hs ⟨0, fun _ => P, fun _ => hP, h1, h2, fun i => Fin.elim0 i⟩
    have hCc : IsOpen Connᶜ := Metric.isOpen_iff.mpr fun s hs => by
      obtain ⟨ν, hν, h⟩ := hloc_plaque s
      refine ⟨ν, hν, fun s' hs' hc => hs ?_⟩
      obtain ⟨P, hP, h1, h2⟩ := h s' (by simpa [Real.dist_eq] using hs')
      exact pc_trans _ _ _ hc ⟨0, fun _ => P, fun _ => hP, h2, h1, fun i => Fin.elim0 i⟩
    by_contra hnot
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_Icc Conn Connᶜ hCo hCc
      (fun s _ => em (s ∈ Conn)) ⟨0, ⟨le_rfl, hT.le⟩, h0C⟩ ⟨t, ht, hnot⟩
    exact hw2 hw1

/-! ### Section 3: Complex winding numbers and zero-singularity Poincare-Bendixson -/

/-- Oriented 2D determinant `det(a, b) = Im(conj(a) * b) = a.re * b.im - a.im * b.re`. -/
noncomputable def det2 (a b : ℂ) : ℝ := (starRingEnd ℂ a * b).im

lemma det2_eq (a b : ℂ) : det2 a b = a.re * b.im - a.im * b.re := by
  simp [det2]; ring

lemma det2_div_im {e v : ℂ} (he : ‖e‖ = 1) : (v / e).im = det2 e v := by
  rw [div_eq_mul_inv, Complex.inv_def]
  have hns : Complex.normSq e = 1 := by
    have : ‖e‖ ^ 2 = 1 := by rw [he]; norm_num
    rwa [Complex.sq_norm] at this
  simp [hns, det2, mul_comm]

lemma det2_self (a : ℂ) : det2 a a = 0 := by rw [det2_eq]; ring

lemma det2_neg_left (a b : ℂ) : det2 (-a) b = -det2 a b := by simp [det2_eq]; ring

lemma det2_neg_right (a b : ℂ) : det2 a (-b) = -det2 a b := by simp [det2_eq]; ring

/-- Abstract nowhere-vanishing `C^0`-vector-field global flow on an open planar domain `D ⊆ C`. -/
structure PlanarFlow where
  D : Set ℂ
  isOpen_D : IsOpen D
  V : ℂ → ℂ
  contOn_V : ContinuousOn V D
  ne_zero : ∀ z ∈ D, V z ≠ 0
  ψ : ℝ → ℂ → ℂ
  maps : ∀ (t : ℝ), ∀ z ∈ D, ψ t z ∈ D
  zero : ∀ z ∈ D, ψ 0 z = z
  add : ∀ (t s : ℝ), ∀ z ∈ D, ψ (t + s) z = ψ t (ψ s z)
  hasDeriv : ∀ (t : ℝ), ∀ z ∈ D, HasDerivAt (fun τ => ψ τ z) (V (ψ t z)) t
  cont : ContinuousOn (fun p : ℝ × ℂ => ψ p.1 p.2) (univ ×ˢ D)

/-- Time-reversed planar flow. -/
noncomputable def PlanarFlow.rev (PF : PlanarFlow) : PlanarFlow where
  D := PF.D
  isOpen_D := PF.isOpen_D
  V := fun z => -PF.V z
  contOn_V := PF.contOn_V.neg
  ne_zero := fun z hz => neg_ne_zero.mpr (PF.ne_zero z hz)
  ψ := fun t z => PF.ψ (-t) z
  maps := fun t z hz => PF.maps (-t) z hz
  zero := fun z hz => by simpa using PF.zero z hz
  add := fun t s z hz => by rw [neg_add, PF.add (-t) (-s) z hz]
  hasDeriv := fun t z hz => hasDerivAt_comp_neg (PF.hasDeriv (-t) z hz)
  cont := PF.cont.comp (continuous_neg.fst'.prodMk continuous_snd).continuousOn
    fun _ hp => ⟨trivial, hp.2⟩

/-- `PF` has no periodic orbit in `PF.D`. -/
def PlanarFlow.NoPeriodic (PF : PlanarFlow) : Prop :=
  ∀ z ∈ PF.D, ∀ T : ℝ, 0 < T → PF.ψ T z ≠ z

lemma PlanarFlow.noPeriodic_rev {PF : PlanarFlow} (h : PF.NoPeriodic) : PF.rev.NoPeriodic := by
  intro z hz T hT heq
  have heq' : PF.ψ (-T) z = z := heq
  have h1 : PF.ψ T z = z := by
    calc PF.ψ T z = PF.ψ T (PF.ψ (-T) z) := congrArg (PF.ψ T) heq'.symm
      _ = PF.ψ (T + -T) z := (PF.add T (-T) z hz).symm
      _ = z := by rw [add_neg_cancel, PF.zero z hz]
  exact h z hz T hT h1

lemma PlanarFlow.orbit_inj {PF : PlanarFlow} (hnp : PF.NoPeriodic) {z : ℂ} (hz : z ∈ PF.D) :
    Function.Injective (fun t : ℝ => PF.ψ t z) := by
  intro t₁ t₂ heq
  dsimp only at heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hper : PF.ψ (t₂ - t₁) (PF.ψ t₁ z) = PF.ψ t₁ z := by
      rw [← PF.add _ _ z hz, sub_add_cancel, heq]
    exact hnp (PF.ψ t₁ z) (PF.maps t₁ z hz) (t₂ - t₁) (sub_pos.mpr hlt) hper
  · rfl
  · exfalso
    have hper : PF.ψ (t₁ - t₂) (PF.ψ t₂ z) = PF.ψ t₂ z := by
      rw [← PF.add _ _ z hz, sub_add_cancel, heq]
    exact hnp (PF.ψ t₂ z) (PF.maps t₂ z hz) (t₁ - t₂) (sub_pos.mpr hgt) hper

/-! #### Logarithmic integral helper and integrality of closed-loop winding numbers -/

/-- Along any `C^1` arc `g : [a, b] -> C \ {z}`, `exp(∫_a^b g'/(g - z)) = (g b - z)/(g a - z)`. -/
lemma exp_logDeriv_arc {g g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {z : ℂ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hgc : ContinuousOn g' (Icc a b))
    (hne : ∀ t ∈ Icc a b, g t ≠ z) :
    exp (∫ t in a..b, g' t / (g t - z)) = (g b - z) / (g a - z) := by
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (fun t => g' t / (g t - z)) (Icc a b) :=
    hgc.div (hg_cont.sub continuousOn_const) fun t ht => sub_ne_zero.mpr (hne t ht)
  let H : ℝ → ℂ := fun t => ∫ s in a..t, g' s / (g s - z)
  let Q : ℝ → ℂ := fun t => (g t - z) * exp (-H t)
  have hHd : ∀ t ∈ Ioo a b, HasDerivAt H (g' t / (g t - z)) t := fun t ht => by
    have hmem : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hint : IntervalIntegrable (fun s => g' s / (g s - z)) volume a t :=
      (hq_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable
    let fext : ℝ → ℂ := fun s =>
      let u := max a (min b s)
      g' u / (g u - z)
    have hfc : Continuous fext :=
      hq_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun s => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hmeas : StronglyMeasurableAtFilter (fun s => g' s / (g s - z)) (nhds t) volume :=
      ⟨Icc a b, hmem, (hfc.aestronglyMeasurable.restrict).congr
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
          dsimp [fext]; rw [min_eq_right hs.2, max_eq_right hs.1])⟩
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hq_cont.continuousAt hmem)
  have hQc : ContinuousOn Q (Icc a b) := by
    have hHc : ContinuousOn H (Icc a b) := by
      obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hq_cont.norm
      let B : ℝ := ‖g' t₀ / (g t₀ - z)‖ + 1
      have hBp : 0 < B := by dsimp only [B]; linarith [norm_nonneg (g' t₀ / (g t₀ - z))]
      refine Metric.continuousOn_iff.mpr fun t₁ ht₁ ε hε =>
        ⟨ε / B, div_pos hε hBp, fun t₂ ht₂ hdist => ?_⟩
      have hsub : H t₂ - H t₁ = ∫ s in t₁..t₂, g' s / (g s - z) := by
        dsimp only [H]
        have hi1 : IntervalIntegrable (fun s => g' s / (g s - z)) volume a t₁ :=
          (hq_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht₁)).intervalIntegrable
        have hi12 : IntervalIntegrable (fun s => g' s / (g s - z)) volume t₁ t₂ :=
          (hq_cont.mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi12, add_sub_cancel_left]
      rw [dist_eq_norm, hsub]
      have hbd : ∀ s ∈ Set.uIoc t₁ t₂, ‖g' s / (g s - z)‖ ≤ B := fun s hs => by
        have h1 : ‖g' s / (g s - z)‖ ≤ ‖g' t₀ / (g t₀ - z)‖ :=
          hmax (uIcc_subset_Icc ht₁ ht₂ (Set.uIoc_subset_uIcc hs))
        dsimp only [B]; linarith
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have h2 : B * |t₂ - t₁| < ε := (lt_div_iff₀' hBp).mp (by rwa [Real.dist_eq] at hdist)
      linarith
    exact (hg_cont.sub continuousOn_const).mul (Complex.continuous_exp.comp_continuousOn hHc.neg)
  have hQd : ∀ t ∈ Ioo a b, HasDerivAt Q 0 t := fun t ht => by
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have h1 := ((hd t ht').sub_const z).mul (hHd t ht).neg.cexp
    refine h1.congr_deriv ?_
    have hnz : g t - z ≠ 0 := sub_ne_zero.mpr (hne t ht')
    field_simp [hnz]; ring
  have hQb : Q b = Q a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hmid : ∀ t ∈ Ioo a b, Q t = Q ((a + b) / 2) := fun t ht =>
        Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo a b)
          (fun s hs => (hQd s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffOn s hs) (hQd s hs).differentiableAt,
              (hQd s hs).hasFDerivAt.fderiv]; simp)
          ht ⟨by linarith, by linarith⟩
      have hta : Tendsto Q (nhdsWithin a (Ioo a b)) (nhds (Q a)) :=
        (hQc a ⟨le_rfl, hab⟩).mono Ioo_subset_Icc_self
      have htb : Tendsto Q (nhdsWithin b (Ioo a b)) (nhds (Q b)) :=
        (hQc b ⟨hab, le_rfl⟩).mono Ioo_subset_Icc_self
      have hne_a : (nhdsWithin a (Ioo a b)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact ⟨le_rfl, hab⟩)
      have hne_b : (nhdsWithin b (Ioo a b)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact ⟨hab, le_rfl⟩)
      have ha_eq : Q a = Q ((a + b) / 2) := tendsto_nhds_unique (f := Q) hta
        (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hmid t ht).symm))
      have hb_eq : Q b = Q ((a + b) / 2) := tendsto_nhds_unique (f := Q) htb
        (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hmid t ht).symm))
      exact hb_eq.trans ha_eq.symm
  have hQa : Q a = g a - z := by simp [Q, H]
  rw [hQa] at hQb
  have hnz : g a - z ≠ 0 := sub_ne_zero.mpr (hne a ⟨le_rfl, hab⟩)
  rw [eq_div_iff hnz]
  have h1 := congrArg (· * exp (H b)) hQb
  dsimp only [Q] at h1
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, mul_comm] at h1
  exact h1.symm

/-- Continuity of `z |-> ∫_a^b g'(t)/(g(t) - z) dt` outside `g '' Icc a b`. -/
lemma continuousAt_logDeriv_arc {g g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {z₀ : ℂ}
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hz₀ : z₀ ∉ g '' Icc a b) :
    ContinuousAt (fun z : ℂ => ∫ t in a..b, g' t / (g t - z)) z₀ := by
  by_cases hne_I : (Icc a b).Nonempty
  · have hKc : IsCompact (Icc a b) := isCompact_Icc
    have hd_pos : ∀ t ∈ Icc a b, 0 < ‖g t - z₀‖ := fun t ht =>
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hz₀ ⟨t, ht, h⟩)
    obtain ⟨t₁, ht₁, hmin⟩ := hKc.exists_isMinOn hne_I
      (continuous_norm.comp_continuousOn (hg.sub continuousOn_const))
    let r : ℝ := ‖g t₁ - z₀‖ / 2
    have hr : 0 < r := half_pos (hd_pos t₁ ht₁)
    obtain ⟨t₂, _, hmax⟩ := hKc.exists_isMaxOn hne_I (continuous_norm.comp_continuousOn hg')
    let M : ℝ := ‖g' t₂‖
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C : ℝ := (M + 1) * (b - a + 1) / (r * r)
    have hCp : 0 < C := div_pos (by positivity) (mul_pos hr hr)
    refine ⟨min r (ε / C), lt_min hr (div_pos hε hCp), fun z hz => ?_⟩
    have hzr : ‖z - z₀‖ < r := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hz (min_le_left _ _)
    have hzε : ‖z - z₀‖ < ε / C := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hz (min_le_right _ _)
    have hlow0 : ∀ t ∈ Icc a b, 2 * r ≤ ‖g t - z₀‖ := fun t ht => by
      have : r * 2 ≤ ‖g t - z₀‖ := by dsimp [r]; linarith [show ‖g t₁ - z₀‖ ≤ ‖g t - z₀‖ from hmin ht]
      linarith
    have hlowz : ∀ t ∈ Icc a b, r ≤ ‖g t - z‖ := fun t ht => by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (g t) z z₀
      linarith [hlow0 t ht]
    have hi1 : IntervalIntegrable (fun t => g' t / (g t - z)) volume a b :=
      (hg'.div (hg.sub continuousOn_const) fun t ht =>
        norm_ne_zero_iff.mp (lt_of_lt_of_le hr (hlowz t ht)).ne').intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun t => g' t / (g t - z₀)) volume a b :=
      (hg'.div (hg.sub continuousOn_const) fun t ht =>
        norm_ne_zero_iff.mp (lt_of_lt_of_le hr (le_trans (by linarith) (hlow0 t ht))).ne').intervalIntegrable_of_Icc hab
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2]
    have hbd : ∀ t ∈ Set.uIoc a b,
        ‖g' t / (g t - z) - g' t / (g t - z₀)‖ ≤ M * ‖z - z₀‖ / (r * r) := fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      have nz1 : g t - z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hlowz t htI])
      have nz0 : g t - z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith [hlow0 t htI])
      have heq : g' t / (g t - z) - g' t / (g t - z₀) =
          g' t * (z - z₀) / ((g t - z) * (g t - z₀)) := by field_simp [nz1, nz0]; ring
      rw [heq, norm_div, norm_mul, norm_mul]
      have hnum : ‖g' t‖ * ‖z - z₀‖ ≤ M * ‖z - z₀‖ :=
        mul_le_mul_of_nonneg_right (hmax htI) (norm_nonneg _)
      have hden : r * r ≤ ‖g t - z‖ * ‖g t - z₀‖ :=
        mul_le_mul (hlowz t htI) (by linarith [hlow0 t htI]) hr.le (norm_nonneg _)
      exact div_le_div₀ (mul_nonneg (norm_nonneg (g' t₂)) (norm_nonneg _)) hnum
        (mul_pos hr hr) hden
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint
    have h1 : M * ‖z - z₀‖ / (r * r) * (b - a) ≤ C * ‖z - z₀‖ := by
      have hrr : 0 < r * r := mul_pos hr hr
      calc M * ‖z - z₀‖ / (r * r) * (b - a)
          = (M * (b - a) * ‖z - z₀‖) / (r * r) := by ring
        _ ≤ ((M + 1) * (b - a + 1) * ‖z - z₀‖) / (r * r) := by
            refine div_le_div_of_nonneg_right ?_ hrr.le
            have : M * (b - a) ≤ (M + 1) * (b - a + 1) :=
              mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hab)
                (by linarith [norm_nonneg (g' t₂)])
            exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = C * ‖z - z₀‖ := by dsimp only [C]; ring
    have h2 : C * ‖z - z₀‖ < ε := by have := (lt_div_iff₀ hCp).mp hzε; linarith
    linarith
  · exfalso; exact hne_I ⟨a, le_rfl, hab⟩

/-- `slitPlane` evaluation of `Im ∫_a^b g'/(g - z)` when `(g t - z) / w₀ ∈ slitPlane`. -/
lemma im_logDeriv_slitPlane {g g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {z w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a b))
    (hslit : ∀ t ∈ Icc a b, (g t - z) / w₀ ∈ Complex.slitPlane) :
    (∫ t in a..b, g' t / (g t - z)).im =
      Complex.arg ((g b - z) / w₀) - Complex.arg ((g a - z) / w₀) := by
  let F : ℝ → ℂ := fun t => Complex.log ((g t - z) / w₀)
  have hFd : ∀ t ∈ Icc a b, HasDerivAt F (g' t / (g t - z)) t := fun t ht => by
    have h1 : HasDerivAt (fun s => (g s - z) / w₀) (g' t / w₀) t :=
      ((hd t ht).sub_const z).div_const w₀
    have h2 := (Complex.hasDerivAt_log (hslit t ht)).scomp t h1
    refine (by simpa [F, Function.comp_def] using h2 : HasDerivAt F _ t).congr_deriv ?_
    have hnz : g t - z ≠ 0 := fun h0 => Complex.slitPlane_ne_zero (hslit t ht) (by simp [h0])
    field_simp [hnz, hw₀]
  have hne : ∀ t ∈ Icc a b, g t ≠ z := fun t ht h =>
    Complex.slitPlane_ne_zero (hslit t ht) (by simp [h])
  have hg_cont : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => g' t / (g t - z)) volume a b :=
    (hg'.div (hg_cont.sub continuousOn_const)
      fun t ht => sub_ne_zero.mpr (hne t ht)).intervalIntegrable_of_Icc hab
  have heq : ∫ t in a..b, g' t / (g t - z) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hFd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hFd t ⟨ht.1.le, ht.2.le⟩) hint
  rw [heq, sub_im, Complex.log_im, Complex.log_im]

/-- Any continuous integer-valued real function on an open set `O` is locally constant on `O`
and constant on any preconnected subset of `O`. -/
lemma intValued_const_on_preconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S)
    (hint : ∀ x ∈ S, ∃ n : ℤ, f x = (n : ℝ)) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  intro x hx y hy
  obtain ⟨nx, hnx⟩ := hint x hx
  let U := {w : X | |f w - (nx : ℝ)| < 1 / 2}
  let V := {w : X | 1 / 2 < |f w - (nx : ℝ)|}
  by_contra hne
  obtain ⟨ny, hny⟩ := hint y hy
  have hny_ne : ny ≠ nx := fun h => hne (by rw [hnx, hny, h])
  have hgap : ∀ w ∈ S, f w = (nx : ℝ) ∨ 1 ≤ |f w - (nx : ℝ)| := fun w hw => by
    obtain ⟨nw, hnw⟩ := hint w hw
    by_cases he : nw = nx
    · exact Or.inl (by rw [hnw, he])
    · right; rw [hnw, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
  have hfc : ContinuousOn (fun w => |f w - (nx : ℝ)|) S :=
    (hf.sub continuousOn_const).abs
  let O₁ := {w : X | ∃ W, IsOpen W ∧ w ∈ W ∧ ∀ u ∈ S ∩ W, |f u - (nx : ℝ)| < 1 / 2}
  let O₂ := {w : X | ∃ W, IsOpen W ∧ w ∈ W ∧ ∀ u ∈ S ∩ W, 1 / 2 < |f u - (nx : ℝ)|}
  have hO₁ : IsOpen O₁ := isOpen_iff_mem_nhds.mpr fun w ⟨W, hW, hw, h⟩ =>
    Filter.mem_of_superset (hW.mem_nhds hw) fun u hu => ⟨W, hW, hu, h⟩
  have hO₂ : IsOpen O₂ := isOpen_iff_mem_nhds.mpr fun w ⟨W, hW, hw, h⟩ =>
    Filter.mem_of_superset (hW.mem_nhds hw) fun u hu => ⟨W, hW, hu, h⟩
  have hm1 : ∀ w ∈ S, f w = (nx : ℝ) → w ∈ O₁ := fun w hw he => by
    obtain ⟨W, hW, hwW, hsub⟩ := _root_.continuousOn_iff.mp hfc w hw (Iio (1 / 2)) isOpen_Iio
      (by simp [he])
    exact ⟨W, hW, hwW, fun u ⟨huS, huW⟩ => hsub ⟨huW, huS⟩⟩
  have hm2 : ∀ w ∈ S, 1 ≤ |f w - (nx : ℝ)| → w ∈ O₂ := fun w hw hle => by
    obtain ⟨W, hW, hwW, hsub⟩ := _root_.continuousOn_iff.mp hfc w hw (Ioi (1 / 2)) isOpen_Ioi
      (show (1 / 2 : ℝ) < |f w - (nx : ℝ)| by linarith)
    exact ⟨W, hW, hwW, fun u ⟨huS, huW⟩ => hsub ⟨huW, huS⟩⟩
  have _ := U; have _ := V
  obtain ⟨w, hwS, ⟨W₁, _, hw1, h1⟩, ⟨W₂, _, hw2, h2⟩⟩ := hS O₁ O₂ hO₁ hO₂
    (fun w hw => (hgap w hw).imp (hm1 w hw) (hm2 w hw))
    ⟨x, hx, hm1 x hx hnx⟩
    ⟨y, hy, hm2 y hy (by
      rw [hny, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hny_ne))⟩
  linarith [h1 w ⟨hwS, hw1⟩, h2 w ⟨hwS, hw2⟩]

/-! #### Elementary angle bounds and the transversal non-return lemma -/

lemma arg_pos_im_close {x y : ℝ} (hx : 0 < x) (hy : |y| ≤ x / 2) :
    |Complex.arg ((y : ℂ) + (x : ℂ) * I) - Real.pi / 2| < Real.pi / 3 := by
  let w : ℂ := (y : ℂ) + (x : ℂ) * I
  have hre : w.re = y := by simp [w]
  have him : w.im = x := by simp [w]
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.im h; simp [w] at this; linarith
  have hnw_le : |y| / ‖w‖ < 1 / 2 := by
    rw [div_lt_iff₀ hnw]
    have hsq : x ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; nlinarith
    have hxl : x ≤ ‖w‖ := le_of_sq_le_sq hsq hnw.le
    by_cases hy0 : y = 0
    · simp only [hy0, abs_zero]; linarith
    · have hlt : x ^ 2 < ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        nlinarith [sq_pos_of_ne_zero hy0]
      have : x < ‖w‖ := by nlinarith [hxl, hnw]
      linarith
  have harg_pos : 0 < Complex.arg w := by
    have hsin : Real.sin (Complex.arg w) = x / ‖w‖ := by
      rw [Complex.sin_arg]; simp [him]
    have hspos : 0 < Real.sin (Complex.arg w) := by rw [hsin]; exact div_pos hx hnw
    by_contra hle; push Not at hle
    have hge : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
    have : Real.sin (Complex.arg w) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hge.le
    linarith
  have harg_le : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
  have hcos : |Real.cos (Complex.arg w)| < 1 / 2 := by
    rw [Complex.cos_arg (norm_ne_zero_iff.mp hnw.ne'), hre, abs_div, abs_of_pos hnw]
    exact hnw_le
  rw [abs_lt]
  constructor
  · -- Show `π / 6 < arg w` since `cos(arg w) < 1/2 < √3/2 = cos(π/6)`
    by_contra hle; push Not at hle
    have h1 : Complex.arg w ≤ Real.pi / 6 := by linarith
    have hc1 : Real.cos (Real.pi / 6) ≤ Real.cos (Complex.arg w) :=
      Real.cos_le_cos_of_nonneg_of_le_pi harg_pos.le (by linarith [Real.pi_pos]) h1
    rw [Real.cos_pi_div_six] at hc1
    have hs3 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith [(abs_lt.mp hcos).2]
  · -- Show `arg w < 5 * π / 6` since `-cos(π/6) = -√3/2 < -1/2 < cos(arg w)`
    by_contra hle; push Not at hle
    have h1 : 5 * Real.pi / 6 ≤ Complex.arg w := by linarith
    have hc1 : Real.cos (Complex.arg w) ≤ Real.cos (5 * Real.pi / 6) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) harg_le h1
    have hc5 : Real.cos (5 * Real.pi / 6) = -Real.cos (Real.pi / 6) := by
      rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub]
    rw [hc5, Real.cos_pi_div_six] at hc1
    have hs3 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith [(abs_lt.mp hcos).1]

lemma arg_neg_im_close {x y : ℝ} (hx : 0 < x) (hy : |y| ≤ x / 2) :
    |Complex.arg ((y : ℂ) - (x : ℂ) * I) + Real.pi / 2| < Real.pi / 3 := by
  have h1 := arg_pos_im_close hx hy
  have hconj : (y : ℂ) - (x : ℂ) * I = starRingEnd ℂ ((y : ℂ) + (x : ℂ) * I) := by apply Complex.ext <;> simp
  have hne : Complex.arg ((y : ℂ) + (x : ℂ) * I) ≠ Real.pi := by
    have := (abs_lt.mp h1).2; linarith [Real.pi_pos]
  rw [hconj, Complex.arg_conj, if_neg hne]
  rw [abs_lt] at h1 ⊢; constructor <;> linarith

/-- Consecutive-hit non-return lemma for a straight transverse segment `I = {p₀ + s e₁ : |s| < a}`
with `‖e₁‖ = 1` and `det2 e₁ (V z) > 0` on `I`. If `PF` has no periodic orbit and `t₁ < t₂` are
consecutive hits of `I` with parameters `s₁, s₂`, then for all `t > t₂`:
- if `s₂ < s₁`, `PF.ψ t z₀` never hits `{p₀ + s e₁ : s ∈ [s₂, a)}`;
- if `s₁ < s₂`, `PF.ψ t z₀` never hits `{p₀ + s e₁ : s ∈ (-a, s₂]}`. -/
lemma PlanarFlow.consecutive_hit_nonreturn (PF : PlanarFlow) (hnp : PF.NoPeriodic)
    {z₀ p₀ e₁ : ℂ} (hz₀ : z₀ ∈ PF.D) (he₁ : ‖e₁‖ = 1) {a : ℝ} (_ha : 0 < a)
    (hI_D : ∀ s ∈ Ioo (-a) a, p₀ + (s : ℂ) * e₁ ∈ PF.D)
    (hI_tr : ∀ s ∈ Ioo (-a) a, 0 < det2 e₁ (PF.V (p₀ + (s : ℂ) * e₁)))
    {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂) (hs₁ : s₁ ∈ Ioo (-a) a) (hs₂ : s₂ ∈ Ioo (-a) a)
    (hγ₁ : PF.ψ t₁ z₀ = p₀ + (s₁ : ℂ) * e₁) (hγ₂ : PF.ψ t₂ z₀ = p₀ + (s₂ : ℂ) * e₁)
    (hcons : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Ioo (-a) a, PF.ψ t z₀ ≠ p₀ + (s : ℂ) * e₁) :
    (s₂ < s₁ → ∀ t > t₂, ∀ s ∈ Ico s₂ a, PF.ψ t z₀ ≠ p₀ + (s : ℂ) * e₁) ∧
    (s₁ < s₂ → ∀ t > t₂, ∀ s ∈ Ioc (-a) s₂, PF.ψ t z₀ ≠ p₀ + (s : ℂ) * e₁) := by
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  let γ : ℝ → ℂ := fun t => PF.ψ t z₀
  have hγd : ∀ t : ℝ, HasDerivAt γ (PF.V (γ t)) t := fun t => PF.hasDeriv t z₀ hz₀
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγd t).continuousAt
  have hVγc : Continuous (fun t => PF.V (γ t)) :=
    PF.contOn_V.comp_continuous hγc fun t => PF.maps t z₀ hz₀
  have hγ_inj : Function.Injective γ := PF.orbit_inj hnp hz₀
  have core : ∀ (e : ℂ), ‖e‖ = 1 → e ≠ 0 →
      ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      (∀ s ∈ Ioo (-a) a, p₀ + (s : ℂ) * e ∈ PF.D) →
      (∀ s ∈ Ioo (-a) a, 0 < σ * det2 e (PF.V (p₀ + (s : ℂ) * e))) →
      ∀ (u₁ u₂ : ℝ), u₁ ∈ Ioo (-a) a → u₂ ∈ Ioo (-a) a → u₂ < u₁ →
      γ t₁ = p₀ + (u₁ : ℂ) * e → γ t₂ = p₀ + (u₂ : ℂ) * e →
      (∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Ioo (-a) a, γ t ≠ p₀ + (s : ℂ) * e) →
      ∀ t > t₂, ∀ s ∈ Ico u₂ a, γ t ≠ p₀ + (s : ℂ) * e := by
    intro e he he_ne σ hσ hID hItr u₁ u₂ hu₁ hu₂ hu h1 h2 hno
    let seg : ℝ → ℂ := fun s => p₀ + (s : ℂ) * e
    let Γ : Set ℂ := γ '' Icc t₁ t₂ ∪ seg '' Icc u₂ u₁
    let W : ℂ → ℝ := fun z =>
      ((∫ t in t₁..t₂, PF.V (γ t) / (γ t - z)) +
       (∫ s in u₂..u₁, e / (seg s - z))).im / (2 * Real.pi)
    have hseg_d : ∀ s : ℝ, HasDerivAt seg e s := fun s => by
      simpa [seg] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const e).const_add p₀
    have hW_int : ∀ z ∉ Γ, ∃ n : ℤ, W z = (n : ℝ) := fun z hz => by
      have hn1 : ∀ t ∈ Icc t₁ t₂, γ t ≠ z := fun t ht h => hz (Or.inl ⟨t, ht, h⟩)
      have hn2 : ∀ s ∈ Icc u₂ u₁, seg s ≠ z := fun s hs h => hz (Or.inr ⟨s, hs, h⟩)
      have he1 := exp_logDeriv_arc ht.le (fun t _ => hγd t) hVγc.continuousOn hn1
      have he2 := exp_logDeriv_arc hu.le (fun s _ => hseg_d s) continuousOn_const hn2
      have hprod : exp ((∫ t in t₁..t₂, PF.V (γ t) / (γ t - z)) +
          (∫ s in u₂..u₁, e / (seg s - z))) = 1 := by
        rw [exp_add, he1, he2, h1, h2]
        have nz1 : seg u₁ - z ≠ 0 := sub_ne_zero.mpr (hn2 u₁ ⟨hu.le, le_rfl⟩)
        have nz2 : seg u₂ - z ≠ 0 := sub_ne_zero.mpr (hn2 u₂ ⟨le_rfl, hu.le⟩)
        change (seg u₂ - z) / (seg u₁ - z) * ((seg u₁ - z) / (seg u₂ - z)) = 1
        rw [div_mul_div_cancel₀ nz1, div_self nz2]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hprod
      refine ⟨n, ?_⟩
      have him := congrArg Complex.im hn
      simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero, ofReal_re, ofReal_im,
        I_re, I_im, mul_one, mul_zero] at him
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      dsimp only [W]; rw [div_eq_iff hpi]
      have h2pi : ((2 : ℂ) * ↑π * I).im = 2 * Real.pi := by simp
      have him' : ((∫ t in t₁..t₂, PF.V (γ t) / (γ t - z)) +
          (∫ s in u₂..u₁, e / (seg s - z))).im = (n : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hn
        rw [show ((n : ℂ) * (2 * ↑π * I)).im = (n : ℝ) * (2 * Real.pi) by simp] at this
        exact this
      linarith
    have hW_cont : ContinuousOn W Γᶜ := fun z hz => by
      have hz1 : z ∉ γ '' Icc t₁ t₂ := fun h => hz (Or.inl h)
      have hz2 : z ∉ seg '' Icc u₂ u₁ := fun h => hz (Or.inr h)
      have hc1 := continuousAt_logDeriv_arc ht.le hγc.continuousOn hVγc.continuousOn hz1
      have hc2 := continuousAt_logDeriv_arc (g := seg) (g' := fun _ => e) hu.le (by dsimp only [seg]; fun_prop) continuousOn_const hz2
      exact ((Complex.imCLM.continuous.continuousAt.comp (hc1.add hc2)).div_const _).continuousWithinAt
    have hW_const : ∀ S : Set ℂ, IsPreconnected S → S ⊆ Γᶜ → ∀ z₁ ∈ S, ∀ z₂ ∈ S, W z₁ = W z₂ :=
      fun S hSc hSsub => intValued_const_on_preconnected hSc (hW_cont.mono hSsub)
        fun z hz => hW_int z (hSsub hz)
    have hseg_disj : ∀ u ∈ Ioo u₂ u₁, seg u ∉ γ '' Icc t₁ t₂ := by
      rintro u huI ⟨τ, hτ, heq⟩
      have huA : u ∈ Ioo (-a) a := ⟨lt_trans hu₂.1 huI.1, lt_trans huI.2 hu₁.2⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hgt1
      · have : (u₁ : ℂ) = (u : ℂ) := mul_right_cancel₀ he_ne (by linear_combination h1.symm.trans heq)
        have : u₁ = u := by exact_mod_cast this
        linarith [huI.2]
      · rcases eq_or_lt_of_le hτ.2 with rfl | hlt2
        · have : (u₂ : ℂ) = (u : ℂ) := mul_right_cancel₀ he_ne (by linear_combination h2.symm.trans heq)
          have : u₂ = u := by exact_mod_cast this
          linarith [huI.1]
        · exact hno τ ⟨hgt1, hlt2⟩ u huA heq
    have hjump : ∀ u ∈ Ioo u₂ u₁, ∃ η : ℝ, 0 < η ∧
        (∀ v : ℝ, 0 < |v| → |v| < η → p₀ + ((u : ℂ) + (v : ℂ) * I) * e ∉ Γ) ∧
        ∀ v ∈ Ioo (0 : ℝ) η,
          W (p₀ + ((u : ℂ) + (v : ℂ) * I) * e) = W (p₀ + ((u : ℂ) - (v : ℂ) * I) * e) + 1 := by
      intro u huI
      have hnot1 : seg u ∉ γ '' Icc t₁ t₂ := hseg_disj u huI
      have hcl1 : IsClosed (γ '' Icc t₁ t₂) := (isCompact_Icc.image hγc).isClosed
      obtain ⟨r₁, hr₁, hr₁d⟩ := Metric.isOpen_iff.mp hcl1.isOpen_compl (seg u) hnot1
      have hc1 := continuousAt_logDeriv_arc ht.le hγc.continuousOn hVγc.continuousOn hnot1
      obtain ⟨r₂, hr₂, hc1'⟩ := Metric.continuousAt_iff.mp hc1 (Real.pi / 6) (by positivity)
      let η₀ : ℝ := min (min r₁ r₂) (min (u₁ - u) (u - u₂) / 3)
      have hη₀ : 0 < η₀ := lt_min (lt_min hr₁ hr₂)
        (div_pos (lt_min (sub_pos.mpr huI.2) (sub_pos.mpr huI.1)) (by norm_num))
      refine ⟨η₀, hη₀, fun v hv0 hvl => ?_, fun v hv => ?_⟩
      · have hdist : dist (p₀ + ((u : ℂ) + (v : ℂ) * I) * e) (seg u) = |v| := by
          rw [dist_eq_norm]
          have : p₀ + ((u : ℂ) + (v : ℂ) * I) * e - seg u = (v : ℂ) * I * e := by dsimp [seg]; ring
          rw [this, norm_mul, norm_mul, he, mul_one, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
        rintro (hA | ⟨s, _, hs⟩)
        · have hmem1 : p₀ + ((u : ℂ) + (v : ℂ) * I) * e ∈ ball (seg u) r₁ := by
            rw [mem_ball, hdist]
            exact lt_of_lt_of_le hvl (le_trans (min_le_left _ _) (min_le_left _ _))
          exact hr₁d hmem1 hA
        · have : (s : ℂ) = (u : ℂ) + (v : ℂ) * I :=
            mul_right_cancel₀ he_ne (by dsimp [seg] at hs; linear_combination hs)
          have him : (0 : ℝ) = v := by simpa using congrArg Complex.im this
          exact hv0.ne' (by simp [← him])
      · set zp := p₀ + ((u : ℂ) + (v : ℂ) * I) * e
        set zm := p₀ + ((u : ℂ) - (v : ℂ) * I) * e
        have hdp : dist zp (seg u) = v := by
          rw [dist_eq_norm]
          have : zp - seg u = (v : ℂ) * I * e := by dsimp [zp, seg]; ring
          rw [this, norm_mul, norm_mul, he, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hv.1]; ring
        have hdm : dist zm (seg u) = v := by
          rw [dist_eq_norm]
          have : zm - seg u = -(v : ℂ) * I * e := by dsimp [zm, seg]; ring
          rw [this, norm_mul, norm_mul, norm_neg, he, Complex.norm_I, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hv.1]; ring
        have hnotp : zp ∉ Γ := by
          rintro (hA | ⟨s, _, hs⟩)
          · have hmp : zp ∈ ball (seg u) r₁ := by
              rw [mem_ball, hdp]; exact lt_of_lt_of_le hv.2 (le_trans (min_le_left _ _) (min_le_left _ _))
            exact hr₁d hmp hA
          · have := congrArg Complex.im (mul_right_cancel₀ he_ne (show (s : ℂ) * e = ((u : ℂ) + (v : ℂ) * I) * e by dsimp only [seg, zp] at hs; linear_combination hs))
            simp at this; linarith [hv.1]
        have hnotm : zm ∉ Γ := by
          rintro (hA | ⟨s, _, hs⟩)
          · have hmm : zm ∈ ball (seg u) r₁ := by
              rw [mem_ball, hdm]; exact lt_of_lt_of_le hv.2 (le_trans (min_le_left _ _) (min_le_left _ _))
            exact hr₁d hmm hA
          · have := congrArg Complex.im (mul_right_cancel₀ he_ne (show (s : ℂ) * e = ((u : ℂ) - (v : ℂ) * I) * e by dsimp only [seg, zm] at hs; linear_combination hs))
            simp at this; linarith [hv.1]
        have hip : (∫ s in u₂..u₁, e / (seg s - zp)).im =
            Complex.arg ((v : ℂ) + ((u₁ - u : ℝ) : ℂ) * I) -
            Complex.arg ((v : ℂ) + ((u₂ - u : ℝ) : ℂ) * I) := by
          have heq_w : ∀ s : ℝ, (seg s - zp) / (-I * e) = (v : ℂ) + ((s - u : ℝ) : ℂ) * I := fun s => by
            have hsub : seg s - zp = (((s - u : ℝ) : ℂ) - (v : ℂ) * I) * e := by
              dsimp [seg, zp]; push_cast; ring
            rw [hsub, mul_div_mul_right _ _ he_ne]
            rw [div_eq_mul_inv, show (-I : ℂ)⁻¹ = I by simp]; apply Complex.ext <;> simp
          have h1 := im_logDeriv_slitPlane hu.le (w₀ := -I * e)
            (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) he_ne)
            (fun s _ => hseg_d s) continuousOn_const
            (fun s _ => by rw [heq_w]; exact Or.inl (by simpa using hv.1))
          rwa [heq_w, heq_w] at h1
        have him_m : (∫ s in u₂..u₁, e / (seg s - zm)).im =
            Complex.arg ((v : ℂ) - ((u₁ - u : ℝ) : ℂ) * I) -
            Complex.arg ((v : ℂ) - ((u₂ - u : ℝ) : ℂ) * I) := by
          have heq_w : ∀ s : ℝ, (seg s - zm) / (I * e) = (v : ℂ) - ((s - u : ℝ) : ℂ) * I := fun s => by
            have hsub : seg s - zm = (((s - u : ℝ) : ℂ) + (v : ℂ) * I) * e := by
              dsimp [seg, zm]; push_cast; ring
            rw [hsub, mul_div_mul_right _ _ he_ne, div_eq_mul_inv, Complex.inv_I]; apply Complex.ext <;> simp
          have h1 := im_logDeriv_slitPlane hu.le (w₀ := I * e)
            (mul_ne_zero Complex.I_ne_zero he_ne)
            (fun s _ => hseg_d s) continuousOn_const
            (fun s _ => by rw [heq_w]; exact Or.inl (by simpa using hv.1))
          rwa [heq_w, heq_w] at h1
        have hv1 : |v| ≤ (u₁ - u) / 2 := by
          rw [abs_of_pos hv.1]
          have h1 : v < min (u₁ - u) (u - u₂) / 3 := lt_of_lt_of_le hv.2 (min_le_right _ _)
          have h2 : min (u₁ - u) (u - u₂) / 3 ≤ (u₁ - u) / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          linarith [huI.2]
        have hv2 : |v| ≤ (u - u₂) / 2 := by
          rw [abs_of_pos hv.1]
          have h1 : v < min (u₁ - u) (u - u₂) / 3 := lt_of_lt_of_le hv.2 (min_le_right _ _)
          have h2 : min (u₁ - u) (u - u₂) / 3 ≤ (u - u₂) / 3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          linarith [huI.1]
        have b1 := arg_pos_im_close (sub_pos.mpr huI.2) hv1
        have b2 : |Complex.arg ((v : ℂ) + ((u₂ - u : ℝ) : ℂ) * I) + Real.pi / 2| < Real.pi / 3 := by
          convert arg_neg_im_close (sub_pos.mpr huI.1) hv2 using 3; push_cast; ring
        have b3 := arg_neg_im_close (sub_pos.mpr huI.2) hv1
        have b4 : |Complex.arg ((v : ℂ) - ((u₂ - u : ℝ) : ℂ) * I) - Real.pi / 2| < Real.pi / 3 := by
          convert arg_pos_im_close (sub_pos.mpr huI.1) hv2 using 3; push_cast; ring
        have hconj1 : Complex.arg ((v : ℂ) - ((u₁ - u : ℝ) : ℂ) * I) =
            -Complex.arg ((v : ℂ) + ((u₁ - u : ℝ) : ℂ) * I) := by
          have hc : (v : ℂ) - ((u₁ - u : ℝ) : ℂ) * I =
              starRingEnd ℂ ((v : ℂ) + ((u₁ - u : ℝ) : ℂ) * I) := by apply Complex.ext <;> simp
          rw [hc, Complex.arg_conj, if_neg (by linarith [(abs_lt.mp b1).2, Real.pi_pos])]
        have hconj2 : Complex.arg ((v : ℂ) - ((u₂ - u : ℝ) : ℂ) * I) =
            -Complex.arg ((v : ℂ) + ((u₂ - u : ℝ) : ℂ) * I) := by
          have hc : (v : ℂ) - ((u₂ - u : ℝ) : ℂ) * I =
              starRingEnd ℂ ((v : ℂ) + ((u₂ - u : ℝ) : ℂ) * I) := by apply Complex.ext <;> simp
          rw [hc, Complex.arg_conj, if_neg (by linarith [(abs_lt.mp b2).2, Real.pi_pos])]
        have _ := b3; have _ := b4
        have hc1p : ‖(∫ t in t₁..t₂, PF.V (γ t) / (γ t - zp)) -
            (∫ t in t₁..t₂, PF.V (γ t) / (γ t - seg u))‖ < Real.pi / 6 := by
          have hpr : dist zp (seg u) < r₂ := by
            rw [hdp]; exact lt_of_lt_of_le hv.2 (le_trans (min_le_left _ _) (min_le_right _ _))
          simpa [dist_eq_norm] using hc1' hpr
        have hc1m : ‖(∫ t in t₁..t₂, PF.V (γ t) / (γ t - zm)) -
            (∫ t in t₁..t₂, PF.V (γ t) / (γ t - seg u))‖ < Real.pi / 6 := by
          have hmr : dist zm (seg u) < r₂ := by
            rw [hdm]; exact lt_of_lt_of_le hv.2 (le_trans (min_le_left _ _) (min_le_right _ _))
          simpa [dist_eq_norm] using hc1' hmr
        have hc1_im : |((∫ t in t₁..t₂, PF.V (γ t) / (γ t - zp)) -
            (∫ t in t₁..t₂, PF.V (γ t) / (γ t - zm))).im| < Real.pi / 3 :=
          lt_of_le_of_lt (Complex.abs_im_le_norm _) (by
            have hc1m' : ‖(∫ t in t₁..t₂, PF.V (γ t) / (γ t - seg u)) -
                (∫ t in t₁..t₂, PF.V (γ t) / (γ t - zm))‖ < Real.pi / 6 := by rwa [norm_sub_rev]
            have htr := norm_sub_le_norm_sub_add_norm_sub
              (∫ t in t₁..t₂, PF.V (γ t) / (γ t - zp))
              (∫ t in t₁..t₂, PF.V (γ t) / (γ t - seg u))
              (∫ t in t₁..t₂, PF.V (γ t) / (γ t - zm))
            linarith)
        obtain ⟨np, hnp'⟩ := hW_int zp hnotp
        obtain ⟨nm, hnm'⟩ := hW_int zm hnotm
        have hdiff_im : |((W zp - W zm) - 1) * (2 * Real.pi)| < 5 * Real.pi / 3 := by
          have hexp : (W zp - W zm) * (2 * Real.pi) =
              ((∫ t in t₁..t₂, PF.V (γ t) / (γ t - zp)) -
               (∫ t in t₁..t₂, PF.V (γ t) / (γ t - zm))).im +
              ((∫ s in u₂..u₁, e / (seg s - zp)).im -
               (∫ s in u₂..u₁, e / (seg s - zm)).im) := by
            dsimp only [W]
            have hpi : 2 * Real.pi ≠ 0 := by positivity
            field_simp [hpi]; simp [sub_im]; ring
          have hsub : ((W zp - W zm) - 1) * (2 * Real.pi) =
              (W zp - W zm) * (2 * Real.pi) - 2 * Real.pi := by ring
          rw [hsub, hexp, hip, him_m, hconj1, hconj2]
          rw [abs_lt] at b1 b2 hc1_im ⊢
          constructor <;> linarith
        have hlt1 : |(np - nm - 1 : ℤ)| < (1 : ℤ) := by
          have hr : |((np - nm - 1 : ℤ) : ℝ)| < 1 := by
            have : ((np - nm - 1 : ℤ) : ℝ) = (W zp - W zm) - 1 := by
              push_cast; rw [hnp', hnm']
            rw [this]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff_im
            exact (mul_lt_iff_lt_one_left (by positivity : 0 < 2 * Real.pi)).mp
              (lt_trans hdiff_im (by linarith [Real.pi_pos]))
          exact_mod_cast hr
        have heq_z : np = nm + 1 := by have := Int.abs_lt_one_iff.mp hlt1; omega
        rw [hnp', hnm', heq_z]; push_cast; ring
    let ηu : ℝ → ℝ := fun u => if h : u ∈ Ioo u₂ u₁ then Classical.choose (hjump u h) else 1
    have hηu : ∀ u ∈ Ioo u₂ u₁, 0 < ηu u := fun u h => by
      simp only [ηu, dif_pos h]; exact (Classical.choose_spec (hjump u h)).1
    have hηnot : ∀ u ∈ Ioo u₂ u₁, ∀ v : ℝ, 0 < |v| → |v| < ηu u →
        p₀ + ((u : ℂ) + (v : ℂ) * I) * e ∉ Γ := fun u h => by
      simp only [ηu, dif_pos h]; exact (Classical.choose_spec (hjump u h)).2.1
    have hηjump : ∀ u ∈ Ioo u₂ u₁, ∀ v ∈ Ioo (0 : ℝ) (ηu u),
        W (p₀ + ((u : ℂ) + (v : ℂ) * I) * e) = W (p₀ + ((u : ℂ) - (v : ℂ) * I) * e) + 1 := fun u h => by
      simp only [ηu, dif_pos h]; exact (Classical.choose_spec (hjump u h)).2.2
    let umid : ℝ := (u₂ + u₁) / 2
    have humid : umid ∈ Ioo u₂ u₁ := ⟨by dsimp only [umid]; linarith, by dsimp only [umid]; linarith⟩
    let kLo : ℝ := W (p₀ + ((umid : ℂ) - ((ηu umid / 2 : ℝ) : ℂ) * I) * e)
    have hsame_lo : ∀ u ∈ Ioo u₂ u₁, ∀ v ∈ Ioo (0 : ℝ) (ηu u),
        W (p₀ + ((u : ℂ) - (v : ℂ) * I) * e) = kLo ∧
        W (p₀ + ((u : ℂ) + (v : ℂ) * I) * e) = kLo + 1 := by
      have hlo : ∀ u ∈ Ioo u₂ u₁, ∀ v ∈ Ioo (0 : ℝ) (ηu u),
          W (p₀ + ((u : ℂ) - (v : ℂ) * I) * e) = kLo := by
        intro u huI v hv
        let S : Set ℂ := {z | ∃ s ∈ Ioo u₂ u₁, ∃ y ∈ Ioo (0 : ℝ) (ηu s),
          z = p₀ + ((s : ℂ) - (y : ℂ) * I) * e}
        have hSsub : S ⊆ Γᶜ := by
          rintro _ ⟨s, hs, y, hy, rfl⟩
          have : p₀ + ((s : ℂ) - (y : ℂ) * I) * e = p₀ + ((s : ℂ) + ((-y : ℝ) : ℂ) * I) * e := by
            push_cast; ring
          rw [this]; exact hηnot s hs (-y) (by simp [hy.1.ne']) (by rw [abs_neg, abs_of_pos hy.1]; exact hy.2)
        let a₀ := min u umid
        let b₀ := max u umid
        have hab₀ : a₀ ≤ b₀ := le_trans (min_le_left _ _) (le_max_left _ _)
        have hsub₀ : Icc a₀ b₀ ⊆ Ioo u₂ u₁ := fun s hs =>
          ⟨lt_of_lt_of_le (lt_min huI.1 humid.1) hs.1,
           lt_of_le_of_lt hs.2 (max_lt huI.2 humid.2)⟩
        have hK1 : IsCompact (Icc a₀ b₀) := isCompact_Icc
        have hK2 : IsClosed (γ '' Icc t₁ t₂) := (isCompact_Icc.image hγc).isClosed
        have hpos_s : ∀ s ∈ Icc a₀ b₀, ∃ ρ > 0, ball (seg s) ρ ⊆ (γ '' Icc t₁ t₂)ᶜ := fun s hs =>
          Metric.isOpen_iff.mp hK2.isOpen_compl (seg s) (hseg_disj s (hsub₀ hs))
        choose ρs hρs hρsub using hpos_s
        classical
        obtain ⟨Ts, hTscov⟩ := hK1.elim_finite_subcover
          (fun s : Icc a₀ b₀ => ball (s : ℝ) (ρs s.1 s.2 / 2))
          (fun _ => isOpen_ball)
          (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (half_pos (hρs s hs))⟩)
        have hTsne : Ts.Nonempty := by
          obtain ⟨s, hs, _⟩ := mem_iUnion₂.mp (hTscov ⟨le_rfl, hab₀⟩); exact ⟨s, hs⟩
        obtain ⟨s_min, hs_min, hsmin⟩ := Ts.exists_min_image
          (fun s : Icc a₀ b₀ => ρs s.1 s.2 / 2) hTsne
        let y₀ : ℝ := min (ρs s_min.1 s_min.2 / 2) (min v (ηu umid / 2))
        have hy₀ : 0 < y₀ := lt_min (half_pos (hρs s_min.1 s_min.2))
          (lt_min hv.1 (half_pos (hηu umid humid)))
        have hhoriz_free : ∀ s ∈ Icc a₀ b₀, p₀ + ((s : ℂ) - (y₀ : ℂ) * I) * e ∉ Γ := by
          intro s hs
          obtain ⟨st, hst, hds⟩ := mem_iUnion₂.mp (hTscov hs)
          have hdist : dist (p₀ + ((s : ℂ) - (y₀ : ℂ) * I) * e) (seg st.1) < ρs st.1 st.2 := by
            rw [dist_eq_norm]
            have : p₀ + ((s : ℂ) - (y₀ : ℂ) * I) * e - seg st.1 =
                (((s - st.1 : ℝ) : ℂ) - (y₀ : ℂ) * I) * e := by dsimp [seg]; push_cast; ring
            rw [this, norm_mul, he, mul_one]
            have h1 : |s - st.1| < ρs st.1 st.2 / 2 := by simpa [Real.dist_eq] using hds
            have h2 : y₀ ≤ ρs st.1 st.2 / 2 := le_trans (min_le_left _ _) (hsmin st hst)
            calc ‖((s - st.1 : ℝ) : ℂ) - (y₀ : ℂ) * I‖
                ≤ ‖((s - st.1 : ℝ) : ℂ)‖ + ‖(y₀ : ℂ) * I‖ := norm_sub_le _ _
              _ = |s - st.1| + y₀ := by
                rw [Complex.norm_real, Real.norm_eq_abs,
                  norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos hy₀]
              _ < ρs st.1 st.2 := by linarith
          rintro (hA | ⟨s', _, hs'⟩)
          · exact hρsub st.1 st.2 hdist hA
          · have hme : (s' : ℂ) * e = ((s : ℂ) - (y₀ : ℂ) * I) * e := by
              dsimp [seg] at hs'; linear_combination hs'
            have := congrArg Complex.im (mul_right_cancel₀ he_ne hme)
            simp at this; linarith
        have hvert : ∀ s ∈ Ioo u₂ u₁, ∀ y₁ ∈ Ioo (0 : ℝ) (ηu s), ∀ y₂ ∈ Ioo (0 : ℝ) (ηu s),
            W (p₀ + ((s : ℂ) - (y₁ : ℂ) * I) * e) = W (p₀ + ((s : ℂ) - (y₂ : ℂ) * I) * e) := by
          intro s hs y₁ hy₁ y₂ hy₂
          let f : ℝ → ℂ := fun y => p₀ + ((s : ℂ) - (y : ℂ) * I) * e
          let J := Icc (min y₁ y₂) (max y₁ y₂)
          refine hW_const (f '' J) (isPreconnected_Icc.image f (by fun_prop)) ?_
            _ ⟨y₁, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
            _ ⟨y₂, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
          rintro _ ⟨y, hy, rfl⟩
          have hyp : 0 < y := lt_of_lt_of_le (lt_min hy₁.1 hy₂.1) hy.1
          have hyl : y < ηu s := lt_of_le_of_lt hy.2 (max_lt hy₁.2 hy₂.2)
          exact hSsub ⟨s, hs, y, ⟨hyp, hyl⟩, rfl⟩
        have hh_eq : W (p₀ + ((u : ℂ) - (y₀ : ℂ) * I) * e) =
            W (p₀ + ((umid : ℂ) - (y₀ : ℂ) * I) * e) := by
          let f : ℝ → ℂ := fun s => p₀ + ((s : ℂ) - (y₀ : ℂ) * I) * e
          exact hW_const (f '' Icc a₀ b₀) (isPreconnected_Icc.image f (by fun_prop))
            (by rintro _ ⟨s, hs, rfl⟩; exact hhoriz_free s hs)
            _ ⟨u, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
            _ ⟨umid, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
        have hy₀_u : y₀ ∈ Ioo (0 : ℝ) (ηu u) :=
          ⟨hy₀, lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) hv.2⟩
        have hy₀_m : y₀ ∈ Ioo (0 : ℝ) (ηu umid) :=
          ⟨hy₀, lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
            (half_lt_self (hηu umid humid))⟩
        exact (hvert u huI v hv y₀ hy₀_u).trans (hh_eq.trans
          (hvert umid humid y₀ hy₀_m (ηu umid / 2) ⟨half_pos (hηu umid humid), half_lt_self (hηu umid humid)⟩))
      intro u huI v hv
      refine ⟨hlo u huI v hv, ?_⟩
      rw [hηjump u huI v hv, hlo u huI v hv]
    have htrans_sign : ∀ (t₀ u : ℝ), u ∈ Ioo (-a) a → γ t₀ = seg u →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧
          (∀ δ ∈ Ioo (0 : ℝ) δ₀, 0 < σ * ((γ (t₀ + δ) - p₀) / e).im) ∧
          (∀ δ ∈ Ioo (0 : ℝ) δ₀, σ * ((γ (t₀ - δ) - p₀) / e).im < 0) := by
      intro t₀ u huA hgt
      let g : ℝ → ℝ := fun t => σ * ((γ t - p₀) / e).im
      have hg0 : g t₀ = 0 := by
        dsimp [g]; rw [hgt]; simp [seg, he_ne]
      have hgd : HasDerivAt g (σ * det2 e (PF.V (seg u))) t₀ := by
        have h1 : HasDerivAt (fun t => (γ t - p₀) / e) (PF.V (γ t₀) / e) t₀ :=
          ((hγd t₀).sub_const p₀).div_const e
        have h2 : HasDerivAt (fun t => ((γ t - p₀) / e).im) (PF.V (γ t₀) / e).im t₀ :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ h1
        rw [hgt, det2_div_im he] at h2
        exact h2.const_mul σ
      set c := σ * det2 e (PF.V (seg u))
      have hcp : 0 < c := hItr u huA
      obtain ⟨δ₀, hδ₀, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope_zero.mp hgd) (c / 2) (half_pos hcp)
      refine ⟨δ₀, hδ₀, fun δ hδ => ?_, fun δ hδ => ?_⟩
      · have h1 := hsl (mem_singleton_iff.not.mpr hδ.1.ne')
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2)
        simp only [Real.dist_eq, hg0, sub_zero, smul_eq_mul, inv_mul_eq_div] at h1
        have : c / 2 < g (t₀ + δ) / δ := by linarith [(abs_lt.mp h1).1]
        have := (lt_div_iff₀ hδ.1).mp this
        nlinarith [hδ.1]
      · have hne : -δ ≠ 0 := neg_ne_zero.mpr hδ.1.ne'
        have h1 := hsl (mem_singleton_iff.not.mpr hne)
          (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ.1]; exact hδ.2)
        simp only [Real.dist_eq, hg0, sub_zero, smul_eq_mul, inv_mul_eq_div] at h1
        have hq : c / 2 < -g (t₀ - δ) / δ := by
          have : g (t₀ + -δ) / -δ = -g (t₀ - δ) / δ := by
            rw [← sub_eq_add_neg, div_neg, neg_div]
          linarith [(abs_lt.mp h1).1]
        have := (lt_div_iff₀ hδ.1).mp hq
        nlinarith [hδ.1]
    let kOut : ℝ := if σ = 1 then kLo + 1 else kLo
    let kIn : ℝ := if σ = 1 then kLo else kLo + 1
    have hk_ne : kOut ≠ kIn := by
      rcases hσ with rfl | rfl
      · simp [kOut, kIn]
      · simp only [kOut, kIn, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]; linarith
    have hW_after : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₁,
        γ (t₂ + δ) ∉ Γ ∧ W (γ (t₂ + δ)) = kOut := by
      obtain ⟨ε₀, hε₀, hs_pos, hs_neg⟩ := htrans_sign t₂ u₂ hu₂ h2
      let ε₁ : ℝ := min ε₀ ((t₂ - t₁) / 2)
      have hε₁ : 0 < ε₁ := lt_min hε₀ (half_pos (sub_pos.mpr ht))
      have hcl : IsClosed (γ '' Icc t₁ (t₂ - ε₁)) := (isCompact_Icc.image hγc).isClosed
      have hnot : seg u₂ ∉ γ '' Icc t₁ (t₂ - ε₁) := by
        rintro ⟨τ, hτ, heq⟩
        have := hγ_inj (heq.trans h2.symm); linarith [hτ.2]
      obtain ⟨r₀, hr₀, hr₀d⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (seg u₂) hnot
      let r₁ : ℝ := min (r₀ / 2) ((u₁ - u₂) / 2)
      have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) (half_pos (sub_pos.mpr hu))
      let u_q : ℝ := u₂ + r₁ / 2
      have hu_q : u_q ∈ Ioo u₂ u₁ := ⟨by dsimp only [u_q]; linarith, by dsimp [u_q, r₁]; linarith [min_le_right (r₀ / 2) ((u₁ - u₂) / 2)]⟩
      let ρ_y : ℝ := min (r₁ / 2) (ηu u_q)
      have hρ_y : 0 < ρ_y := lt_min (half_pos hr₁) (hηu u_q hu_q)
      obtain ⟨δ₁, hδ₁, hδc⟩ := Metric.continuousAt_iff.mp hγc.continuousAt ρ_y hρ_y
      refine ⟨min δ₁ ε₁, lt_min hδ₁ hε₁, fun δ hδ => ?_⟩
      have hd_lt : ‖γ (t₂ + δ) - seg u₂‖ < ρ_y := by
        change ‖γ (t₂ + δ) - (p₀ + (u₂ : ℂ) * e)‖ < ρ_y; rw [← h2, ← dist_eq_norm]
        exact hδc (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ.1]; exact lt_of_lt_of_le hδ.2 (min_le_left _ _))
      set w := (γ (t₂ + δ) - p₀) / e
      have hw_eq : γ (t₂ + δ) = p₀ + ((w.re : ℂ) + (w.im : ℂ) * I) * e := by
        rw [Complex.re_add_im w]; dsimp [w]; rw [div_mul_cancel₀ _ he_ne]; ring
      have hw_sub : w - (u₂ : ℂ) = (γ (t₂ + δ) - seg u₂) / e := by
        dsimp [w, seg]; field_simp [he_ne]; ring
      have hnw : ‖w - (u₂ : ℂ)‖ < ρ_y := by rw [hw_sub, norm_div, he, div_one]; exact hd_lt
      have hre_b : |w.re - u₂| < ρ_y := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - (u₂ : ℂ))) hnw
      have him_b : |w.im| < ρ_y := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - (u₂ : ℂ))) hnw
      have him_s : 0 < σ * w.im := hs_pos δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
      let hseg : ℝ → ℂ := fun θ =>
        p₀ + ((((1 - θ) * w.re + θ * u_q : ℝ) : ℂ) + (w.im : ℂ) * I) * e
      have hhseg_free : ∀ θ ∈ Icc (0 : ℝ) 1, hseg θ ∉ Γ := fun θ hθ => by
        have him_θ : ((hseg θ - p₀) / e).im = w.im := by
          dsimp [hseg]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ he_ne]; simp
        have hdist_θ : dist (hseg θ) (seg u₂) < r₀ := by
          rw [dist_eq_norm]
          have : hseg θ - seg u₂ = ((((1 - θ) * (w.re - u₂) + θ * (r₁ / 2) : ℝ) : ℂ) + (w.im : ℂ) * I) * e := by
            dsimp [hseg, seg, u_q]; push_cast; ring
          rw [this, norm_mul, he, mul_one]
          have h1 : |(1 - θ) * (w.re - u₂) + θ * (r₁ / 2)| ≤ r₁ / 2 := by
            have ha1 : |w.re - u₂| ≤ r₁ / 2 := le_trans hre_b.le (min_le_left _ _)
            calc |(1 - θ) * (w.re - u₂) + θ * (r₁ / 2)|
                ≤ (1 - θ) * |w.re - u₂| + θ * (r₁ / 2) := by
                  refine le_trans (abs_add_le _ _) ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1,
                    abs_of_pos (half_pos hr₁)]
              _ ≤ (1 - θ) * (r₁ / 2) + θ * (r₁ / 2) := by nlinarith [hθ.1, hθ.2]
              _ = r₁ / 2 := by ring
          have h2 : |w.im| < r₁ / 2 := lt_of_lt_of_le him_b (min_le_left _ _)
          have h3 : r₁ ≤ r₀ / 2 := min_le_left _ _
          calc ‖(((1 - θ) * (w.re - u₂) + θ * (r₁ / 2) : ℝ) : ℂ) + (w.im : ℂ) * I‖
              ≤ |((1 - θ) * (w.re - u₂) + θ * (r₁ / 2))| + |w.im| := by
                refine le_trans (norm_add_le _ _) ?_
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            _ < r₀ := by linarith
        rintro (⟨τ, hτ, hτeq⟩ | ⟨s, _, hseq⟩)
        · by_cases hτe : τ ≤ t₂ - ε₁
          · exact hr₀d hdist_θ ⟨τ, ⟨hτ.1, hτe⟩, hτeq⟩
          · push Not at hτe
            rcases eq_or_lt_of_le hτ.2 with rfl | hτlt
            · have : ((γ τ - p₀) / e).im = 0 := by rw [h2]; simp [he_ne]
              rw [hτeq, him_θ] at this; rw [this, mul_zero] at him_s; exact lt_irrefl 0 him_s
            · have hneg := hs_neg (t₂ - τ) ⟨sub_pos.mpr hτlt,
                lt_of_lt_of_le (by linarith) (min_le_left _ _)⟩
              rw [show t₂ - (t₂ - τ) = τ by ring, hτeq, him_θ] at hneg; linarith
        · have : ((seg s - p₀) / e).im = 0 := by simp [seg, he_ne]
          rw [hseq, him_θ] at this; rw [this, mul_zero] at him_s; exact lt_irrefl 0 him_s
      have h0eq : hseg 0 = γ (t₂ + δ) := by
        rw [hw_eq]; dsimp [hseg]; simp
      refine ⟨h0eq ▸ hhseg_free 0 ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hweq : W (hseg 0) = W (hseg 1) :=
        hW_const (hseg '' Icc 0 1) (isPreconnected_Icc.image hseg (by fun_prop))
          (by rintro _ ⟨θ, hθ, rfl⟩; exact hhseg_free θ hθ)
          _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [← h0eq, hweq]
      have h1eq : hseg 1 = p₀ + ((u_q : ℂ) + (w.im : ℂ) * I) * e := by dsimp [hseg]; simp
      rw [h1eq]
      have him_η : |w.im| < ηu u_q := lt_of_lt_of_le him_b (min_le_right _ _)
      rcases hσ with rfl | rfl
      · have hp : 0 < w.im := by linarith
        simp only [kOut, ↓reduceIte]
        exact (hsame_lo u_q hu_q w.im ⟨hp, by rwa [abs_of_pos hp] at him_η⟩).2
      · have hn : w.im < 0 := by linarith
        simp only [kOut, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
        have : p₀ + ((u_q : ℂ) + (w.im : ℂ) * I) * e =
            p₀ + ((u_q : ℂ) - ((-w.im : ℝ) : ℂ) * I) * e := by push_cast; ring
        rw [this]
        exact (hsame_lo u_q hu_q (-w.im) ⟨by linarith, by rwa [abs_of_neg hn] at him_η⟩).1
    obtain ⟨δ₁, hδ₁, hafter⟩ := hW_after
    have hno_hit_seg : ∀ t > t₂, γ t ∉ seg '' Icc u₂ u₁ := by
      intro t_bad ht_bad hbad
      let E : Set ℝ := {t : ℝ | t₂ < t ∧ γ t ∈ seg '' Icc u₂ u₁}
      have hEne : E.Nonempty := ⟨t_bad, ht_bad, hbad⟩
      have hEbdd : BddBelow E := ⟨t₂, fun t ht => ht.1.le⟩
      let t₃ : ℝ := sInf E
      have hno_small : ∀ t ∈ Ioo t₂ (t₂ + δ₁), t ∉ E := fun t hti hE =>
        (hafter (t - t₂) ⟨sub_pos.mpr hti.1, by linarith [hti.2]⟩).1
          (by rw [show t₂ + (t - t₂) = t by ring]; exact Or.inr hE.2)
      have ht₃_ge : t₂ + δ₁ ≤ t₃ := le_csInf hEne fun t hE => by
        by_contra hlt; exact hno_small t ⟨hE.1, not_le.mp hlt⟩ hE
      have ht₃_gt : t₂ < t₃ := by linarith
      have ht₃_mem : γ t₃ ∈ seg '' Icc u₂ u₁ := by
        have hcl : IsClosed (γ ⁻¹' (seg '' Icc u₂ u₁)) :=
          ((isCompact_Icc.image (by fun_prop)).isClosed).preimage hγc
        have hsub : E ⊆ γ ⁻¹' (seg '' Icc u₂ u₁) := fun t h => h.2
        exact hcl.closure_subset (closure_mono hsub (csInf_mem_closure hEne hEbdd))
      obtain ⟨u₃, hu₃, hγ₃⟩ := ht₃_mem
      have hu₃_oo : u₃ ∈ Ioo u₂ u₁ := by
        refine ⟨lt_of_le_of_ne hu₃.1 fun he' => ?_, lt_of_le_of_ne hu₃.2 fun he' => ?_⟩
        · subst he'; exact ht₃_gt.ne' (hγ_inj (hγ₃.symm.trans h2.symm))
        · subst he'; linarith [hγ_inj (hγ₃.symm.trans h1.symm)]
      have hfree_int : ∀ t ∈ Ioo t₂ t₃, γ t ∉ Γ := fun t hti hG => by
        rcases hG with ⟨τ, hτ, heq⟩ | hseg_m
        · linarith [hγ_inj heq, hti.1, hτ.2]
        · exact not_lt.mpr (csInf_le hEbdd ⟨hti.1, hseg_m⟩) hti.2
      have hW_int_eq : ∀ t ∈ Ioo t₂ t₃, W (γ t) = kOut := fun t hti => by
        let t_ref := t₂ + min (δ₁ / 2) ((t₃ - t₂) / 2)
        have href_I : t_ref ∈ Ioo t₂ t₃ := ⟨by dsimp [t_ref]; linarith [lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr ht₃_gt))],
          by dsimp [t_ref]; linarith [min_le_right (δ₁ / 2) ((t₃ - t₂) / 2)]⟩
        have href_W : W (γ t_ref) = kOut :=
          (hafter (min (δ₁ / 2) ((t₃ - t₂) / 2)) ⟨lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr ht₃_gt)),
            lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)⟩).2
        rw [← href_W]
        exact hW_const (γ '' Ioo t₂ t₃) (isPreconnected_Ioo.image γ hγc.continuousOn)
          (by rintro _ ⟨s, hs, rfl⟩; exact hfree_int s hs)
          _ ⟨t, hti, rfl⟩ _ ⟨t_ref, href_I, rfl⟩
      have hu₃A : u₃ ∈ Ioo (-a) a := ⟨lt_trans hu₂.1 hu₃_oo.1, lt_trans hu₃_oo.2 hu₁.2⟩
      obtain ⟨ε₃, hε₃, _, hs_neg₃⟩ := htrans_sign t₃ u₃ hu₃A hγ₃.symm
      let r₃ : ℝ := min (u₃ - u₂) (u₁ - u₃) / 2
      have hr₃ : 0 < r₃ := div_pos (lt_min (sub_pos.mpr hu₃_oo.1) (sub_pos.mpr hu₃_oo.2)) (by norm_num)
      have hnot3 : seg u₃ ∉ γ '' Icc t₁ t₂ := hseg_disj u₃ hu₃_oo
      obtain ⟨r₄, hr₄, hr₄d⟩ := Metric.isOpen_iff.mp
        (isCompact_Icc.image hγc).isClosed.isOpen_compl (seg u₃) hnot3
      let ρ₃ : ℝ := min (min r₃ (r₄ / 2)) (ηu u₃)
      have hρ₃ : 0 < ρ₃ := lt_min (lt_min hr₃ (half_pos hr₄)) (hηu u₃ hu₃_oo)
      obtain ⟨δ₃, hδ₃, hc3⟩ := Metric.continuousAt_iff.mp hγc.continuousAt ρ₃ hρ₃
      let δ : ℝ := min (min (δ₃ / 2) (ε₃ / 2)) ((t₃ - t₂) / 2)
      have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₃) (half_pos hε₃)) (half_pos (sub_pos.mpr ht₃_gt))
      have ht_in : t₃ - δ ∈ Ioo t₂ t₃ := ⟨by dsimp [δ]; linarith [min_le_right (min (δ₃ / 2) (ε₃ / 2)) ((t₃ - t₂) / 2)], by linarith⟩
      have hd3 : ‖γ (t₃ - δ) - seg u₃‖ < ρ₃ := by
        rw [hγ₃, ← dist_eq_norm]
        exact hc3 (by rw [Real.dist_eq, show t₃ - δ - t₃ = -δ by ring, abs_neg, abs_of_pos hδ]
                      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ₃))
      set w := (γ (t₃ - δ) - p₀) / e
      have hw_eq : γ (t₃ - δ) = p₀ + ((w.re : ℂ) + (w.im : ℂ) * I) * e := by
        rw [Complex.re_add_im w]; dsimp [w]; rw [div_mul_cancel₀ _ he_ne]; ring
      have hnw : ‖w - (u₃ : ℂ)‖ < ρ₃ := by
        have : w - (u₃ : ℂ) = (γ (t₃ - δ) - seg u₃) / e := by dsimp [w, seg]; field_simp [he_ne]; ring
        rw [this, norm_div, he, div_one]; exact hd3
      have hre3 : |w.re - u₃| < ρ₃ := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - (u₃ : ℂ))) hnw
      have him3 : |w.im| < ρ₃ := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - (u₃ : ℂ))) hnw
      have him_in : σ * w.im < 0 := hs_neg₃ δ ⟨hδ,
        lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hε₃)⟩
      let hs3 : ℝ → ℂ := fun θ => p₀ + ((((1 - θ) * w.re + θ * u₃ : ℝ) : ℂ) + (w.im : ℂ) * I) * e
      have hhs3 : ∀ θ ∈ Icc (0 : ℝ) 1, hs3 θ ∉ Γ := fun θ hθ => by
        have hdist : dist (hs3 θ) (seg u₃) < r₄ := by
          rw [dist_eq_norm]
          have : hs3 θ - seg u₃ = ((((1 - θ) * (w.re - u₃) : ℝ) : ℂ) + (w.im : ℂ) * I) * e := by
            dsimp [hs3, seg]; push_cast; ring
          rw [this, norm_mul, he, mul_one]
          have h1 : |(1 - θ) * (w.re - u₃)| ≤ |w.re - u₃| := by
            rw [abs_mul, abs_of_nonneg (by linarith [hθ.2])]
            exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hθ.1])
          have h2 : ρ₃ ≤ r₄ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          calc ‖(((1 - θ) * (w.re - u₃) : ℝ) : ℂ) + (w.im : ℂ) * I‖
              ≤ |(1 - θ) * (w.re - u₃)| + |w.im| := by
                refine le_trans (norm_add_le _ _) ?_
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            _ < r₄ := by linarith
        rintro (hA | ⟨s, _, hseq⟩)
        · exact hr₄d hdist hA
        · have hme : (s : ℂ) * e =
              ((((1 - θ) * w.re + θ * u₃ : ℝ) : ℂ) + (w.im : ℂ) * I) * e := by
            dsimp only [hs3, seg] at hseq; linear_combination hseq
          have := congrArg Complex.im (mul_right_cancel₀ he_ne hme)
          simp at this; rw [← this, mul_zero] at him_in; exact lt_irrefl 0 him_in
      have hW_in : W (γ (t₃ - δ)) = kIn := by
        have h0e : hs3 0 = γ (t₃ - δ) := by rw [hw_eq]; dsimp [hs3]; simp
        have h1e : hs3 1 = p₀ + ((u₃ : ℂ) + (w.im : ℂ) * I) * e := by dsimp [hs3]; simp
        have heq := hW_const (hs3 '' Icc 0 1) (isPreconnected_Icc.image hs3 (by fun_prop))
          (by rintro _ ⟨θ, hθ, rfl⟩; exact hhs3 θ hθ)
          _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        rw [← h0e, heq, h1e]
        have hηb : |w.im| < ηu u₃ := lt_of_lt_of_le him3 (min_le_right _ _)
        rcases hσ with rfl | rfl
        · have hn : w.im < 0 := by linarith
          simp only [kIn, ↓reduceIte]
          have : p₀ + ((u₃ : ℂ) + (w.im : ℂ) * I) * e =
              p₀ + ((u₃ : ℂ) - ((-w.im : ℝ) : ℂ) * I) * e := by push_cast; ring
          rw [this]
          exact (hsame_lo u₃ hu₃_oo (-w.im) ⟨by linarith, by rwa [abs_of_neg hn] at hηb⟩).1
        · have hp : 0 < w.im := by linarith
          simp only [kIn, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
          exact (hsame_lo u₃ hu₃_oo w.im ⟨hp, by rwa [abs_of_pos hp] at hηb⟩).2
      exact hk_ne ((hW_int_eq (t₃ - δ) ht_in).symm.trans hW_in)
    have hfree_all : ∀ t > t₂, γ t ∉ Γ := fun t ht' hG => by
      rcases hG with ⟨τ, hτ, heq⟩ | hs
      · linarith [hγ_inj heq, ht', hτ.2]
      · exact hno_hit_seg t ht' hs
    have hW_all : ∀ t > t₂, W (γ t) = kOut := fun t ht' => by
      have href := (hafter (δ₁ / 2) ⟨half_pos hδ₁, half_lt_self hδ₁⟩).2
      rw [← href]
      exact hW_const (γ '' Ioi t₂) (isPreconnected_Ioi.image γ hγc.continuousOn)
        (by rintro _ ⟨s, hs, rfl⟩; exact hfree_all s hs)
        _ ⟨t, ht', rfl⟩ _ ⟨t₂ + δ₁ / 2, show t₂ < t₂ + δ₁ / 2 by linarith, rfl⟩
    have hright_free : ∀ s ∈ Ioo u₁ a, seg s ∉ Γ := fun s hs hG => by
      have hsA : s ∈ Ioo (-a) a := ⟨lt_trans hu₁.1 hs.1, hs.2⟩
      rcases hG with ⟨τ, hτ, heq⟩ | ⟨s', hs', heq⟩
      · rcases eq_or_lt_of_le hτ.1 with rfl | hgt1
        · have : u₁ = s := Complex.ofReal_injective (mul_right_cancel₀ he_ne (by dsimp only [seg] at heq; linear_combination h1.symm.trans heq))
          linarith [hs.1]
        · rcases eq_or_lt_of_le hτ.2 with rfl | hlt2
          · have : u₂ = s := Complex.ofReal_injective (mul_right_cancel₀ he_ne (by dsimp only [seg] at heq; linear_combination h2.symm.trans heq))
            linarith [hs.1, hu]
          · exact hno τ ⟨hgt1, hlt2⟩ s hsA heq
      · have : s' = s := Complex.ofReal_injective (mul_right_cancel₀ he_ne (by dsimp only [seg] at heq; linear_combination heq))
        linarith [hs.1, hs'.2]
    have hW_right : ∀ s ∈ Ioo u₁ a, W (seg s) = kIn := by
      obtain ⟨ε₁, hε₁, hs_pos₁, _⟩ := htrans_sign t₁ u₁ hu₁ h1
      let ε₂ : ℝ := min ε₁ ((t₂ - t₁) / 2)
      have hε₂ : 0 < ε₂ := lt_min hε₁ (half_pos (sub_pos.mpr ht))
      have hnot1 : seg u₁ ∉ γ '' Icc (t₁ + ε₂) t₂ := by
        rintro ⟨τ, hτ, heq⟩; linarith [hγ_inj (heq.trans h1.symm), hτ.1]
      obtain ⟨r₀, hr₀, hr₀d⟩ := Metric.isOpen_iff.mp
        (isCompact_Icc.image hγc).isClosed.isOpen_compl (seg u₁) hnot1
      let r : ℝ := min (r₀ / 2) (min (u₁ - u₂) (a - u₁) / 2)
      have hr : 0 < r := lt_min (half_pos hr₀)
        (div_pos (lt_min (sub_pos.mpr hu) (sub_pos.mpr hu₁.2)) (by norm_num))
      let uL : ℝ := u₁ - r / 2
      let uR : ℝ := u₁ + r / 2
      have huL : uL ∈ Ioo u₂ u₁ := ⟨by dsimp only [uL, r]; linarith [min_le_right (r₀ / 2) (min (u₁ - u₂) (a - u₁) / 2), min_le_left (u₁ - u₂) (a - u₁)], by dsimp only [uL]; linarith⟩
      have huR : uR ∈ Ioo u₁ a := ⟨by dsimp only [uR]; linarith, by dsimp only [uR, r]; linarith [min_le_right (r₀ / 2) (min (u₁ - u₂) (a - u₁) / 2), min_le_right (u₁ - u₂) (a - u₁)]⟩
      let y : ℝ := min (r / 2) (ηu uL / 2)
      have hy : 0 < y := lt_min (half_pos hr) (half_pos (hηu uL huL))
      have hbox : ∀ x ∈ Icc uL uR, ∀ v ∈ Ioc (0 : ℝ) y,
          p₀ + ((x : ℂ) + ((-σ * v : ℝ) : ℂ) * I) * e ∉ Γ := fun x hx v hv => by
        have hdist : dist (p₀ + ((x : ℂ) + ((-σ * v : ℝ) : ℂ) * I) * e) (seg u₁) < r₀ := by
          rw [dist_eq_norm]
          have : p₀ + ((x : ℂ) + ((-σ * v : ℝ) : ℂ) * I) * e - seg u₁ =
              (((x - u₁ : ℝ) : ℂ) + ((-σ * v : ℝ) : ℂ) * I) * e := by dsimp [seg]; push_cast; ring
          rw [this, norm_mul, he, mul_one]
          have h1 : |x - u₁| ≤ r / 2 := abs_le.mpr ⟨by dsimp [uL] at hx; linarith [hx.1], by dsimp [uR] at hx; linarith [hx.2]⟩
          have h2 : |-σ * v| ≤ r / 2 := by
            have hs1 : |-σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
            rw [abs_mul, hs1, one_mul, abs_of_pos hv.1]
            exact le_trans hv.2 (min_le_left _ _)
          have h3 : r ≤ r₀ / 2 := min_le_left _ _
          calc ‖((x - u₁ : ℝ) : ℂ) + ((-σ * v : ℝ) : ℂ) * I‖
              ≤ |x - u₁| + |-σ * v| := le_trans (norm_add_le _ _) (by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs])
            _ < r₀ := by linarith
        have him_v : σ * (((p₀ + ((x : ℂ) + ((-σ * v : ℝ) : ℂ) * I) * e) - p₀) / e).im < 0 := by
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ he_ne]
          have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
          have hmv : σ * (-σ * v) = -v := by linear_combination -v * hsq
          simp; linarith [hv.1, hmv]
        rintro (⟨τ, hτ, hτeq⟩ | ⟨s', _, hseq⟩)
        · by_cases hτl : t₁ + ε₂ ≤ τ
          · exact hr₀d hdist ⟨τ, ⟨hτl, hτ.2⟩, hτeq⟩
          · push Not at hτl
            rcases eq_or_lt_of_le hτ.1 with rfl | hτgt
            · rw [← hτeq, h1] at him_v; simp [he_ne] at him_v
            · have hp := hs_pos₁ (τ - t₁) ⟨sub_pos.mpr hτgt,
                lt_of_lt_of_le (by linarith) (min_le_left _ _)⟩
              rw [show t₁ + (τ - t₁) = τ by ring, hτeq] at hp; linarith
        · rw [← hseq] at him_v; simp [seg, he_ne] at him_v
      have hWuL : W (p₀ + ((uL : ℂ) + ((-σ * y : ℝ) : ℂ) * I) * e) = kIn := by
        have hyL : y ∈ Ioo (0 : ℝ) (ηu uL) :=
          ⟨hy, lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hηu uL huL))⟩
        rcases hσ with rfl | rfl
        · simp only [kIn, ↓reduceIte, neg_mul, one_mul, ofReal_neg, ← sub_eq_add_neg]
          exact (hsame_lo uL huL y hyL).1
        · simp only [kIn, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_neg, one_mul]
          exact (hsame_lo uL huL y hyL).2
      have hWh : W (p₀ + ((uL : ℂ) + ((-σ * y : ℝ) : ℂ) * I) * e) =
          W (p₀ + ((uR : ℂ) + ((-σ * y : ℝ) : ℂ) * I) * e) := by
        let f : ℝ → ℂ := fun x => p₀ + ((x : ℂ) + ((-σ * y : ℝ) : ℂ) * I) * e
        exact hW_const (f '' Icc uL uR) (isPreconnected_Icc.image f (by fun_prop))
          (by rintro _ ⟨x, hx, rfl⟩; exact hbox x hx y ⟨hy, le_rfl⟩)
          _ ⟨uL, ⟨le_rfl, by dsimp [uL, uR]; linarith⟩, rfl⟩
          _ ⟨uR, ⟨by dsimp [uL, uR]; linarith, le_rfl⟩, rfl⟩
      have hWv : W (p₀ + ((uR : ℂ) + ((-σ * y : ℝ) : ℂ) * I) * e) = W (seg uR) := by
        let f : ℝ → ℂ := fun v => p₀ + ((uR : ℂ) + ((-σ * v : ℝ) : ℂ) * I) * e
        have hf0 : f 0 = seg uR := by simp [f, seg]
        rw [← hf0]
        refine hW_const (f '' Icc 0 y) (isPreconnected_Icc.image f (by fun_prop)) ?_
          _ ⟨y, ⟨hy.le, le_rfl⟩, rfl⟩ _ ⟨0, ⟨le_rfl, hy.le⟩, rfl⟩
        rintro _ ⟨v, hv, rfl⟩
        rcases eq_or_lt_of_le hv.1 with rfl | hvp
        · rw [hf0]; exact hright_free uR huR
        · exact hbox uR ⟨by dsimp [uL, uR]; linarith, le_rfl⟩ v ⟨hvp, hv.2⟩
      intro s hs
      have hs_eq : W (seg s) = W (seg uR) :=
        hW_const (seg '' Ioo u₁ a) (isPreconnected_Ioo.image seg (by fun_prop))
          (by rintro _ ⟨s', hs', rfl⟩; exact hright_free s' hs')
          _ ⟨s, hs, rfl⟩ _ ⟨uR, huR, rfl⟩
      rw [hs_eq, ← hWv, ← hWh, hWuL]
    intro t ht' s hs heq
    by_cases hsu : s ≤ u₁
    · exact hno_hit_seg t ht' ⟨s, ⟨hs.1, hsu⟩, heq.symm⟩
    · push Not at hsu
      exact hk_ne ((hW_all t ht').symm.trans (heq ▸ hW_right s ⟨hsu, hs.2⟩))
  refine ⟨fun hlt => core e₁ he₁ he₁_ne 1 (Or.inl rfl) hI_D
      (fun s hs => by simpa using hI_tr s hs) s₁ s₂ hs₁ hs₂ hlt hγ₁ hγ₂ hcons,
    fun hlt t ht' s hs heq => ?_⟩
  have hneg := core (-e₁) (by rw [norm_neg]; exact he₁) (neg_ne_zero.mpr he₁_ne) (-1) (Or.inr rfl)
    (fun u hu => by
      have : p₀ + (u : ℂ) * (-e₁) = p₀ + ((-u : ℝ) : ℂ) * e₁ := by push_cast; ring
      rw [this]; exact hI_D (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun u hu => by
      have : p₀ + (u : ℂ) * (-e₁) = p₀ + ((-u : ℝ) : ℂ) * e₁ := by push_cast; ring
      rw [this, det2_neg_left]; linarith [hI_tr (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩])
    (-s₁) (-s₂) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
    ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩ (by linarith)
    (by change PF.ψ t₁ z₀ = _; rw [hγ₁]; push_cast; ring) (by change PF.ψ t₂ z₀ = _; rw [hγ₂]; push_cast; ring)
    (fun τ hτ u hu => by
      have : p₀ + (u : ℂ) * (-e₁) = p₀ + ((-u : ℝ) : ℂ) * e₁ := by push_cast; ring
      rw [this]; exact hcons τ hτ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    t ht' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact hneg (by change PF.ψ t z₀ = _; rw [heq]; push_cast; ring)

/-- Local transverse segment hitting lemma: near any `p₀ ∈ PF.D`, setting `e₁ = -i V(p₀)/‖V(p₀)‖`,
there exist `a > 0` and `r > 0` such that `I = {p₀ + s e₁ : |s| < a} ⊆ PF.D` has `det2 e₁ V > 0`,
every orbit passing through `ball p₀ r` crosses `I` nearby, and hits of `I` are isolated in time. -/
lemma PlanarFlow.local_transversal (PF : PlanarFlow) {p₀ : ℂ} (hp₀ : p₀ ∈ PF.D) :
    ∃ (e₁ : ℂ) (a : ℝ), ‖e₁‖ = 1 ∧ 0 < a ∧
      (∀ s ∈ Ioo (-a) a, p₀ + (s : ℂ) * e₁ ∈ PF.D) ∧
      (∀ s ∈ Ioo (-a) a, 0 < det2 e₁ (PF.V (p₀ + (s : ℂ) * e₁))) ∧
      (∀ u ∈ Ioo (-a) a, ∀ ε > 0, ∃ r > 0, ∀ z ∈ ball (p₀ + (u : ℂ) * e₁) r,
        z ∈ PF.D ∧ ∃ τ ∈ Ioo (-ε) ε, ∃ s ∈ Ioo (-a) a,
          |s - u| < ε ∧ PF.ψ τ z = p₀ + (s : ℂ) * e₁) ∧
      ∀ z ∈ PF.D, ∀ t₀ : ℝ, ∀ s₀ ∈ Ioo (-a) a, PF.ψ t₀ z = p₀ + (s₀ : ℂ) * e₁ →
        ∃ η > 0, ∀ t : ℝ, 0 < |t - t₀| → |t - t₀| < η →
          ∀ s ∈ Ioo (-a) a, PF.ψ t z ≠ p₀ + (s : ℂ) * e₁ := by
  have hVp : PF.V p₀ ≠ 0 := PF.ne_zero p₀ hp₀
  let c₀ : ℝ := ‖PF.V p₀‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr hVp
  let e₁ : ℂ := -I * (PF.V p₀ / (c₀ : ℂ))
  have he₁ : ‖e₁‖ = 1 := by
    simp [e₁, c₀, div_self hc₀.ne']
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  have hdet0 : det2 e₁ (PF.V p₀) = c₀ := by
    rw [← det2_div_im he₁]
    have : PF.V p₀ / e₁ = (c₀ : ℂ) * I := by
      dsimp [e₁]
      have hc0c : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
      field_simp [hVp, hc0c, Complex.I_ne_zero]; simp
    rw [this]; simp
  obtain ⟨rD, hrD, hrDsub⟩ := Metric.isOpen_iff.mp PF.isOpen_D p₀ hp₀
  have hdet_cont : ContinuousOn (fun z => det2 e₁ (PF.V z)) PF.D :=
    Complex.imCLM.continuous.comp_continuousOn (continuousOn_const.mul PF.contOn_V)
  obtain ⟨rV, hrV, hrVsub⟩ := Metric.continuousWithinAt_iff.mp (hdet_cont p₀ hp₀) (c₀ / 2) (half_pos hc₀)
  let a : ℝ := min rD rV / 3
  have ha : 0 < a := div_pos (lt_min hrD hrV) (by norm_num)
  have hball_D : ∀ z ∈ ball p₀ (2 * a), z ∈ PF.D := fun z hz =>
    hrDsub (lt_of_lt_of_le (show dist z p₀ < 2 * a from hz) (by dsimp only [a]; linarith [min_le_left rD rV]))
  have hball_det : ∀ z ∈ ball p₀ (2 * a), c₀ / 2 < det2 e₁ (PF.V z) := fun z hz => by
    have h := hrVsub (hball_D z hz) (lt_of_lt_of_le (show dist z p₀ < 2 * a from hz) (by dsimp only [a]; linarith [min_le_right rD rV]))
    rw [Real.dist_eq, hdet0] at h; linarith [(abs_lt.mp h).1]
  have hI_ball : ∀ s ∈ Ioo (-a) a, p₀ + (s : ℂ) * e₁ ∈ ball p₀ (2 * a) := fun s hs => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, he₁, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    have := abs_lt.mpr hs; linarith
  refine ⟨e₁, a, he₁, ha, fun s hs => hball_D _ (hI_ball s hs),
    fun s hs => lt_trans (half_pos hc₀) (hball_det _ (hI_ball s hs)), ?_, ?_⟩
  · intro u hu ε hε
    let q := p₀ + (u : ℂ) * e₁
    have hqD : q ∈ PF.D := hball_D q (hI_ball u hu)
    let ρ : ℝ := min (min ε (a - |u|)) (2 * a - |u|) / 2
    have habs_u : |u| < a := abs_lt.mpr hu
    have hρ : 0 < ρ := div_pos (lt_min (lt_min hε (by linarith)) (by linarith)) (by norm_num)
    have hcont0 : ContinuousAt (fun p : ℝ × ℂ => PF.ψ p.1 p.2) (0, q) :=
      PF.cont.continuousAt ((isOpen_univ.prod PF.isOpen_D).mem_nhds ⟨trivial, hqD⟩)
    obtain ⟨δ₀, hδ₀, hc0⟩ := Metric.continuousAt_iff.mp hcont0 ρ hρ
    let δ_t : ℝ := min (δ₀ / 2) (ε / 2)
    have hδ_t : 0 < δ_t := lt_min (half_pos hδ₀) (half_pos hε)
    let r : ℝ := min (δ₀ / 2) (min (δ_t * (c₀ / 4)) (2 * a - |u|))
    have hr : 0 < r := lt_min (half_pos hδ₀) (lt_min (by positivity) (by linarith))
    refine ⟨r, hr, fun z hz => ?_⟩
    have hz_b : z ∈ ball p₀ (2 * a) := by
      rw [mem_ball]
      have h1 : dist z q < 2 * a - |u| :=
        lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : dist q p₀ = |u| := by
        simp [q, dist_eq_norm, he₁, Complex.norm_real]
      linarith [dist_triangle z q p₀]
    have hzD : z ∈ PF.D := hball_D z hz_b
    refine ⟨hzD, ?_⟩
    have hstay : ∀ τ ∈ Icc (-δ_t) δ_t, PF.ψ τ z ∈ ball q ρ := fun τ hτ => by
      have hp : dist (τ, z) (0, q) < δ₀ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ (lt_of_lt_of_le hz (le_trans (min_le_left _ _) (half_le_self hδ₀.le)))
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (abs_le.mpr hτ) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
      simpa [PF.zero q hqD] using hc0 hp
    have hstay2a : ∀ τ ∈ Icc (-δ_t) δ_t, PF.ψ τ z ∈ ball p₀ (2 * a) := fun τ hτ => by
      have h1 : dist (PF.ψ τ z) q < ρ := hstay τ hτ
      have h2 : dist q p₀ = |u| := by simp [q, dist_eq_norm, he₁, Complex.norm_real]
      have h3 : ρ ≤ (2 * a - |u|) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      rw [mem_ball]; linarith [dist_triangle (PF.ψ τ z) q p₀]
    let g : ℝ → ℝ := fun τ => ((PF.ψ τ z - p₀) / e₁).im
    have hgd : ∀ τ ∈ Icc (-δ_t) δ_t, HasDerivAt g (det2 e₁ (PF.V (PF.ψ τ z))) τ := fun τ hτ => by
      have h1 := (((PF.hasDeriv τ z hzD).sub_const p₀).div_const e₁)
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ h1
      have h2' : HasDerivAt g ((PF.V (PF.ψ τ z) / e₁).im) τ := h2
      rwa [det2_div_im he₁] at h2'
    have hgd_low : ∀ τ ∈ Icc (-δ_t) δ_t, c₀ / 2 < det2 e₁ (PF.V (PF.ψ τ z)) :=
      fun τ hτ => hball_det _ (hstay2a τ hτ)
    have hg0_abs : |g 0| < δ_t * (c₀ / 4) := by
      have heq : g 0 = ((z - q) / e₁).im := by
        dsimp [g, q]; rw [PF.zero z hzD]
        have : (z - p₀) / e₁ = (z - (p₀ + (u : ℂ) * e₁)) / e₁ + (u : ℂ) := by
          field_simp [he₁_ne]; ring
        rw [this]; simp
      rw [heq]
      calc |((z - q) / e₁).im| ≤ ‖(z - q) / e₁‖ := Complex.abs_im_le_norm _
        _ = dist z q := by rw [norm_div, he₁, div_one, dist_eq_norm]
        _ < δ_t * (c₀ / 4) := lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _))
    have hinc : ∀ t₁ t₂ : ℝ, -δ_t ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ δ_t →
        g t₁ + (t₂ - t₁) * (c₀ / 2) ≤ g t₂ := fun t₁ t₂ h1 h12 h2 => by
      let f : ℝ → ℝ := fun τ => g τ - τ * (c₀ / 2)
      have hfd : ∀ τ ∈ Icc t₁ t₂, HasDerivAt f (det2 e₁ (PF.V (PF.ψ τ z)) - c₀ / 2) τ :=
        fun τ hτ => (hgd τ ⟨le_trans h1 hτ.1, le_trans hτ.2 h2⟩).sub
          (by simpa using (hasDerivAt_id' τ).mul_const (c₀ / 2))
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
        (fun τ hτ => (hfd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hfd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [(hfd τ (interior_subset hτ)).deriv]
          linarith [hgd_low τ ⟨le_trans h1 (interior_subset hτ).1, le_trans (interior_subset hτ).2 h2⟩])
      have := hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
      dsimp only [f] at this; linarith
    have hgp : 0 < g δ_t := by
      have := hinc 0 δ_t (by linarith) hδ_t.le le_rfl
      linarith [(abs_lt.mp hg0_abs).1, show 0 < δ_t * (c₀ / 4) by positivity]
    have hgm : g (-δ_t) < 0 := by
      have := hinc (-δ_t) 0 le_rfl (by linarith) hδ_t.le
      linarith [(abs_lt.mp hg0_abs).2, show 0 < δ_t * (c₀ / 4) by positivity]
    have hgc : ContinuousOn g (Icc (-δ_t) δ_t) := fun τ hτ => (hgd τ hτ).continuousAt.continuousWithinAt
    obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc (by linarith) hgc ⟨hgm.le, hgp.le⟩
    have hτ_oo : τ ∈ Ioo (-ε) ε := by
      have : δ_t < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    let s : ℝ := ((PF.ψ τ z - p₀) / e₁).re
    have hψ_eq : PF.ψ τ z = p₀ + (s : ℂ) * e₁ := by
      have : (PF.ψ τ z - p₀) / e₁ = (s : ℂ) := Complex.ext rfl hgτ
      have := congrArg (fun w => w * e₁) this
      rw [div_mul_cancel₀ _ he₁_ne] at this
      linear_combination this
    have hsu : |s - u| < ρ := by
      have : (s : ℂ) - (u : ℂ) = (PF.ψ τ z - q) / e₁ := by
        rw [hψ_eq]; dsimp [q]; field_simp [he₁_ne]; ring
      have h1 : |s - u| = ‖(PF.ψ τ z - q) / e₁‖ := by
        rw [← this, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h1, norm_div, he₁, div_one, ← dist_eq_norm]; exact hstay τ hτ
    have hs_oo : s ∈ Ioo (-a) a := by
      have hρa : ρ ≤ (a - |u|) / 2 := div_le_div_of_nonneg_right
        (le_trans (min_le_left _ _) (min_le_right ε (a - |u|))) (by norm_num)
      have : ρ < a - |u| := by linarith [habs_u]
      rw [abs_lt] at hsu; have := neg_abs_le u; have := le_abs_self u
      constructor <;> linarith
    have hs_ε : |s - u| < ε := lt_trans hsu (lt_of_le_of_lt
      (div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left ε (a - |u|))) (by norm_num))
      (half_lt_self hε))
    exact ⟨τ, hτ_oo, s, hs_oo, hs_ε, hψ_eq⟩
  · intro z hz t₀ s₀ hs₀ heq
    let g : ℝ → ℝ := fun t => ((PF.ψ t z - p₀) / e₁).im
    have hg0 : g t₀ = 0 := by dsimp [g]; rw [heq]; simp [he₁_ne]
    have hgd : HasDerivAt g (det2 e₁ (PF.V (p₀ + (s₀ : ℂ) * e₁))) t₀ := by
      have h1 := ((PF.hasDeriv t₀ z hz).sub_const p₀).div_const e₁
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ h1
      have h2' : HasDerivAt g ((PF.V (PF.ψ t₀ z) / e₁).im) t₀ := h2
      rwa [heq, det2_div_im he₁] at h2'
    have hpos : 0 < det2 e₁ (PF.V (p₀ + (s₀ : ℂ) * e₁)) :=
      lt_trans (half_pos hc₀) (hball_det _ (hI_ball s₀ hs₀))
    obtain ⟨η, hη, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hgd)
      (det2 e₁ (PF.V (p₀ + (s₀ : ℂ) * e₁)) / 2) (half_pos hpos)
    refine ⟨η, hη, fun t ht0 htl s _ hts => ?_⟩
    have h1 := hsl (mem_compl_singleton_iff.mpr (abs_pos.mp ht0))
      (by rwa [Real.dist_eq, sub_zero])
    have hgt : g (t₀ + (t - t₀)) = 0 := by rw [add_sub_cancel]; dsimp [g]; rw [hts]; simp [he₁_ne]
    simp only [Real.dist_eq, hgt, hg0, sub_self, smul_zero, zero_sub, abs_neg,
      abs_of_pos hpos] at h1
    linarith

/-- Zero-singularity Poincare-Bendixson theorem on any open planar domain `PF.D ⊆ C`:
if `PF` has no periodic orbits, no forward orbit can stay trapped in a compact subset `K ⊆ PF.D`. -/
theorem PlanarFlow.no_compact_trap (PF : PlanarFlow) (hper_any : PF.NoPeriodic)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ PF.D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ PF.D) (htrap : ∀ t : ℝ, 0 ≤ t → PF.ψ t z₀ ∈ K) :
    False := by
  let Ω : Set ℂ := {w ∈ K | ∃ τ : ℕ → ℝ,
    Tendsto τ atTop atTop ∧ Tendsto (fun n => PF.ψ (τ n) z₀) atTop (nhds w)}
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨w, hwK, φ, hφm, hφt⟩ := hK.tendsto_subseq (x := fun n : ℕ => PF.ψ (n : ℝ) z₀)
      fun n => htrap (n : ℝ) (Nat.cast_nonneg n)
    exact ⟨w, hwK, fun n => (φ n : ℝ),
      tendsto_natCast_atTop_atTop.comp hφm.tendsto_atTop, hφt⟩
  have hΩ_inv : ∀ w ∈ Ω, ∀ s : ℝ, PF.ψ s w ∈ Ω := by
    rintro w ⟨hwK, τ, hτtop, hτw⟩ s
    have hseq : Tendsto (fun n => PF.ψ (s + τ n) z₀) atTop (nhds (PF.ψ s w)) := by
      have hc : ContinuousAt (fun p : ℝ × ℂ => PF.ψ p.1 p.2) (s, w) :=
        PF.cont.continuousAt ((isOpen_univ.prod PF.isOpen_D).mem_nhds ⟨trivial, hKD hwK⟩)
      have h1 := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds hτw)
      exact h1.congr fun n => (PF.add s (τ n) z₀ hz₀).symm
    have hstop : Tendsto (fun n => s + τ n) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop s hτtop
    have hmemK : PF.ψ s w ∈ K := by
      refine hK.isClosed.mem_of_tendsto hseq ?_
      filter_upwards [hstop.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with n hn
      exact htrap (s + τ n) hn
    exact ⟨hmemK, fun n => s + τ n, hstop, hseq⟩
  cases True.intro with
  | intro =>
    obtain ⟨w₀, hw₀⟩ := hΩ_ne
    obtain ⟨p₀, hp₀K, φ, hφm, hφt⟩ := hK.tendsto_subseq (x := fun n : ℕ => PF.ψ (n : ℝ) w₀)
      fun n => (hΩ_inv w₀ hw₀ (n : ℝ)).1
    obtain ⟨e₁, a, he₁, ha, hID, hItr, hhit, hiso⟩ := PF.local_transversal (hKD hp₀K)
    have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
    let seg : ℝ → ℂ := fun s => p₀ + (s : ℂ) * e₁
    have seg_inj : ∀ {u v : ℝ}, seg u = seg v → u = v := fun {u v} h =>
      Complex.ofReal_injective (mul_right_cancel₀ he₁_ne (by dsimp only [seg] at h; linear_combination h))
    let a₂ : ℝ := a / 2
    have ha₂ : 0 < a₂ := half_pos ha
    have ha₂_sub : Icc (-a₂) a₂ ⊆ Ioo (-a) a := fun s hs =>
      ⟨by dsimp only [a₂] at hs; linarith [hs.1], by dsimp only [a₂] at hs; linarith [hs.2]⟩
    have hΩ_I_sub : ∀ u₁ ∈ Ioo (-a₂) a₂, ∀ u₂ ∈ Ioo (-a₂) a₂,
        seg u₁ ∈ Ω → seg u₂ ∈ Ω → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ h1Ω h2Ω
      wlog hlt : u₂ < u₁ generalizing u₁ u₂
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
        · rfl
        · exact (this u₂ hu₂ u₁ hu₁ h2Ω h1Ω hgt).symm
      exfalso
      let ε : ℝ := min ((u₁ - u₂) / 4) (min (a₂ - |u₁|) (a₂ - |u₂|) / 2)
      have hε : 0 < ε := lt_min (by linarith)
        (div_pos (lt_min (by linarith [abs_lt.mpr hu₁])
          (by linarith [abs_lt.mpr hu₂])) (by norm_num))
      have hit_near : ∀ u ∈ Ioo (-a₂) a₂, seg u ∈ Ω → |u| ≤ max |u₁| |u₂| → ∀ T : ℝ,
          ∃ τ > T, ∃ s ∈ Ioo (-a₂) a₂, |s - u| < ε ∧ PF.ψ τ z₀ = seg s := by
        intro u hu ⟨_, θ, hθtop, hθu⟩ hule T
        obtain ⟨r, hr, hrhit⟩ := hhit u (ha₂_sub ⟨hu.1.le, hu.2.le⟩) ε hε
        have hev1 := hθtop.eventually (Filter.eventually_gt_atTop (T + ε))
        have hev2 := hθu.eventually (Metric.ball_mem_nhds (seg u) hr)
        obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
        obtain ⟨_, δ, hδ, s, _, hsu, hψ⟩ := hrhit (PF.ψ (θ n) z₀) hn2
        rw [← PF.add δ (θ n) z₀ hz₀] at hψ
        have hs2 : s ∈ Ioo (-a₂) a₂ := by
          have h1 : ε ≤ min (a₂ - |u₁|) (a₂ - |u₂|) / 2 := min_le_right _ _
          have h2 : min (a₂ - |u₁|) (a₂ - |u₂|) ≤ a₂ - |u| := by
            rcases max_choice |u₁| |u₂| with hm | hm
            · linarith [min_le_left (a₂ - |u₁|) (a₂ - |u₂|)]
            · linarith [min_le_right (a₂ - |u₁|) (a₂ - |u₂|)]
          rw [abs_lt] at hsu; have := neg_abs_le u; have := le_abs_self u
          constructor <;> linarith
        exact ⟨δ + θ n, by linarith [hδ.1], s, hs2, hsu, hψ⟩
      obtain ⟨τ₁, _, σ₁, hσ₁, hσ₁u, hψ₁⟩ := hit_near u₁ hu₁ h1Ω (le_max_left _ _) 0
      obtain ⟨τ₂, hτ₂, σ₂, hσ₂, hσ₂u, hψ₂⟩ := hit_near u₂ hu₂ h2Ω (le_max_right _ _) (τ₁ + 1)
      have hτ12 : τ₁ < τ₂ := by linarith
      let mid : ℝ := (u₁ + u₂) / 2
      have hε4 : ε ≤ (u₁ - u₂) / 4 := min_le_left _ _
      have hσ₂_lt : σ₂ < mid := by dsimp only [mid]; linarith [(abs_lt.mp hσ₂u).2]
      have hσ₁_gt : mid < σ₁ := by dsimp only [mid]; linarith [(abs_lt.mp hσ₁u).1]
      have hγc : Continuous (fun t => PF.ψ t z₀) :=
        continuous_iff_continuousAt.mpr fun t => (PF.hasDeriv t z₀ hz₀).continuousAt
      let E₂ : Set ℝ := {t ∈ Icc τ₁ τ₂ | ∃ s ∈ Icc (-a₂) mid, PF.ψ t z₀ = seg s}
      have hE₂cl : IsClosed E₂ := by
        have heqE : E₂ = Icc τ₁ τ₂ ∩ (fun t => PF.ψ t z₀) ⁻¹' (seg '' Icc (-a₂) mid) := by
          ext t; simp only [E₂, mem_inter_iff, mem_preimage, mem_image, eq_comm]; rfl
        rw [heqE]
        exact isClosed_Icc.inter
          ((isCompact_Icc.image (by fun_prop : Continuous seg)).isClosed.preimage hγc)
      have hE₂ne : E₂.Nonempty := ⟨τ₂, ⟨hτ12.le, le_rfl⟩, σ₂, ⟨hσ₂.1.le, hσ₂_lt.le⟩, hψ₂⟩
      let t₂ : ℝ := sInf E₂
      obtain ⟨ht₂I, s₂, hs₂I, hγt₂⟩ := hE₂cl.csInf_mem hE₂ne ⟨τ₁, fun t h => h.1.1⟩
      have ht₂_gt : τ₁ < t₂ := lt_of_le_of_ne ht₂I.1 fun he => by
        rw [show sInf E₂ = τ₁ from he.symm, hψ₁] at hγt₂; linarith [seg_inj hγt₂, hs₂I.2]
      obtain ⟨η₂, hη₂, hiso₂⟩ := hiso z₀ hz₀ t₂ s₂
        (ha₂_sub ⟨hs₂I.1, le_trans hs₂I.2 (by linarith [hσ₁.2])⟩) hγt₂
      let t₂' : ℝ := max τ₁ (t₂ - η₂ / 2)
      have ht₂'_lt : t₂' < t₂ := max_lt ht₂_gt (by linarith)
      let E₁ : Set ℝ := {t ∈ Icc τ₁ t₂' | ∃ s ∈ Icc (-a₂) a₂, PF.ψ t z₀ = seg s}
      have hE₁cl : IsClosed E₁ := by
        have heqE : E₁ = Icc τ₁ t₂' ∩ (fun t => PF.ψ t z₀) ⁻¹' (seg '' Icc (-a₂) a₂) := by
          ext t; simp only [E₁, mem_inter_iff, mem_preimage, mem_image, eq_comm]; rfl
        rw [heqE]
        exact isClosed_Icc.inter
          ((isCompact_Icc.image (by fun_prop : Continuous seg)).isClosed.preimage hγc)
      have hE₁ne : E₁.Nonempty := ⟨τ₁, ⟨le_rfl, le_max_left _ _⟩, σ₁, ⟨hσ₁.1.le, hσ₁.2.le⟩, hψ₁⟩
      let t₁ : ℝ := sSup E₁
      obtain ⟨ht₁I, s₁, hs₁I, hγt₁⟩ := hE₁cl.csSup_mem hE₁ne ⟨t₂', fun t h => h.1.2⟩
      have ht12 : t₁ < t₂ := lt_of_le_of_lt ht₁I.2 ht₂'_lt
      have hs₁_gt : mid < s₁ := by
        by_contra hle; push Not at hle
        have hmE : t₁ ∈ E₂ := ⟨⟨ht₁I.1, ht12.le.trans ht₂I.2⟩, s₁, ⟨hs₁I.1, hle⟩, hγt₁⟩
        exact not_lt.mpr (csInf_le ⟨τ₁, fun t h => h.1.1⟩ hmE) ht12
      have hcons : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Ioo (-a₂) a₂, PF.ψ t z₀ ≠ seg s := by
        intro t hti s hs hts
        by_cases hle : t ≤ t₂'
        · have hm1 : t ∈ E₁ := ⟨⟨le_trans ht₁I.1 hti.1.le, hle⟩, s, ⟨hs.1.le, hs.2.le⟩, hts⟩
          exact not_lt.mpr (le_csSup ⟨t₂', fun x hx => hx.1.2⟩ hm1) hti.1
        · push Not at hle
          have : t₂ - η₂ / 2 < t := lt_of_le_of_lt (le_max_right _ _) hle
          exact hiso₂ t (by rw [abs_pos]; linarith [hti.2])
            (by rw [abs_lt]; constructor <;> linarith [hti.2]) s (ha₂_sub ⟨hs.1.le, hs.2.le⟩) hts
      have hnonret : ∀ t > t₂, ∀ s ∈ Ico s₂ a₂, PF.ψ t z₀ ≠ seg s := by
        by_cases hb : s₁ ∈ Ioo (-a₂) a₂ ∧ s₂ ∈ Ioo (-a₂) a₂
        · exact (PF.consecutive_hit_nonreturn hper_any hz₀ he₁ ha₂
            (fun s hs => hID s (ha₂_sub ⟨hs.1.le, hs.2.le⟩))
            (fun s hs => hItr s (ha₂_sub ⟨hs.1.le, hs.2.le⟩))
            ht12 hb.1 hb.2 hγt₁ hγt₂ hcons).1 (lt_of_le_of_lt hs₂I.2 hs₁_gt)
        · -- Note `s₁ = a₂` or `s₂ = -a₂`: since `Icc (-a₂) a₂ ⊂ Ioo (-a) a`, pick `a₃` slightly above `a₂`
          have hex_a₃ : ∃ a₃ ∈ Ioo a₂ a, ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Ioo (-a₃) a₃, PF.ψ t z₀ ≠ seg s := by
            by_contra hno3; push Not at hno3
            let seq_a : ℕ → ℝ := fun n => a₂ + (a - a₂) / ((n : ℝ) + 2)
            have hsa : ∀ n, seq_a n ∈ Ioo a₂ a := fun n => by
              have haa : 0 < a - a₂ := by dsimp only [a₂]; linarith
              have hd : 0 < (a - a₂) / ((n : ℝ) + 2) := div_pos haa (by positivity)
              have hl : (a - a₂) / ((n : ℝ) + 2) < a - a₂ :=
                div_lt_self haa (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact ⟨by dsimp [seq_a]; linarith, by dsimp [seq_a]; linarith⟩
            choose tn htn sn hsn htsn using fun n => hno3 (seq_a n) (hsa n)
            obtain ⟨tLim, _, ψ1, hψ1m, hψ1t⟩ := isCompact_Icc.tendsto_subseq (x := tn)
              fun n => ⟨(htn n).1.le, (htn n).2.le⟩
            obtain ⟨sLim, _, ψ2, hψ2m, hψ2t⟩ := (isCompact_Icc (a := -a) (b := a)).tendsto_subseq
              (x := fun n => sn (ψ1 n))
              fun n => ⟨by linarith [(hsn (ψ1 n)).1, (hsa (ψ1 n)).2],
                by linarith [(hsn (ψ1 n)).2, (hsa (ψ1 n)).2]⟩
            have hseq_lim : Tendsto (fun n => seq_a (ψ1 (ψ2 n))) atTop (nhds a₂) := by
              have h0 : Tendsto (fun k : ℕ => a₂ + (a - a₂) / ((k : ℝ) + 2)) atTop (nhds (a₂ + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
              rw [add_zero] at h0
              exact h0.comp (hψ1m.comp hψ2m).tendsto_atTop
            have habs_t : Tendsto (fun n => |sn (ψ1 (ψ2 n))|) atTop (nhds |sLim|) :=
              (continuous_abs.continuousAt.tendsto.comp hψ2t).congr fun _ => rfl
            have hs_abs : |sLim| = a₂ := le_antisymm
              (le_of_tendsto_of_tendsto habs_t hseq_lim
                (Filter.Eventually.of_forall fun n => (abs_lt.mpr (hsn (ψ1 (ψ2 n)))).le))
              (ge_of_tendsto' habs_t fun n => by
                by_contra hlt'; push Not at hlt'
                exact hcons _ (htn (ψ1 (ψ2 n))) _ (abs_lt.mp hlt') (htsn (ψ1 (ψ2 n))))
            have heqLim : PF.ψ tLim z₀ = seg sLim := tendsto_nhds_unique
              (((hγc.tendsto tLim).comp (hψ1t.comp hψ2m.tendsto_atTop)).congr fun n => htsn (ψ1 (ψ2 n)))
              (((by fun_prop : Continuous seg).tendsto sLim).comp hψ2t)
            have hsLimA : sLim ∈ Ioo (-a) a := ha₂_sub (abs_le.mp hs_abs.le)
            obtain ⟨ηLim, hηLim, hisoLim⟩ := hiso z₀ hz₀ tLim sLim hsLimA heqLim
            have hev_t := (hψ1t.comp hψ2m.tendsto_atTop).eventually (Metric.ball_mem_nhds tLim hηLim)
            obtain ⟨n, hn⟩ := hev_t.exists
            set k := ψ1 (ψ2 n)
            have htk_ne : tn k ≠ tLim := by
              intro heq_t
              have hsk : sn k = sLim := seg_inj ((htsn k).symm.trans (heq_t ▸ heqLim))
              by_cases hle : tn k ≤ t₂'
              · have hm1 : tn k ∈ E₁ := ⟨⟨le_trans ht₁I.1 (htn k).1.le, hle⟩, sn k,
                  abs_le.mp (by rw [hsk, hs_abs]), htsn k⟩
                exact not_lt.mpr (le_csSup ⟨t₂', fun x hx => hx.1.2⟩ hm1) (htn k).1
              · push Not at hle
                have : t₂ - η₂ / 2 < tn k := lt_of_le_of_lt (le_max_right _ _) hle
                exact hiso₂ (tn k) (by rw [abs_pos]; linarith [(htn k).2])
                  (by rw [abs_lt]; constructor <;> linarith [(htn k).2])
                  (sn k) (hsk ▸ hsLimA) (htsn k)
            exact hisoLim (tn k) (abs_pos.mpr (sub_ne_zero.mpr htk_ne))
              (by simpa [Real.dist_eq] using hn) (sn k)
              ⟨by linarith [(hsn k).1, (hsa k).2], by linarith [(hsn k).2, (hsa k).2]⟩ (htsn k)
          obtain ⟨a₃, ha₃, hcons₃⟩ := hex_a₃
          have ha₃_pos : 0 < a₃ := lt_trans ha₂ ha₃.1
          have hsub3 : ∀ s ∈ Ioo (-a₃) a₃, s ∈ Ioo (-a) a :=
            fun s hs => ⟨by linarith [hs.1, ha₃.2], by linarith [hs.2, ha₃.2]⟩
          exact fun t ht' s hs => (PF.consecutive_hit_nonreturn hper_any hz₀ he₁ ha₃_pos
            (fun u hu => hID u (hsub3 u hu)) (fun u hu => hItr u (hsub3 u hu))
            ht12 ⟨by linarith [hs₁I.1, ha₃.1], by linarith [hs₁I.2, ha₃.1]⟩
            ⟨by linarith [hs₂I.1, ha₃.1], by linarith [hs₂I.2, hσ₁.2, ha₃.1]⟩
            hγt₁ hγt₂ hcons₃).1 (lt_of_le_of_lt hs₂I.2 hs₁_gt) t ht' s ⟨hs.1, lt_trans hs.2 ha₃.1⟩
      obtain ⟨τ₃, hτ₃, σ₃, hσ₃, hσ₃u, hψ₃⟩ := hit_near u₁ hu₁ h1Ω (le_max_left _ _) (t₂ + 1)
      have hσ₃_ge : s₂ ≤ σ₃ := by dsimp only [mid] at hs₂I; linarith [(abs_lt.mp hσ₃u).1, hs₂I.2]
      exact hnonret τ₃ (by linarith) σ₃ ⟨hσ₃_ge, hσ₃.2⟩ hψ₃
    obtain ⟨r, hr, hrhit⟩ := hhit 0 ⟨by linarith, by linarith⟩ (min (a₂ / 2) (1 / 3))
      (lt_min (half_pos ha₂) (by norm_num))
    rw [show p₀ + ((0 : ℝ) : ℂ) * e₁ = p₀ by simp] at hrhit
    have hev := hφt.eventually (Metric.ball_mem_nhds p₀ hr)
    obtain ⟨n₁, hn₁⟩ := hev.exists
    obtain ⟨n₂, hn₂, hn₂_ge⟩ := (hev.and (Filter.eventually_ge_atTop (n₁ + 2))).exists
    obtain ⟨_, δ₁, hδ₁, v₁, _, hv₁, hψv₁⟩ := hrhit _ hn₁
    obtain ⟨_, δ₂, hδ₂, v₂, _, hv₂, hψv₂⟩ := hrhit _ hn₂
    dsimp only [Function.comp_apply] at hψv₁ hψv₂
    rw [← PF.add δ₁ (φ n₁ : ℝ) w₀ (hKD hw₀.1)] at hψv₁
    rw [← PF.add δ₂ (φ n₂ : ℝ) w₀ (hKD hw₀.1)] at hψv₂
    have hv₁' : v₁ ∈ Ioo (-a₂) a₂ := abs_lt.mp (by
      simpa using lt_of_lt_of_le hv₁ (le_trans (min_le_left _ _) (half_le_self ha₂.le)))
    have hv₂' : v₂ ∈ Ioo (-a₂) a₂ := abs_lt.mp (by
      simpa using lt_of_lt_of_le hv₂ (le_trans (min_le_left _ _) (half_le_self ha₂.le)))
    have hv_eq : v₁ = v₂ := hΩ_I_sub v₁ hv₁' v₂ hv₂'
      (by change p₀ + (v₁ : ℂ) * e₁ ∈ Ω; rw [← hψv₁]; exact hΩ_inv w₀ hw₀ _)
      (by change p₀ + (v₂ : ℂ) * e₁ ∈ Ω; rw [← hψv₂]; exact hΩ_inv w₀ hw₀ _)
    have hlt_S : δ₁ + (φ n₁ : ℝ) < δ₂ + (φ n₂ : ℝ) := by
      have hfn : φ n₁ + 2 ≤ φ n₂ := by
        have := hφm.id_le
        have h1 : φ n₁ < φ (n₁ + 1) := hφm (Nat.lt_succ_self n₁)
        have h2 : φ (n₁ + 1) < φ (n₁ + 2) := hφm (Nat.lt_succ_self (n₁ + 1))
        have h3 : φ (n₁ + 2) ≤ φ n₂ := hφm.monotone hn₂_ge
        omega
      have hfnr : (φ n₁ : ℝ) + 2 ≤ (φ n₂ : ℝ) := by exact_mod_cast hfn
      have hd1 : |δ₁| < 1 / 3 := lt_of_lt_of_le (abs_lt.mpr hδ₁) (min_le_right _ _)
      have hd2 : |δ₂| < 1 / 3 := lt_of_lt_of_le (abs_lt.mpr hδ₂) (min_le_right _ _)
      rw [abs_lt] at hd1 hd2; linarith
    have heq_ψ : PF.ψ (δ₁ + (φ n₁ : ℝ)) w₀ = PF.ψ (δ₂ + (φ n₂ : ℝ)) w₀ := by
      rw [hψv₁, hψv₂, hv_eq]
    exact hlt_S.ne (PF.orbit_inj hper_any (hKD hw₀.1) heq_ψ)

/-! #### Winding number of a `1`-periodic `C^1` embedded closed transversal and annulus return -/

/-- A `1`-periodic `C^1` simple closed curve `Γ : R -> C`. -/
structure SimpleClosedC1 (Γ : ℝ → ℂ) : Prop where
  periodic : ∀ s : ℝ, Γ (s + 1) = Γ s
  deriv_cont : Continuous (deriv Γ)
  hasDeriv : ∀ s : ℝ, HasDerivAt Γ (deriv Γ s) s
  deriv_ne : ∀ s : ℝ, deriv Γ s ≠ 0
  inj_mod1 : ∀ s₁ s₂ : ℝ, Γ s₁ = Γ s₂ → ∃ k : ℤ, s₁ - s₂ = (k : ℝ)

lemma SimpleClosedC1.continuous {Γ : ℝ → ℂ} (h : SimpleClosedC1 Γ) : Continuous Γ :=
  continuous_iff_continuousAt.mpr fun s => (h.hasDeriv s).continuousAt

lemma SimpleClosedC1.periodic_int {Γ : ℝ → ℂ} (h : SimpleClosedC1 Γ) (k : ℤ) (s : ℝ) :
    Γ (s + (k : ℝ)) = Γ s := by
  have hp : ∀ n : ℕ, ∀ u : ℝ, Γ (u + (n : ℝ)) = Γ u := fun n => by
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u; rw [Nat.cast_succ, show u + ((n : ℝ) + 1) = (u + (n : ℝ)) + 1 by ring, h.periodic, ih]
  cases k with
  | ofNat n => simpa using hp n s
  | negSucc n =>
    have h1 := hp (n + 1) (s + (Int.negSucc n : ℝ))
    rw [show s + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s by
      rw [Int.cast_negSucc]; push_cast; ring] at h1
    exact h1.symm

lemma SimpleClosedC1.range_eq_Icc {Γ : ℝ → ℂ} (h : SimpleClosedC1 Γ) :
    range Γ = Γ '' Icc 0 1 := by
  ext z; constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s - (⌊s⌋ : ℝ), ⟨sub_nonneg.mpr (Int.floor_le s),
      by linarith [Int.lt_floor_add_one s]⟩, ?_⟩
    rw [sub_eq_add_neg]; simpa using h.periodic_int (-⌊s⌋) s
  · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩

lemma SimpleClosedC1.isCompact_range {Γ : ℝ → ℂ} (h : SimpleClosedC1 Γ) :
    IsCompact (range Γ) := by
  rw [h.range_eq_Icc]; exact isCompact_Icc.image h.continuous

lemma SimpleClosedC1.isClosed_range {Γ : ℝ → ℂ} (h : SimpleClosedC1 Γ) :
    IsClosed (range Γ) := h.isCompact_range.isClosed

/-- Winding number of a `1`-periodic `C^1` closed curve `Γ` around `z ∈ C`. -/
noncomputable def curveWind (Γ : ℝ → ℂ) (z : ℂ) : ℝ :=
  (∫ s in (0 : ℝ)..1, deriv Γ s / (Γ s - z)).im / (2 * Real.pi)

lemma curveWind_shift {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ) (a : ℝ) (z : ℂ) :
    curveWind Γ z = (∫ s in a..(a + 1), deriv Γ s / (Γ s - z)).im / (2 * Real.pi) := by
  have hper : Function.Periodic (fun s : ℝ => deriv Γ s / (Γ s - z)) 1 := fun s => by
    have hd : deriv Γ (s + 1) = deriv Γ s := by
      have h1 : HasDerivAt (fun u => Γ (u + 1)) (deriv Γ (s + 1)) s :=
        hasDerivAt_comp_add_r (hΓ.hasDeriv (s + 1))
      have he : (fun u => Γ (u + 1)) = Γ := funext hΓ.periodic
      rw [he] at h1
      exact h1.unique (hΓ.hasDeriv s)
    simp only [hd, hΓ.periodic]
  have heq := hper.intervalIntegral_add_eq a 0
  simp only [zero_add] at heq
  dsimp [curveWind]; rw [heq]

lemma curveWind_int {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ) {z : ℂ} (hz : z ∉ range Γ) :
    ∃ n : ℤ, curveWind Γ z = (n : ℝ) := by
  have he := exp_logDeriv_arc zero_le_one (fun s _ => hΓ.hasDeriv s)
    hΓ.deriv_cont.continuousOn (fun s _ h => hz ⟨s, h⟩)
  have h1 : Γ 1 = Γ 0 := by simpa using hΓ.periodic 0
  rw [h1, div_self (sub_ne_zero.mpr fun h => hz ⟨0, h⟩)] at he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  rw [show ((n : ℂ) * (2 * ↑π * I)).im = (n : ℝ) * (2 * Real.pi) by simp] at him
  dsimp [curveWind]; rw [him, mul_div_cancel_right₀ _ (by positivity)]

lemma continuousOn_curveWind {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ) :
    ContinuousOn (curveWind Γ) (range Γ)ᶜ := fun z hz => by
  have hc := continuousAt_logDeriv_arc zero_le_one hΓ.continuous.continuousOn
    hΓ.deriv_cont.continuousOn (fun h => hz (by rwa [hΓ.range_eq_Icc]))
  exact ((Complex.imCLM.continuous.continuousAt.comp hc).div_const _).continuousWithinAt

lemma curveWind_const_on {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ) {S : Set ℂ}
    (hS : IsPreconnected S) (hsub : S ⊆ (range Γ)ᶜ) :
    ∀ z₁ ∈ S, ∀ z₂ ∈ S, curveWind Γ z₁ = curveWind Γ z₂ :=
  intValued_const_on_preconnected hS (continuousOn_curveWind hΓ |>.mono hsub)
    fun _ hz => curveWind_int hΓ (hsub hz)

/-- `curveWind Γ z = 0` whenever `‖z‖` exceeds `sup ‖Γ‖`. -/
lemma curveWind_eq_zero_of_large {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ) :
    ∃ R : ℝ, 0 < R ∧ (∀ s : ℝ, ‖Γ s‖ < R) ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      z ∉ range Γ ∧ curveWind Γ z = 0 := by
  obtain ⟨w₀, hw₀, hmax⟩ := hΓ.isCompact_range.exists_isMaxOn ⟨Γ 0, 0, rfl⟩
    continuous_norm.continuousOn
  let R : ℝ := ‖w₀‖ + 1
  have hR : 0 < R := by linarith [norm_nonneg w₀]
  have hlt : ∀ s : ℝ, ‖Γ s‖ < R := fun s =>
    lt_of_le_of_lt (show ‖Γ s‖ ≤ ‖w₀‖ from hmax ⟨s, rfl⟩) (by dsimp [R]; linarith)
  have hfree : ∀ z : ℂ, R ≤ ‖z‖ → z ∉ range Γ := by
    rintro z hz ⟨s, rfl⟩; linarith [hlt s]
  have hz0 : curveWind Γ (-(R : ℂ)) = 0 := by
    have him := im_logDeriv_slitPlane zero_le_one (w₀ := 1) one_ne_zero
      (fun s _ => hΓ.hasDeriv s) hΓ.deriv_cont.continuousOn fun s _ => by
        rw [div_one]; refine Or.inl ?_
        have : -‖Γ s‖ ≤ (Γ s).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
        have hgs : ‖Γ s‖ < ‖w₀‖ + 1 := hlt s
        rw [sub_neg_eq_add, add_re, ofReal_re]; change 0 < (Γ s).re + (‖w₀‖ + 1); linarith
    have h1 : Γ 1 = Γ 0 := by simpa using hΓ.periodic 0
    dsimp [curveWind]; rw [him, h1, sub_self, zero_div]
  refine ⟨R, hR, hlt, fun z hz => ⟨hfree z hz, ?_⟩⟩
  let Out : Set ℂ := {w : ℂ | R ≤ ‖w‖}
  have hconn : IsPreconnected Out := by
    refine (IsPathConnected.isConnected ⟨-(R : ℂ), by simp [Out, abs_of_pos hR], ?_⟩).isPreconnected
    intro w hw
    have hwn : R ≤ ‖w‖ := hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let p : ℝ → ℂ := fun t =>
      (((1 - t) * R + t * ‖w‖ : ℝ) : ℂ) * exp ((((1 - t) * Real.pi + t * Complex.arg w : ℝ) : ℂ) * I)
    refine ⟨{ toFun := fun t : Icc (0 : ℝ) 1 => p t.1
              continuous_toFun := by dsimp [p]; fun_prop
              source' := by simp [p, exp_pi_mul_I]
              target' := by simp [p, Complex.norm_mul_exp_arg_mul_I] }, fun t => ?_⟩
    change R ≤ ‖p t.1‖
    dsimp only [p]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [t.2.1, t.2.2, hR, hwn])]
    nlinarith [t.2.1, t.2.2, hwn]
  rw [← hz0]
  exact curveWind_const_on hΓ hconn (fun w hw => hfree w hw) z hz (-(R : ℂ))
    (by simp [Out, abs_of_pos hR])

/-- Winding number jump `+1` along every orbit crossing a `1`-periodic `C^1` simple closed
transversal `Γ` with `det2 (deriv Γ s) (PF.V (Γ s)) > 0`, and global constancy of the incoming
winding number `k₀ : Z` along `Γ`. -/
lemma PlanarFlow.curveWind_transversal_jump_pt (PF : PlanarFlow) {Γ : ℝ → ℂ}
    (hΓ : SimpleClosedC1 Γ) (hΓD : ∀ s : ℝ, Γ s ∈ PF.D)
    (htr : ∀ s : ℝ, 0 < det2 (deriv Γ s) (PF.V (Γ s))) (s₀ : ℝ) :
    ∃ (k : ℤ) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      PF.ψ δ (Γ s₀) ∉ range Γ ∧
      PF.ψ (-δ) (Γ s₀) ∉ range Γ ∧
      curveWind Γ (PF.ψ (-δ) (Γ s₀)) = (k : ℝ) ∧
      curveWind Γ (PF.ψ δ (Γ s₀)) = (k : ℝ) + 1 := by
    let d₀ : ℝ := ‖deriv Γ s₀‖
    have hd₀ : 0 < d₀ := norm_pos_iff.mpr (hΓ.deriv_ne s₀)
    let e : ℂ := deriv Γ s₀ / (d₀ : ℂ)
    have he : ‖e‖ = 1 := by simp [e, d₀, div_self hd₀.ne']
    have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
    let v : ℂ := PF.V (Γ s₀) / e
    have hvb : 0 < v.im := by
      rw [det2_div_im he]
      have : det2 (deriv Γ s₀) (PF.V (Γ s₀)) = d₀ * det2 e (PF.V (Γ s₀)) := by
        have hde : deriv Γ s₀ = (d₀ : ℂ) * e := by
          dsimp [e]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd₀.ne')]
        rw [hde]; simp [det2_eq]; ring
      nlinarith [htr s₀]
    let κ : ℝ := min (1 / 4) (v.im / (8 * (|v.re| + 1)))
    have hκ : 0 < κ := lt_min (by norm_num) (div_pos hvb (by positivity))
    let coord : ℝ → ℂ := fun s => (Γ s - Γ s₀) / e
    have hcd : HasDerivAt coord (d₀ : ℂ) s₀ := by
      have h1 := ((hΓ.hasDeriv s₀).sub_const (Γ s₀)).div_const e
      refine h1.congr_deriv ?_
      dsimp [e]; have hc : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₀.ne'
      field_simp [hc, hΓ.deriv_ne s₀]
    have hcd_eps : 0 < min (d₀ / 2) (κ * (d₀ / 2)) := lt_min (half_pos hd₀) (by positivity)
    obtain ⟨η₁, hη₁, hsl_c⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hcd) _ hcd_eps
    let η : ℝ := min (1 / 4) (η₁ / 2)
    have hη : 0 < η := lt_min (by norm_num) (half_pos hη₁)
    have hcoord_bd : ∀ s ∈ Icc (s₀ - η) (s₀ + η),
        (d₀ / 2) * |s - s₀| ≤ |(coord s).re| ∧
        |(coord s).im| ≤ κ * |(coord s).re| ∧
        (s < s₀ → (coord s).re < 0) ∧ (s₀ < s → 0 < (coord s).re) := fun s hs => by
      by_cases hse : s = s₀
      · subst hse; simp [coord]
      · have hh : |s - s₀| < η₁ := by
          have : |s - s₀| ≤ η := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact lt_of_le_of_lt this (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁))
        have h1 := hsl_c (mem_singleton_iff.not.mpr (sub_ne_zero.mpr hse))
          (by rwa [Real.dist_eq, sub_zero])
        rw [dist_eq_norm] at h1
        have hcs0 : coord s₀ = 0 := by simp [coord]
        rw [hcs0, sub_zero, show s₀ + (s - s₀) = s by ring] at h1
        have hre1 : |(s - s₀)⁻¹ * (coord s).re - d₀| < d₀ / 2 :=
          lt_of_le_of_lt (by simpa only [sub_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using Complex.abs_re_le_norm ((s - s₀)⁻¹ • coord s - (d₀ : ℂ)))
            (lt_of_lt_of_le h1 (min_le_left _ _))
        have him1 : |(s - s₀)⁻¹ * (coord s).im| < κ * (d₀ / 2) :=
          lt_of_le_of_lt (by simpa only [sub_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero] using Complex.abs_im_le_norm ((s - s₀)⁻¹ • coord s - (d₀ : ℂ)))
            (lt_of_lt_of_le h1 (min_le_right _ _))
        have hpos_q : d₀ / 2 < (coord s).re / (s - s₀) := by
          have h0 := (abs_lt.mp hre1).1; rw [inv_mul_eq_div] at h0; linarith
        have habs_pos : 0 < |s - s₀| := abs_pos.mpr (sub_ne_zero.mpr hse)
        have hre_lb : (d₀ / 2) * |s - s₀| ≤ |(coord s).re| := by
          have : d₀ / 2 < |(coord s).re| / |s - s₀| := by
            rw [← abs_div]; exact lt_of_lt_of_le hpos_q (le_abs_self _)
          exact ((lt_div_iff₀ habs_pos).mp this).le
        have him_ub : |(coord s).im| ≤ κ * (d₀ / 2) * |s - s₀| := by
          rw [abs_mul, abs_inv, inv_mul_eq_div, div_lt_iff₀ habs_pos] at him1
          exact him1.le
        refine ⟨hre_lb, le_trans him_ub (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hre_lb hκ.le),
          fun hlt => ?_, fun hgt => ?_⟩
        · by_contra hnn; push Not at hnn
          have : (coord s).re / (s - s₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnn (by linarith)
          linarith
        · have := (lt_div_iff₀ (sub_pos.mpr hgt)).mp (lt_trans (half_pos hd₀) hpos_q); linarith
    have hfar_le : s₀ + η ≤ s₀ - η + 1 := by
      have : η ≤ 1 / 4 := min_le_left _ _; linarith
    have hfar_not : Γ s₀ ∉ Γ '' Icc (s₀ + η) (s₀ - η + 1) := by
      rintro ⟨s, hs, heq⟩
      obtain ⟨k, hk⟩ := hΓ.inj_mod1 s s₀ heq
      have h1 : η ≤ (k : ℝ) := by linarith [hs.1]
      have h2 : (k : ℝ) ≤ 1 - η := by linarith [hs.2]
      have hkpos : (0 : ℤ) < k := by
        have : (0 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      have hklt : k < 1 := by
        have : (k : ℝ) < (1 : ℝ) := by linarith
        exact_mod_cast this
      omega
    obtain ⟨rfar, hrfar, hrfard⟩ := Metric.isOpen_iff.mp
      (isCompact_Icc.image hΓ.continuous).isClosed.isOpen_compl (Γ s₀) hfar_not
    have hcfar := continuousAt_logDeriv_arc hfar_le hΓ.continuous.continuousOn
      hΓ.deriv_cont.continuousOn hfar_not
    obtain ⟨rfar2, hrfar2, hcfar'⟩ := Metric.continuousAt_iff.mp hcfar (Real.pi / 6) (by positivity)
    let orb : ℝ → ℂ := fun t => (PF.ψ t (Γ s₀) - Γ s₀) / e
    have horb0 : orb 0 = 0 := by simp [orb, PF.zero _ (hΓD s₀)]
    have horbd : HasDerivAt orb v 0 := by
      have h1 := ((PF.hasDeriv 0 (Γ s₀) (hΓD s₀)).sub_const (Γ s₀)).div_const e
      simpa [orb, v, PF.zero _ (hΓD s₀)] using h1
    obtain ⟨δ₁, hδ₁, hsl_o⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp horbd) (min (v.im / 4) 1)
      (lt_min (by positivity) one_pos)
    obtain ⟨δ₂, hδ₂, hco2⟩ := Metric.continuousAt_iff.mp
      (PF.hasDeriv 0 (Γ s₀) (hΓD s₀)).continuousAt
      (min rfar (min rfar2 (d₀ * η / 16)))
      (lt_min hrfar (lt_min hrfar2 (by positivity)))
    let δ₀ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((d₀ * η / 16) / (‖v‖ + 2))
    have hδ₀ : 0 < δ₀ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
      (div_pos (by positivity) (by positivity))
    have hgood : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        PF.ψ δ (Γ s₀) ∉ range Γ ∧ PF.ψ (-δ) (Γ s₀) ∉ range Γ ∧
        curveWind Γ (PF.ψ δ (Γ s₀)) = curveWind Γ (PF.ψ (-δ) (Γ s₀)) + 1 := by
      intro δ hδ
      have hδ1 : δ < δ₁ := lt_of_lt_of_le hδ.2
        (le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (half_le_self hδ₁.le))
      have hδ2 : δ < δ₂ := lt_of_lt_of_le hδ.2
        (le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (half_le_self hδ₂.le))
      have hδ3 : δ * (‖v‖ + 2) < d₀ * η / 16 :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hδ.2 (min_le_right _ _))
      set zp := PF.ψ δ (Γ s₀)
      set zm := PF.ψ (-δ) (Γ s₀)
      have hop : ‖δ⁻¹ • orb δ - v‖ < min (v.im / 4) 1 := by
        simpa [horb0, dist_eq_norm] using hsl_o (mem_singleton_iff.not.mpr hδ.1.ne')
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ1)
      have hom : ‖(-δ)⁻¹ • orb (-δ) - v‖ < min (v.im / 4) 1 := by
        simpa [horb0, dist_eq_norm] using hsl_o (mem_singleton_iff.not.mpr (neg_ne_zero.mpr hδ.1.ne'))
          (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ.1]; exact hδ1)
      have hop_im : (3 / 4) * v.im * δ < (orb δ).im := by
        have h1 : |δ⁻¹ * (orb δ).im - v.im| < v.im / 4 :=
          lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (δ⁻¹ • orb δ - v))
            (lt_of_lt_of_le hop (min_le_left _ _))
        have : (3 / 4) * v.im < (orb δ).im / δ := by
          have h0 := (abs_lt.mp h1).1; rw [inv_mul_eq_div] at h0; linarith
        exact (lt_div_iff₀ hδ.1).mp this
      have hom_im : (orb (-δ)).im < -((3 / 4) * v.im * δ) := by
        have h1 : |(-δ)⁻¹ * (orb (-δ)).im - v.im| < v.im / 4 :=
          lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm ((-δ)⁻¹ • orb (-δ) - v))
            (lt_of_lt_of_le hom (min_le_left _ _))
        have hq : (3 / 4) * v.im < -(orb (-δ)).im / δ := by
          have : (-δ)⁻¹ * (orb (-δ)).im = -(orb (-δ)).im / δ := by rw [inv_neg, neg_mul, neg_div, div_eq_inv_mul]
          linarith [(abs_lt.mp h1).1]
        linarith [(lt_div_iff₀ hδ.1).mp hq]
      have hop_re : |(orb δ).re| < (|v.re| + 1) * δ := by
        have h1 : |δ⁻¹ * (orb δ).re - v.re| < 1 :=
          lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (δ⁻¹ • orb δ - v))
            (lt_of_lt_of_le hop (min_le_right _ _))
        have : |(orb δ).re| / δ < |v.re| + 1 := by
          have ha : |δ⁻¹ * (orb δ).re| < |v.re| + 1 := by
            have := abs_lt.mp h1; have := neg_abs_le v.re; have := le_abs_self v.re
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          rwa [abs_mul, abs_inv, abs_of_pos hδ.1, inv_mul_eq_div] at ha
        exact (div_lt_iff₀ hδ.1).mp this
      have hom_re : |(orb (-δ)).re| < (|v.re| + 1) * δ := by
        have h1 : |(-δ)⁻¹ * (orb (-δ)).re - v.re| < 1 :=
          lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm ((-δ)⁻¹ • orb (-δ) - v))
            (lt_of_lt_of_le hom (min_le_right _ _))
        have : |(orb (-δ)).re| / δ < |v.re| + 1 := by
          have ha : |(-δ)⁻¹ * (orb (-δ)).re| < |v.re| + 1 := by
            have := abs_lt.mp h1; have := neg_abs_le v.re; have := le_abs_self v.re
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          rwa [abs_mul, abs_inv, abs_neg, abs_of_pos hδ.1, inv_mul_eq_div] at ha
        exact (div_lt_iff₀ hδ.1).mp this
      have hslit_p : ∀ s ∈ Icc (s₀ - η) (s₀ + η), (Γ s - zp) / (-I * e) ∈ Complex.slitPlane := by
        intro s hs
        have hrel : (Γ s - zp) / (-I * e) =
            (((orb δ).im - (coord s).im : ℝ) : ℂ) + (((coord s).re - (orb δ).re : ℝ) : ℂ) * I := by
          have : (Γ s - zp) / e = coord s - orb δ := by dsimp [coord, orb, zp]; field_simp [he_ne]; ring
          have h2 : (Γ s - zp) / (-I * e) = ((Γ s - zp) / e) * I := by
            rw [mul_comm (-I) e, ← div_div, div_eq_mul_inv, show (-I : ℂ)⁻¹ = I by simp]
          rw [h2, this]; apply Complex.ext <;> simp
        rw [hrel]
        by_cases him0 : (coord s).re - (orb δ).re = 0
        · left; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          have hxr : |(coord s).re| = |(orb δ).re| := by rw [sub_eq_zero.mp him0]
          have hyb : |(coord s).im| ≤ (v.im / 8) * δ := by
            calc |(coord s).im| ≤ κ * |(coord s).re| := (hcoord_bd s hs).2.1
              _ = κ * |(orb δ).re| := by rw [hxr]
              _ ≤ (v.im / (8 * (|v.re| + 1))) * ((|v.re| + 1) * δ) :=
                  mul_le_mul (min_le_right _ _) hop_re.le (abs_nonneg _) (by positivity)
              _ = (v.im / 8) * δ := by field_simp
          have h1 := (abs_le.mp hyb).2; linarith [hop_im, mul_pos hvb hδ.1]
        · right; simpa using him0
      have hslit_m : ∀ s ∈ Icc (s₀ - η) (s₀ + η), (Γ s - zm) / (I * e) ∈ Complex.slitPlane := by
        intro s hs
        have hrel : (Γ s - zm) / (I * e) =
            (((-(orb (-δ)).im + (coord s).im : ℝ) : ℂ) - (((coord s).re - (orb (-δ)).re : ℝ) : ℂ) * I) := by
          have : (Γ s - zm) / e = coord s - orb (-δ) := by dsimp [coord, orb, zm]; field_simp [he_ne]; ring
          have h2 : (Γ s - zm) / (I * e) = ((Γ s - zm) / e) * (-I) := by
            rw [mul_comm I e, ← div_div, div_eq_mul_inv, Complex.inv_I]
          rw [h2, this]; apply Complex.ext <;> simp; ring
        rw [hrel]
        by_cases him0 : (coord s).re - (orb (-δ)).re = 0
        · left; simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, sub_zero]
          have hxr : |(coord s).re| = |(orb (-δ)).re| := by rw [sub_eq_zero.mp him0]
          have hyb : |(coord s).im| ≤ (v.im / 8) * δ := by
            calc |(coord s).im| ≤ κ * |(coord s).re| := (hcoord_bd s hs).2.1
              _ = κ * |(orb (-δ)).re| := by rw [hxr]
              _ ≤ (v.im / (8 * (|v.re| + 1))) * ((|v.re| + 1) * δ) :=
                  mul_le_mul (min_le_right _ _) hom_re.le (abs_nonneg _) (by positivity)
              _ = (v.im / 8) * δ := by field_simp
          have h1 := (abs_le.mp hyb).1; linarith [hom_im, mul_pos hvb hδ.1]
        · right; simpa using neg_ne_zero.mpr him0
      have hdp_far : dist zp (Γ s₀) < min rfar (min rfar2 (d₀ * η / 16)) := by
        simpa [zp, PF.zero _ (hΓD s₀)] using hco2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ2)
      have hdm_far : dist zm (Γ s₀) < min rfar (min rfar2 (d₀ * η / 16)) := by
        simpa [zm, PF.zero _ (hΓD s₀)] using hco2 (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ.1]; exact hδ2)
      have hnot_range : ∀ z : ℂ, dist z (Γ s₀) < rfar →
          (∀ s ∈ Icc (s₀ - η) (s₀ + η), Γ s ≠ z) → z ∉ range Γ := by
        rintro z hdz hnear ⟨s, rfl⟩
        let k : ℤ := ⌊s - (s₀ - η)⌋
        let s' : ℝ := s - (k : ℝ)
        have hΓeq : Γ s' = Γ s := by simpa [s', sub_eq_add_neg] using hΓ.periodic_int (-k) s
        have hs'1 : s₀ - η ≤ s' := by dsimp [s', k]; linarith [Int.floor_le (s - (s₀ - η))]
        have hs'2 : s' ≤ s₀ - η + 1 := by dsimp [s', k]; linarith [Int.lt_floor_add_one (s - (s₀ - η))]
        by_cases hmid : s' ≤ s₀ + η
        · exact hnear s' ⟨hs'1, hmid⟩ hΓeq
        · exact hrfard hdz ⟨s', ⟨by linarith, hs'2⟩, hΓeq⟩
      have hzp_out : zp ∉ range Γ := hnot_range zp (lt_of_lt_of_le hdp_far (min_le_left _ _))
        fun s hs h => Complex.slitPlane_ne_zero (hslit_p s hs) (by simp [h])
      have hzm_out : zm ∉ range Γ := hnot_range zm (lt_of_lt_of_le hdm_far (min_le_left _ _))
        fun s hs h => Complex.slitPlane_ne_zero (hslit_m s hs) (by simp [h])
      refine ⟨hzp_out, hzm_out, ?_⟩
      have hsplit : ∀ z ∉ range Γ,
          curveWind Γ z * (2 * Real.pi) =
            (∫ s in (s₀ - η)..(s₀ + η), deriv Γ s / (Γ s - z)).im +
            (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - z)).im := fun z hz => by
        rw [curveWind_shift hΓ (s₀ - η) z, div_mul_cancel₀ _ (by positivity)]
        have hcont : Continuous (fun s => deriv Γ s / (Γ s - z)) :=
          hΓ.deriv_cont.div (hΓ.continuous.sub continuous_const)
            fun s => sub_ne_zero.mpr fun h => hz ⟨s, h⟩
        rw [← add_im, intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have hnear_p := im_logDeriv_slitPlane (by linarith : s₀ - η ≤ s₀ + η)
        (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) he_ne)
        (fun s _ => hΓ.hasDeriv s) hΓ.deriv_cont.continuousOn hslit_p
      have hnear_m := im_logDeriv_slitPlane (by linarith : s₀ - η ≤ s₀ + η)
        (mul_ne_zero Complex.I_ne_zero he_ne)
        (fun s _ => hΓ.hasDeriv s) hΓ.deriv_cont.continuousOn hslit_m
      have horb_n : ∀ z : ℂ, dist z (Γ s₀) < d₀ * η / 16 →
          ‖(z - Γ s₀) / e‖ < d₀ * η / 16 := fun z hz => by
        rw [norm_div, he, div_one, ← dist_eq_norm]; exact hz
      have hnp_o : ‖orb δ‖ < d₀ * η / 16 :=
        horb_n zp (lt_of_lt_of_le hdp_far (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hnm_o : ‖orb (-δ)‖ < d₀ * η / 16 :=
        horb_n zm (lt_of_lt_of_le hdm_far (le_trans (min_le_right _ _) (min_le_right _ _)))
      have _ := hδ3
      have hend_pos : ∀ o : ℂ, ‖o‖ < d₀ * η / 16 →
          0 < (coord (s₀ + η)).re - o.re ∧
          |o.im - (coord (s₀ + η)).im| ≤ ((coord (s₀ + η)).re - o.re) / 2 := fun o ho => by
        obtain ⟨hlb, hub, _, hpos⟩ := hcoord_bd (s₀ + η) ⟨by linarith, le_rfl⟩
        simp only [add_sub_cancel_left, abs_of_pos hη, abs_of_pos (hpos (by linarith))] at hlb hub
        have hore : |o.re| < d₀ * η / 16 := lt_of_le_of_lt (Complex.abs_re_le_norm o) ho
        have hoim : |o.im| < d₀ * η / 16 := lt_of_le_of_lt (Complex.abs_im_le_norm o) ho
        have hub' : |(coord (s₀ + η)).im| ≤ (1 / 4) * (coord (s₀ + η)).re :=
          le_trans hub (mul_le_mul_of_nonneg_right (min_le_left _ _) (hpos (by linarith)).le)
        have hlb' : d₀ * η / 2 ≤ (coord (s₀ + η)).re := by linarith [hlb]
        have h1o : o.re < d₀ * η / 16 := (abs_lt.mp hore).2
        refine ⟨by linarith [mul_pos hd₀ hη], ?_⟩
        calc |o.im - (coord (s₀ + η)).im| ≤ |o.im| + |(coord (s₀ + η)).im| := by
              simpa only [Real.norm_eq_abs] using norm_sub_le o.im (coord (s₀ + η)).im
          _ ≤ ((coord (s₀ + η)).re - o.re) / 2 := by
            linarith [hoim, hub', hlb', h1o, mul_pos hd₀ hη]
      have hend_neg : ∀ o : ℂ, ‖o‖ < d₀ * η / 16 →
          0 < -((coord (s₀ - η)).re - o.re) ∧
          |o.im - (coord (s₀ - η)).im| ≤ (-((coord (s₀ - η)).re - o.re)) / 2 := fun o ho => by
        obtain ⟨hlb, hub, hneg, _⟩ := hcoord_bd (s₀ - η) ⟨le_rfl, by linarith⟩
        have hxn : (coord (s₀ - η)).re < 0 := hneg (by linarith)
        have hsub_e : |s₀ - η - s₀| = η := by rw [show s₀ - η - s₀ = -η by ring, abs_neg, abs_of_pos hη]
        rw [hsub_e, abs_of_neg hxn] at hlb; rw [abs_of_neg hxn] at hub
        have hore : |o.re| < d₀ * η / 16 := lt_of_le_of_lt (Complex.abs_re_le_norm o) ho
        have hoim : |o.im| < d₀ * η / 16 := lt_of_le_of_lt (Complex.abs_im_le_norm o) ho
        have hub' : |(coord (s₀ - η)).im| ≤ (1 / 4) * (-(coord (s₀ - η)).re) :=
          le_trans hub (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
        refine ⟨by linarith [(abs_lt.mp hore).1], ?_⟩
        have h1o : -(d₀ * η / 16) < o.re := (abs_lt.mp hore).1
        calc |o.im - (coord (s₀ - η)).im| ≤ |o.im| + |(coord (s₀ - η)).im| := by
              simpa only [Real.norm_eq_abs] using norm_sub_le o.im (coord (s₀ - η)).im
          _ ≤ (-((coord (s₀ - η)).re - o.re)) / 2 := by linarith [hoim, hub', hlb, h1o]
      have harg_pp : |Complex.arg ((Γ (s₀ + η) - zp) / (-I * e)) - Real.pi / 2| < Real.pi / 3 := by
        obtain ⟨h1, h2⟩ := hend_pos (orb δ) hnp_o
        convert arg_pos_im_close h1 h2 using 3
        have : (Γ (s₀ + η) - zp) / (-I * e) = (coord (s₀ + η) - orb δ) * I := by
          dsimp [coord, orb, zp]
          rw [mul_comm (-I) e, ← div_div, div_eq_mul_inv, show (-I : ℂ)⁻¹ = I by simp]; field_simp [he_ne]; ring
        rw [this]; apply congrArg Complex.arg; apply Complex.ext <;> simp
      have harg_pm : |Complex.arg ((Γ (s₀ - η) - zp) / (-I * e)) + Real.pi / 2| < Real.pi / 3 := by
        obtain ⟨h1, h2⟩ := hend_neg (orb δ) hnp_o
        convert arg_neg_im_close h1 h2 using 3
        have : (Γ (s₀ - η) - zp) / (-I * e) = (coord (s₀ - η) - orb δ) * I := by
          dsimp [coord, orb, zp]
          rw [mul_comm (-I) e, ← div_div, div_eq_mul_inv, show (-I : ℂ)⁻¹ = I by simp]; field_simp [he_ne]; ring
        rw [this]; apply congrArg Complex.arg; apply Complex.ext <;> simp
      have harg_mp : |Complex.arg ((Γ (s₀ + η) - zm) / (I * e)) + Real.pi / 2| < Real.pi / 3 := by
        obtain ⟨h1, h2⟩ := hend_pos (orb (-δ)) hnm_o
        have h2' : |-(orb (-δ)).im + (coord (s₀ + η)).im| ≤ ((coord (s₀ + η)).re - (orb (-δ)).re) / 2 := by
          rw [show -(orb (-δ)).im + (coord (s₀ + η)).im = -((orb (-δ)).im - (coord (s₀ + η)).im) by ring, abs_neg]
          exact h2
        convert arg_neg_im_close h1 h2' using 3
        have : (Γ (s₀ + η) - zm) / (I * e) = (coord (s₀ + η) - orb (-δ)) * (-I) := by
          dsimp [coord, orb, zm]
          rw [mul_comm I e, ← div_div, div_eq_mul_inv, Complex.inv_I]; field_simp [he_ne]; ring
        rw [this]; apply congrArg Complex.arg; apply Complex.ext <;> simp; ring
      have harg_mm : |Complex.arg ((Γ (s₀ - η) - zm) / (I * e)) - Real.pi / 2| < Real.pi / 3 := by
        obtain ⟨h1, h2⟩ := hend_neg (orb (-δ)) hnm_o
        have h2' : |-(orb (-δ)).im + (coord (s₀ - η)).im| ≤ (-((coord (s₀ - η)).re - (orb (-δ)).re)) / 2 := by
          rw [show -(orb (-δ)).im + (coord (s₀ - η)).im = -((orb (-δ)).im - (coord (s₀ - η)).im) by ring, abs_neg]
          exact h2
        convert arg_pos_im_close h1 h2' using 3
        have : (Γ (s₀ - η) - zm) / (I * e) = (coord (s₀ - η) - orb (-δ)) * (-I) := by
          dsimp [coord, orb, zm]
          rw [mul_comm I e, ← div_div, div_eq_mul_inv, Complex.inv_I]; field_simp [he_ne]; ring
        rw [this]; apply congrArg Complex.arg; apply Complex.ext <;> simp; ring
      have hfar_diff : |(∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zp)).im -
          (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zm)).im| < Real.pi / 3 := by
        have h1 : ‖(∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zp)) -
            (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - Γ s₀))‖ < Real.pi / 6 := by
          simpa [dist_eq_norm] using hcfar' (lt_of_lt_of_le hdp_far (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h2 : ‖(∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zm)) -
            (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - Γ s₀))‖ < Real.pi / 6 := by
          simpa [dist_eq_norm] using hcfar' (lt_of_lt_of_le hdm_far (le_trans (min_le_right _ _) (min_le_left _ _)))
        rw [← sub_im]
        refine lt_of_le_of_lt (Complex.abs_im_le_norm _) ?_
        have h2' : ‖(∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - Γ s₀)) -
            (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zm))‖ < Real.pi / 6 := by
          rwa [norm_sub_rev]
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zp))
          (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - Γ s₀))
          (∫ s in (s₀ + η)..(s₀ - η + 1), deriv Γ s / (Γ s - zm))]
      obtain ⟨np, hnp'⟩ := curveWind_int hΓ hzp_out
      obtain ⟨nm, hnm'⟩ := curveWind_int hΓ hzm_out
      have htot : |((curveWind Γ zp - curveWind Γ zm) - 1) * (2 * Real.pi)| < 5 * Real.pi / 3 := by
        have he : ((curveWind Γ zp - curveWind Γ zm) - 1) * (2 * Real.pi) =
            curveWind Γ zp * (2 * Real.pi) - curveWind Γ zm * (2 * Real.pi) - 2 * Real.pi := by ring
        rw [he, hsplit zp hzp_out, hsplit zm hzm_out, hnear_p, hnear_m]
        rw [abs_lt] at harg_pp harg_pm harg_mp harg_mm hfar_diff ⊢
        constructor <;> linarith
      have hr : |((np - nm - 1 : ℤ) : ℝ)| < 1 := by
        have : ((np - nm - 1 : ℤ) : ℝ) = (curveWind Γ zp - curveWind Γ zm) - 1 := by
          push_cast; rw [hnp', hnm']
        rw [this]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htot
        exact (mul_lt_iff_lt_one_left (by positivity : 0 < 2 * Real.pi)).mp
          (lt_trans htot (by linarith [Real.pi_pos]))
      have : np = nm + 1 := by have h0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hr : |np - nm - 1| < 1); omega
      rw [hnp', hnm', this]; push_cast; ring
    obtain ⟨k, hk⟩ := curveWind_int hΓ (hgood (δ₀ / 2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩).2.1
    refine ⟨k, δ₀, hδ₀, fun δ hδ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hgood δ hδ
    have hkeq : curveWind Γ (PF.ψ (-δ) (Γ s₀)) = (k : ℝ) := by
      rw [← hk]
      let f : ℝ → ℂ := fun t => PF.ψ (-t) (Γ s₀)
      have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_comp_neg (PF.hasDeriv (-t) (Γ s₀) (hΓD s₀))).continuousAt
      exact curveWind_const_on hΓ (isPreconnected_Ioo.image f hfc.continuousOn)
        (by rintro _ ⟨t, ht, rfl⟩; exact (hgood t ht).2.1)
        _ ⟨δ, hδ, rfl⟩ _ ⟨δ₀ / 2, ⟨half_pos hδ₀, half_lt_self hδ₀⟩, rfl⟩
    exact ⟨h1, h2, hkeq, by rw [h3, hkeq]⟩
lemma PlanarFlow.curveWind_transversal_jump (PF : PlanarFlow) {Γ : ℝ → ℂ}
    (hΓ : SimpleClosedC1 Γ) (hΓD : ∀ s : ℝ, Γ s ∈ PF.D)
    (htr : ∀ s : ℝ, 0 < det2 (deriv Γ s) (PF.V (Γ s))) :
    ∃ k₀ : ℤ, ∀ s₀ : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      PF.ψ δ (Γ s₀) ∉ range Γ ∧
      PF.ψ (-δ) (Γ s₀) ∉ range Γ ∧
      curveWind Γ (PF.ψ (-δ) (Γ s₀)) = (k₀ : ℝ) ∧
      curveWind Γ (PF.ψ δ (Γ s₀)) = (k₀ : ℝ) + 1 := by
  choose ks δs hδs hks using PF.curveWind_transversal_jump_pt hΓ hΓD htr
  have hloc : ∀ s₀ : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ, |s - s₀| < ρ → ks s = ks s₀ := fun s₀ => by
    let d₀ : ℝ := ‖deriv Γ s₀‖
    have hd₀ : 0 < d₀ := norm_pos_iff.mpr (hΓ.deriv_ne s₀)
    have hcont_m : ∀ t : ℝ, ContinuousAt (fun s : ℝ => PF.ψ t (Γ s)) s₀ := fun t =>
      (PF.cont.continuousAt ((isOpen_univ.prod PF.isOpen_D).mem_nhds ⟨trivial, hΓD s₀⟩)).comp
        (ContinuousAt.prodMk continuousAt_const (hΓ.continuous.continuousAt))
    let nvec : ℂ := I * deriv Γ s₀
    have hdot0 : 0 < (starRingEnd ℂ nvec * PF.V (Γ s₀)).re := by
      have : (starRingEnd ℂ nvec * PF.V (Γ s₀)).re = det2 (deriv Γ s₀) (PF.V (Γ s₀)) := by
        simp [nvec, det2]; ring
      rw [this]; exact htr s₀
    set m₀ := (starRingEnd ℂ nvec * PF.V (Γ s₀)).re
    have hΓ'c : ContinuousAt (deriv Γ) s₀ := hΓ.deriv_cont.continuousAt
    let Mv : ℝ := ‖PF.V (Γ s₀)‖ + 1
    let ε_d : ℝ := min (d₀ / 2) ((m₀ / 4) / ((2 * Mv / d₀ + 1) * ‖nvec‖ + 1))
    have hε_d : 0 < ε_d := lt_min (half_pos hd₀) (div_pos (by positivity) (by positivity))
    obtain ⟨η₁, hη₁, hΓ'1⟩ := Metric.continuousAt_iff.mp hΓ'c ε_d hε_d
    let η : ℝ := min (1 / 4) (η₁ / 2)
    have hη : 0 < η := lt_min (by norm_num) (half_pos hη₁)
    have hlip_Γ : ∀ u ∈ Icc (s₀ - η) (s₀ + η), ∀ s ∈ Icc (s₀ - η) (s₀ + η),
        (d₀ / 2) * |u - s| ≤ ‖Γ u - Γ s‖ ∧
        |(starRingEnd ℂ nvec * (Γ u - Γ s)).re| ≤ (‖nvec‖ * ε_d) * |u - s| := by
      intro u hu s hs
      have hbd : ∀ τ ∈ Icc (s₀ - η) (s₀ + η), ‖deriv Γ τ - deriv Γ s₀‖ < ε_d := fun τ hτ => by
        simpa [dist_eq_norm] using hΓ'1 (by
          rw [Real.dist_eq]
          have : |τ - s₀| ≤ η := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          exact lt_of_le_of_lt this (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁)))
      let g : ℝ → ℂ := fun τ => Γ τ - (τ : ℂ) * deriv Γ s₀
      have hgd : ∀ τ, HasDerivAt g (deriv Γ τ - deriv Γ s₀) τ := fun τ =>
        (hΓ.hasDeriv τ).sub (by simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (deriv Γ s₀))
      have hgn : ‖g u - g s‖ ≤ ε_d * |u - s| := by
        have := (convex_Icc (s₀ - η) (s₀ + η)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ _ => (hgd τ).hasDerivWithinAt) (fun τ hτ => (hbd τ hτ).le) hs hu
        simpa [Real.norm_eq_abs] using this
      have hgu : Γ u - Γ s = ((u - s : ℝ) : ℂ) * deriv Γ s₀ + (g u - g s) := by
        dsimp [g]; push_cast; ring
      constructor
      · have h1 : ‖((u - s : ℝ) : ℂ) * deriv Γ s₀‖ = d₀ * |u - s| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        have h2 := norm_sub_le_norm_sub_add_norm_sub (((u - s : ℝ) : ℂ) * deriv Γ s₀) (-(g u - g s)) 0
        simp only [sub_zero, sub_neg_eq_add, ← hgu, norm_neg] at h2
        have h3 : ε_d * |u - s| ≤ (d₀ / 2) * |u - s| :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
        linarith
      · have h0 : (starRingEnd ℂ nvec * (((u - s : ℝ) : ℂ) * deriv Γ s₀)).re = 0 := by
          simp [nvec]; ring
        rw [hgu, mul_add, add_re, h0, zero_add]
        calc |(starRingEnd ℂ nvec * (g u - g s)).re|
            ≤ ‖starRingEnd ℂ nvec * (g u - g s)‖ := Complex.abs_re_le_norm _
          _ = ‖nvec‖ * ‖g u - g s‖ := by rw [norm_mul, RCLike.norm_conj]
          _ ≤ (‖nvec‖ * ε_d) * |u - s| := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgn (norm_nonneg _)
    have hfar_not : Γ s₀ ∉ Γ '' Icc (s₀ + η) (s₀ - η + 1) := by
      rintro ⟨u, hu, heq⟩
      obtain ⟨k, hk⟩ := hΓ.inj_mod1 u s₀ heq
      have hk1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith [hu.1])
      have hk2 : k < 1 := by
        have : η ≤ 1 / 4 := min_le_left _ _
        exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [hu.2])
      omega
    obtain ⟨rfar, hrfar, hrfard⟩ := Metric.isOpen_iff.mp
      (isCompact_Icc.image hΓ.continuous).isClosed.isOpen_compl (Γ s₀) hfar_not
    obtain ⟨rD1, hrD1, hrD1s⟩ := Metric.isOpen_iff.mp PF.isOpen_D (Γ s₀) (hΓD s₀)
    obtain ⟨rD2, hrD2, hrD2s⟩ := Metric.continuousWithinAt_iff.mp (PF.contOn_V (Γ s₀) (hΓD s₀))
      (min 1 (m₀ / (2 * (‖nvec‖ + 1)))) (lt_min one_pos (div_pos hdot0 (by positivity)))
    let rB : ℝ := min (min rD1 rD2) (min (rfar / 2) (d₀ * η / 4))
    have hrB : 0 < rB := lt_min (lt_min hrD1 hrD2) (lt_min (half_pos hrfar) (by positivity))
    obtain ⟨δ_j, hδ_j, hcj⟩ := Metric.continuousAt_iff.mp
      (PF.cont.continuousAt ((isOpen_univ.prod PF.isOpen_D).mem_nhds (x := ((0 : ℝ), Γ s₀)) ⟨trivial, hΓD s₀⟩)) rB hrB
    let δ_u : ℝ := min (δ_j / 2) (δs s₀ / 2)
    have hδ_u : 0 < δ_u := lt_min (half_pos hδ_j) (half_pos (hδs s₀))
    obtain ⟨ρ₁, hρ₁, hcΓ1⟩ := Metric.continuousAt_iff.mp hΓ.continuous.continuousAt
      (min (δ_j / 2) rB) (lt_min (half_pos hδ_j) hrB)
    have hunif_free : ∀ s : ℝ, |s - s₀| < min ρ₁ (η / 2) → ∀ t ∈ Ioc (0 : ℝ) δ_u,
        PF.ψ (-t) (Γ s) ∉ range Γ := by
      intro s hs t ht ⟨u, hu_eq⟩
      have hs1 : |s - s₀| < ρ₁ := lt_of_lt_of_le hs (min_le_left _ _)
      have hs2 : |s - s₀| < η / 2 := lt_of_lt_of_le hs (min_le_right _ _)
      have hstay : ∀ τ ∈ Icc (0 : ℝ) t, PF.ψ (-τ) (Γ s) ∈ ball (Γ s₀) rB := fun τ hτ => by
        have : dist (-τ, Γ s) (0, Γ s₀) < δ_j := by
          rw [Prod.dist_eq]
          refine max_lt ?_ (lt_of_lt_of_le (hcΓ1 hs1) (le_trans (min_le_left _ _) (half_le_self hδ_j.le)))
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hτ.1]
          exact lt_of_le_of_lt (le_trans hτ.2 ht.2) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_j))
        simpa [PF.zero _ (hΓD s₀)] using hcj this
      have hV_bd : ∀ τ ∈ Icc (0 : ℝ) t,
          ‖PF.V (PF.ψ (-τ) (Γ s))‖ ≤ Mv ∧
          m₀ / 2 ≤ (starRingEnd ℂ nvec * PF.V (PF.ψ (-τ) (Γ s))).re := fun τ hτ => by
        have hb := hstay τ hτ
        have hbr : dist (PF.ψ (-τ) (Γ s)) (Γ s₀) < rB := hb
        have hD : PF.ψ (-τ) (Γ s) ∈ PF.D :=
          hrD1s (lt_of_lt_of_le hbr (le_trans (min_le_left _ _) (min_le_left _ _)))
        have hv := hrD2s hD (lt_of_lt_of_le hbr (le_trans (min_le_left _ _) (min_le_right _ _)))
        rw [dist_eq_norm] at hv
        refine ⟨?_, ?_⟩
        · have := norm_sub_le_norm_sub_add_norm_sub (PF.V (PF.ψ (-τ) (Γ s))) (PF.V (Γ s₀)) 0
          simp only [sub_zero] at this
          dsimp [Mv]; linarith [lt_of_lt_of_le hv (min_le_left _ _)]
        · have hdiff : |(starRingEnd ℂ nvec * (PF.V (PF.ψ (-τ) (Γ s)) - PF.V (Γ s₀))).re| < m₀ / 2 := by
            calc |(starRingEnd ℂ nvec * (PF.V (PF.ψ (-τ) (Γ s)) - PF.V (Γ s₀))).re|
                ≤ ‖nvec‖ * ‖PF.V (PF.ψ (-τ) (Γ s)) - PF.V (Γ s₀)‖ := by
                  refine le_trans (Complex.abs_re_le_norm _) ?_; rw [norm_mul, RCLike.norm_conj]
              _ ≤ ‖nvec‖ * (m₀ / (2 * (‖nvec‖ + 1))) :=
                  mul_le_mul_of_nonneg_left (lt_of_lt_of_le hv (min_le_right _ _)).le (norm_nonneg _)
              _ < m₀ / 2 := by
                  have : ‖nvec‖ * m₀ < (‖nvec‖ + 1) * m₀ := by nlinarith [hdot0]
                  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have : (starRingEnd ℂ nvec * PF.V (PF.ψ (-τ) (Γ s))).re =
              m₀ + (starRingEnd ℂ nvec * (PF.V (PF.ψ (-τ) (Γ s)) - PF.V (Γ s₀))).re := by
            dsimp [m₀]; rw [mul_sub, sub_re]; ring
          linarith [(abs_lt.mp hdiff).1]
      let k : ℤ := ⌊u - (s₀ - η)⌋
      let u' : ℝ := u - (k : ℝ)
      have hu'eq : Γ u' = PF.ψ (-t) (Γ s) := by
        rw [← hu_eq]; simpa [u', sub_eq_add_neg] using hΓ.periodic_int (-k) u
      have hu'I : u' ∈ Icc (s₀ - η) (s₀ - η + 1) :=
        ⟨by dsimp [u', k]; linarith [Int.floor_le (u - (s₀ - η))],
         by dsimp [u', k]; linarith [Int.lt_floor_add_one (u - (s₀ - η))]⟩
      have hu'_near : u' ∈ Icc (s₀ - η) (s₀ + η) := by
        refine ⟨hu'I.1, ?_⟩
        by_contra hgt; push Not at hgt
        exact hrfard (lt_of_lt_of_le (hstay t ⟨ht.1.le, le_rfl⟩)
          (le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (half_le_self hrfar.le)))
          ⟨u', ⟨hgt.le, hu'I.2⟩, hu'eq⟩
      have hs_near : s ∈ Icc (s₀ - η) (s₀ + η) := by
        rw [abs_lt] at hs2; constructor <;> linarith
      have hdisp : ‖PF.ψ (-t) (Γ s) - Γ s‖ ≤ Mv * t := by
        have h1 := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ => PF.ψ (-τ) (Γ s))
          (fun τ _ => (hasDerivAt_comp_neg (PF.hasDeriv (-τ) (Γ s) (hΓD s))).hasDerivWithinAt)
          (fun τ hτ => by rw [norm_neg]; exact (hV_bd τ hτ).1)
          ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩
        simpa [PF.zero _ (hΓD s), abs_of_pos ht.1] using h1
      have hproj : (m₀ / 2) * t ≤ -(starRingEnd ℂ nvec * (PF.ψ (-t) (Γ s) - Γ s)).re := by
        let q : ℝ → ℝ := fun τ => -(starRingEnd ℂ nvec * (PF.ψ (-τ) (Γ s) - Γ s)).re - τ * (m₀ / 2)
        have hqd : ∀ τ, HasDerivAt q
            ((starRingEnd ℂ nvec * PF.V (PF.ψ (-τ) (Γ s))).re - m₀ / 2) τ := fun τ => by
          have h1 := ((hasDerivAt_comp_neg (PF.hasDeriv (-τ) (Γ s) (hΓD s))).sub_const (Γ s)).const_mul
            (starRingEnd ℂ nvec)
          have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ h1).neg
          have h2' : HasDerivAt (fun r => -(starRingEnd ℂ nvec * (PF.ψ (-r) (Γ s) - Γ s)).re)
              (starRingEnd ℂ nvec * PF.V (PF.ψ (-τ) (Γ s))).re τ := by
            have h2a : HasDerivAt (fun r => -(starRingEnd ℂ nvec * (PF.ψ (-r) (Γ s) - Γ s)).re) (-((starRingEnd ℂ nvec * -PF.V (PF.ψ (-τ) (Γ s))).re)) τ := h2
            simpa only [mul_neg, neg_re, neg_neg] using h2a
          exact h2'.sub (by simpa using (hasDerivAt_id' τ).mul_const (m₀ / 2))
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun τ _ => (hqd τ).continuousAt.continuousWithinAt)
          (fun τ _ => (hqd τ).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by rw [(hqd τ).deriv]; linarith [(hV_bd τ (interior_subset hτ)).2])
        have := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
        simp only [q, neg_zero, PF.zero _ (hΓD s), sub_self, mul_zero, zero_re, neg_zero,
          zero_mul] at this
        linarith
      obtain ⟨hl1, hl2⟩ := hlip_Γ u' hu'_near s hs_near
      rw [hu'eq] at hl1 hl2
      have hus : |u' - s| ≤ (2 * Mv / d₀) * t := by
        have : |u' - s| * (d₀ / 2) ≤ Mv * t := by linarith
        have h0 := (le_div_iff₀ (half_pos hd₀)).mpr this
        exact le_of_le_of_eq h0 (by field_simp [hd₀.ne'])
      have hpr_ub : |(starRingEnd ℂ nvec * (PF.ψ (-t) (Γ s) - Γ s)).re| ≤ (m₀ / 4) * t := by
        calc |(starRingEnd ℂ nvec * (PF.ψ (-t) (Γ s) - Γ s)).re|
            ≤ (‖nvec‖ * ε_d) * ((2 * Mv / d₀) * t) :=
              le_trans hl2 (mul_le_mul_of_nonneg_left hus (mul_nonneg (norm_nonneg nvec) hε_d.le))
          _ = (ε_d * ((2 * Mv / d₀) * ‖nvec‖)) * t := by ring
          _ ≤ (m₀ / 4) * t := by
              refine mul_le_mul_of_nonneg_right ?_ ht.1.le
              have h1 : ε_d ≤ (m₀ / 4) / ((2 * Mv / d₀ + 1) * ‖nvec‖ + 1) := min_le_right _ _
              have h2 : (2 * Mv / d₀) * ‖nvec‖ ≤ (2 * Mv / d₀ + 1) * ‖nvec‖ + 1 := by
                nlinarith [norm_nonneg nvec]
              calc ε_d * ((2 * Mv / d₀) * ‖nvec‖)
                  ≤ ((m₀ / 4) / ((2 * Mv / d₀ + 1) * ‖nvec‖ + 1)) *
                    ((2 * Mv / d₀ + 1) * ‖nvec‖ + 1) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = m₀ / 4 := div_mul_cancel₀ _ (by positivity)
      linarith [(abs_le.mp hpr_ub).1, mul_pos hdot0 ht.1]
    have hnot_u0 : PF.ψ (-δ_u) (Γ s₀) ∉ range Γ :=
      hunif_free s₀ (by simp [lt_min hρ₁ (half_pos hη)]) δ_u ⟨hδ_u, le_rfl⟩
    have hcont_du : ContinuousAt (fun s => PF.ψ (-δ_u) (Γ s)) s₀ :=
      (PF.cont.comp_continuous (continuous_const.prodMk hΓ.continuous)
        fun s => ⟨trivial, hΓD s⟩).continuousAt
    have hcw_cont : ContinuousAt (fun s => curveWind Γ (PF.ψ (-δ_u) (Γ s))) s₀ :=
      ContinuousAt.comp (g := curveWind Γ) (f := fun s => PF.ψ (-δ_u) (Γ s))
        ((continuousOn_curveWind hΓ).continuousAt (hΓ.isClosed_range.isOpen_compl.mem_nhds hnot_u0))
        hcont_du
    obtain ⟨ρ₂, hρ₂, hcw2⟩ := Metric.continuousAt_iff.mp hcw_cont (1 / 2) (by norm_num)
    refine ⟨min (min ρ₁ (η / 2)) ρ₂, lt_min (lt_min hρ₁ (half_pos hη)) hρ₂, fun s hs => ?_⟩
    have hs1 : |s - s₀| < min ρ₁ (η / 2) := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s - s₀| < ρ₂ := lt_of_lt_of_le hs (min_le_right _ _)
    have hval_s : curveWind Γ (PF.ψ (-δ_u) (Γ s)) = (ks s : ℝ) := by
      let t₁ := min (δ_u / 2) (δs s / 2)
      have ht₁ : 0 < t₁ := lt_min (half_pos hδ_u) (half_pos (hδs s))
      have h1 : curveWind Γ (PF.ψ (-t₁) (Γ s)) = (ks s : ℝ) :=
        (hks s t₁ ⟨ht₁, lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hδs s))⟩).2.2.1
      rw [← h1]
      let f : ℝ → ℂ := fun t => PF.ψ (-t) (Γ s)
      have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_comp_neg (PF.hasDeriv (-t) (Γ s) (hΓD s))).continuousAt
      exact curveWind_const_on hΓ (isPreconnected_Ioc.image f hfc.continuousOn)
        (by rintro _ ⟨t, ht, rfl⟩; exact hunif_free s hs1 t ht)
        _ ⟨δ_u, ⟨hδ_u, le_rfl⟩, rfl⟩
        _ ⟨t₁, ⟨ht₁, le_trans (min_le_left _ _) (half_le_self hδ_u.le)⟩, rfl⟩
    have hval_0 : curveWind Γ (PF.ψ (-δ_u) (Γ s₀)) = (ks s₀ : ℝ) :=
      (hks s₀ δ_u ⟨hδ_u, lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hδs s₀))⟩).2.2.1
    have hclose : |((ks s - ks s₀ : ℤ) : ℝ)| < 1 / 2 := by
      push_cast; rw [← hval_s, ← hval_0]; simpa [Real.dist_eq] using hcw2 hs2
    have h0 := Int.abs_lt_one_iff.mp
      (show |ks s - ks s₀| < 1 by exact_mod_cast lt_trans hclose (by norm_num : (1 / 2 : ℝ) < 1))
    omega
  refine ⟨ks 0, fun s => ?_⟩
  have heq : ks s = ks 0 := by
    let A := {u : ℝ | ks u = ks 0}
    have hAo : IsOpen A := Metric.isOpen_iff.mpr fun u hu => by
      obtain ⟨ρ, hρ, h⟩ := hloc u
      exact ⟨ρ, hρ, fun w hw => (h w (by simpa [Real.dist_eq] using hw)).trans hu⟩
    have hAc : IsOpen Aᶜ := Metric.isOpen_iff.mpr fun u hu => by
      obtain ⟨ρ, hρ, h⟩ := hloc u
      exact ⟨ρ, hρ, fun w hw hA => hu ((h w (by simpa [Real.dist_eq] using hw)).symm.trans hA)⟩
    by_contra hne
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_univ A Aᶜ hAo hAc (fun u _ => em (u ∈ A))
      ⟨0, trivial, rfl⟩ ⟨s, trivial, hne⟩
    exact hw2 hw1
  exact ⟨δs s, hδs s, fun δ hδ => by rw [← heq]; exact hks s δ hδ⟩

/-- Once the constant incoming winding number `k₀` of a simple closed transversal `Γ` is known,
no orbit starting in `{w ∈ PF.D \ range Γ | curveWind Γ w ≠ k₀}` ever hits `range Γ`. -/
lemma PlanarFlow.forward_barrier (PF : PlanarFlow) {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ)
    {k₀ : ℤ}
    (hjump : ∀ s₀ : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      PF.ψ δ (Γ s₀) ∉ range Γ ∧ PF.ψ (-δ) (Γ s₀) ∉ range Γ ∧
      curveWind Γ (PF.ψ (-δ) (Γ s₀)) = (k₀ : ℝ) ∧
      curveWind Γ (PF.ψ δ (Γ s₀)) = (k₀ : ℝ) + 1) :
    ∀ z ∈ PF.D, z ∉ range Γ → curveWind Γ z ≠ (k₀ : ℝ) →
      ∀ t ≥ (0 : ℝ), PF.ψ t z ∉ range Γ ∧ curveWind Γ (PF.ψ t z) = curveWind Γ z := by
  intro z hz hzout hzne
  have hnot : ∀ t ≥ (0 : ℝ), PF.ψ t z ∉ range Γ := by
    intro tb htb hbad
    let E := {t : ℝ | 0 ≤ t ∧ PF.ψ t z ∈ range Γ}
    have hEcl : IsClosed E := isClosed_Ici.inter
      (hΓ.isClosed_range.preimage
        (continuous_iff_continuousAt.mpr fun t => (PF.hasDeriv t z hz).continuousAt))
    let t₁ := sInf E
    obtain ⟨ht₁0, s₁, hs₁⟩ := hEcl.csInf_mem ⟨tb, htb, hbad⟩ ⟨0, fun t h => h.1⟩
    have ht₁p : 0 < t₁ := lt_of_le_of_ne ht₁0 fun h0 =>
      hzout ⟨s₁, by rw [show sInf E = 0 from h0.symm, PF.zero z hz] at hs₁; exact hs₁⟩
    have hfree : ∀ t ∈ Ico (0 : ℝ) t₁, PF.ψ t z ∉ range Γ := fun t ht hm =>
      not_lt.mpr (csInf_le ⟨(0 : ℝ), fun _ hu => hu.1⟩ (⟨ht.1, hm⟩ : t ∈ E)) ht.2
    obtain ⟨δ₀, hδ₀, hj⟩ := hjump s₁
    let δ := min (δ₀ / 2) (t₁ / 2)
    have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos ht₁p)
    have hpeq : PF.ψ (-δ) (Γ s₁) = PF.ψ (t₁ - δ) z := by
      rw [hs₁, ← PF.add (-δ) t₁ z hz]; congr 1; ring
    have hk1 : curveWind Γ (PF.ψ (t₁ - δ) z) = (k₀ : ℝ) := by
      rw [← hpeq]; exact (hj δ ⟨hδ, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)⟩).2.2.1
    have hcw : curveWind Γ (PF.ψ (t₁ - δ) z) = curveWind Γ z := by
      conv_rhs => rw [← PF.zero z hz]
      exact curveWind_const_on hΓ
        (isPreconnected_Ico.image (fun t => PF.ψ t z)
          (continuous_iff_continuousAt.mpr fun t => (PF.hasDeriv t z hz).continuousAt).continuousOn)
        (by rintro _ ⟨t, ht, rfl⟩; exact hfree t ht)
        _ ⟨t₁ - δ, ⟨by dsimp [δ]; linarith [min_le_right (δ₀ / 2) (t₁ / 2)], by linarith⟩, rfl⟩
        _ ⟨0, ⟨le_rfl, ht₁p⟩, rfl⟩
    exact hzne (hcw.symm.trans hk1)
  refine fun t ht => ⟨hnot t ht, ?_⟩
  conv_rhs => rw [← PF.zero z hz]
  exact curveWind_const_on hΓ
    (isPreconnected_Ici.image (fun τ => PF.ψ τ z)
      (continuous_iff_continuousAt.mpr fun τ => (PF.hasDeriv τ z hz).continuousAt).continuousOn)
    (by rintro _ ⟨τ, hτ, rfl⟩; exact hnot τ hτ)
    _ ⟨t, ht, rfl⟩ _ ⟨0, (le_rfl : (0 : ℝ) ≤ 0), rfl⟩

/-- Corollary 1: a nowhere-vanishing global flow on `C` without periodic orbits admits NO
`1`-periodic `C^1` simple closed transversal. -/
theorem PlanarFlow.no_closed_transversal_univ (PF : PlanarFlow) (hD : PF.D = univ)
    (hnp : PF.NoPeriodic) {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ)
    (htr : ∀ s : ℝ, 0 < det2 (deriv Γ s) (PF.V (Γ s))) : False := by
  have hΓD : ∀ s : ℝ, Γ s ∈ PF.D := fun s => hD ▸ trivial
  obtain ⟨k₀, hjump⟩ := PF.curveWind_transversal_jump hΓ hΓD htr
  obtain ⟨R, hR, _, hR0⟩ := curveWind_eq_zero_of_large hΓ
  obtain ⟨δ₀, hδ₀, hj0⟩ := hjump 0
  let δ := δ₀ / 2
  have hδ : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  obtain ⟨hp_out, hm_out, hm_w, hp_w⟩ := hj0 δ hδ
  have hbar := PF.forward_barrier hΓ hjump
  by_cases hk : (0 : ℤ) ≤ k₀
  · have hne0 : (k₀ : ℝ) + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk
      linarith
    have htrap : ∀ t ≥ (0 : ℝ), PF.ψ t (PF.ψ δ (Γ 0)) ∈ closedBall 0 R := fun t ht => by
      have hw := (hbar _ (hD ▸ trivial) hp_out (by rw [hp_w]; linarith) t ht).2
      rw [hp_w] at hw
      rw [mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hne0 (hw.symm.trans (hR0 _ hgt.le).2)
    exact PF.no_compact_trap hnp (isCompact_closedBall 0 R)
      (fun _ _ => hD ▸ trivial) (hD ▸ trivial) htrap
  · push Not at hk
    have hne0 : (k₀ : ℝ) ≠ 0 := by
      have : (k₀ : ℝ) < 0 := by exact_mod_cast hk
      exact this.ne
    have hnot_back : ∀ t ≥ (0 : ℝ), PF.rev.ψ t (PF.ψ (-δ) (Γ 0)) ∉ range Γ := by
      intro tb htb hbad
      let E := {t : ℝ | 0 ≤ t ∧ PF.rev.ψ t (PF.ψ (-δ) (Γ 0)) ∈ range Γ}
      have hEcl : IsClosed E := isClosed_Ici.inter (hΓ.isClosed_range.preimage
        (continuous_iff_continuousAt.mpr fun t => (PF.rev.hasDeriv t _ (hD ▸ trivial)).continuousAt))
      let t₁ := sInf E
      obtain ⟨ht₁0, s₁, hs₁⟩ := hEcl.csInf_mem ⟨tb, htb, hbad⟩ ⟨0, fun t h => h.1⟩
      have ht₁p : 0 < t₁ := lt_of_le_of_ne ht₁0 fun h0 =>
        hm_out ⟨s₁, by rw [show sInf E = 0 from h0.symm, PF.rev.zero _ (hD ▸ trivial)] at hs₁; exact hs₁⟩
      obtain ⟨δ₁, hδ₁, hj1⟩ := hjump s₁
      let η := min (δ₁ / 2) (t₁ / 2)
      have hη : 0 < η := lt_min (half_pos hδ₁) (half_pos ht₁p)
      have hpeq : PF.ψ η (Γ s₁) = PF.rev.ψ (t₁ - η) (PF.ψ (-δ) (Γ 0)) := by
        dsimp [PlanarFlow.rev] at hs₁ ⊢
        rw [hs₁, ← PF.add η (-t₁) _ (hD ▸ trivial)]; congr 1; ring
      have hw1 : curveWind Γ (PF.rev.ψ (t₁ - η) (PF.ψ (-δ) (Γ 0))) = (k₀ : ℝ) + 1 := by
        rw [← hpeq]; exact (hj1 η ⟨hη, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)⟩).2.2.2
      have hw2 : curveWind Γ (PF.rev.ψ (t₁ - η) (PF.ψ (-δ) (Γ 0))) = (k₀ : ℝ) := by
        rw [← hm_w]; conv_rhs => rw [← PF.rev.zero (PF.ψ (-δ) (Γ 0)) (hD ▸ trivial)]
        exact curveWind_const_on hΓ
          (isPreconnected_Ico.image (fun t => PF.rev.ψ t (PF.ψ (-δ) (Γ 0)))
            (continuous_iff_continuousAt.mpr fun t => (PF.rev.hasDeriv t _ (hD ▸ trivial)).continuousAt).continuousOn)
          (by rintro _ ⟨t, ht, rfl⟩ hm; exact not_lt.mpr (csInf_le ⟨(0 : ℝ), fun _ hu => hu.1⟩ (⟨ht.1, hm⟩ : t ∈ E)) ht.2)
          _ ⟨t₁ - η, ⟨by dsimp [η]; linarith [min_le_right (δ₁ / 2) (t₁ / 2)], by linarith⟩, rfl⟩
          _ ⟨0, ⟨le_rfl, ht₁p⟩, rfl⟩
      linarith
    have htrap : ∀ t ≥ (0 : ℝ), PF.rev.ψ t (PF.ψ (-δ) (Γ 0)) ∈ closedBall 0 R := fun t ht => by
      have hw : curveWind Γ (PF.rev.ψ t (PF.ψ (-δ) (Γ 0))) = (k₀ : ℝ) := by
        rw [← hm_w]; conv_rhs => rw [← PF.rev.zero (PF.ψ (-δ) (Γ 0)) (hD ▸ trivial)]
        exact curveWind_const_on hΓ
          (isPreconnected_Ici.image (fun τ => PF.rev.ψ τ (PF.ψ (-δ) (Γ 0)))
            (continuous_iff_continuousAt.mpr fun τ => (PF.rev.hasDeriv τ _ (hD ▸ trivial)).continuousAt).continuousOn)
          (by rintro _ ⟨τ, hτ, rfl⟩; exact hnot_back τ hτ)
          _ ⟨t, ht, rfl⟩ _ ⟨0, (le_rfl : (0 : ℝ) ≤ 0), rfl⟩
      rw [mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hne0 (hw.symm.trans (hR0 _ hgt.le).2)
    have _ := hR
    exact PF.rev.no_compact_trap (PF.noPeriodic_rev hnp) (isCompact_closedBall 0 R)
      (fun _ _ => show _ ∈ PF.D from hD ▸ trivial) (show _ ∈ PF.D from hD ▸ trivial) htrap

/-- Corollary 2 (punctured-plane incoming winding `k₀ = 0` and Siegel annulus return):
on `PF.D = {0}ᶜ` with no periodic orbits, every simple closed transversal `Γ` with
`curveWind Γ 0 = 1` has incoming winding `k₀ = 0` (and outgoing `1`), never re-intersects
itself along forward orbits, and every orbit bounded between `Γ₂` (`W = 1`) and `Γ₁` (`W ≠ 1`)
must hit `range Γ₁` in finite nonnegative time! -/
theorem PlanarFlow.punctured_transversal_k0 (PF : PlanarFlow) (hD : PF.D = ({0}ᶜ : Set ℂ))
    (hnp : PF.NoPeriodic) {Γ : ℝ → ℂ} (hΓ : SimpleClosedC1 Γ)
    (hΓ0 : ∀ s : ℝ, Γ s ≠ 0) (htr : ∀ s : ℝ, 0 < det2 (deriv Γ s) (PF.V (Γ s)))
    (hw0 : curveWind Γ 0 = 1) :
    (∀ s₀ : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      PF.ψ δ (Γ s₀) ∉ range Γ ∧ PF.ψ (-δ) (Γ s₀) ∉ range Γ ∧
      curveWind Γ (PF.ψ (-δ) (Γ s₀)) = 0 ∧ curveWind Γ (PF.ψ δ (Γ s₀)) = 1) ∧
    (∀ s : ℝ, ∀ t > (0 : ℝ), PF.ψ t (Γ s) ∉ range Γ ∧ curveWind Γ (PF.ψ t (Γ s)) = 1) := by
  have hΓD : ∀ s : ℝ, Γ s ∈ PF.D := fun s => hD ▸ hΓ0 s
  have h0out : (0 : ℂ) ∉ range Γ := by rintro ⟨s, hs⟩; exact hΓ0 s hs
  obtain ⟨r₀, hr₀, hr₀w⟩ : ∃ r₀ > 0, ∀ z : ℂ, ‖z‖ < r₀ → z ∉ range Γ ∧ curveWind Γ z = 1 := by
    obtain ⟨r, hr, hrd⟩ := Metric.isOpen_iff.mp hΓ.isClosed_range.isOpen_compl 0 h0out
    refine ⟨r, hr, fun z hz => ?_⟩
    have hzb : z ∈ ball (0 : ℂ) r := by rwa [mem_ball, dist_zero_right]
    exact ⟨hrd hzb, (curveWind_const_on hΓ (convex_ball 0 r).isPreconnected hrd z hzb 0
      (mem_ball_self hr)).trans hw0⟩
  obtain ⟨R, hR, _, hR0⟩ := curveWind_eq_zero_of_large hΓ
  have hK_ann : IsCompact {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hz.2
  have hK_D : {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R} ⊆ PF.D := fun z hz =>
    hD ▸ norm_ne_zero_iff.mp (by linarith [hz.1])
  obtain ⟨k₀, hjump⟩ := PF.curveWind_transversal_jump hΓ hΓD htr
  have hk0 : k₀ = 0 := by
    obtain ⟨δ₀, hδ₀, hj0⟩ := hjump 0
    let δ := δ₀ / 2
    obtain ⟨hp_out, hm_out, hm_w, hp_w⟩ := hj0 δ ⟨half_pos hδ₀, half_lt_self hδ₀⟩
    have hbar := PF.forward_barrier hΓ hjump
    have _ := hR
    by_cases hpos : (1 : ℤ) ≤ k₀
    · exfalso
      have hge2 : (2 : ℝ) ≤ (k₀ : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hpos
        linarith
      have htrap : ∀ t ≥ (0 : ℝ), PF.ψ t (PF.ψ δ (Γ 0)) ∈ {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
        fun t ht => by
          have hw := (hbar _ (PF.maps δ _ (hΓD 0)) hp_out (by rw [hp_w]; linarith) t ht).2
          rw [hp_w] at hw
          refine ⟨by by_contra h; push Not at h; linarith [(hr₀w _ h).2],
            by by_contra h; push Not at h; linarith [(hR0 _ h.le).2]⟩
      exact PF.no_compact_trap hnp hK_ann hK_D (PF.maps δ _ (hΓD 0)) htrap
    · by_cases hneg : k₀ ≤ -1
      · exfalso
        have hle1 : (k₀ : ℝ) ≤ -1 := by exact_mod_cast hneg
        have hz_m : PF.ψ (-δ) (Γ 0) ∈ PF.D := PF.maps (-δ) _ (hΓD 0)
        have hnot_b : ∀ t ≥ (0 : ℝ), PF.rev.ψ t (PF.ψ (-δ) (Γ 0)) ∉ range Γ := by
          intro tb htb hbad
          let E := {t : ℝ | 0 ≤ t ∧ PF.rev.ψ t (PF.ψ (-δ) (Γ 0)) ∈ range Γ}
          have hEcl : IsClosed E := isClosed_Ici.inter (hΓ.isClosed_range.preimage
            (continuous_iff_continuousAt.mpr fun t => (PF.rev.hasDeriv t _ hz_m).continuousAt))
          let t₁ := sInf E
          obtain ⟨ht₁0, s₁, hs₁⟩ := hEcl.csInf_mem ⟨tb, htb, hbad⟩ ⟨0, fun t h => h.1⟩
          have ht₁p : 0 < t₁ := lt_of_le_of_ne ht₁0 fun h0 =>
            hm_out ⟨s₁, by rw [show sInf E = 0 from h0.symm, PF.rev.zero _ hz_m] at hs₁; exact hs₁⟩
          obtain ⟨δ₁, hδ₁, hj1⟩ := hjump s₁
          let η := min (δ₁ / 2) (t₁ / 2)
          have hη : 0 < η := lt_min (half_pos hδ₁) (half_pos ht₁p)
          have hpeq : PF.ψ η (Γ s₁) = PF.rev.ψ (t₁ - η) (PF.ψ (-δ) (Γ 0)) := by
            dsimp [PlanarFlow.rev] at hs₁ ⊢
            rw [hs₁, ← PF.add η (-t₁) _ hz_m]; congr 1; ring
          have hw1 : curveWind Γ (PF.rev.ψ (t₁ - η) (PF.ψ (-δ) (Γ 0))) = (k₀ : ℝ) + 1 := by
            rw [← hpeq]; exact (hj1 η ⟨hη, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)⟩).2.2.2
          have hw2 : curveWind Γ (PF.rev.ψ (t₁ - η) (PF.ψ (-δ) (Γ 0))) = (k₀ : ℝ) := by
            rw [← hm_w]; conv_rhs => rw [← PF.rev.zero _ hz_m]
            exact curveWind_const_on hΓ
              (isPreconnected_Ico.image (fun t => PF.rev.ψ t (PF.ψ (-δ) (Γ 0)))
                (continuous_iff_continuousAt.mpr fun t => (PF.rev.hasDeriv t _ hz_m).continuousAt).continuousOn)
              (by rintro _ ⟨t, ht, rfl⟩ hm; exact not_lt.mpr (csInf_le ⟨(0 : ℝ), fun _ hu => hu.1⟩ (⟨ht.1, hm⟩ : t ∈ E)) ht.2)
              _ ⟨t₁ - η, ⟨by dsimp [η]; linarith [min_le_right (δ₁ / 2) (t₁ / 2)], by linarith⟩, rfl⟩
              _ ⟨0, ⟨le_rfl, ht₁p⟩, rfl⟩
          linarith
        have htrap : ∀ t ≥ (0 : ℝ), PF.rev.ψ t (PF.ψ (-δ) (Γ 0)) ∈ {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
          fun t ht => by
            have hw : curveWind Γ (PF.rev.ψ t (PF.ψ (-δ) (Γ 0))) = (k₀ : ℝ) := by
              rw [← hm_w]; conv_rhs => rw [← PF.rev.zero _ hz_m]
              exact curveWind_const_on hΓ
                (isPreconnected_Ici.image (fun τ => PF.rev.ψ τ (PF.ψ (-δ) (Γ 0)))
                  (continuous_iff_continuousAt.mpr fun τ => (PF.rev.hasDeriv τ _ hz_m).continuousAt).continuousOn)
                (by rintro _ ⟨τ, hτ, rfl⟩; exact hnot_b τ hτ)
                _ ⟨t, ht, rfl⟩ _ ⟨0, (le_rfl : (0 : ℝ) ≤ 0), rfl⟩
            refine ⟨by by_contra h; push Not at h; linarith [(hr₀w _ h).2],
              by by_contra h; push Not at h; linarith [(hR0 _ h.le).2]⟩
        exact PF.rev.no_compact_trap (PF.noPeriodic_rev hnp) hK_ann hK_D hz_m htrap
      · omega
  subst hk0
  have hj0' : ∀ s₀ : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      PF.ψ δ (Γ s₀) ∉ range Γ ∧ PF.ψ (-δ) (Γ s₀) ∉ range Γ ∧
      curveWind Γ (PF.ψ (-δ) (Γ s₀)) = 0 ∧ curveWind Γ (PF.ψ δ (Γ s₀)) = 1 := fun s₀ => by
    simpa using hjump s₀
  refine ⟨hj0', fun s t ht => ?_⟩
  obtain ⟨δ₀, hδ₀, hj⟩ := hj0' s
  let δ := min (δ₀ / 2) (t / 2)
  have hδ : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨lt_min (half_pos hδ₀) (half_pos ht),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)⟩
  obtain ⟨hp_out, _, _, hp_w⟩ := hj δ hδ
  have hbar := PF.forward_barrier hΓ (k₀ := 0) (by simpa using hj0')
    (PF.ψ δ (Γ s)) (PF.maps δ _ (hΓD s)) hp_out (by rw [hp_w]; norm_num)
    (t - δ) (by dsimp [δ]; linarith [min_le_right (δ₀ / 2) (t / 2)])
  rw [← PF.add (t - δ) δ _ (hΓD s), sub_add_cancel, hp_w] at hbar
  exact hbar

/-- Siegel annulus return theorem on `PF.D = {0}ᶜ`: every orbit trapped inside `Γ₂` (`W_{Γ₂} = 1`
or starting on `Γ₂`) and outside `Γ₁` (`W_{Γ₁} ≠ 1`) hits `range Γ₁` in finite time `t ≥ 0`. -/
theorem PlanarFlow.punctured_annulus_hit (PF : PlanarFlow) (hD : PF.D = ({0}ᶜ : Set ℂ))
    (hnp : PF.NoPeriodic) {Γ₁ Γ₂ : ℝ → ℂ}
    (hΓ₁ : SimpleClosedC1 Γ₁) (hΓ₂ : SimpleClosedC1 Γ₂)
    (h10 : ∀ s, Γ₁ s ≠ 0) (h20 : ∀ s, Γ₂ s ≠ 0)
    (htr₂ : ∀ s, 0 < det2 (deriv Γ₂ s) (PF.V (Γ₂ s)))
    (hw1 : curveWind Γ₁ 0 = 1) (hw2 : curveWind Γ₂ 0 = 1)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hin₂ : w₀ ∈ range Γ₂ ∨ (w₀ ∉ range Γ₂ ∧ curveWind Γ₂ w₀ = 1))
    (hout₁ : w₀ ∈ range Γ₁ ∨ curveWind Γ₁ w₀ ≠ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ PF.ψ t w₀ ∈ range Γ₁ := by
  by_cases hmem1 : w₀ ∈ range Γ₁
  · exact ⟨0, le_rfl, by rwa [PF.zero w₀ (hD ▸ hw₀)]⟩
  have hw₁_ne : curveWind Γ₁ w₀ ≠ 1 := hout₁.resolve_left hmem1
  by_contra hnever; push Not at hnever
  have hnot1 : ∀ t ≥ (0 : ℝ), PF.ψ t w₀ ∉ range Γ₁ := hnever
  obtain ⟨hj2, hforw2⟩ := PF.punctured_transversal_k0 hD hnp hΓ₂ h20 htr₂ hw2
  have hw2_all : ∀ t ≥ (1 : ℝ), curveWind Γ₂ (PF.ψ t w₀) = 1 := fun t ht => by
    rcases hin₂ with ⟨s, rfl⟩ | ⟨hout, hw⟩
    · exact (hforw2 s t (by linarith)).2
    · exact (PF.forward_barrier hΓ₂ (k₀ := 0) (by simpa using hj2)
        w₀ (hD ▸ hw₀) hout (by rw [hw]; norm_num) t (by linarith)).2.trans hw
  have hw1_all : ∀ t ≥ (0 : ℝ), curveWind Γ₁ (PF.ψ t w₀) = curveWind Γ₁ w₀ := fun t ht => by
    conv_rhs => rw [← PF.zero w₀ (hD ▸ hw₀)]
    exact curveWind_const_on hΓ₁
      (isPreconnected_Ici.image (fun τ => PF.ψ τ w₀)
        (continuous_iff_continuousAt.mpr fun τ => (PF.hasDeriv τ w₀ (hD ▸ hw₀)).continuousAt).continuousOn)
      (by rintro _ ⟨τ, hτ, rfl⟩; exact hnot1 τ hτ)
      _ ⟨t, ht, rfl⟩ _ ⟨0, (le_rfl : (0 : ℝ) ≤ 0), rfl⟩
  have h01 : (0 : ℂ) ∉ range Γ₁ := by rintro ⟨s, hs⟩; exact h10 s hs
  obtain ⟨r₀, hr₀, hr₀d⟩ := Metric.isOpen_iff.mp hΓ₁.isClosed_range.isOpen_compl 0 h01
  obtain ⟨R, _, _, hR0⟩ := curveWind_eq_zero_of_large hΓ₂
  let K : Set ℂ := {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hz.2
  have hKD : K ⊆ PF.D := fun z hz => hD ▸ norm_ne_zero_iff.mp (by linarith [hz.1])
  have htrap : ∀ t ≥ (0 : ℝ), PF.ψ t (PF.ψ 1 w₀) ∈ K := fun t ht => by
    rw [← PF.add t 1 w₀ (hD ▸ hw₀)]
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hzb : PF.ψ (t + 1) w₀ ∈ ball (0 : ℂ) r₀ := by rwa [mem_ball, dist_zero_right]
      have h1 : curveWind Γ₁ (PF.ψ (t + 1) w₀) = 1 :=
        (curveWind_const_on hΓ₁ (convex_ball 0 r₀).isPreconnected hr₀d _ hzb 0
          (mem_ball_self hr₀)).trans hw1
      exact hw₁_ne ((hw1_all (t + 1) (by linarith)).symm.trans h1)
    · by_contra hgt; push Not at hgt
      have h0 : curveWind Γ₂ (PF.ψ (t + 1) w₀) = 0 := (hR0 _ hgt.le).2
      have h1 : curveWind Γ₂ (PF.ψ (t + 1) w₀) = 1 := hw2_all (t + 1) (by linarith)
      linarith
  exact PF.no_compact_trap hnp hKc hKD (PF.maps 1 w₀ (hD ▸ hw₀)) htrap

/-- Even integer lattice vector `2 m + 2 n i ∈ C`. -/
noncomputable def latVec (m n : ℤ) : ℂ :=
  2 * (m : ℂ) + 2 * (n : ℂ) * I

lemma latVec_re (m n : ℤ) : (latVec m n).re = 2 * (m : ℝ) := by simp [latVec]

lemma latVec_im (m n : ℤ) : (latVec m n).im = 2 * (n : ℝ) := by simp [latVec]

lemma latVec_zero : latVec 0 0 = 0 := by simp [latVec]

lemma latVec_add (m₁ n₁ m₂ n₂ : ℤ) :
    latVec m₁ n₁ + latVec m₂ n₂ = latVec (m₁ + m₂) (n₁ + n₂) := by
  simp only [latVec, Int.cast_add]; ring

lemma latVec_neg (m n : ℤ) : -latVec m n = latVec (-m) (-n) := by
  simp only [latVec, Int.cast_neg]; ring

lemma latVec_sub (m₁ n₁ m₂ n₂ : ℤ) :
    latVec m₁ n₁ - latVec m₂ n₂ = latVec (m₁ - m₂) (n₁ - n₂) := by
  simp only [latVec, Int.cast_sub]; ring

lemma latVec_zmul (k m n : ℤ) :
    (k : ℂ) * latVec m n = latVec (k * m) (k * n) := by
  simp only [latVec, Int.cast_mul]; ring

lemma latVec_inj {m₁ n₁ m₂ n₂ : ℤ} (h : latVec m₁ n₁ = latVec m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [latVec_re, latVec_im] at hre him
  have hm : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
  have hn : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩

lemma latVec_eq_zero_of_norm_lt {m n : ℤ} (h : ‖latVec m n‖ < 2) :
    m = 0 ∧ n = 0 := by
  have hre : |(latVec m n).re| < 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h
  have him : |(latVec m n).im| < 2 := lt_of_le_of_lt (Complex.abs_im_le_norm _) h
  rw [latVec_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hre
  rw [latVec_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at him
  have hm : |(m : ℝ)| < 1 := by linarith
  have hn : |(n : ℝ)| < 1 := by linarith
  have hmz : |m| < (1 : ℤ) := by exact_mod_cast hm
  have hnz : |n| < (1 : ℤ) := by exact_mod_cast hn
  exact ⟨Int.abs_lt_one_iff.mp hmz, Int.abs_lt_one_iff.mp hnz⟩

/-- The even lattice `2 Z + 2 Z i ⊆ C`. -/
def EvenLat : Set ℂ := {Λ : ℂ | ∃ m n : ℤ, Λ = latVec m n}

lemma zero_mem_evenLat : (0 : ℂ) ∈ EvenLat := ⟨0, 0, latVec_zero.symm⟩

lemma add_mem_evenLat {a b : ℂ} (ha : a ∈ EvenLat) (hb : b ∈ EvenLat) : a + b ∈ EvenLat := by
  obtain ⟨m₁, n₁, rfl⟩ := ha; obtain ⟨m₂, n₂, rfl⟩ := hb
  exact ⟨m₁ + m₂, n₁ + n₂, latVec_add m₁ n₁ m₂ n₂⟩

lemma neg_mem_evenLat {a : ℂ} (ha : a ∈ EvenLat) : -a ∈ EvenLat := by
  obtain ⟨m, n, rfl⟩ := ha; exact ⟨-m, -n, latVec_neg m n⟩

lemma sub_mem_evenLat {a b : ℂ} (ha : a ∈ EvenLat) (hb : b ∈ EvenLat) : a - b ∈ EvenLat := by
  rw [sub_eq_add_neg]; exact add_mem_evenLat ha (neg_mem_evenLat hb)

lemma zmul_mem_evenLat (k : ℤ) {a : ℂ} (ha : a ∈ EvenLat) : (k : ℂ) * a ∈ EvenLat := by
  obtain ⟨m, n, rfl⟩ := ha; exact ⟨k * m, k * n, latVec_zmul k m n⟩

lemma evenLat_eq_zero_of_norm_lt {Λ : ℂ} (hΛ : Λ ∈ EvenLat) (h : ‖Λ‖ < 2) : Λ = 0 := by
  obtain ⟨m, n, rfl⟩ := hΛ
  obtain ⟨rfl, rfl⟩ := latVec_eq_zero_of_norm_lt h
  exact latVec_zero

lemma evenLat_eventually_const {Λs : ℕ → ℂ} {w : ℂ}
    (hmem : ∀ n : ℕ, Λs n ∈ EvenLat) (ht : Tendsto Λs atTop (nhds w)) :
    w ∈ EvenLat ∧ ∀ᶠ n in atTop, Λs n = w := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq 1 one_pos
  have hconst : ∀ n ≥ N, Λs n = Λs N := fun n hn => by
    have hd : ‖Λs n - Λs N‖ < 2 := by
      have := hN n hn N le_rfl; rw [dist_eq_norm] at this; linarith
    exact sub_eq_zero.mp (evenLat_eq_zero_of_norm_lt (sub_mem_evenLat (hmem n) (hmem N)) hd)
  have hev : ∀ᶠ n in atTop, Λs n = Λs N := Filter.eventually_atTop.mpr ⟨N, hconst⟩
  have hw : w = Λs N :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  rw [hw]; exact ⟨hmem N, hev⟩

lemma isClosed_evenLat : IsClosed EvenLat :=
  isSeqClosed_iff_isClosed.mp fun _ _ hm ht => (evenLat_eventually_const hm ht).1

lemma abs_det2_le (a b : ℂ) : |det2 a b| ≤ ‖a‖ * ‖b‖ := by
  unfold det2
  calc |(starRingEnd ℂ a * b).im|
      ≤ ‖starRingEnd ℂ a * b‖ := Complex.abs_im_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]

lemma det2_add_left (a₁ a₂ b : ℂ) : det2 (a₁ + a₂) b = det2 a₁ b + det2 a₂ b := by
  simp only [det2_eq, add_re, add_im]; ring

lemma det2_sub_left (a₁ a₂ b : ℂ) : det2 (a₁ - a₂) b = det2 a₁ b - det2 a₂ b := by
  simp only [det2_eq, sub_re, sub_im]; ring

lemma det2_add_right (a b₁ b₂ : ℂ) : det2 a (b₁ + b₂) = det2 a b₁ + det2 a b₂ := by
  simp only [det2_eq, add_re, add_im]; ring

lemma det2_sub_right (a b₁ b₂ : ℂ) : det2 a (b₁ - b₂) = det2 a b₁ - det2 a b₂ := by
  simp only [det2_eq, sub_re, sub_im]; ring

lemma det2_mul_real_left (r : ℝ) (a b : ℂ) : det2 ((r : ℂ) * a) b = r * det2 a b := by
  simp only [det2_eq, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring

lemma det2_mul_real_right (r : ℝ) (a b : ℂ) : det2 a ((r : ℂ) * b) = r * det2 a b := by
  simp only [det2_eq, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring

lemma det2_neg_I_mul_self (u : ℂ) : det2 (-I * u) u = ‖u‖ ^ 2 := by
  rw [det2_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring

lemma hasDerivAt_det2_left {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (hf : HasDerivAt f v s) (w : ℂ) :
    HasDerivAt (fun t => det2 (f t) w) (det2 v w) s := by
  have hre : HasDerivAt (fun t => (f t).re) v.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have him : HasDerivAt (fun t => (f t).im) v.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  have h : HasDerivAt (fun t => (f t).re * w.im - (f t).im * w.re) (v.re * w.im - v.im * w.re) s :=
    (hre.mul_const w.im).sub (him.mul_const w.re)
  simpa only [← det2_eq] using h

lemma evenLat_period_U {U : ℂ → ℂ} (hU2 : ∀ z, U (z + 2) = U z)
    (hU2I : ∀ z, U (z + 2 * I) = U z) {Λ : ℂ} (hΛ : Λ ∈ EvenLat) (z : ℂ) :
    U (z + Λ) = U z := by
  have hstep : ∀ {d : ℂ}, (∀ w, U (w + d) = U w) →
      ∀ (k : ℤ) (w : ℂ), U (w + (k : ℂ) * d) = U w := by
    intro d hd k
    have hnat : ∀ n : ℕ, ∀ w : ℂ, U (w + (n : ℂ) * d) = U w := fun n => by
      induction n with
      | zero => intro w; simp
      | succ n ih =>
        intro w
        rw [Nat.cast_succ, show w + ((n : ℂ) + 1) * d = (w + (n : ℂ) * d) + d by ring, hd, ih]
    cases k with
    | ofNat n => intro w; simpa using hnat n w
    | negSucc n =>
      intro w
      have h1 := hnat (n + 1) (w + (Int.negSucc n : ℂ) * d)
      rw [show w + (Int.negSucc n : ℂ) * d + ((n + 1 : ℕ) : ℂ) * d = w by
        rw [Int.cast_negSucc]; push_cast; ring] at h1
      exact h1.symm
  obtain ⟨m, n, rfl⟩ := hΛ
  calc U (z + latVec m n)
      = U ((z + (m : ℂ) * 2) + (n : ℂ) * (2 * I)) := by congr 1; simp only [latVec]; ring
    _ = U (z + (m : ℂ) * 2) := hstep hU2I n _
    _ = U z := hstep hU2 m z

lemma evenLat_period_flow {U : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    (hLip : ∀ z₁ z₂, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hU2 : ∀ z, U (z + 2) = U z) (hU2I : ∀ z, U (z + 2 * I) = U z)
    {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦd : ∀ t z, HasDerivAt (fun s => Φ s z) (U (Φ t z)) t)
    {Λ : ℂ} (hΛ : Λ ∈ EvenLat) (t : ℝ) (z : ℂ) :
    Φ t (z + Λ) = Φ t z + Λ :=
  ode_unique_global hL hLip (fun s => hΦd s (z + Λ))
    (fun s => by
      have h := (hΦd s z).add_const Λ
      rwa [← evenLat_period_U hU2 hU2I hΛ (Φ s z)] at h)
    (by rw [hΦ0, hΦ0]) t

lemma flow_unit_lip {U : ℂ → ℂ} (hUunit : ∀ z, ‖U z‖ = 1)
    {Φ : ℝ → ℂ → ℂ} (hΦd : ∀ t z, HasDerivAt (fun s => Φ s z) (U (Φ t z)) t)
    (t₁ t₂ : ℝ) (z : ℂ) :
    ‖Φ t₁ z - Φ t₂ z‖ ≤ |t₁ - t₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Φ s z) (C := 1)
    (fun s _ => (hΦd s z).hasDerivWithinAt)
    (fun s _ => (hUunit (Φ s z)).le) trivial trivial (x := t₂) (y := t₁)
  simpa only [one_mul, Real.norm_eq_abs] using h

lemma quasiPer_int {c : ℝ → ℂ} {Λ : ℂ} (hper : ∀ s : ℝ, c (s + 1) = c s + Λ)
    (k : ℤ) (s : ℝ) :
    c (s + (k : ℝ)) = c s + (k : ℂ) * Λ := by
  have hnat : ∀ n : ℕ, ∀ u : ℝ, c (u + (n : ℝ)) = c u + (n : ℂ) * Λ := fun n => by
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [Nat.cast_succ, show u + ((n : ℝ) + 1) = (u + (n : ℝ)) + 1 by ring, hper, ih]
      push_cast; ring
  cases k with
  | ofNat n => simpa using hnat n s
  | negSucc n =>
    have h1 := hnat (n + 1) (s + (Int.negSucc n : ℝ))
    rw [show s + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s by
      rw [Int.cast_negSucc]; push_cast; ring] at h1
    rw [h1, Int.cast_negSucc]; push_cast; ring

/-- Gluing monotonicity of a continuous real function across half-integer intervals `[k/2, (k+1)/2]`. -/
lemma monotone_of_half_int_deriv_nonneg {φ φ' : ℝ → ℝ} (hc : Continuous φ)
    (hd : ∀ k : ℤ, ∀ s ∈ Ioo ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      HasDerivAt φ (φ' s) s ∧ 0 ≤ φ' s) :
    Monotone φ := by
  have hpiece : ∀ k : ℤ, MonotoneOn φ (Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) := fun k =>
    monotoneOn_of_deriv_nonneg (convex_Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2))
      hc.continuousOn
      (fun s hs => by rw [interior_Icc] at hs; exact (hd k s hs).1.differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hd k s hs).1.deriv]; exact (hd k s hs).2)
  have hchain : ∀ (k : ℤ) (n : ℕ), φ ((k : ℝ) / 2) ≤ φ (((k : ℝ) + (n : ℝ)) / 2) := by
    intro k n; induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ih ?_
      have h1 := hpiece (k + (n : ℤ))
        (show ((k + (n : ℤ) : ℤ) : ℝ) / 2 ∈ Icc _ _ from ⟨le_rfl, by linarith⟩)
        (show (((k + (n : ℤ) : ℤ) : ℝ) + 1) / 2 ∈ Icc _ _ from ⟨by linarith, le_rfl⟩)
        (by linarith)
      push_cast at h1 ⊢
      convert h1 using 2; ring
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | _
  · exact le_rfl
  let ka : ℤ := ⌊2 * a⌋
  let kb : ℤ := ⌊2 * b⌋
  have ha1 : (ka : ℝ) / 2 ≤ a := by linarith [Int.floor_le (2 * a)]
  have ha2 : a ≤ ((ka : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * a)]
  have hb1 : (kb : ℝ) / 2 ≤ b := by linarith [Int.floor_le (2 * b)]
  have hb2 : b ≤ ((kb : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * b)]
  rcases eq_or_lt_of_le (Int.floor_mono (by linarith) : ka ≤ kb) with heq | hklt
  · have hke : (ka : ℝ) = (kb : ℝ) := by exact_mod_cast heq
    exact hpiece ka ⟨ha1, ha2⟩ ⟨by rwa [hke], by rwa [hke]⟩ hab
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (show ka + 1 ≤ kb from hklt))
    have hkb_eq : (kb : ℝ) = ((ka + 1 : ℤ) : ℝ) + (n : ℝ) := by
      rw [show kb = ka + 1 + (n : ℤ) by omega]; push_cast; ring
    have hs1 : φ a ≤ φ (((ka : ℝ) + 1) / 2) := hpiece ka ⟨ha1, ha2⟩ ⟨by linarith, le_rfl⟩ ha2
    have hs2 : φ (((ka : ℝ) + 1) / 2) ≤ φ ((kb : ℝ) / 2) := by
      have := hchain (ka + 1) n; rw [hkb_eq]; push_cast at this ⊢; exact this
    have hs3 : φ ((kb : ℝ) / 2) ≤ φ b := hpiece kb ⟨le_rfl, by linarith⟩ ⟨hb1, hb2⟩ hb1
    exact le_trans hs1 (le_trans hs2 hs3)

/-- Running-average mollification turning a continuous piecewise-`C^1` quasi-periodic transversal
`g : R -> C` into a globally `C^1` oriented quasi-periodic transversal `c : R -> C`. -/
lemma mollify_piecewise_transversal
    {U : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    {PFu : PlanarFlow} (hDu : PFu.D = univ) (hVu : PFu.V = U) (hnp_u : PFu.NoPeriodic)
    {g gDer : ℝ → ℂ} {Λ₁ : ℂ} (hΛ₁ : Λ₁ ∈ EvenLat)
    {σs cmin Kg : ℝ} (hσs_pm : σs = 1 ∨ σs = -1) (hcmin : 0 < cmin) (hKg : 0 < Kg)
    (hgc : Continuous g) (hg_per : ∀ s : ℝ, g (s + 1) = g s + Λ₁)
    (hg_inj : ∀ u v : ℝ, ∀ Λ ∈ EvenLat,
      g u = g v + Λ → ∃ k : ℤ, u - v = (k : ℝ) ∧ Λ = (k : ℂ) * Λ₁)
    (hg_piece : ∀ k : ℤ, ∀ s ∈ Ioo ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      HasDerivAt g (gDer s) s ∧ ‖gDer s‖ ≤ Kg ∧ cmin ≤ σs * det2 (gDer s) (U (g s))) :
    ∃ (c : ℝ → ℂ) (m₀ n₀ : ℤ),
      (m₀ ≠ 0 ∨ n₀ ≠ 0) ∧
      (∀ s : ℝ, c (s + 1) = c s + latVec m₀ n₀) ∧
      (∀ s : ℝ, HasDerivAt c (deriv c s) s) ∧
      Continuous (deriv c) ∧
      (∀ s : ℝ, 0 < det2 (deriv c s) (U (c s))) ∧
      ∀ s₁ s₂ : ℝ, ∀ m n : ℤ, c s₁ = c s₂ + latVec m n →
        ∃ k : ℤ, s₁ - s₂ = (k : ℝ) ∧ m = k * m₀ ∧ n = k * n₀ := by
  have hσs_abs : |σs| = 1 := by rcases hσs_pm with rfl | rfl <;> norm_num
  have hg_lip : ∀ x y : ℝ, ‖g y - g x‖ ≤ Kg * |y - x| := by
    have hord : ∀ x y : ℝ, x ≤ y → ‖g y - g x‖ ≤ Kg * (y - x) := fun x y hxy => by
      by_cases he : g y - g x = 0
      · rw [he, norm_zero]; exact mul_nonneg hKg.le (sub_nonneg.mpr hxy)
      let w : ℂ := -I * ((g y - g x) / (‖g y - g x‖ : ℂ))
      have hw : ‖w‖ = 1 := by simp [w, div_self (norm_ne_zero_iff.mpr he)]
      let φ : ℝ → ℝ := fun s => Kg * s - det2 w (g s)
      have hmono : Monotone φ := monotone_of_half_int_deriv_nonneg
        (by dsimp only [φ]; simp only [det2_eq]; fun_prop)
        fun k s hs => by
          obtain ⟨hd, hnb, _⟩ := hg_piece k s hs
          have hdw : HasDerivAt (fun t => det2 w (g t)) (det2 w (gDer s)) s := by
            have h1 : HasDerivAt (fun t => -det2 (g t) w) (-det2 (gDer s) w) s :=
              (hasDerivAt_det2_left hd w).neg
            rw [show (fun t => -det2 (g t) w) = fun t => det2 w (g t) by ext t; simp only [det2_eq]; ring,
              show -det2 (gDer s) w = det2 w (gDer s) by simp only [det2_eq]; ring] at h1
            exact h1
          have hlinK : HasDerivAt (fun t : ℝ => Kg * t) Kg s := by
            simpa using (hasDerivAt_id' s).const_mul Kg
          refine ⟨hlinK.sub hdw, ?_⟩
          have hb := abs_det2_le w (gDer s); rw [hw, one_mul] at hb
          linarith [(abs_le.mp (le_trans hb hnb)).2]
      have hle := hmono hxy; dsimp only [φ] at hle
      have hdet_eq : det2 w (g y) - det2 w (g x) = ‖g y - g x‖ := by
        rw [← det2_sub_right]
        set d := g y - g x
        have hn : 0 < ‖d‖ := norm_pos_iff.mpr he
        conv_lhs => arg 2; rw [show d = (‖d‖ : ℂ) * (d / (‖d‖ : ℂ)) by
          field_simp [Complex.ofReal_ne_zero.mpr hn.ne']]
        rw [det2_mul_real_right]; dsimp only [w]
        rw [det2_neg_I_mul_self, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hn, div_self hn.ne', one_pow, mul_one]
      linarith
    intro x y
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hord x y h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hord y x h
  have hg_chord : ∀ x y : ℝ, x ≤ y → ∀ z : ℂ,
      (∀ s ∈ Icc x y, ‖U (g s) - U z‖ ≤ cmin / (2 * Kg)) →
      (cmin / 2) * (y - x) ≤ σs * det2 (g y - g x) (U z) := by
    intro x y hxy z hclose
    let ψf : ℝ → ℝ := fun s => σs * det2 (g s) (U z) - (cmin / 2) * s
    have hψc : Continuous ψf := by dsimp only [ψf]; simp only [det2_eq]; fun_prop
    have hsub_p : ∀ a b : ℝ, a ≤ b → x ≤ a → b ≤ y →
        (∃ k : ℤ, (k : ℝ) / 2 ≤ a ∧ b ≤ ((k : ℝ) + 1) / 2) → ψf a ≤ ψf b := by
      rintro a b hab hxa hby ⟨k, hka, hkb⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hψc.continuousOn
        (fun s hs => ?_) (fun s hs => ?_) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      · rw [interior_Icc] at hs
        obtain ⟨hd, _, _⟩ := hg_piece k s ⟨lt_of_le_of_lt hka hs.1, lt_of_lt_of_le hs.2 hkb⟩
        exact (((hasDerivAt_det2_left hd (U z)).const_mul σs).sub
          ((hasDerivAt_id' s).const_mul (cmin / 2))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨hd, hnb, htr⟩ := hg_piece k s ⟨lt_of_le_of_lt hka hs.1, lt_of_lt_of_le hs.2 hkb⟩
        have hlinC : HasDerivAt (fun t : ℝ => cmin / 2 * t) (cmin / 2) s := by
          simpa using (hasDerivAt_id' s).const_mul (cmin / 2)
        have hψd : HasDerivAt ψf (σs * det2 (gDer s) (U z) - cmin / 2) s :=
          ((hasDerivAt_det2_left hd (U z)).const_mul σs).sub hlinC
        rw [hψd.deriv]
        have hsp : σs * det2 (gDer s) (U z) =
            σs * det2 (gDer s) (U (g s)) + σs * det2 (gDer s) (U z - U (g s)) := by
          rw [← mul_add, ← det2_add_right, add_sub_cancel]
        have herr : |σs * det2 (gDer s) (U z - U (g s))| ≤ cmin / 2 := by
          rw [abs_mul, hσs_abs, one_mul]
          refine le_trans (abs_det2_le _ _) ?_
          rw [norm_sub_rev]
          calc ‖gDer s‖ * ‖U (g s) - U z‖
              ≤ Kg * (cmin / (2 * Kg)) := mul_le_mul hnb
                (hclose s ⟨le_trans hxa hs.1.le, le_trans hs.2.le hby⟩) (norm_nonneg _) hKg.le
            _ = cmin / 2 := by field_simp [hKg.ne']
        rw [hsp]; linarith [(abs_le.mp herr).1]
    have hψ_le : ψf x ≤ ψf y := by
      let kx : ℤ := ⌊2 * x⌋; let ky : ℤ := ⌊2 * y⌋
      have hx1 : (kx : ℝ) / 2 ≤ x := by linarith [Int.floor_le (2 * x)]
      have hx2 : x ≤ ((kx : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * x)]
      have hy1 : (ky : ℝ) / 2 ≤ y := by linarith [Int.floor_le (2 * y)]
      have hy2 : y ≤ ((ky : ℝ) + 1) / 2 := by linarith [Int.lt_floor_add_one (2 * y)]
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (sub_nonneg.mpr (Int.floor_mono (by linarith) : kx ≤ ky))
      rcases n with _ | m
      · have hke : (kx : ℝ) = (ky : ℝ) := by exact_mod_cast (show kx = ky by omega)
        exact hsub_p x y hxy le_rfl le_rfl ⟨kx, hx1, by rwa [hke]⟩
      · have hky_eq : ky = kx + 1 + (m : ℤ) := by omega
        have hkxy : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast (show kx + 1 ≤ ky by omega)
        have hmid : ∀ r : ℕ, r ≤ m →
            ψf (((kx : ℝ) + 1) / 2) ≤ ψf (((kx : ℝ) + 1 + (r : ℝ)) / 2) := fun r => by
          induction r with
          | zero => intro _; simp
          | succ r ihr =>
            intro hrm
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            refine le_trans (ihr (by omega)) (hsub_p _ _
              (by push_cast; linarith) (by linarith) ?_
              ⟨kx + 1 + (r : ℤ), by push_cast; linarith, by push_cast; linarith⟩)
            have hrm' : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
            have hky' : (ky : ℝ) = (kx : ℝ) + 1 + (m : ℝ) := by rw [hky_eq]; push_cast; ring
            linarith
        refine le_trans (hsub_p x _ hx2 le_rfl (by linarith) ⟨kx, hx1, le_rfl⟩)
          (le_trans ?_ (hsub_p _ y hy1 (by linarith) le_rfl ⟨ky, le_rfl, hy2⟩))
        rw [show (ky : ℝ) = (kx : ℝ) + 1 + (m : ℝ) by rw [hky_eq]; push_cast; ring]
        exact hmid m le_rfl
    dsimp only [ψf] at hψ_le; rw [det2_sub_left]; linarith
  let cMol : ℝ → ℝ → ℂ := fun δ s => ((2 * δ)⁻¹ : ℂ) * ∫ τ in (s - δ)..(s + δ), g τ
  let cMol' : ℝ → ℝ → ℂ := fun δ s => ((2 * δ)⁻¹ : ℂ) * (g (s + δ) - g (s - δ))
  have hcMol_per : ∀ δ > 0, ∀ s : ℝ, cMol δ (s + 1) = cMol δ s + Λ₁ := fun δ hδ s => by
    dsimp only [cMol]
    have hcomp := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := s - δ) (b := s + δ)
    rw [show s + 1 - δ = s - δ + 1 by ring, show s + 1 + δ = s + δ + 1 by ring, ← hcomp,
      show (fun x : ℝ => g (x + 1)) = fun x : ℝ => g x + Λ₁ from funext hg_per,
      intervalIntegral.integral_add (hgc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, show s + δ - (s - δ) = 2 * δ by ring,
      Complex.real_smul, mul_add, ← mul_assoc]
    have h2d : ((2 * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at h2d ⊢; rw [inv_mul_cancel₀ h2d, one_mul]
  have hcMol_hd : ∀ δ > 0, ∀ s : ℝ, HasDerivAt (cMol δ) (cMol' δ s) s := fun δ _ s => by
    have hF : ∀ x : ℝ, HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..u, g τ) (g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 x)
        (hgc.stronglyMeasurableAtFilter volume (nhds x)) hgc.continuousAt
    have hp := hasDerivAt_comp_add_r (hF (s + δ))
    have hm : HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..(u - δ), g τ) (g (s - δ)) s := by
      simpa only [sub_eq_add_neg] using hasDerivAt_comp_add_r (hF (s + -δ))
    have hsubd : HasDerivAt (fun u : ℝ =>
        (∫ τ in (0 : ℝ)..(u + δ), g τ) - (∫ τ in (0 : ℝ)..(u - δ), g τ))
        (g (s + δ) - g (s - δ)) s := hp.sub hm
    exact (hsubd.const_mul ((2 * δ)⁻¹ : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by
        change cMol δ u = ((2 * δ)⁻¹ : ℂ) *
          ((∫ τ in (0 : ℝ)..(u + δ), g τ) - (∫ τ in (0 : ℝ)..(u - δ), g τ))
        dsimp only [cMol]
        rw [show (∫ τ in (u - δ)..(u + δ), g τ) =
          (∫ τ in (0 : ℝ)..(u + δ), g τ) - (∫ τ in (0 : ℝ)..(u - δ), g τ) by
          rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
            (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]])
  have hnorm_inv2 : ∀ {δ : ℝ}, 0 < δ → ‖((2 * δ)⁻¹ : ℂ)‖ = (2 * δ)⁻¹ := fun {δ} hδ => by
    have : ((2 * δ)⁻¹ : ℂ) = (((2 * δ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcMol_dist : ∀ δ > 0, ∀ s : ℝ, ‖cMol δ s - g s‖ ≤ Kg * δ := fun δ hδ s => by
    have hconst : g s = ((2 * δ)⁻¹ : ℂ) * ∫ _ in (s - δ)..(s + δ), g s := by
      rw [intervalIntegral.integral_const, show s + δ - (s - δ) = 2 * δ by ring,
        Complex.real_smul, ← mul_assoc]
      have h2d : ((2 * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at h2d ⊢; rw [inv_mul_cancel₀ h2d, one_mul]
    have hsub : cMol δ s - g s = ((2 * δ)⁻¹ : ℂ) * ∫ τ in (s - δ)..(s + δ), (g τ - g s) := by
      conv_lhs => arg 2; rw [hconst]
      dsimp only [cMol]
      rw [← mul_sub, intervalIntegral.integral_sub (hgc.intervalIntegrable _ _)
        intervalIntegrable_const]
    rw [hsub, norm_mul, hnorm_inv2 hδ]
    have hint : ‖∫ τ in (s - δ)..(s + δ), (g τ - g s)‖ ≤ (Kg * δ) * (2 * δ) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - δ) (b := s + δ) (C := Kg * δ) fun τ hτ => by
        rw [Set.uIoc_of_le (by linarith)] at hτ
        refine le_trans (hg_lip s τ) (mul_le_mul_of_nonneg_left ?_ hKg.le)
        rw [abs_le]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rwa [show s + δ - (s - δ) = 2 * δ by ring, abs_of_pos (by positivity)] at h
    calc (2 * δ)⁻¹ * ‖∫ τ in (s - δ)..(s + δ), (g τ - g s)‖
        ≤ (2 * δ)⁻¹ * ((Kg * δ) * (2 * δ)) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Kg * δ := by field_simp [hδ.ne']
  have hcMol'_norm : ∀ δ > 0, ∀ s : ℝ, ‖cMol' δ s‖ ≤ Kg := fun δ hδ s => by
    dsimp only [cMol']; rw [norm_mul, hnorm_inv2 hδ]
    have h1 : ‖g (s + δ) - g (s - δ)‖ ≤ Kg * (2 * δ) := by
      have := hg_lip (s - δ) (s + δ)
      rwa [show s + δ - (s - δ) = 2 * δ by ring, abs_of_pos (by positivity)] at this
    calc (2 * δ)⁻¹ * ‖g (s + δ) - g (s - δ)‖
        ≤ (2 * δ)⁻¹ * (Kg * (2 * δ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Kg := by field_simp [hδ.ne']
  let δ_tr : ℝ := cmin / (4 * L * Kg * Kg)
  have hδ_tr : 0 < δ_tr := div_pos hcmin (by positivity)
  have hcMol_tr : ∀ δ ∈ Ioc (0 : ℝ) δ_tr, ∀ s : ℝ,
      cmin / 2 ≤ σs * det2 (cMol' δ s) (U (cMol δ s)) := by
    intro δ hδ s
    have hch := hg_chord (s - δ) (s + δ) (by linarith [hδ.1]) (cMol δ s) fun τ hτ => by
      refine le_trans (hLip _ _) ?_
      have h1 : ‖g τ - cMol δ s‖ ≤ 2 * Kg * δ := by
        have ha := norm_sub_le_norm_sub_add_norm_sub (g τ) (g s) (cMol δ s)
        have hb : ‖g τ - g s‖ ≤ Kg * δ := le_trans (hg_lip s τ)
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) hKg.le)
        have hc : ‖g s - cMol δ s‖ ≤ Kg * δ := by rw [norm_sub_rev]; exact hcMol_dist δ hδ.1 s
        linarith
      calc L * ‖g τ - cMol δ s‖
          ≤ L * (2 * Kg * δ_tr) := mul_le_mul_of_nonneg_left
            (le_trans h1 (mul_le_mul_of_nonneg_left hδ.2 (by positivity))) hL.le
        _ = cmin / (2 * Kg) := by dsimp only [δ_tr]; field_simp [hL.ne', hKg.ne']; ring
    rw [show s + δ - (s - δ) = 2 * δ by ring] at hch
    dsimp only [cMol']
    rw [show ((2 * δ)⁻¹ : ℂ) = (((2 * δ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      det2_mul_real_left, show σs * ((2 * δ)⁻¹ * det2 (g (s + δ) - g (s - δ)) (U (cMol δ s))) =
        (2 * δ)⁻¹ * (σs * det2 (g (s + δ) - g (s - δ)) (U (cMol δ s))) by ring]
    have h2dp : 0 < 2 * δ := mul_pos two_pos hδ.1
    have h1 := mul_le_mul_of_nonneg_left hch (inv_pos.mpr h2dp).le
    have h2 : (2 * δ)⁻¹ * (cmin / 2 * (2 * δ)) = cmin / 2 := by field_simp [hδ.1.ne']
    linarith
  have hcMol_loc_inj : ∀ δ ∈ Ioc (0 : ℝ) δ_tr, ∀ x y : ℝ, x < y → y - x ≤ δ_tr →
      cMol δ x ≠ cMol δ y := by
    intro δ hδ x y hxy hle heq
    let ψ : ℝ → ℝ := fun s => σs * det2 (cMol δ s) (U (cMol δ x)) - (cmin / 4) * s
    have hψd : ∀ s ∈ Icc x y,
        HasDerivAt ψ (σs * det2 (cMol' δ s) (U (cMol δ x)) - cmin / 4) s ∧
        0 ≤ σs * det2 (cMol' δ s) (U (cMol δ x)) - cmin / 4 := fun s hs => by
      have hlin4 : HasDerivAt (fun t : ℝ => cmin / 4 * t) (cmin / 4) s := by
        simpa using (hasDerivAt_id' s).const_mul (cmin / 4)
      refine ⟨((hasDerivAt_det2_left (hcMol_hd δ hδ.1 s) _).const_mul σs).sub hlin4, ?_⟩
      have hsp : σs * det2 (cMol' δ s) (U (cMol δ x)) =
          σs * det2 (cMol' δ s) (U (cMol δ s)) +
          σs * det2 (cMol' δ s) (U (cMol δ x) - U (cMol δ s)) := by
        rw [← mul_add, ← det2_add_right, add_sub_cancel]
      have hcx : ‖cMol δ s - cMol δ x‖ ≤ Kg * δ_tr := by
        have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := cMol δ) (C := Kg) (fun u _ => (hcMol_hd δ hδ.1 u).hasDerivWithinAt)
          (fun u _ => hcMol'_norm δ hδ.1 u) trivial trivial (x := x) (y := s)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hm
        exact le_trans hm (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hKg.le)
      have herr : |σs * det2 (cMol' δ s) (U (cMol δ x) - U (cMol δ s))| ≤ cmin / 4 := by
        rw [abs_mul, hσs_abs, one_mul]
        refine le_trans (abs_det2_le _ _) ?_
        rw [norm_sub_rev]
        calc ‖cMol' δ s‖ * ‖U (cMol δ s) - U (cMol δ x)‖
            ≤ Kg * (L * (Kg * δ_tr)) := mul_le_mul (hcMol'_norm δ hδ.1 s)
              (le_trans (hLip _ _) (mul_le_mul_of_nonneg_left hcx hL.le))
              (norm_nonneg _) hKg.le
          _ = cmin / 4 := by dsimp only [δ_tr]; field_simp [hL.ne', hKg.ne']
      rw [hsp]; linarith [hcMol_tr δ hδ s, (abs_le.mp herr).1]
    have hleψ : ψ x ≤ ψ y := monotoneOn_of_deriv_nonneg (convex_Icc x y)
      (fun s hs => (hψd s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; exact (hψd s ⟨hs.1.le, hs.2.le⟩).1.differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hψd s ⟨hs.1.le, hs.2.le⟩).1.deriv]; exact (hψd s ⟨hs.1.le, hs.2.le⟩).2)
      ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.le
    dsimp only [ψ] at hleψ; rw [heq] at hleψ; nlinarith [hcmin, hxy]
  have hex_del : ∃ δ ∈ Ioc (0 : ℝ) δ_tr, ∀ u v : ℝ, ∀ Λ ∈ EvenLat,
      cMol δ u = cMol δ v + Λ → ∃ k : ℤ, u - v = (k : ℝ) ∧ Λ = (k : ℂ) * Λ₁ := by
    by_contra hno; push Not at hno
    let δs : ℕ → ℝ := fun n => δ_tr / ((n : ℝ) + 1)
    have hδs : ∀ n, δs n ∈ Ioc (0 : ℝ) δ_tr := fun n =>
      ⟨div_pos hδ_tr (by positivity),
       div_le_self hδ_tr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hδs_lim : Tendsto δs atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hnorm : ∀ n, ∃ (u v : ℝ) (Λ : ℂ), 0 ≤ u ∧ u < v ∧ v < 1 ∧ Λ ∈ EvenLat ∧
        cMol (δs n) u = cMol (δs n) v + Λ := fun n => by
      obtain ⟨u₀, v₀, Λ', hΛ', heq, hbad⟩ := hno (δs n) (hδs n)
      have hpZ := quasiPer_int (hcMol_per (δs n) (hδs n).1)
      let u₁ := Int.fract u₀; let v₁ := Int.fract v₀
      let Λ'' : ℂ := Λ' + ((⌊v₀⌋ - ⌊u₀⌋ : ℤ) : ℂ) * Λ₁
      have hΛ'' : Λ'' ∈ EvenLat := add_mem_evenLat hΛ' (zmul_mem_evenLat _ hΛ₁)
      have heq1 : cMol (δs n) u₁ = cMol (δs n) v₁ + Λ'' := by
        have hu := hpZ ⌊u₀⌋ u₁; have hv := hpZ ⌊v₀⌋ v₁
        rw [Int.fract_add_floor] at hu hv
        dsimp only [Λ'']; push_cast; linear_combination heq - hu + hv
      have hne1 : u₁ ≠ v₁ := fun huv => by
        rw [huv] at heq1
        have hΛ0 : Λ'' = 0 := by linear_combination -heq1
        refine hbad (⌊u₀⌋ - ⌊v₀⌋) ?_ ?_
        · dsimp only [u₁, v₁, Int.fract] at huv; push_cast; linarith
        · dsimp only [Λ''] at hΛ0; push_cast at hΛ0 ⊢; linear_combination hΛ0
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact ⟨u₁, v₁, Λ'', Int.fract_nonneg u₀, hlt, Int.fract_lt_one v₀, hΛ'', heq1⟩
      · exact ⟨v₁, u₁, -Λ'', Int.fract_nonneg v₀, hgt, Int.fract_lt_one u₀,
          neg_mem_evenLat hΛ'', by linear_combination -heq1⟩
    choose un vn Λn hun0 huv hvn1 hΛn heqn using hnorm
    obtain ⟨uLim, huLim, ψ1, hψ1m, hψ1t⟩ := isCompact_Icc.tendsto_subseq (x := un)
      fun n => ⟨hun0 n, (lt_trans (huv n) (hvn1 n)).le⟩
    obtain ⟨vLim, hvLim, ψ2, hψ2m, hψ2t⟩ := isCompact_Icc.tendsto_subseq (x := fun n => vn (ψ1 n))
      fun n => ⟨le_trans (hun0 _) (huv _).le, (hvn1 _).le⟩
    let idx : ℕ → ℕ := fun n => ψ1 (ψ2 n)
    have hut : Tendsto (fun n => un (idx n)) atTop (nhds uLim) := hψ1t.comp hψ2m.tendsto_atTop
    have hvt : Tendsto (fun n => vn (idx n)) atTop (nhds vLim) := hψ2t
    have hδt : Tendsto (fun n => δs (idx n)) atTop (nhds 0) :=
      hδs_lim.comp (hψ1m.comp hψ2m).tendsto_atTop
    have hcu : Tendsto (fun n => cMol (δs (idx n)) (un (idx n))) atTop (nhds (g uLim)) := by
      have hd : Tendsto (fun n => cMol (δs (idx n)) (un (idx n)) - g (un (idx n))) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => hcMol_dist _ (hδs _).1 _) (by simpa using hδt.const_mul Kg))
      simpa using hd.add ((hgc.tendsto uLim).comp hut)
    have hcv : Tendsto (fun n => cMol (δs (idx n)) (vn (idx n))) atTop (nhds (g vLim)) := by
      have hd : Tendsto (fun n => cMol (δs (idx n)) (vn (idx n)) - g (vn (idx n))) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => hcMol_dist _ (hδs _).1 _) (by simpa using hδt.const_mul Kg))
      simpa using hd.add ((hgc.tendsto vLim).comp hvt)
    have hΛt : Tendsto (fun n => Λn (idx n)) atTop (nhds (g uLim - g vLim)) :=
      (hcu.sub hcv).congr fun n => by linear_combination heqn (idx n)
    obtain ⟨hΛLim, hΛev⟩ := evenLat_eventually_const (fun n => hΛn (idx n)) hΛt
    obtain ⟨k, hk_uv, hk_Λ⟩ := hg_inj uLim vLim (g uLim - g vLim) hΛLim (by ring)
    have huv_le : uLim ≤ vLim :=
      le_of_tendsto_of_tendsto hut hvt (Filter.Eventually.of_forall fun n => (huv (idx n)).le)
    have hk_range : k = 0 ∨ k = -1 := by
      have z1 : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ (k : ℝ) by linarith [huLim.1, hvLim.2])
      have z2 : k ≤ 0 := by exact_mod_cast (show (k : ℝ) ≤ 0 by linarith)
      omega
    rcases hk_range with rfl | rfl
    · have hdiff0 : Tendsto (fun n => vn (idx n) - un (idx n)) atTop (nhds 0) := by
        simpa [show uLim = vLim by simp at hk_uv; linarith] using hvt.sub hut
      obtain ⟨n, hΛn0, hdl⟩ := (hΛev.and (hdiff0.eventually (Iio_mem_nhds hδ_tr))).exists
      have he := heqn (idx n); rw [hΛn0, hk_Λ] at he; simp at he
      exact hcMol_loc_inj _ (hδs _) _ _ (huv _) (le_of_lt hdl) he
    · have hdiff0 : Tendsto (fun n => un (idx n) - (vn (idx n) - 1)) atTop (nhds 0) := by
        rw [← show uLim - (vLim - 1) = 0 by push_cast at hk_uv; linarith]
        exact hut.sub (hvt.sub tendsto_const_nhds)
      obtain ⟨n, hΛnm, hdl⟩ := (hΛev.and (hdiff0.eventually (Iio_mem_nhds hδ_tr))).exists
      have he := heqn (idx n); rw [hΛnm, hk_Λ] at he
      have hvm := hcMol_per _ (hδs (idx n)).1 (vn (idx n) - 1); rw [sub_add_cancel] at hvm
      exact hcMol_loc_inj _ (hδs _) (vn (idx n) - 1) (un (idx n))
        (by linarith [hun0 (idx n), hvn1 (idx n)]) (le_of_lt hdl)
        (by push_cast at he; linear_combination -hvm - he)
  obtain ⟨δ₀, hδ₀, hcMol_inj⟩ := hex_del
  obtain ⟨m₁, n₁, hΛ₁_eq⟩ := hΛ₁
  let c : ℝ → ℂ := fun s => cMol δ₀ (σs * s)
  let m₀ : ℤ := if σs = 1 then m₁ else -m₁
  let n₀ : ℤ := if σs = 1 then n₁ else -n₁
  have hΛ₀_eq : latVec m₀ n₀ = (σs : ℂ) * Λ₁ := by
    rw [hΛ₁_eq]; dsimp only [m₀, n₀]
    rcases hσs_pm with rfl | rfl
    · simp
    · rw [if_neg (by norm_num), if_neg (by norm_num)]; simp [latVec_neg]
  have hc_per : ∀ s : ℝ, c (s + 1) = c s + latVec m₀ n₀ := fun s => by
    rw [hΛ₀_eq]; dsimp only [c]
    rcases hσs_pm with rfl | rfl
    · simpa using hcMol_per δ₀ hδ₀.1 s
    · have h := hcMol_per δ₀ hδ₀.1 (-s - 1); rw [show -s - 1 + 1 = -s by ring] at h
      rw [show (-1 : ℝ) * (s + 1) = -s - 1 by ring, show (-1 : ℝ) * s = -s by ring]; push_cast; linear_combination -h
  have hc_hd : ∀ s : ℝ, HasDerivAt c ((σs : ℂ) * cMol' δ₀ (σs * s)) s := fun s => by
    have h1 := (hcMol_hd δ₀ hδ₀.1 (σs * s)).scomp s
      (by simpa using (hasDerivAt_id' s).const_mul σs)
    simpa only [c, Complex.real_smul, Function.comp_def] using h1
  have hc_deriv : ∀ s : ℝ, deriv c s = (σs : ℂ) * cMol' δ₀ (σs * s) := fun s => (hc_hd s).deriv
  have hc_dc : Continuous (deriv c) := by
    rw [show deriv c = fun s => (σs : ℂ) * cMol' δ₀ (σs * s) from funext hc_deriv]
    dsimp only [cMol']; fun_prop
  have hc_tr : ∀ s : ℝ, 0 < det2 (deriv c s) (U (c s)) := fun s => by
    rw [hc_deriv s, det2_mul_real_left]
    exact lt_of_lt_of_le (half_pos hcmin) (hcMol_tr δ₀ hδ₀ (σs * s))
  have hc_inj_raw : ∀ u v : ℝ, ∀ Λ ∈ EvenLat, c u = c v + Λ →
      ∃ k : ℤ, u - v = (k : ℝ) ∧ Λ = (k : ℂ) * latVec m₀ n₀ := by
    intro u v Λ hΛ heq
    obtain ⟨k, hkuv, hkΛ⟩ := hcMol_inj (σs * u) (σs * v) Λ hΛ heq
    rcases hσs_pm with hσ1 | hσ1
    · rw [hσ1] at hkuv
      exact ⟨k, by linarith, by rw [hΛ₀_eq, hσ1, hkΛ]; simp⟩
    · rw [hσ1] at hkuv
      exact ⟨-k, by push_cast; linarith, by rw [hΛ₀_eq, hσ1, hkΛ]; push_cast; ring⟩
  have hmn_ne : m₀ ≠ 0 ∨ n₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have hΓ : SimpleClosedC1 c :=
      { periodic := fun s => by rw [hc_per s, h0.1, h0.2, latVec_zero, add_zero]
        deriv_cont := hc_dc
        hasDeriv := fun s => by rw [hc_deriv s]; exact hc_hd s
        deriv_ne := fun s h => (hc_tr s).ne' (by rw [h]; simp [det2_eq])
        inj_mod1 := fun u v h => by
          obtain ⟨k, hk, _⟩ := hc_inj_raw u v 0 zero_mem_evenLat (by simpa using h)
          exact ⟨k, hk⟩ }
    exact PFu.no_closed_transversal_univ hDu hnp_u hΓ (fun s => by rw [hVu]; exact hc_tr s)
  refine ⟨c, m₀, n₀, hmn_ne, hc_per, fun s => by rw [hc_deriv s]; exact hc_hd s,
    hc_dc, hc_tr, fun u v m n heq => ?_⟩
  obtain ⟨k, hkuv, hkΛ⟩ := hc_inj_raw u v (latVec m n) ⟨m, n, rfl⟩ heq
  rw [latVec_zmul] at hkΛ
  obtain ⟨hm, hn⟩ := latVec_inj hkΛ
  exact ⟨k, hkuv, hm, hn⟩

/-- Construction of a smooth `C^1` quasi-periodic closed transversal `c : R -> C` with non-zero
even-lattice period `Λ = latVec m₀ n₀ ≠ 0` for any `(2, 2i)`-periodic unit vector field `U`
without lattice-periodic orbits. -/
lemma norm_sub_chord_le {f f' : ℝ → ℂ} {v₀ : ℂ} {x y η : ℝ} (hxy : x ≤ y)
    (hd : ∀ s, HasDerivAt f (f' s) s) (hbd : ∀ s ∈ Icc x y, ‖f' s - v₀‖ ≤ η) :
    ‖(f y - f x) - ((y - x : ℝ) : ℂ) * v₀‖ ≤ η * (y - x) := by
  have hm := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f s - (s : ℂ) * v₀) (C := η)
    (fun s _ => ((hd s).sub (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v₀).congr_deriv
      (by simp))).hasDerivWithinAt)
    hbd ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
  have hsub : (f y - (y : ℂ) * v₀) - (f x - (x : ℂ) * v₀) =
      (f y - f x) - ((y - x : ℝ) : ℂ) * v₀ := by push_cast; ring
  have hr : ‖y - x‖ = y - x := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)]
  rwa [hsub, hr] at hm

lemma two_branch_det_contra {an bn : ℕ → ℝ} {v₁ v₂ : ℂ} (hdet : det2 v₁ v₂ ≠ 0)
    (hpos : ∀ᶠ n in atTop, 0 ≤ an n ∧ 0 ≤ bn n ∧ 0 < an n + bn n)
    (hsmall : ∀ η > 0, ∀ᶠ n in atTop,
      ‖(an n : ℂ) * v₁ + (bn n : ℂ) * v₂‖ ≤ η * (an n + bn n)) : False := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hpos
  let αn : ℕ → ℝ := fun k => an (k + N₀) / (an (k + N₀) + bn (k + N₀))
  obtain ⟨α, _, χ, hχm, hχt⟩ := isCompact_Icc.tendsto_subseq (x := αn) fun k => by
    obtain ⟨ha1, hb1, hs1⟩ := hN₀ (k + N₀) (by omega)
    exact ⟨div_nonneg ha1 hs1.le, (div_le_one hs1).mpr (by linarith)⟩
  have hlim : Tendsto (fun k => (αn (χ k) : ℂ) * v₁ + ((1 - αn (χ k) : ℝ) : ℂ) * v₂)
      atTop (nhds ((α : ℂ) * v₁ + ((1 - α : ℝ) : ℂ) * v₂)) :=
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hχt).mul_const v₁).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hχt)).mul_const v₂)
  have h0 : Tendsto (fun k => (αn (χ k) : ℂ) * v₁ + ((1 - αn (χ k) : ℝ) : ℂ) * v₂)
      atTop (nhds 0) := Metric.tendsto_nhds.mpr fun η hη => by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hsmall (η / 2) (half_pos hη))
    filter_upwards [hχm.tendsto_atTop.eventually (Filter.eventually_ge_atTop N₁)] with k hk
    set m := χ k + N₀
    obtain ⟨_, _, hsp⟩ := hN₀ m (by omega)
    have hsm := hN₁ m (by omega)
    have hsp_ne : an (χ k + N₀) + bn (χ k + N₀) ≠ 0 := hsp.ne'
    rw [dist_zero_right, show 1 - αn (χ k) = bn m / (an m + bn m) by
        dsimp only [αn, m]; field_simp [hsp_ne]; ring,
      show (αn (χ k) : ℂ) * v₁ + ((bn m / (an m + bn m) : ℝ) : ℂ) * v₂ =
        (((an m + bn m)⁻¹ : ℝ) : ℂ) * ((an m : ℂ) * v₁ + (bn m : ℂ) * v₂) by
        dsimp only [αn, m]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hsp]
    have hb : (an m + bn m)⁻¹ * ‖(an m : ℂ) * v₁ + (bn m : ℂ) * v₂‖ ≤ η / 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hsp]; exact hsm
    linarith
  have heq := tendsto_nhds_unique hlim h0
  have hd1 := congrArg (fun z => det2 z v₂) heq
  rw [det2_add_left, det2_mul_real_left, det2_mul_real_left, det2_self, mul_zero, add_zero,
    show det2 0 v₂ = 0 by simp [det2_eq]] at hd1
  have hα : α = 0 := (mul_eq_zero.mp hd1).resolve_right hdet
  rw [hα] at heq; simp at heq; exact hdet (by rw [heq]; simp [det2_eq])

lemma piecewise_eps_injective
    {U : ℂ → ℂ} (hUunit : ∀ z : ℂ, ‖U z‖ = 1)
    (hU2 : ∀ z : ℂ, U (z + 2) = U z) (hU2I : ∀ z : ℂ, U (z + 2 * I) = U z)
    {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ z, Φ 0 z = z) (hΦadd : ∀ t s z, Φ (t + s) z = Φ t (Φ s z))
    (hno_lat : ∀ z : ℂ, ∀ T : ℝ, 0 < T → ∀ Λ ∈ EvenLat, Φ T z ≠ z + Λ)
    {w0 e₁ Λ₁ : ℂ} (he₁ : ‖e₁‖ = 1) (hΛ₁ : Λ₁ ∈ EvenLat)
    {a₀ a s₁ s₂' T₁ E0 εT : ℝ} (ha_half : a ≤ 1 / 2)
    (hItr : ∀ s ∈ Ioo (-a₀) a₀, 0 < det2 e₁ (U (w0 + (s : ℂ) * e₁)))
    (hs₁a : |s₁| < a / 2) (hs₁_a0 : s₁ ∈ Ioo (-a₀) a₀) (hs_ne : s₂' ≠ s₁)
    (hJ_a0 : ∀ θ ∈ Icc (min s₁ s₂') (max s₁ s₂'), θ ∈ Ioo (-a₀) a₀)
    (hJ_half : ∀ θ ∈ Icc (min s₁ s₂') (max s₁ s₂'), θ ∈ Icc (-a / 2) (a / 2))
    (hT₁ : 0 < T₁) (hεT : 0 < εT)
    (hret1 : Φ T₁ (w0 + (s₁ : ℂ) * e₁) - Λ₁ = w0 + (s₂' : ℂ) * e₁)
    (hfree1 : ∀ t ∈ Ioo (0 : ℝ) T₁, ∀ Λ ∈ EvenLat,
      ∀ s ∈ Icc (min s₁ s₂') (max s₁ s₂'),
        Φ t (w0 + (s₁ : ℂ) * e₁) - Λ ≠ w0 + (s : ℂ) * e₁)
    {gC gA gB : ℝ → ℝ → ℂ}
    (hg_perZ : ∀ (ε : ℝ) (k : ℤ) (s : ℝ), gC ε (s + (k : ℝ)) = gC ε s + (k : ℂ) * Λ₁)
    (hg_on1 : ∀ ε, ∀ s ∈ Icc (0 : ℝ) (1 / 2), gC ε s = gA ε s)
    (hg_on2 : ∀ ε, ∀ s ∈ Icc (1 / 2 : ℝ) 1, gC ε s = gB ε s)
    (hg_cont : ∀ ε, Continuous (gC ε))
    (hg_unif : ∀ ε ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ‖gC ε s - gC 0 s‖ ≤ ε * E0)
    (hg0_1 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), gC 0 s = Φ (2 * T₁ * s) (w0 + (s₁ : ℂ) * e₁))
    (hg0_2 : ∀ s ∈ Icc (1 / 2 : ℝ) 1,
      gC 0 s = (w0 + (((2 - 2 * s) * s₂' + (2 * s - 1) * s₁ : ℝ) : ℂ) * e₁) + Λ₁)
    (chord1 : ∀ s₀ ∈ Icc (0 : ℝ) (1 / 2), ∀ η > 0, ∃ δ > 0,
      ∀ ε ∈ Ioc (0 : ℝ) δ, ∀ x y : ℝ, x ∈ Icc (0 : ℝ) (1 / 2) → y ∈ Icc (0 : ℝ) (1 / 2) →
      x ≤ y → |x - s₀| < δ → |y - s₀| < δ →
      ‖(gA ε y - gA ε x) -
        ((y - x : ℝ) : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s₀) (w0 + (s₁ : ℂ) * e₁)))‖ ≤
        η * (y - x))
    (chord2 : ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Ioc (0 : ℝ) δ, ∀ x y : ℝ, x ≤ y →
      ‖(gB ε y - gB ε x) - ((y - x : ℝ) : ℂ) * (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁)‖ ≤
        η * (y - x)) :
    ∃ ε ∈ Ioc (0 : ℝ) εT, ∀ u v : ℝ, ∀ Λ ∈ EvenLat,
      gC ε u = gC ε v + Λ → ∃ k : ℤ, u - v = (k : ℝ) ∧ Λ = (k : ℂ) * Λ₁ := by
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  have hgap : 0 < |s₁ - s₂'| := abs_pos.mpr (sub_ne_zero.mpr hs_ne.symm)
  let seg : ℝ → ℂ := fun s => w0 + (s : ℂ) * e₁
  let p₁ : ℂ := seg s₁
  let θfun : ℝ → ℝ := fun s => (2 - 2 * s) * s₂' + (2 * s - 1) * s₁
  have hθ_mem : ∀ s ∈ Icc (1 / 2 : ℝ) 1, θfun s ∈ Icc (min s₁ s₂') (max s₁ s₂') := fun s hs => by
    have h1 : 0 ≤ 2 - 2 * s := by linarith [hs.2]
    have h2 : 0 ≤ 2 * s - 1 := by linarith [hs.1]
    refine ⟨?_, ?_⟩
    · have a1 := mul_le_mul_of_nonneg_left (min_le_right s₁ s₂') h1
      have a2 := mul_le_mul_of_nonneg_left (min_le_left s₁ s₂') h2
      dsimp only [θfun]; linarith
    · have a1 := mul_le_mul_of_nonneg_left (le_max_right s₁ s₂') h1
      have a2 := mul_le_mul_of_nonneg_left (le_max_left s₁ s₂') h2
      dsimp only [θfun]; linarith
  by_contra hno_eps; push Not at hno_eps
  let εs : ℕ → ℝ := fun n => εT / ((n : ℝ) + 1)
  have hεs : ∀ n, εs n ∈ Ioc (0 : ℝ) εT := fun n =>
    ⟨div_pos hεT (by positivity),
     div_le_self hεT.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hεs_lim : Tendsto εs atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hnorm : ∀ n, ∃ (u v : ℝ) (Λ : ℂ), 0 ≤ u ∧ u < v ∧ v < 1 ∧ Λ ∈ EvenLat ∧
      gC (εs n) u = gC (εs n) v + Λ := fun n => by
    obtain ⟨u₀, v₀, Λ', hΛ', heq, hbad⟩ := hno_eps (εs n) (hεs n)
    let u₁ := Int.fract u₀; let v₁ := Int.fract v₀
    let Λ'' : ℂ := Λ' + ((⌊v₀⌋ - ⌊u₀⌋ : ℤ) : ℂ) * Λ₁
    have hΛ'' : Λ'' ∈ EvenLat := add_mem_evenLat hΛ' (zmul_mem_evenLat _ hΛ₁)
    have heq1 : gC (εs n) u₁ = gC (εs n) v₁ + Λ'' := by
      have hu := hg_perZ (εs n) ⌊u₀⌋ u₁; have hv := hg_perZ (εs n) ⌊v₀⌋ v₁
      rw [Int.fract_add_floor] at hu hv
      dsimp only [Λ'']; push_cast; linear_combination heq - hu + hv
    have hne1 : u₁ ≠ v₁ := fun huv => by
      rw [huv] at heq1
      have hΛ0 : Λ'' = 0 := by linear_combination -heq1
      refine hbad (⌊u₀⌋ - ⌊v₀⌋) ?_ ?_
      · dsimp only [u₁, v₁, Int.fract] at huv; push_cast; linarith
      · dsimp only [Λ''] at hΛ0; push_cast at hΛ0 ⊢; linear_combination hΛ0
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ⟨u₁, v₁, Λ'', Int.fract_nonneg u₀, hlt, Int.fract_lt_one v₀, hΛ'', heq1⟩
    · exact ⟨v₁, u₁, -Λ'', Int.fract_nonneg v₀, hgt, Int.fract_lt_one u₀,
        neg_mem_evenLat hΛ'', by linear_combination -heq1⟩
  choose un vn Λn hun0 huv hvn1 hΛn heqn using hnorm
  obtain ⟨uLim, huLim, ψ1, hψ1m, hψ1t⟩ := isCompact_Icc.tendsto_subseq (x := un)
    fun n => ⟨hun0 n, (lt_trans (huv n) (hvn1 n)).le⟩
  obtain ⟨vLim, hvLim, ψ2, hψ2m, hψ2t⟩ := isCompact_Icc.tendsto_subseq (x := fun n => vn (ψ1 n))
    fun n => ⟨le_trans (hun0 _) (huv _).le, (hvn1 _).le⟩
  let idx : ℕ → ℕ := fun n => ψ1 (ψ2 n)
  have hut : Tendsto (fun n => un (idx n)) atTop (nhds uLim) := hψ1t.comp hψ2m.tendsto_atTop
  have hvt : Tendsto (fun n => vn (idx n)) atTop (nhds vLim) := hψ2t
  have hεt : Tendsto (fun n => εs (idx n)) atTop (nhds 0) :=
    hεs_lim.comp (hψ1m.comp hψ2m).tendsto_atTop
  have huv_le : uLim ≤ vLim :=
    le_of_tendsto_of_tendsto hut hvt (Filter.Eventually.of_forall fun n => (huv (idx n)).le)
  have hgu : Tendsto (fun n => gC (εs (idx n)) (un (idx n))) atTop (nhds (gC 0 uLim)) := by
    have hd : Tendsto (fun n => gC (εs (idx n)) (un (idx n)) - gC 0 (un (idx n)))
        atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => hg_unif _ (hεs _).1.le _ ⟨hun0 _, (lt_trans (huv _) (hvn1 _)).le⟩)
        (by simpa using hεt.mul_const E0))
    simpa using hd.add (((hg_cont 0).tendsto uLim).comp hut)
  have hgv : Tendsto (fun n => gC (εs (idx n)) (vn (idx n))) atTop (nhds (gC 0 vLim)) := by
    have hd : Tendsto (fun n => gC (εs (idx n)) (vn (idx n)) - gC 0 (vn (idx n)))
        atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => hg_unif _ (hεs _).1.le _ ⟨le_trans (hun0 _) (huv _).le, (hvn1 _).le⟩)
        (by simpa using hεt.mul_const E0))
    simpa using hd.add (((hg_cont 0).tendsto vLim).comp hvt)
  have hΛt : Tendsto (fun n => Λn (idx n)) atTop (nhds (gC 0 uLim - gC 0 vLim)) :=
    (hgu.sub hgv).congr fun n => by linear_combination heqn (idx n)
  obtain ⟨hΛLim, hΛev⟩ := evenLat_eventually_const (fun n => hΛn (idx n)) hΛt
  set ΛLim : ℂ := gC 0 uLim - gC 0 vLim
  have heq0 : gC 0 uLim = gC 0 vLim + ΛLim := by dsimp only [ΛLim]; ring
  rcases eq_or_lt_of_le huv_le with rfl | hlt_uv
  · have hΛ0 : ΛLim = 0 := by dsimp only [ΛLim]; ring
    have hev_eq : ∀ᶠ n in atTop,
        gC (εs (idx n)) (un (idx n)) = gC (εs (idx n)) (vn (idx n)) := by
      filter_upwards [hΛev] with n hn
      have := heqn (idx n); rwa [hn, hΛ0, add_zero] at this
    let v₂ : ℂ := ((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁
    rcases lt_trichotomy uLim (1 / 2) with hu_lt | rfl | hu_gt
    · obtain ⟨δ, hδ, hch⟩ := chord1 uLim ⟨huLim.1, hu_lt.le⟩ T₁ hT₁
      obtain ⟨n, hgeq, hεd, hud, hvd⟩ := (hev_eq.and ((hεt.eventually (Iio_mem_nhds hδ)).and
        ((hut.eventually (Metric.ball_mem_nhds uLim (lt_min hδ (sub_pos.mpr hu_lt)))).and
         (hvt.eventually (Metric.ball_mem_nhds uLim (lt_min hδ (sub_pos.mpr hu_lt))))))).exists
      rw [Real.dist_eq] at hud hvd
      have huI : un (idx n) ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨hun0 _, by linarith [(abs_lt.mp (lt_of_lt_of_le hud (min_le_right _ _))).2]⟩
      have hvI : vn (idx n) ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨le_trans (hun0 _) (huv _).le,
         by linarith [(abs_lt.mp (lt_of_lt_of_le hvd (min_le_right _ _))).2]⟩
      have hc := hch _ ⟨(hεs _).1, le_of_lt hεd⟩ _ _ huI hvI (huv _).le
        (lt_of_lt_of_le hud (min_le_left _ _)) (lt_of_lt_of_le hvd (min_le_left _ _))
      rw [← hg_on1 _ _ hvI, ← hg_on1 _ _ huI, hgeq, sub_self, zero_sub, norm_neg,
        norm_mul, norm_mul, hUunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (huv _)), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * T₁)] at hc
      have hpos_m : 0 < T₁ * (vn (idx n) - un (idx n)) := mul_pos hT₁ (sub_pos.mpr (huv (idx n)))
      have hmul_eq : (vn (idx n) - un (idx n)) * (2 * T₁) = 2 * (T₁ * (vn (idx n) - un (idx n))) := by ring
      linarith
    · have hdet : det2 (((2 * T₁ : ℝ) : ℂ) * U (Φ T₁ p₁)) v₂ ≠ 0 := by
        dsimp only [v₂]
        rw [det2_mul_real_left, det2_mul_real_right,
          show Φ T₁ p₁ = seg s₂' + Λ₁ by linear_combination hret1,
          evenLat_period_U hU2 hU2I hΛ₁,
          show det2 (U (seg s₂')) e₁ = -det2 e₁ (U (seg s₂')) by simp only [det2_eq]; ring]
        have hpd := hItr s₂' (hJ_a0 s₂' ⟨min_le_right _ _, le_max_right _ _⟩)
        exact mul_ne_zero (by positivity)
          (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs_ne.symm)) (by linarith))
      let an : ℕ → ℝ := fun n => min (vn (idx n)) (1 / 2) - min (un (idx n)) (1 / 2)
      let bn : ℕ → ℝ := fun n => max (vn (idx n)) (1 / 2) - max (un (idx n)) (1 / 2)
      refine two_branch_det_contra (an := an) (bn := bn) hdet
        (Filter.Eventually.of_forall fun n => by
          have hlt := huv (idx n)
          refine ⟨sub_nonneg.mpr (min_le_min_right _ hlt.le),
            sub_nonneg.mpr (max_le_max_right _ hlt.le), ?_⟩
          dsimp only [an, bn]
          linarith [min_add_max (vn (idx n)) (1 / 2), min_add_max (un (idx n)) (1 / 2)])
        fun η hη => ?_
      obtain ⟨δ₁, hδ₁, hch1⟩ := chord1 (1 / 2) ⟨by norm_num, le_rfl⟩ (η / 2) (half_pos hη)
      obtain ⟨δ₂, hδ₂, hch2⟩ := chord2 (η / 2) (half_pos hη)
      filter_upwards [hev_eq, hεt.eventually (Iio_mem_nhds (lt_min hδ₁ hδ₂)),
        hut.eventually (Metric.ball_mem_nhds (1 / 2) hδ₁),
        hvt.eventually (Metric.ball_mem_nhds (1 / 2) hδ₁)] with n hgeq hεd hud hvd
      rw [Real.dist_eq] at hud hvd
      set x1 := min (un (idx n)) (1 / 2); set y1 := min (vn (idx n)) (1 / 2)
      set x2 := max (un (idx n)) (1 / 2); set y2 := max (vn (idx n)) (1 / 2)
      have hx1 : x1 ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_min (hun0 _) (by norm_num), min_le_right _ _⟩
      have hy1 : y1 ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨le_min (le_trans (hun0 _) (huv _).le) (by norm_num), min_le_right _ _⟩
      have hx2 : x2 ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (lt_trans (huv _) (hvn1 _)).le (by norm_num)⟩
      have hy2 : y2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_le (hvn1 _).le (by norm_num)⟩
      have hsplit0 : (gA (εs (idx n)) y1 - gA (εs (idx n)) x1) +
          (gB (εs (idx n)) y2 - gB (εs (idx n)) x2) = 0 := by
        rw [← hg_on1 _ _ hy1, ← hg_on1 _ _ hx1, ← hg_on2 _ _ hy2, ← hg_on2 _ _ hx2]
        by_cases h1 : vn (idx n) ≤ 1 / 2
        · have h2 : un (idx n) ≤ 1 / 2 := le_trans (huv _).le h1
          simp [x1, y1, x2, y2, min_eq_left h1, min_eq_left h2, max_eq_right h1, max_eq_right h2, hgeq]
        · by_cases h2 : 1 / 2 ≤ un (idx n)
          · have h1' : 1 / 2 ≤ vn (idx n) := le_trans h2 (huv _).le
            simp [x1, y1, x2, y2, min_eq_right h1', min_eq_right h2, max_eq_left h1', max_eq_left h2, hgeq]
          · push Not at h1 h2
            simp [x1, y1, x2, y2, min_eq_right h1.le, min_eq_left h2.le,
              max_eq_left h1.le, max_eq_right h2.le, hgeq]
      have hc1 := hch1 _ ⟨(hεs _).1, (lt_of_lt_of_le hεd (min_le_left _ _)).le⟩ x1 y1 hx1 hy1
        (min_le_min_right _ (huv _).le)
        (by dsimp only [x1]; by_cases h : un (idx n) ≤ 1 / 2
            · rwa [min_eq_left h]
            · rw [min_eq_right (le_of_not_ge h), sub_self, abs_zero]; exact hδ₁)
        (by dsimp only [y1]; by_cases h : vn (idx n) ≤ 1 / 2
            · rwa [min_eq_left h]
            · rw [min_eq_right (le_of_not_ge h), sub_self, abs_zero]; exact hδ₁)
      rw [show 2 * T₁ * (1 / 2 : ℝ) = T₁ by ring] at hc1
      have hc2 := hch2 _ ⟨(hεs _).1, (lt_of_lt_of_le hεd (min_le_right _ _)).le⟩ x2 y2
        (max_le_max_right _ (huv _).le)
      rw [show (an n : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U (Φ T₁ p₁)) + (bn n : ℂ) * v₂ =
        -(((gA (εs (idx n)) y1 - gA (εs (idx n)) x1) -
           ((y1 - x1 : ℝ) : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U (Φ T₁ p₁))) +
          ((gB (εs (idx n)) y2 - gB (εs (idx n)) x2) - ((y2 - x2 : ℝ) : ℂ) * v₂)) by
        dsimp only [an, bn, x1, y1, x2, y2] at hsplit0 ⊢; push_cast; linear_combination hsplit0, norm_neg]
      have htr := norm_add_le
        ((gA (εs (idx n)) y1 - gA (εs (idx n)) x1) -
          ((y1 - x1 : ℝ) : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U (Φ T₁ p₁)))
        ((gB (εs (idx n)) y2 - gB (εs (idx n)) x2) - ((y2 - x2 : ℝ) : ℂ) * v₂)
      change _ ≤ η / 2 * an n at hc1; change _ ≤ η / 2 * bn n at hc2
      have hann : 0 ≤ an n := sub_nonneg.mpr (min_le_min_right (1 / 2 : ℝ) (huv (idx n)).le)
      have hbnn : 0 ≤ bn n := sub_nonneg.mpr (max_le_max_right (1 / 2 : ℝ) (huv (idx n)).le)
      have hsum : η / 2 * (an n + bn n) ≤ η * (an n + bn n) := by
        have := mul_nonneg hη.le (add_nonneg hann hbnn); linarith
      linarith
    · obtain ⟨δ, hδ, hch2⟩ := chord2 |s₁ - s₂'| hgap
      obtain ⟨n, hgeq, hεd, hug⟩ := (hev_eq.and ((hεt.eventually (Iio_mem_nhds hδ)).and
        (hut.eventually (Ioi_mem_nhds hu_gt)))).exists
      have huI : un (idx n) ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨le_of_lt hug, (lt_trans (huv _) (hvn1 _)).le⟩
      have hvI : vn (idx n) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_trans huI.1 (huv _).le, (hvn1 _).le⟩
      have hc := hch2 (εs (idx n)) ⟨(hεs (idx n)).1, le_of_lt hεd⟩ (un (idx n)) (vn (idx n)) (huv (idx n)).le
      rw [← hg_on2 _ _ hvI, ← hg_on2 _ _ huI, hgeq, sub_self, zero_sub, norm_neg,
        norm_mul, norm_mul, he₁, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (huv _)), Complex.norm_real, Real.norm_eq_abs,
        abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hc
      have hpos_m : 0 < |s₁ - s₂'| * (vn (idx n) - un (idx n)) := mul_pos hgap (sub_pos.mpr (huv (idx n)))
      have hmul_eq : (vn (idx n) - un (idx n)) * (2 * |s₁ - s₂'|) = 2 * (|s₁ - s₂'| * (vn (idx n) - un (idx n))) := by ring
      linarith
  · by_cases hv_le : vLim ≤ 1 / 2
    · rw [hg0_1 uLim ⟨huLim.1, le_trans hlt_uv.le hv_le⟩,
          hg0_1 vLim ⟨le_trans huLim.1 hlt_uv.le, hv_le⟩] at heq0
      exact hno_lat _ (2 * T₁ * (vLim - uLim)) (mul_pos (by positivity) (sub_pos.mpr hlt_uv))
        (-ΛLim) (neg_mem_evenLat hΛLim) (by
          rw [← hΦadd, show 2 * T₁ * (vLim - uLim) + 2 * T₁ * uLim = 2 * T₁ * vLim by ring]
          linear_combination -heq0)
    · push Not at hv_le
      by_cases hu_ge : 1 / 2 ≤ uLim
      · rw [hg0_2 uLim ⟨hu_ge, le_trans hlt_uv.le hvLim.2⟩,
            hg0_2 vLim ⟨hv_le.le, hvLim.2⟩] at heq0
        have hΛeq : ΛLim = ((θfun uLim - θfun vLim : ℝ) : ℂ) * e₁ := by
          dsimp only [θfun]; push_cast at heq0 ⊢; linear_combination -heq0
        have hΛ0 : ΛLim = 0 := evenLat_eq_zero_of_norm_lt hΛLim (by
          rw [hΛeq, norm_mul, he₁, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          have h1 := hJ_half _ (hθ_mem uLim ⟨hu_ge, le_trans hlt_uv.le hvLim.2⟩)
          have h2 := hJ_half _ (hθ_mem vLim ⟨hv_le.le, hvLim.2⟩)
          exact ⟨by linarith [h1.1, h2.2, ha_half], by linarith [h1.2, h2.1, ha_half]⟩)
        rw [hΛ0] at hΛeq
        have hθeq : θfun uLim = θfun vLim :=
          sub_eq_zero.mp (Complex.ofReal_injective (by simpa [he₁_ne] using hΛeq.symm))
        dsimp only [θfun] at hθeq
        have : (uLim - vLim) * (s₁ - s₂') = 0 := by linarith
        exact hs_ne.symm (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
          (sub_ne_zero.mpr hlt_uv.ne)))
      · push Not at hu_ge
        rw [hg0_1 uLim ⟨huLim.1, hu_ge.le⟩, hg0_2 vLim ⟨hv_le.le, hvLim.2⟩] at heq0
        rcases eq_or_lt_of_le huLim.1 with hu0 | hu_pos
        · rw [← hu0, mul_zero, hΦ0] at heq0
          have hΛeq : Λ₁ + ΛLim = ((s₁ - θfun vLim : ℝ) : ℂ) * e₁ := by
            dsimp only [θfun]; push_cast at heq0 ⊢; linear_combination -heq0
          have hΛs : Λ₁ + ΛLim = 0 := evenLat_eq_zero_of_norm_lt
            (add_mem_evenLat hΛ₁ hΛLim) (by
              rw [hΛeq, norm_mul, he₁, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
              have h1 := abs_lt.mp hs₁a
              have h2 := hJ_half _ (hθ_mem vLim ⟨hv_le.le, hvLim.2⟩)
              exact ⟨by linarith [h1.1, h2.2, ha_half], by linarith [h1.2, h2.1, ha_half]⟩)
          have hΛm : ΛLim = -Λ₁ := by linear_combination hΛs
          rw [hΛs] at hΛeq
          have hθ1 : s₁ = θfun vLim :=
            sub_eq_zero.mp (Complex.ofReal_injective (by simpa [he₁_ne] using hΛeq.symm))
          have hv1 : vLim = 1 := by
            dsimp only [θfun] at hθ1
            have : (1 - vLim) * (s₁ - s₂') = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hs_ne.symm)]
          have hdet : det2 (((2 * T₁ : ℝ) : ℂ) * U p₁)
              (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁) ≠ 0 := by
            rw [det2_mul_real_left, det2_mul_real_right,
              show det2 (U p₁) e₁ = -det2 e₁ (U (seg s₁)) by
                dsimp only [p₁]; simp only [det2_eq]; ring]
            have hp := hItr s₁ hs₁_a0
            exact mul_ne_zero (by positivity)
              (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs_ne.symm)) (by linarith))
          let an : ℕ → ℝ := fun n => un (idx n)
          let bn : ℕ → ℝ := fun n => 1 - vn (idx n)
          refine two_branch_det_contra (an := an) (bn := bn) hdet
            (Filter.Eventually.of_forall fun n =>
              ⟨hun0 _, by linarith [hvn1 (idx n)], by linarith [hun0 (idx n), hvn1 (idx n)]⟩)
            fun η hη => ?_
          obtain ⟨δ₁, hδ₁, hch1⟩ := chord1 0 ⟨le_rfl, by norm_num⟩ (η / 2) (half_pos hη)
          obtain ⟨δ₂, hδ₂, hch2⟩ := chord2 (η / 2) (half_pos hη)
          rw [← hu0] at hut; rw [hv1] at hvt
          filter_upwards [hΛev, hεt.eventually (Iio_mem_nhds (lt_min hδ₁ hδ₂)),
            hut.eventually (Metric.ball_mem_nhds 0 (lt_min hδ₁ (by norm_num : (0 : ℝ) < 1 / 2))),
            hvt.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hΛeq_n hεd hud hvd
          rw [Real.dist_eq, sub_zero] at hud
          have huI : un (idx n) ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨hun0 _, (abs_lt.mp (lt_of_lt_of_le hud (min_le_right _ _))).2.le⟩
          have hvI : vn (idx n) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hvd, (hvn1 _).le⟩
          have hsplit0 : (gA (εs (idx n)) (un (idx n)) - gA (εs (idx n)) 0) +
              (gB (εs (idx n)) 1 - gB (εs (idx n)) (vn (idx n))) = 0 := by
            have he := heqn (idx n)
            rw [hΛeq_n, hΛm, hg_on1 _ _ huI, hg_on2 _ _ hvI] at he
            have hb1 : gB (εs (idx n)) 1 = gA (εs (idx n)) 0 + Λ₁ := by
              rw [← hg_on2 _ 1 ⟨by norm_num, le_rfl⟩, ← hg_on1 _ 0 ⟨le_rfl, by norm_num⟩,
                show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num, hg_perZ]; simp
            rw [hb1]
            linear_combination he
          have hc1 := hch1 _ ⟨(hεs _).1, (lt_of_lt_of_le hεd (min_le_left _ _)).le⟩
            0 (un (idx n)) ⟨le_rfl, by norm_num⟩ huI (hun0 _)
            (by simp [hδ₁]) (by rw [sub_zero]; exact lt_of_lt_of_le hud (min_le_left _ _))
          simp only [mul_zero, hΦ0, sub_zero] at hc1
          have hc2 := hch2 _ ⟨(hεs _).1, (lt_of_lt_of_le hεd (min_le_right _ _)).le⟩
            (vn (idx n)) 1 (hvn1 _).le
          rw [show (an n : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U p₁) +
              (bn n : ℂ) * (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁) =
              -(((gA (εs (idx n)) (un (idx n)) - gA (εs (idx n)) 0) -
                 (un (idx n) : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U p₁)) +
                ((gB (εs (idx n)) 1 - gB (εs (idx n)) (vn (idx n))) -
                 ((1 - vn (idx n) : ℝ) : ℂ) * (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁))) by
            dsimp only [an, bn]; push_cast; linear_combination hsplit0, norm_neg]
          have htr := norm_add_le
            ((gA (εs (idx n)) (un (idx n)) - gA (εs (idx n)) 0) -
              (un (idx n) : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U p₁))
            ((gB (εs (idx n)) 1 - gB (εs (idx n)) (vn (idx n))) -
              ((1 - vn (idx n) : ℝ) : ℂ) * (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁))
          change _ ≤ η / 2 * an n at hc1; change _ ≤ η / 2 * bn n at hc2
          have hsum : η / 2 * (an n + bn n) ≤ η * (an n + bn n) := by
            have : 0 ≤ an n + bn n := by dsimp only [an, bn]; linarith [hun0 (idx n), hvn1 (idx n)]
            have := mul_nonneg hη.le this; linarith
          linarith
        · exact hfree1 (2 * T₁ * uLim) ⟨by positivity, by have := mul_lt_mul_of_pos_left hu_ge (show 0 < 2 * T₁ by positivity); linarith⟩
            (Λ₁ + ΛLim) (add_mem_evenLat hΛ₁ hΛLim) (θfun vLim)
            (hθ_mem vLim ⟨hv_le.le, hvLim.2⟩) (by linear_combination heq0)

theorem exists_torus_transversal
    {U : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hUc1 : ContDiff ℝ 1 U)
    (hUunit : ∀ z : ℂ, ‖U z‖ = 1)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hU2 : ∀ z : ℂ, U (z + 2) = U z) (hU2I : ∀ z : ℂ, U (z + 2 * I) = U z)
    {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦd : ∀ t z, HasDerivAt (fun s => Φ s z) (U (Φ t z)) t)
    (hΦadd : ∀ t s z, Φ (t + s) z = Φ t (Φ s z))
    (hΦcont : Continuous (fun p : ℝ × ℂ => Φ p.1 p.2))
    (hno_per : ∀ z : ℂ, ∀ T : ℝ, 0 < T → ∀ m n : ℤ, Φ T z ≠ z + latVec m n) :
    ∃ (c : ℝ → ℂ) (m₀ n₀ : ℤ),
      (m₀ ≠ 0 ∨ n₀ ≠ 0) ∧
      (∀ s : ℝ, c (s + 1) = c s + latVec m₀ n₀) ∧
      (∀ s : ℝ, HasDerivAt c (deriv c s) s) ∧
      Continuous (deriv c) ∧
      (∀ s : ℝ, 0 < det2 (deriv c s) (U (c s))) ∧
      ∀ s₁ s₂ : ℝ, ∀ m n : ℤ, c s₁ = c s₂ + latVec m n →
        ∃ k : ℤ, s₁ - s₂ = (k : ℝ) ∧ m = k * m₀ ∧ n = k * n₀ := by
  have hUc : Continuous U := hUc1.continuous
  have hno_lat : ∀ z : ℂ, ∀ T : ℝ, 0 < T → ∀ Λ ∈ EvenLat, Φ T z ≠ z + Λ := by
    rintro z T hT _ ⟨m, n, rfl⟩; exact hno_per z T hT m n
  let PFu : PlanarFlow :=
    { D := univ
      isOpen_D := isOpen_univ
      V := U
      contOn_V := hUc.continuousOn
      ne_zero := fun z _ => norm_ne_zero_iff.mp (by rw [hUunit z]; exact one_ne_zero)
      ψ := Φ
      maps := fun _ _ _ => trivial
      zero := fun z _ => hΦ0 z
      add := fun t s z _ => hΦadd t s z
      hasDeriv := fun t z _ => hΦd t z
      cont := hΦcont.continuousOn }
  have hnp_u : PFu.NoPeriodic := fun z _ T hT heq =>
    hno_per z T hT 0 0 (by simpa [PFu, latVec_zero] using heq)
  let Λseq : ℕ → ℂ := fun n => latVec ⌊(Φ (n : ℝ) 0).re / 2⌋ ⌊(Φ (n : ℝ) 0).im / 2⌋
  have hΛseq : ∀ n : ℕ, Λseq n ∈ EvenLat := fun n => ⟨_, _, rfl⟩
  let zseq : ℕ → ℂ := fun n => Φ (n : ℝ) 0 - Λseq n
  let Box : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc 0 2 ×ˢ Icc 0 2)
  have hBoxc : IsCompact Box := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hzBox : ∀ n : ℕ, zseq n ∈ Box := fun n => by
    refine ⟨((zseq n).re, (zseq n).im), ⟨?_, ?_⟩, by apply Complex.ext <;> simp⟩
    · simp only [zseq, Λseq, sub_re, latVec_re]
      exact ⟨by linarith [Int.floor_le ((Φ (n : ℝ) 0).re / 2)],
        by linarith [Int.lt_floor_add_one ((Φ (n : ℝ) 0).re / 2)]⟩
    · simp only [zseq, Λseq, sub_im, latVec_im]
      exact ⟨by linarith [Int.floor_le ((Φ (n : ℝ) 0).im / 2)],
        by linarith [Int.lt_floor_add_one ((Φ (n : ℝ) 0).im / 2)]⟩
  obtain ⟨w0, _, φ, hφm, hφt⟩ := hBoxc.tendsto_subseq hzBox
  obtain ⟨e₁, a₀, he₁, ha₀, _, hItr, hhit, hiso⟩ := PFu.local_transversal (p₀ := w0) trivial
  have he₁_ne : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
  let a : ℝ := min a₀ (1 / 2)
  have ha : 0 < a := lt_min ha₀ (by norm_num)
  have ha_le0 : a ≤ a₀ := min_le_left _ _
  have ha_half : a ≤ 1 / 2 := min_le_right _ _
  let εh : ℝ := min (a / 2) (1 / 3)
  have hεh : 0 < εh := lt_min (half_pos ha) (by norm_num)
  obtain ⟨rh, hrh, hrhit⟩ := hhit 0 ⟨by linarith, by linarith⟩ εh hεh
  rw [show w0 + ((0 : ℝ) : ℂ) * e₁ = w0 by simp] at hrhit
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hφt.eventually (Metric.ball_mem_nhds w0 hrh))
  let k₁ : ℕ := N₀
  let k₂ : ℕ := N₀ + 2
  have hφ_gap : (φ k₁ : ℝ) + 2 ≤ (φ k₂ : ℝ) := by
    have h1 : φ k₁ < φ (N₀ + 1) := hφm (Nat.lt_succ_self N₀)
    have h2 : φ (N₀ + 1) < φ k₂ := hφm (Nat.lt_succ_self (N₀ + 1))
    exact_mod_cast (show φ k₁ + 2 ≤ φ k₂ by omega)
  obtain ⟨_, τ₁, hτ₁, s₁, _, hs₁ε, hhit₁⟩ := hrhit (zseq (φ k₁)) (hN₀ k₁ le_rfl)
  obtain ⟨_, τ₂, hτ₂, s₂, _, hs₂ε, hhit₂⟩ := hrhit (zseq (φ k₂)) (hN₀ k₂ (by omega))
  rw [sub_zero] at hs₁ε hs₂ε
  have hs₁a : |s₁| < a / 2 := lt_of_lt_of_le hs₁ε (min_le_left _ _)
  have hs₂a : |s₂| < a / 2 := lt_of_lt_of_le hs₂ε (min_le_left _ _)
  have hτ₁b : |τ₁| < 1 / 3 := lt_of_lt_of_le (abs_lt.mpr hτ₁) (min_le_right _ _)
  have hτ₂b : |τ₂| < 1 / 3 := lt_of_lt_of_le (abs_lt.mpr hτ₂) (min_le_right _ _)
  let seg : ℝ → ℂ := fun s => w0 + (s : ℂ) * e₁
  let p₁ : ℂ := seg s₁
  let T₀ : ℝ := ((φ k₂ : ℝ) + τ₂) - ((φ k₁ : ℝ) + τ₁)
  have hT₀ : 1 < T₀ := by
    dsimp only [T₀]; linarith [(abs_lt.mp hτ₁b).1, (abs_lt.mp hτ₁b).2,
      (abs_lt.mp hτ₂b).1, (abs_lt.mp hτ₂b).2]
  let Λ₀ : ℂ := Λseq (φ k₂) - Λseq (φ k₁)
  have hΛ₀ : Λ₀ ∈ EvenLat := sub_mem_evenLat (hΛseq _) (hΛseq _)
  have hret0 : Φ T₀ p₁ - Λ₀ = seg s₂ := by
    have h1 : p₁ = Φ ((φ k₁ : ℝ) + τ₁) 0 + (-Λseq (φ k₁)) := by
      have hh : Φ τ₁ (Φ (φ k₁ : ℝ) 0 + (-Λseq (φ k₁))) = p₁ := hhit₁
      rw [← hh, evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd (neg_mem_evenLat (hΛseq _)),
        ← hΦadd, add_comm τ₁]
    have h2 : seg s₂ = Φ ((φ k₂ : ℝ) + τ₂) 0 - Λseq (φ k₂) := by
      have hh : Φ τ₂ (Φ (φ k₂ : ℝ) 0 + (-Λseq (φ k₂))) = seg s₂ := hhit₂
      rw [← hh, evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd (neg_mem_evenLat (hΛseq _)),
        ← hΦadd, add_comm τ₂, sub_eq_add_neg]
    rw [h1, evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd (neg_mem_evenLat (hΛseq _)),
      ← hΦadd, show T₀ + ((φ k₁ : ℝ) + τ₁) = (φ k₂ : ℝ) + τ₂ by dsimp only [T₀]; ring, h2]
    dsimp only [Λ₀]; ring
  have hs₁_a0 : s₁ ∈ Ioo (-a₀) a₀ := by
    have := abs_lt.mp hs₁a; exact ⟨by linarith, by linarith⟩
  obtain ⟨η₀, hη₀, hiso₀⟩ := hiso p₁ trivial 0 s₁ hs₁_a0 (by change Φ 0 p₁ = seg s₁; rw [hΦ0])
  let η₁ : ℝ := min η₀ (1 / 2)
  have hη₁ : 0 < η₁ := lt_min hη₀ (by norm_num)
  have hshort_free : ∀ t ∈ Ioo (0 : ℝ) η₁, ∀ Λ ∈ EvenLat,
      ∀ s ∈ Icc (-a / 2) (a / 2), Φ t p₁ - Λ ≠ seg s := by
    intro t ht Λ hΛ s hs heq
    have ht_half : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have ht_η0 : t < η₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have hΛeq : Λ = (Φ t p₁ - p₁) + ((s₁ - s : ℝ) : ℂ) * e₁ := by
      dsimp only [p₁, seg] at heq ⊢; push_cast; linear_combination -heq
    have hΛn : ‖Λ‖ < 2 := by
      rw [hΛeq]
      have h1 := norm_add_le (Φ t p₁ - p₁) (((s₁ - s : ℝ) : ℂ) * e₁)
      have h2 : ‖Φ t p₁ - p₁‖ ≤ t := by
        have := flow_unit_lip hUunit hΦd t 0 p₁
        rwa [hΦ0, sub_zero, abs_of_pos ht.1] at this
      have h3 : ‖((s₁ - s : ℝ) : ℂ) * e₁‖ ≤ a := by
        rw [norm_mul, he₁, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have := abs_lt.mp hs₁a; constructor <;> linarith [hs.1, hs.2]
      linarith
    rw [evenLat_eq_zero_of_norm_lt hΛ hΛn, sub_zero] at heq
    exact hiso₀ t (by rw [sub_zero, abs_of_pos ht.1]; exact ht.1)
      (by rw [sub_zero, abs_of_pos ht.1]; exact ht_η0)
      s ⟨by linarith [hs.1], by linarith [hs.2]⟩ heq
  let slo : ℝ := min s₁ s₂
  let shi : ℝ := max s₁ s₂
  have hslo_hi : ∀ s ∈ Icc slo shi, s ∈ Icc (-a / 2) (a / 2) := fun s hs => by
    have h1 := abs_lt.mp hs₁a; have h2 := abs_lt.mp hs₂a
    exact ⟨le_trans (le_min (by linarith) (by linarith)) hs.1,
      le_trans hs.2 (max_le (by linarith) (by linarith))⟩
  let Eret : Set ℝ :=
    {t : ℝ | t ∈ Icc (η₁ / 2) T₀ ∧ ∃ Λ ∈ EvenLat, ∃ s ∈ Icc slo shi, Φ t p₁ - Λ = seg s}
  have hEret_ne : Eret.Nonempty :=
    ⟨T₀, ⟨by linarith [show η₁ ≤ 1 / 2 from min_le_right _ _], le_rfl⟩,
      Λ₀, hΛ₀, s₂, ⟨min_le_right _ _, le_max_right _ _⟩, hret0⟩
  have hEret_cl : IsClosed Eret := isSeqClosed_iff_isClosed.mp fun ts tLim hmem hts => by
    have htI : tLim ∈ Icc (η₁ / 2) T₀ := isClosed_Icc.mem_of_tendsto hts
      (Filter.Eventually.of_forall fun n => (hmem n).1)
    choose Λs hΛs ss hss heqs using fun n => (hmem n).2
    obtain ⟨sLim, hsLim, ψ, hψm, hψt⟩ := isCompact_Icc.tendsto_subseq hss
    have hΦt : Tendsto (fun n => Φ (ts (ψ n)) p₁) atTop (nhds (Φ tLim p₁)) :=
      (continuous_iff_continuousAt.mpr fun t => (hΦd t p₁).continuousAt).continuousAt.tendsto.comp
        (hts.comp hψm.tendsto_atTop)
    have hsegt : Tendsto (fun n => seg (ss (ψ n))) atTop (nhds (seg sLim)) :=
      ((by fun_prop : Continuous seg).tendsto sLim).comp hψt
    have hΛt : Tendsto (fun n => Λs (ψ n)) atTop (nhds (Φ tLim p₁ - seg sLim)) :=
      (hΦt.sub hsegt).congr fun n => by linear_combination heqs (ψ n)
    exact ⟨htI, Φ tLim p₁ - seg sLim,
      isClosed_evenLat.mem_of_tendsto hΛt (Filter.Eventually.of_forall fun n => hΛs (ψ n)),
      sLim, hsLim, by ring⟩
  obtain ⟨T₁, hT₁, Λ₁, hΛ₁, s₂', hs₂'I, hret1, hfree1⟩ :
      ∃ (T₁ : ℝ), 0 < T₁ ∧ ∃ Λ₁ ∈ EvenLat, ∃ s₂' ∈ Icc slo shi,
        Φ T₁ p₁ - Λ₁ = seg s₂' ∧
        ∀ t ∈ Ioo (0 : ℝ) T₁, ∀ Λ ∈ EvenLat,
          ∀ s ∈ Icc (min s₁ s₂') (max s₁ s₂'), Φ t p₁ - Λ ≠ seg s := by
    obtain ⟨hTI, Λ₁, hΛ₁, s₂', hs₂'I, hret1⟩ :=
      hEret_cl.csInf_mem hEret_ne ⟨η₁ / 2, fun _ h => h.1.1⟩
    refine ⟨sInf Eret, lt_of_lt_of_le (half_pos hη₁) hTI.1, Λ₁, hΛ₁, s₂', hs₂'I, hret1,
      fun t ht Λ hΛ s hs heq => ?_⟩
    have hs' : s ∈ Icc slo shi :=
      ⟨le_trans (le_min (min_le_left s₁ s₂) hs₂'I.1) hs.1,
       le_trans hs.2 (max_le (le_max_left s₁ s₂) hs₂'I.2)⟩
    by_cases hlt : t < η₁ / 2
    · exact hshort_free t ⟨ht.1, by linarith⟩ Λ hΛ s (hslo_hi s hs') heq
    · push Not at hlt
      exact not_lt.mpr (csInf_le ⟨η₁ / 2, fun _ h => h.1.1⟩
        (⟨⟨hlt, le_trans ht.2.le hTI.2⟩, Λ, hΛ, s, hs', heq⟩ : t ∈ Eret)) ht.2
  clear Eret hEret_ne hEret_cl hshort_free η₁ hη₁ η₀ hη₀ hiso₀ hret0 Λ₀ hΛ₀ T₀ hT₀
    hτ₁b hτ₂b hhit₁ hhit₂ τ₁ hτ₁ τ₂ hτ₂ hs₁ε hs₂ε hφ_gap hN₀ hrhit hhit hiso
  have hs_ne : s₂' ≠ s₁ := fun he => by
    rw [he] at hret1
    exact hno_lat p₁ T₁ hT₁ Λ₁ hΛ₁ (by change Φ T₁ p₁ = seg s₁ + Λ₁; linear_combination hret1)
  let Nv : ℝ → ℂ := fun t => -I * U (Φ t p₁)
  let Nv' : ℝ → ℂ := fun t => -I * fderiv ℝ U (Φ t p₁) (U (Φ t p₁))
  have hNv_unit : ∀ t : ℝ, ‖Nv t‖ = 1 := fun t => by simp [Nv, hUunit]
  have hNv_det : ∀ t : ℝ, det2 (Nv t) (U (Φ t p₁)) = 1 := fun t => by
    dsimp only [Nv]; rw [det2_neg_I_mul_self, hUunit, one_pow]
  have hNv_lip : ∀ t₁ t₂ : ℝ, ‖Nv t₁ - Nv t₂‖ ≤ L * |t₁ - t₂| := fun t₁ t₂ => by
    rw [show Nv t₁ - Nv t₂ = -I * (U (Φ t₁ p₁) - U (Φ t₂ p₁)) by dsimp only [Nv]; ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact le_trans (hLip _ _) (mul_le_mul_of_nonneg_left (flow_unit_lip hUunit hΦd t₁ t₂ p₁) hL.le)
  have hNv_d : ∀ t : ℝ, HasDerivAt Nv (Nv' t) t := fun t =>
    ((hUc1.differentiable (by simp) (Φ t p₁)).hasFDerivAt.comp_hasDerivAt t
      (hΦd t p₁)).const_mul (-I)
  have hNv_dnorm : ∀ t : ℝ, ‖Nv' t‖ ≤ L := fun t => by
    by_contra hgt; push Not at hgt
    obtain ⟨η, hη, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp (hNv_d t)) ((‖Nv' t‖ - L) / 2) (by linarith)
    have h1 := hsl (mem_compl_singleton_iff.mpr (half_pos hη).ne')
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη)
    rw [dist_eq_norm] at h1
    have hq : ‖(η / 2)⁻¹ • (Nv (t + η / 2) - Nv t)‖ ≤ L := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hη)]
      have hl := hNv_lip (t + η / 2) t
      rw [show t + η / 2 - t = η / 2 by ring, abs_of_pos (half_pos hη)] at hl
      calc (η / 2)⁻¹ * ‖Nv (t + η / 2) - Nv t‖
          ≤ (η / 2)⁻¹ * (L * (η / 2)) := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = L := by field_simp [hη.ne']
    have htr := norm_sub_le_norm_sub_add_norm_sub (Nv' t) ((η / 2)⁻¹ • (Nv (t + η / 2) - Nv t)) 0
    rw [sub_zero, sub_zero, norm_sub_rev] at htr; linarith
  let M : ℝ := 4 * L + 2
  have hMp : 0 < M := by positivity
  let σs : ℝ := if s₂' < s₁ then 1 else -1
  have hσs_pm : σs = 1 ∨ σs = -1 := by
    dsimp only [σs]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hσs_sq : σs * σs = 1 := by rcases hσs_pm with h | h <;> rw [h] <;> norm_num
  have hσs_abs : |σs| = 1 := by rcases hσs_pm with h | h <;> rw [h] <;> norm_num
  have hgap : 0 < |s₁ - s₂'| := abs_pos.mpr (sub_ne_zero.mpr hs_ne.symm)
  have hσs_diff : σs * (s₁ - s₂') = |s₁ - s₂'| := by
    dsimp only [σs]; split_ifs with h
    · rw [one_mul, abs_of_pos (sub_pos.mpr h)]
    · rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp h) hs_ne.symm))]
  let Jseg : Set ℝ := Icc (min s₁ s₂') (max s₁ s₂')
  have hJ_a0 : ∀ θ ∈ Jseg, θ ∈ Ioo (-a₀) a₀ := fun θ hθ => by
    have h2 : θ ∈ Icc (-a / 2) (a / 2) := hslo_hi θ
      ⟨le_trans (le_min (min_le_left s₁ s₂) hs₂'I.1) hθ.1, le_trans hθ.2 (max_le (le_max_left s₁ s₂) hs₂'I.2)⟩
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨θmin, hθmin, hμmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨s₁, min_le_left _ _, le_max_left _ _⟩
    (show Continuous (fun θ : ℝ => det2 e₁ (U (seg θ))) by
      simp only [det2_eq]; fun_prop).continuousOn
  let μ₀ : ℝ := det2 e₁ (U (seg θmin))
  have hμ₀ : 0 < μ₀ := hItr θmin (hJ_a0 θmin hθmin)
  let E_exp : ℝ := Real.exp (M * T₁)
  have hE_pos : 0 < E_exp := Real.exp_pos _
  let θfun : ℝ → ℝ := fun s => (2 - 2 * s) * s₂' + (2 * s - 1) * s₁
  have hθ_mem : ∀ s ∈ Icc (1 / 2 : ℝ) 1, θfun s ∈ Jseg := fun s hs => by
    dsimp only [θfun, Jseg]
    have h1 : 0 ≤ 2 - 2 * s := by linarith [hs.2]
    have h2 : 0 ≤ 2 * s - 1 := by linarith [hs.1]
    exact ⟨by nlinarith [min_le_left s₁ s₂', min_le_right s₁ s₂'],
      by nlinarith [le_max_left s₁ s₂', le_max_right s₁ s₂']⟩
  let g₁ : ℝ → ℝ → ℂ := fun ε s =>
    Φ (2 * T₁ * s) p₁ + ((σs * ε * Real.exp (2 * M * T₁ * s) : ℝ) : ℂ) * Nv (2 * T₁ * s)
  let g₂ : ℝ → ℝ → ℂ := fun ε s =>
    ((2 - 2 * s : ℝ) : ℂ) * g₁ ε (1 / 2) + ((2 * s - 1 : ℝ) : ℂ) * (g₁ ε 0 + Λ₁)
  let g₀ : ℝ → ℝ → ℂ := fun ε s => if s ≤ 1 / 2 then g₁ ε s else g₂ ε s
  let gCurve : ℝ → ℝ → ℂ := fun ε s => g₀ ε (Int.fract s) + (⌊s⌋ : ℂ) * Λ₁
  have hg_per : ∀ ε s, gCurve ε (s + 1) = gCurve ε s + Λ₁ := fun ε s => by
    simp only [gCurve, Int.fract_add_one, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  have hg_perZ : ∀ ε (k : ℤ) s, gCurve ε (s + (k : ℝ)) = gCurve ε s + (k : ℂ) * Λ₁ :=
    fun ε => quasiPer_int (hg_per ε)
  have hg_on1 : ∀ ε, ∀ s ∈ Icc (0 : ℝ) (1 / 2), gCurve ε s = g₁ ε s := fun ε s hs => by
    have hlt1 : s < 1 := by linarith [hs.2]
    have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [hs.1], by norm_num; exact hlt1⟩
    dsimp only [gCurve, g₀]
    rw [Int.fract_eq_self.mpr ⟨hs.1, hlt1⟩, hfl, if_pos hs.2]; simp
  have hg_on2 : ∀ ε, ∀ s ∈ Icc (1 / 2 : ℝ) 1, gCurve ε s = g₂ ε s := fun ε s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [hg_on1 ε (1 / 2) ⟨by norm_num, le_rfl⟩]; dsimp only [g₂]; norm_num
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt1
      · simp only [gCurve, Int.fract_one, Int.floor_one, Int.cast_one, one_mul, g₀, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, g₂]; push_cast; ring
      · have hs0 : 0 ≤ s := by linarith
        have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [hs0], by norm_num; exact hlt1⟩
        dsimp only [gCurve, g₀]
        rw [Int.fract_eq_self.mpr ⟨hs0, hlt1⟩, hfl, if_neg (not_le.mpr hgt)]; simp
  have hg₁_err : ∀ ε ≥ 0, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ‖g₁ ε s - Φ (2 * T₁ * s) p₁‖ ≤ ε * E_exp := fun ε hε s hs => by
    rw [show g₁ ε s - Φ (2 * T₁ * s) p₁ =
      ((σs * ε * Real.exp (2 * M * T₁ * s) : ℝ) : ℂ) * Nv (2 * T₁ * s) by dsimp only [g₁]; ring,
      norm_mul, hNv_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, hσs_abs, one_mul, abs_of_nonneg hε, abs_of_pos (Real.exp_pos _)]
    have hMT : 2 * M * T₁ * s ≤ M * T₁ := by
      have := mul_le_mul_of_nonneg_left hs.2 (mul_pos hMp hT₁).le; linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMT) hε
  have hg₂_base : ∀ s : ℝ,
      ((2 - 2 * s : ℝ) : ℂ) * Φ T₁ p₁ + ((2 * s - 1 : ℝ) : ℂ) * (p₁ + Λ₁) =
        seg (θfun s) + Λ₁ := fun s => by
    rw [show Φ T₁ p₁ = seg s₂' + Λ₁ by linear_combination hret1]
    dsimp only [p₁, seg, θfun]; push_cast; ring
  have hg₂_err : ∀ ε ≥ 0, ∀ s ∈ Icc (1 / 2 : ℝ) 1,
      ‖g₂ ε s - (seg (θfun s) + Λ₁)‖ ≤ ε * E_exp := fun ε hε s hs => by
    have h1 : 0 ≤ 2 - 2 * s := by linarith [hs.2]
    have h2 : 0 ≤ 2 * s - 1 := by linarith [hs.1]
    have heq : g₂ ε s - (seg (θfun s) + Λ₁) =
        ((2 - 2 * s : ℝ) : ℂ) * (g₁ ε (1 / 2) - Φ T₁ p₁) +
        ((2 * s - 1 : ℝ) : ℂ) * (g₁ ε 0 - p₁) := by
      have hb := hg₂_base s
      have he1 : g₂ ε s = ((2 - 2 * s : ℝ) : ℂ) * g₁ ε (1 / 2) +
          ((2 * s - 1 : ℝ) : ℂ) * (g₁ ε 0 + Λ₁) := rfl
      rw [he1]; push_cast at hb ⊢; linear_combination hb
    have he1 : ‖g₁ ε (1 / 2) - Φ T₁ p₁‖ ≤ ε * E_exp := by
      have h := hg₁_err ε hε (1 / 2) ⟨by norm_num, le_rfl⟩
      rwa [show 2 * T₁ * (1 / 2 : ℝ) = T₁ by ring] at h
    have he0 : ‖g₁ ε 0 - p₁‖ ≤ ε * E_exp := by
      simpa [hΦ0] using hg₁_err ε hε 0 ⟨le_rfl, by norm_num⟩
    rw [heq]
    calc ‖((2 - 2 * s : ℝ) : ℂ) * (g₁ ε (1 / 2) - Φ T₁ p₁) +
            ((2 * s - 1 : ℝ) : ℂ) * (g₁ ε 0 - p₁)‖
        ≤ (2 - 2 * s) * ‖g₁ ε (1 / 2) - Φ T₁ p₁‖ + (2 * s - 1) * ‖g₁ ε 0 - p₁‖ := by
          refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
      _ ≤ (2 - 2 * s) * (ε * E_exp) + (2 * s - 1) * (ε * E_exp) :=
          add_le_add (mul_le_mul_of_nonneg_left he1 h1) (mul_le_mul_of_nonneg_left he0 h2)
      _ = ε * E_exp := by ring
  have hg_unif : ∀ ε ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ‖gCurve ε s - gCurve 0 s‖ ≤ ε * E_exp := by
    intro ε hε s hs
    by_cases hle : s ≤ 1 / 2
    · rw [hg_on1 ε s ⟨hs.1, hle⟩, hg_on1 0 s ⟨hs.1, hle⟩, show g₁ 0 s = Φ (2 * T₁ * s) p₁ by simp [g₁]]
      exact hg₁_err ε hε s ⟨hs.1, hle⟩
    · push Not at hle
      rw [hg_on2 ε s ⟨hle.le, hs.2⟩, hg_on2 0 s ⟨hle.le, hs.2⟩,
        show g₂ 0 s = seg (θfun s) + Λ₁ by
          rw [← hg₂_base s]
          have h0a : g₁ 0 (1 / 2) = Φ T₁ p₁ := by
            dsimp only [g₁]; rw [show 2 * T₁ * (1 / 2 : ℝ) = T₁ by ring]; simp
          have h0b : g₁ 0 0 = p₁ := by simp [g₁, hΦ0]
          dsimp only [g₂]; rw [h0a, h0b]]
      exact hg₂_err ε hε s ⟨hle.le, hs.2⟩
  let g₁' : ℝ → ℝ → ℂ := fun ε s =>
    let τ := 2 * T₁ * s
    ((2 * T₁ : ℝ) : ℂ) * U (Φ τ p₁) +
      ((2 * M * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv τ +
      ((2 * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv' τ
  let g₂' : ℝ → ℂ := fun ε => ((2 : ℝ) : ℂ) * ((g₁ ε 0 + Λ₁) - g₁ ε (1 / 2))
  have hg₁_hd : ∀ ε s, HasDerivAt (g₁ ε) (g₁' ε s) s := fun ε s => by
    have hlin : HasDerivAt (fun u : ℝ => 2 * T₁ * u) (2 * T₁) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * T₁)
    have hlinM : HasDerivAt (fun u : ℝ => 2 * M * T₁ * u) (2 * M * T₁) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * M * T₁)
    have hdΦ := (hΦd (2 * T₁ * s) p₁).scomp s hlin
    have hdec := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hlinM.exp.const_mul (σs * ε))
    have hdN := (hNv_d (2 * T₁ * s)).scomp s hlin
    refine (hdΦ.add (hdec.mul hdN)).congr_deriv ?_
    change _ = ((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s) p₁) +
      ((2 * M * T₁ * σs * ε * Real.exp (M * (2 * T₁ * s)) : ℝ) : ℂ) * Nv (2 * T₁ * s) +
      ((2 * T₁ * σs * ε * Real.exp (M * (2 * T₁ * s)) : ℝ) : ℂ) * Nv' (2 * T₁ * s)
    simp only [Complex.real_smul, Function.comp_apply, Complex.ofRealCLM_apply]
    rw [show M * (2 * T₁ * s) = 2 * M * T₁ * s by ring]
    push_cast; ring
  have hg₂_hd : ∀ ε s, HasDerivAt (g₂ ε) (g₂' ε) s := fun ε s => by
    have hr1 : HasDerivAt (fun u : ℝ => 2 - 2 * u) (-2) s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).const_sub 2
    have hr2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const 1
    have h1 : HasDerivAt (fun u : ℝ => ((2 - 2 * u : ℝ) : ℂ)) ((-2 : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr1
    have h2 : HasDerivAt (fun u : ℝ => ((2 * u - 1 : ℝ) : ℂ)) ((2 : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr2
    refine ((h1.mul_const _).add (h2.mul_const _)).congr_deriv ?_
    dsimp only [g₂']; push_cast; ring
  have hg₂'_err : ∀ ε ≥ 0,
      ‖g₂' ε - ((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁‖ ≤ 4 * ε * E_exp := fun ε hε => by
    have heq : g₂' ε - ((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁ =
        ((2 : ℝ) : ℂ) * ((g₁ ε 0 - p₁) - (g₁ ε (1 / 2) - Φ T₁ p₁)) := by
      dsimp only [g₂', p₁, seg]
      rw [show Φ T₁ p₁ = w0 + (s₂' : ℂ) * e₁ + Λ₁ by dsimp only [seg] at hret1; linear_combination hret1]
      push_cast; ring
    have he1 : ‖g₁ ε (1 / 2) - Φ T₁ p₁‖ ≤ ε * E_exp := by
      have h := hg₁_err ε hε (1 / 2) ⟨by norm_num, le_rfl⟩
      rwa [show 2 * T₁ * (1 / 2 : ℝ) = T₁ by ring] at h
    have he0 : ‖g₁ ε 0 - p₁‖ ≤ ε * E_exp := by
      simpa [hΦ0] using hg₁_err ε hε 0 ⟨le_rfl, by norm_num⟩
    rw [heq, norm_mul, show ‖((2 : ℝ) : ℂ)‖ = 2 by norm_num]
    linarith [norm_sub_le (g₁ ε 0 - p₁) (g₁ ε (1 / 2) - Φ T₁ p₁)]
  have hg₁'_err : ∀ ε ≥ 0, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ‖g₁' ε s - ((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s) p₁)‖ ≤
        2 * T₁ * (M + L) * ε * E_exp := fun ε hε s hs => by
    set τ := 2 * T₁ * s
    have hexp : Real.exp (M * τ) ≤ E_exp :=
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left hs.2 (mul_pos hMp hT₁).le; dsimp only [τ]; linarith)
    have heq : g₁' ε s - ((2 * T₁ : ℝ) : ℂ) * U (Φ τ p₁) =
        ((2 * M * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv τ +
        ((2 * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv' τ := by dsimp only [g₁']; ring
    rw [heq]
    have hn1 : ‖((2 * M * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv τ‖ ≤
        2 * T₁ * M * ε * E_exp := by
      rw [norm_mul, hNv_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        show 2 * M * T₁ * σs * ε * Real.exp (M * τ) =
          σs * (2 * T₁ * M * ε * Real.exp (M * τ)) by ring,
        abs_mul, hσs_abs, one_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hn2 : ‖((2 * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv' τ‖ ≤
        2 * T₁ * L * ε * E_exp := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show 2 * T₁ * σs * ε * Real.exp (M * τ) = σs * (2 * T₁ * ε * Real.exp (M * τ)) by ring,
        abs_mul, hσs_abs, one_mul, abs_of_nonneg (by positivity)]
      calc (2 * T₁ * ε * Real.exp (M * τ)) * ‖Nv' τ‖
          ≤ (2 * T₁ * ε * E_exp) * L :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
              (hNv_dnorm τ) (norm_nonneg _) (by positivity)
        _ = 2 * T₁ * L * ε * E_exp := by ring
    linarith [norm_add_le (((2 * M * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv τ)
      (((2 * T₁ * σs * ε * Real.exp (M * τ) : ℝ) : ℂ) * Nv' τ)]
  have hg_cont : ∀ ε, Continuous (gCurve ε) := fun ε => by
    have hg1c : Continuous (g₁ ε) := continuous_iff_continuousAt.mpr fun s => (hg₁_hd ε s).continuousAt
    have hg2c : Continuous (g₂ ε) := continuous_iff_continuousAt.mpr fun s => (hg₂_hd ε s).continuousAt
    have glue_Icc : ∀ {f : ℝ → ℂ} {x y z : ℝ}, x ≤ y → y ≤ z →
        ContinuousOn f (Icc x y) → ContinuousOn f (Icc y z) → ContinuousOn f (Icc x z) := by
      intro f x y z hxy hyz h1 h2 s hs
      have hun : Icc x z = Icc x y ∪ Icc y z := by
        ext u; simp only [mem_Icc, mem_union]; constructor
        · intro h; by_cases hle : u ≤ y
          · exact Or.inl ⟨h.1, hle⟩
          · exact Or.inr ⟨by linarith, h.2⟩
        · rintro (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rcases lt_trichotomy s y with hlt | rfl | hgt
      · exact (h1 s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
          (by filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with u hu1 hu2
              exact ⟨hu1.1, hu2.le⟩)
      · rw [hun]; exact (h1 s ⟨hxy, le_rfl⟩).union (h2 s ⟨le_rfl, hyz⟩)
      · exact (h2 s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin
          (by filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with u hu1 hu2
              exact ⟨hu2.le, hu1.2⟩)
    have hpc1 : ∀ m : ℤ, ContinuousOn (gCurve ε) (Icc (m : ℝ) ((m : ℝ) + 1 / 2)) := fun m =>
      ((hg1c.comp (continuous_id.sub continuous_const)).add continuous_const).continuousOn.congr
        fun s hs => by
          have h1 := hg_perZ ε m (s - (m : ℝ)); rw [sub_add_cancel] at h1
          rw [h1, hg_on1 ε (s - (m : ℝ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩]; rfl
    have hpc2 : ∀ m : ℤ, ContinuousOn (gCurve ε) (Icc ((m : ℝ) + 1 / 2) ((m : ℝ) + 1)) := fun m =>
      ((hg2c.comp (continuous_id.sub continuous_const)).add continuous_const).continuousOn.congr
        fun s hs => by
          have h1 := hg_perZ ε m (s - (m : ℝ)); rw [sub_add_cancel] at h1
          rw [h1, hg_on2 ε (s - (m : ℝ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩]; rfl
    have hunit : ∀ m : ℤ, ContinuousOn (gCurve ε) (Icc (m : ℝ) ((m : ℝ) + 1)) := fun m =>
      glue_Icc (by linarith) (by linarith) (hpc1 m) (hpc2 m)
    refine continuous_iff_continuousAt.mpr fun s₀ => ?_
    let k : ℤ := ⌊s₀⌋
    have hm1 : ContinuousOn (gCurve ε) (Icc ((k : ℝ) - 1) (k : ℝ)) := by
      have := hunit (k - 1); push_cast at this; rwa [sub_add_cancel] at this
    exact (glue_Icc (by linarith) (by linarith) hm1 (hunit k)).continuousAt
      (Icc_mem_nhds (by linarith [Int.floor_le s₀]) (by linarith [Int.lt_floor_add_one s₀]))
  let ε_top : ℝ := min (1 / (4 * L * E_exp))
    (|s₁ - s₂'| * μ₀ / ((4 + 2 * |s₁ - s₂'| * L) * E_exp + 1))
  have hε_top : 0 < ε_top := lt_min (div_pos one_pos (by positivity))
    (div_pos (mul_pos hgap hμ₀) (by positivity))
  have htr_g₁ : ∀ ε ∈ Ioc (0 : ℝ) ε_top, ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      2 * T₁ * ε ≤ σs * det2 (g₁' ε s) (U (g₁ ε s)) := by
    intro ε hε s hs
    set τ := 2 * T₁ * s
    set r := Real.exp (M * τ)
    have hr_pos : 0 < r := Real.exp_pos _
    have hε_pos : 0 < ε := hε.1
    have hr1 : 1 ≤ r := Real.one_le_exp (mul_nonneg hMp.le
      (by dsimp only [τ]; exact mul_nonneg (by positivity) hs.1.le))
    have hrE : r ≤ E_exp := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hs.2.le (mul_pos hMp hT₁).le; dsimp only [τ]; linarith)
    have hLε : L * ε * r ≤ 1 / 4 := by
      have h2 := (le_div_iff₀ (by positivity)).mp
        (le_trans hε.2 (min_le_left _ _) : ε ≤ 1 / (4 * L * E_exp))
      have h3 : L * ε * r ≤ L * ε * E_exp := mul_le_mul_of_nonneg_left hrE (mul_pos hL hε_pos).le
      linarith
    set Δu : ℂ := U (g₁ ε s) - U (Φ τ p₁)
    have hΔu : ‖Δu‖ ≤ L * ε * r := by
      have heq : g₁ ε s - Φ τ p₁ = ((σs * ε * r : ℝ) : ℂ) * Nv τ := by
        dsimp only [g₁, r, τ]; rw [show M * (2 * T₁ * s) = 2 * M * T₁ * s by ring]; ring
      refine le_trans (hLip _ _) ?_
      rw [heq, norm_mul, hNv_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, hσs_abs, one_mul, abs_of_pos hε.1, abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by ring)
    have hexp_det : σs * det2 (g₁' ε s) (U (g₁ ε s)) =
        2 * T₁ * σs * det2 (U (Φ τ p₁)) Δu +
        2 * T₁ * M * ε * r * (1 + det2 (Nv τ) Δu) +
        2 * T₁ * ε * r * det2 (Nv' τ) (U (g₁ ε s)) := by
      have hUeq : U (g₁ ε s) = U (Φ τ p₁) + Δu := by dsimp only [Δu]; ring
      change σs * det2 (((2 * T₁ : ℝ) : ℂ) * U (Φ τ p₁) +
        ((2 * M * T₁ * σs * ε * r : ℝ) : ℂ) * Nv τ +
        ((2 * T₁ * σs * ε * r : ℝ) : ℂ) * Nv' τ) (U (g₁ ε s)) = _
      rw [det2_add_left, det2_add_left, det2_mul_real_left, det2_mul_real_left, det2_mul_real_left]
      have hd1 : det2 (U (Φ τ p₁)) (U (g₁ ε s)) = det2 (U (Φ τ p₁)) Δu := by
        rw [hUeq, det2_add_right, det2_self, zero_add]
      have hd2 : det2 (Nv τ) (U (g₁ ε s)) = 1 + det2 (Nv τ) Δu := by
        rw [hUeq, det2_add_right, hNv_det]
      rw [hd1, hd2]
      linear_combination (2 * T₁ * M * ε * r * (1 + det2 (Nv τ) Δu) +
        2 * T₁ * ε * r * det2 (Nv' τ) (U (g₁ ε s))) * hσs_sq
    have hb1 : |σs * det2 (U (Φ τ p₁)) Δu| ≤ L * ε * r := by
      rw [abs_mul, hσs_abs, one_mul]
      have := abs_det2_le (U (Φ τ p₁)) Δu; rw [hUunit, one_mul] at this; exact le_trans this hΔu
    have hb2 : |det2 (Nv τ) Δu| ≤ 1 / 4 := by
      have := abs_det2_le (Nv τ) Δu; rw [hNv_unit, one_mul] at this
      exact le_trans (le_trans this hΔu) hLε
    have hb3 : |det2 (Nv' τ) (U (g₁ ε s))| ≤ L := by
      have := abs_det2_le (Nv' τ) (U (g₁ ε s)); rw [hUunit, mul_one] at this
      exact le_trans this (hNv_dnorm τ)
    have h2Tεr : 0 < 2 * T₁ * ε * r := by positivity
    have hb1' : -(2 * T₁ * L * ε * r) ≤ 2 * T₁ * σs * det2 (U (Φ τ p₁)) Δu := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hb1).1 (mul_pos two_pos hT₁).le; linarith
    have hb2' : 2 * T₁ * M * ε * r * (3 / 4) ≤ 2 * T₁ * M * ε * r * (1 + det2 (Nv τ) Δu) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hb2).1]) (by positivity)
    have hb3' : -(2 * T₁ * ε * r * L) ≤ 2 * T₁ * ε * r * det2 (Nv' τ) (U (g₁ ε s)) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hb3).1 h2Tεr.le; linarith
    have hcomb : 2 * T₁ * ε * r ≤
        -(2 * T₁ * L * ε * r) + 2 * T₁ * M * ε * r * (3 / 4) - 2 * T₁ * ε * r * L := by
      have hm : (1 : ℝ) ≤ -L + M * (3 / 4) - L := by dsimp only [M]; linarith
      have := mul_le_mul_of_nonneg_left hm h2Tεr.le; linarith
    have hbase : 2 * T₁ * ε ≤ 2 * T₁ * ε * r := by
      simpa using mul_le_mul_of_nonneg_left hr1 (show 0 ≤ 2 * T₁ * ε by positivity)
    rw [hexp_det]; linarith
  have htr_g₂ : ∀ ε ∈ Ioc (0 : ℝ) ε_top, ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      |s₁ - s₂'| * μ₀ ≤ σs * det2 (g₂' ε) (U (g₂ ε s)) := by
    intro ε hε s hs
    have hsI : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    set dr : ℂ := g₂' ε - ((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁
    set du : ℂ := U (g₂ ε s) - U (seg (θfun s) + Λ₁)
    have hdr : ‖dr‖ ≤ 4 * ε * E_exp := hg₂'_err ε hε.1.le
    have hdu : ‖du‖ ≤ L * (ε * E_exp) :=
      le_trans (hLip _ _) (mul_le_mul_of_nonneg_left (hg₂_err ε hε.1.le s hsI) hL.le)
    have hUper : U (seg (θfun s) + Λ₁) = U (seg (θfun s)) := evenLat_period_U hU2 hU2I hΛ₁ _
    have hsplit : σs * det2 (g₂' ε) (U (g₂ ε s)) =
        2 * |s₁ - s₂'| * det2 e₁ (U (seg (θfun s))) +
        2 * |s₁ - s₂'| * det2 e₁ du +
        σs * det2 dr (U (g₂ ε s)) := by
      have h1 : g₂' ε = ((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁ + dr := by dsimp only [dr]; ring
      have h2 : det2 e₁ (U (g₂ ε s)) = det2 e₁ (U (seg (θfun s))) + det2 e₁ du := by
        rw [show U (g₂ ε s) = U (seg (θfun s)) + du by rw [← hUper]; dsimp only [du]; ring,
          det2_add_right]
      rw [h1, det2_add_left, det2_mul_real_left, h2]
      linear_combination (2 * det2 e₁ (U (seg (θfun s))) + 2 * det2 e₁ du) * hσs_diff
    have hb1 : |2 * |s₁ - s₂'| * det2 e₁ du| ≤ 2 * |s₁ - s₂'| * L * ε * E_exp := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * |s₁ - s₂'|)]
      have h := abs_det2_le e₁ du; rw [he₁, one_mul] at h
      have := mul_le_mul_of_nonneg_left (le_trans h hdu) (show 0 ≤ 2 * |s₁ - s₂'| by positivity); linarith
    have hb2 : |σs * det2 dr (U (g₂ ε s))| ≤ 4 * ε * E_exp := by
      rw [abs_mul, hσs_abs, one_mul]
      have h := abs_det2_le dr (U (g₂ ε s)); rw [hUunit, mul_one] at h
      exact le_trans h hdr
    have hεb : (4 + 2 * |s₁ - s₂'| * L) * E_exp * ε ≤ |s₁ - s₂'| * μ₀ := by
      have h2 := (le_div_iff₀' (by positivity)).mp (le_trans hε.2 (min_le_right _ _))
      linarith [hε.1]
    have hmain : 2 * |s₁ - s₂'| * μ₀ ≤ 2 * |s₁ - s₂'| * det2 e₁ (U (seg (θfun s))) :=
      mul_le_mul_of_nonneg_left (hμmin (hθ_mem s hsI)) (by positivity)
    rw [hsplit]; linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).1]
  have hg0_1 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), gCurve 0 s = Φ (2 * T₁ * s) p₁ := fun s hs => by
    rw [hg_on1 0 s hs]; simp [g₁]
  have hg0_2 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, gCurve 0 s = seg (θfun s) + Λ₁ := fun s hs => by
    rw [hg_on2 0 s hs, ← hg₂_base s]; dsimp only [g₂, g₁]
    rw [show 2 * T₁ * (1 / 2 : ℝ) = T₁ by ring]; simp [hΦ0]
  have chord1 : ∀ s₀ ∈ Icc (0 : ℝ) (1 / 2), ∀ η > 0, ∃ δ > 0,
      ∀ ε ∈ Ioc (0 : ℝ) δ, ∀ x y : ℝ, x ∈ Icc (0 : ℝ) (1 / 2) → y ∈ Icc (0 : ℝ) (1 / 2) →
      x ≤ y → |x - s₀| < δ → |y - s₀| < δ →
      ‖(g₁ ε y - g₁ ε x) -
        ((y - x : ℝ) : ℂ) * (((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s₀) p₁))‖ ≤
        η * (y - x) := by
    intro s₀ _ η hη
    have hcont : Continuous (fun s : ℝ => ((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s) p₁)) :=
      continuous_const.mul (hUc.comp ((continuous_iff_continuousAt.mpr fun t =>
        (hΦd t p₁).continuousAt).comp (by fun_prop)))
    obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := s₀))
      (η / 2) (half_pos hη)
    let δ : ℝ := min δ₁ ((η / 2) / (2 * T₁ * (M + L) * E_exp + 1))
    refine ⟨δ, lt_min hδ₁ (div_pos (half_pos hη) (by positivity)),
      fun ε hε x y hx hy hxy hxs hys => ?_⟩
    set v₀ : ℂ := ((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s₀) p₁)
    have hbd : ∀ s ∈ Icc x y, ‖g₁' ε s - v₀‖ ≤ η := fun s hs => by
      have h1 := hg₁'_err ε hε.1.le s ⟨le_trans hx.1 hs.1, le_trans hs.2 hy.2⟩
      have hεb : 2 * T₁ * (M + L) * ε * E_exp ≤ η / 2 := by
        have ha2 := (le_div_iff₀' (by positivity)).mp (le_trans hε.2 (min_le_right _ _))
        have : 2 * T₁ * (M + L) * ε * E_exp = (2 * T₁ * (M + L) * E_exp) * ε := by ring
        linarith [hε.1]
      have hsδ : |s - s₀| < δ₁ := lt_of_lt_of_le
        (abs_lt.mpr ⟨by linarith [(abs_lt.mp hxs).1, hs.1],
          by linarith [(abs_lt.mp hys).2, hs.2]⟩) (min_le_left _ _)
      have h2 : ‖((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s) p₁) - v₀‖ < η / 2 := by
        simpa [dist_eq_norm, Real.dist_eq] using hc hsδ
      linarith [norm_sub_le_norm_sub_add_norm_sub (g₁' ε s)
        (((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * s) p₁)) v₀]
    exact norm_sub_chord_le hxy (hg₁_hd ε) hbd
  have chord2 : ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Ioc (0 : ℝ) δ, ∀ x y : ℝ, x ≤ y →
      ‖(g₂ ε y - g₂ ε x) - ((y - x : ℝ) : ℂ) * (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁)‖ ≤
        η * (y - x) := fun η hη =>
    ⟨η / (4 * E_exp + 1), div_pos hη (by positivity), fun ε hε x y hxy => by
      rw [show g₂ ε y - g₂ ε x = ((y - x : ℝ) : ℂ) * g₂' ε by dsimp only [g₂, g₂']; push_cast; ring,
        show ((y - x : ℝ) : ℂ) * g₂' ε -
          ((y - x : ℝ) : ℂ) * (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁) =
          ((y - x : ℝ) : ℂ) * (g₂' ε - ((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]
      refine mul_le_mul_of_nonneg_right (le_trans (hg₂'_err ε hε.1.le) ?_) (sub_nonneg.mpr hxy)
      have := (le_div_iff₀' (by positivity)).mp hε.2
      have : 4 * ε * E_exp = 4 * E_exp * ε := by ring
      linarith [hε.1]⟩
  have hJ_half : ∀ θ ∈ Icc (min s₁ s₂') (max s₁ s₂'), θ ∈ Icc (-a / 2) (a / 2) := fun θ hθ =>
    hslo_hi θ ⟨le_trans (le_min (min_le_left s₁ s₂) hs₂'I.1) hθ.1,
      le_trans hθ.2 (max_le (le_max_left s₁ s₂) hs₂'I.2)⟩
  obtain ⟨ε₀, hε₀, hg_inj⟩ := piecewise_eps_injective hUunit hU2 hU2I hΦ0 hΦadd hno_lat
    he₁ hΛ₁ ha_half hItr hs₁a hs₁_a0 hs_ne hJ_a0 hJ_half hT₁ hε_top hret1 hfree1
    hg_perZ hg_on1 hg_on2 hg_cont hg_unif hg0_1 hg0_2 chord1 chord2
  have hε₀p : 0 < ε₀ := hε₀.1
  have hε₀nn : 0 ≤ ε₀ := hε₀p.le
  let g : ℝ → ℂ := gCurve ε₀
  have hgc : Continuous g := hg_cont ε₀
  let cmin : ℝ := min (2 * T₁ * ε₀) (|s₁ - s₂'| * μ₀)
  have hcmin : 0 < cmin := lt_min (by positivity) (mul_pos hgap hμ₀)
  let Kg : ℝ := max (2 * T₁ + 2 * T₁ * (M + L) * ε₀ * E_exp)
    (2 * |s₁ - s₂'| + 4 * ε₀ * E_exp) + 1
  have hKg : 0 < Kg := by
    have : 0 ≤ max (2 * T₁ + 2 * T₁ * (M + L) * ε₀ * E_exp)
      (2 * |s₁ - s₂'| + 4 * ε₀ * E_exp) := le_trans (by positivity) (le_max_left _ _)
    dsimp only [Kg]; linarith
  have hKg1 : 2 * T₁ + 2 * T₁ * (M + L) * ε₀ * E_exp ≤ Kg := by
    dsimp only [Kg]; linarith [le_max_left (2 * T₁ + 2 * T₁ * (M + L) * ε₀ * E_exp)
      (2 * |s₁ - s₂'| + 4 * ε₀ * E_exp)]
  have hKg2 : 2 * |s₁ - s₂'| + 4 * ε₀ * E_exp ≤ Kg := by
    dsimp only [Kg]; linarith [le_max_right (2 * T₁ + 2 * T₁ * (M + L) * ε₀ * E_exp)
      (2 * |s₁ - s₂'| + 4 * ε₀ * E_exp)]
  have hg1_hd0 := hg₁_hd ε₀; have hg2_hd0 := hg₂_hd ε₀
  have hg1_on0 := hg_on1 ε₀; have hg2_on0 := hg_on2 ε₀
  have hg_perZ0 := hg_perZ ε₀
  have hg1'_e0 := hg₁'_err ε₀ hε₀nn; have hg2'_e0 := hg₂'_err ε₀ hε₀nn
  have htr1_0 := htr_g₁ ε₀ hε₀; have htr2_0 := htr_g₂ ε₀ hε₀
  let gDer : ℝ → ℂ := fun s =>
    if Int.fract s ≤ 1 / 2 then g₁' ε₀ (Int.fract s) else g₂' ε₀
  have hg_piece : ∀ k : ℤ, ∀ s ∈ Ioo ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      HasDerivAt g (gDer s) s ∧ ‖gDer s‖ ≤ Kg ∧ cmin ≤ σs * det2 (gDer s) (U (g s)) := by
    have hgd1 : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), gDer u = g₁' ε₀ u := fun u hu => by
      dsimp only [gDer]; rw [Int.fract_eq_self.mpr ⟨hu.1.le, by linarith [hu.2]⟩, if_pos hu.2.le]
    have hgd2 : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, gDer u = g₂' ε₀ := fun u hu => by
      dsimp only [gDer]; rw [Int.fract_eq_self.mpr ⟨by linarith [hu.1], hu.2⟩, if_neg (not_le.mpr hu.1)]
    have hgd_per : ∀ (m : ℤ) (s : ℝ), gDer (s - (m : ℝ)) = gDer s := fun m s => by
      have hfl : ⌊s - (m : ℝ)⌋ = ⌊s⌋ - m := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [Int.floor_le s], by push_cast; linarith [Int.lt_floor_add_one s]⟩
      have hfr : Int.fract (s - (m : ℝ)) = Int.fract s := by
        dsimp only [Int.fract]; rw [hfl]; push_cast; ring
      dsimp only [gDer]; rw [hfr]
    change ∀ k : ℤ, ∀ s ∈ Ioo ((k : ℝ) / 2) (((k : ℝ) + 1) / 2),
      HasDerivAt (gCurve ε₀) (gDer s) s ∧ ‖gDer s‖ ≤ Kg ∧ cmin ≤ σs * det2 (gDer s) (U (gCurve ε₀ s))
    revert hKg1 hKg2 hg1_hd0 hg2_hd0 hg1_on0 hg2_on0 hg_perZ0 hg1'_e0 hg2'_e0 htr1_0 htr2_0
      hgd1 hgd2 hgd_per
    generalize gCurve ε₀ = gF, (gDer : ℝ → ℂ) = gD, g₁ ε₀ = gA0, g₂ ε₀ = gB0,
      g₁' ε₀ = gA0', g₂' ε₀ = gB0', E_exp = E0, Kg = K0
    clear hKg hgc g gDer Kg hg_inj hε₀ chord1 chord2 hg0_1 hg0_2
      htr_g₁ htr_g₂ hg₁'_err hg₂'_err hg₁_hd hg₂_hd hg_cont hg_unif hg₁_err hg₂_err hg₂_base
      hg_on1 hg_on2 hg_perZ hg_per hε_top hE_pos gCurve g₀ g₂' g₂ g₁' g₁ ε_top E_exp
      hNv_dnorm hNv_d hNv_lip hNv_det hNv_unit Nv' Nv
    intro hKg1 hKg2 hg1_hd0 hg2_hd0 hg1_on0 hg2_on0 hg_perZ0 hg1'_e0 hg2'_e0 htr1_0 htr2_0
      hgd1 hgd2 hgd_per k s hs
    let m : ℤ := ⌊s⌋
    have h2m : k = 2 * m ∨ k = 2 * m + 1 := by
      have z1 : k < 2 * m + 2 := by
        exact_mod_cast (show (k : ℝ) < ((2 * m + 2 : ℤ) : ℝ) by
          push_cast; linarith [Int.lt_floor_add_one s, hs.1])
      have z2 : 2 * m < k + 1 := by
        exact_mod_cast (show ((2 * m : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) by
          push_cast; linarith [Int.floor_le s, hs.2])
      omega
    rcases h2m with rfl | rfl
    · have hsI : s - (m : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
        push_cast at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hmem : Ioo (m : ℝ) ((m : ℝ) + 1 / 2) ∈ nhds s :=
        isOpen_Ioo.mem_nhds ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      have hhd : HasDerivAt gF (gA0' (s - (m : ℝ))) s :=
        ((((hg1_hd0 (s - (m : ℝ))).scomp s ((hasDerivAt_id' s).sub_const (m : ℝ))).congr_deriv
          (by simp)).add_const ((m : ℂ) * Λ₁)).congr_of_eventuallyEq
          (by filter_upwards [hmem] with u hu
              have hp := hg_perZ0 m (u - (m : ℝ)); rw [sub_add_cancel] at hp
              rw [hp, hg1_on0 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]; rfl)
      have hgd : gD s = gA0' (s - (m : ℝ)) := by rw [← hgd_per m s, hgd1 _ hsI]
      have hgs : U (gF s) = U (gA0 (s - (m : ℝ))) := by
        have hp := hg_perZ0 m (s - (m : ℝ)); rw [sub_add_cancel] at hp
        rw [hp, hg1_on0 _ ⟨hsI.1.le, hsI.2.le⟩]
        exact evenLat_period_U hU2 hU2I (zmul_mem_evenLat m hΛ₁) _
      have hnb : ‖gA0' (s - (m : ℝ))‖ ≤ K0 := by
        have h1 := hg1'_e0 _ ⟨hsI.1.le, hsI.2.le⟩
        have h2 : ‖((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * (s - (m : ℝ))) p₁)‖ = 2 * T₁ := by
          rw [norm_mul, hUunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
        have h3 := norm_sub_le_norm_sub_add_norm_sub (gA0' (s - (m : ℝ)))
          (((2 * T₁ : ℝ) : ℂ) * U (Φ (2 * T₁ * (s - (m : ℝ))) p₁)) 0
        rw [sub_zero, sub_zero, h2] at h3; linarith
      rw [hgd, hgs]
      exact ⟨hhd, hnb, le_trans (min_le_left _ _) (htr1_0 _ hsI)⟩
    · have hsI : s - (m : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by
        push_cast at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hmem : Ioo ((m : ℝ) + 1 / 2) ((m : ℝ) + 1) ∈ nhds s :=
        isOpen_Ioo.mem_nhds ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
      have hhd : HasDerivAt gF gB0' s :=
        ((((hg2_hd0 (s - (m : ℝ))).scomp s ((hasDerivAt_id' s).sub_const (m : ℝ))).congr_deriv
          (by simp)).add_const ((m : ℂ) * Λ₁)).congr_of_eventuallyEq
          (by filter_upwards [hmem] with u hu
              have hp := hg_perZ0 m (u - (m : ℝ)); rw [sub_add_cancel] at hp
              rw [hp, hg2_on0 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]; rfl)
      have hgd : gD s = gB0' := by rw [← hgd_per m s, hgd2 _ hsI]
      have hgs : U (gF s) = U (gB0 (s - (m : ℝ))) := by
        have hp := hg_perZ0 m (s - (m : ℝ)); rw [sub_add_cancel] at hp
        rw [hp, hg2_on0 _ ⟨hsI.1.le, hsI.2.le⟩]
        exact evenLat_period_U hU2 hU2I (zmul_mem_evenLat m hΛ₁) _
      have hnb : ‖gB0'‖ ≤ K0 := by
        have h1 := hg2'_e0
        have h2 : ‖((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁‖ = 2 * |s₁ - s₂'| := by
          rw [norm_mul, he₁, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            show |(2 : ℝ)| = 2 by norm_num]
        have h3 := norm_sub_le_norm_sub_add_norm_sub gB0'
          (((2 * (s₁ - s₂') : ℝ) : ℂ) * e₁) 0
        rw [sub_zero, sub_zero, h2] at h3; linarith
      rw [hgd, hgs]
      exact ⟨hhd, hnb, le_trans (min_le_right _ _) (htr2_0 _ hsI)⟩
  exact mollify_piecewise_transversal hL hLip (PFu := PFu) rfl rfl hnp_u hΛ₁ hσs_pm hcmin hKg hgc (hg_per ε₀) hg_inj hg_piece

/-- Unit-direction stability: if `‖a n - b n‖ ≤ C`, `‖b n‖ -> +∞`, and `b n / ‖b n‖ -> u`,
then `a n / ‖a n‖ -> u`. -/
lemma tendsto_unit_of_bdd_diff {a b : ℕ → ℂ} {C : ℝ} {u : ℂ}
    (hbdd : ∀ᶠ n in atTop, ‖a n - b n‖ ≤ C)
    (hbinf : Tendsto (fun n => ‖b n‖) atTop atTop)
    (hbdir : Tendsto (fun n => b n / (‖b n‖ : ℂ)) atTop (nhds u)) :
    Tendsto (fun n => a n / (‖a n‖ : ℂ)) atTop (nhds u) := by
  let C₁ : ℝ := max C 0 + 1
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hdiff : Tendsto (fun n => a n / (‖a n‖ : ℂ) - b n / (‖b n‖ : ℂ)) atTop (nhds 0) :=
    Metric.tendsto_nhds.mpr fun ε hε => by
      let R : ℝ := max (2 * C₁) (4 * C₁ / ε + C₁)
      filter_upwards [hbdd, hbinf.eventually (Filter.eventually_gt_atTop R)] with n hn hbn
      have hC1 : ‖a n - b n‖ ≤ C₁ := le_trans hn (by dsimp only [C₁]; linarith [le_max_left C 0])
      have hbn_pos : 0 < ‖b n‖ := lt_of_le_of_lt (by dsimp only [R]; positivity) hbn
      have han_ge : ‖b n‖ - C₁ ≤ ‖a n‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (b n) (a n) 0
        rw [sub_zero, sub_zero, norm_sub_rev] at this; linarith
      have han_pos : 0 < ‖a n‖ := by linarith [show 2 * C₁ ≤ R from le_max_left _ _]
      have hnd : |‖a n‖ - ‖b n‖| ≤ C₁ := le_trans (abs_norm_sub_norm_le (a n) (b n)) hC1
      have hsp : a n / (‖a n‖ : ℂ) - b n / (‖b n‖ : ℂ) =
          (a n - b n) / (‖a n‖ : ℂ) +
          (((‖b n‖ - ‖a n‖) / ‖a n‖ : ℝ) : ℂ) * (b n / (‖b n‖ : ℂ)) := by
        have na : (‖a n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr han_pos.ne'
        have nb : (‖b n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbn_pos.ne'
        push_cast; field_simp [na, nb]; ring
      rw [dist_zero_right, hsp]
      have h1 : ‖(a n - b n) / (‖a n‖ : ℂ)‖ ≤ C₁ / ‖a n‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos han_pos]
        exact div_le_div_of_nonneg_right hC1 han_pos.le
      have h2 : ‖(((‖b n‖ - ‖a n‖) / ‖a n‖ : ℝ) : ℂ) * (b n / (‖b n‖ : ℂ))‖ ≤ C₁ / ‖a n‖ := by
        have hbu : ‖b n / (‖b n‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbn_pos, div_self hbn_pos.ne']
        rw [norm_mul, hbu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos han_pos, abs_sub_comm]
        exact div_le_div_of_nonneg_right hnd han_pos.le
      have h3 : 2 * C₁ / ‖a n‖ < ε := by
        rw [div_lt_iff₀ han_pos]
        have h4 : 4 * C₁ / ε < ‖a n‖ := by linarith [lt_of_le_of_lt (le_max_right _ _) hbn]
        have h5 := (div_lt_iff₀ hε).mp h4
        linarith
      have htr := norm_add_le ((a n - b n) / (‖a n‖ : ℂ))
        ((((‖b n‖ - ‖a n‖) / ‖a n‖ : ℝ) : ℂ) * (b n / (‖b n‖ : ℂ)))
      have : C₁ / ‖a n‖ + C₁ / ‖a n‖ = 2 * C₁ / ‖a n‖ := by ring
      linarith
  simpa using hdiff.add hbdir

lemma tendsto_unit_linear {a : ℕ → ℂ} {v : ℂ} {C : ℝ} (hv : v ≠ 0)
    (hbdd : ∀ n : ℕ, ‖a n - (n : ℂ) * v‖ ≤ C) :
    Tendsto (fun n => a n / (‖a n‖ : ℂ)) atTop (nhds (v / (‖v‖ : ℂ))) := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine tendsto_unit_of_bdd_diff (b := fun n => (n : ℂ) * v)
    (Filter.Eventually.of_forall hbdd) ?_ ?_
  · rw [show (fun n : ℕ => ‖(n : ℂ) * v‖) = fun n : ℕ => (n : ℝ) * ‖v‖ by
      ext n; rw [norm_mul, Complex.norm_natCast]]
    exact Filter.Tendsto.atTop_mul_const hvp tendsto_natCast_atTop_atTop
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hvc : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvp.ne'
    rw [norm_mul, Complex.norm_natCast, Complex.ofReal_mul, show ((n : ℝ) : ℂ) = (n : ℂ) by simp]
    field_simp [hnc, hvc]

lemma det2_mul_same (w a b : ℂ) : det2 (w * a) (w * b) = ‖w‖ ^ 2 * det2 a b := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [det2_eq, mul_re, mul_im]; ring

/-- Elementary Poincare rotation number of a continuous strictly monotone lift `f : R -> R`
satisfying `f (s + 1) = f s + 1`. -/
lemma exists_rotation_number {f : ℝ → ℝ} (hfc : Continuous f) (hfm : StrictMono f)
    (hfp : ∀ s : ℝ, f (s + 1) = f s + 1) :
    ∃ ρ : ℝ,
      (∀ (N : ℕ) (s : ℝ), |f^[N] s - s - (N : ℝ) * ρ| ≤ 2) ∧
      ∀ (a : ℤ) (k : ℕ), 0 < k → ρ = (a : ℝ) / (k : ℝ) →
        ∃ s₀ : ℝ, f^[k] s₀ = s₀ + (a : ℝ) := by
  have hfpZ : ∀ (k : ℤ) (s : ℝ), f (s + (k : ℝ)) = f s + (k : ℝ) := by
    have hnat : ∀ (n : ℕ) (s : ℝ), f (s + (n : ℝ)) = f s + (n : ℝ) := fun n => by
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Nat.cast_succ, show s + ((n : ℝ) + 1) = (s + (n : ℝ)) + 1 by ring, hfp, ih]; ring
    intro k s; cases k with
    | ofNat n => simpa using hnat n s
    | negSucc n =>
      have h1 := hnat (n + 1) (s + (Int.negSucc n : ℝ))
      rw [show s + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s by
        rw [Int.cast_negSucc]; push_cast; ring] at h1
      rw [Int.cast_negSucc]; push_cast at h1 ⊢; linarith
  have hit_pZ : ∀ (N : ℕ) (k : ℤ) (s : ℝ), f^[N] (s + (k : ℝ)) = f^[N] s + (k : ℝ) := by
    intro N; induction N with
    | zero => intro _ s; simp
    | succ N ih => intro k s; simp only [Function.iterate_succ', Function.comp_apply, ih, hfpZ]
  have hit_mono : ∀ N : ℕ, StrictMono (f^[N]) := fun N => by
    induction N with
    | zero => exact strictMono_id
    | succ N ih => rw [Function.iterate_succ']; exact hfm.comp ih
  have hit_cont : ∀ N : ℕ, Continuous (f^[N]) := fun N => by
    induction N with
    | zero => exact continuous_id
    | succ N ih => rw [Function.iterate_succ']; exact hfc.comp ih
  let aseq : ℕ → ℝ := fun N => f^[N] 0
  have hdisp : ∀ (N : ℕ) (s : ℝ), |(f^[N] s - s) - aseq N| ≤ 1 := fun N s => by
    let k : ℤ := ⌊s⌋
    have h1 : (k : ℝ) ≤ s := Int.floor_le s
    have h2 : s < (k : ℝ) + 1 := Int.lt_floor_add_one s
    have hlo : aseq N + (k : ℝ) ≤ f^[N] s := by
      have := (hit_mono N).monotone h1
      rwa [show (k : ℝ) = 0 + (k : ℝ) by ring, hit_pZ N k 0] at this
    have hhi : f^[N] s ≤ aseq N + (k : ℝ) + 1 := by
      have := (hit_mono N).monotone h2.le
      rw [show (k : ℝ) + 1 = 0 + ((k + 1 : ℤ) : ℝ) by push_cast; ring, hit_pZ N (k + 1) 0] at this
      push_cast at this; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : ∀ m n : ℕ, |aseq (m + n) - aseq m - aseq n| ≤ 1 := fun m n => by
    have h2 := hdisp m (aseq n)
    rw [← show aseq (m + n) = f^[m] (aseq n) from Function.iterate_add_apply f m n 0] at h2
    rwa [show aseq (m + n) - aseq m - aseq n = (aseq (m + n) - aseq n) - aseq m by ring]
  have hmul : ∀ q m : ℕ, |aseq (q * m) - (q : ℝ) * aseq m| ≤ (q : ℝ) := by
    intro q m; induction q with
    | zero => simp [aseq]
    | succ q ih =>
      rw [Nat.succ_mul, add_comm (q * m) m, Nat.cast_succ]
      have h1 := hsub m (q * m)
      rw [abs_le] at ih h1 ⊢; exact ⟨by linarith, by linarith⟩
  have hpair : ∀ m n : ℕ, 0 < m → 0 < n →
      |aseq m / (m : ℝ) - aseq n / (n : ℝ)| ≤ 1 / (m : ℝ) + 1 / (n : ℝ) := by
    intro m n hm hn
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := hmul n m
    have h2 := hmul m n; rw [mul_comm m n] at h2
    have h3 : |(n : ℝ) * aseq m - (m : ℝ) * aseq n| ≤ (n : ℝ) + (m : ℝ) := by
      rw [abs_le] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
    rw [show aseq m / (m : ℝ) - aseq n / (n : ℝ) =
          ((n : ℝ) * aseq m - (m : ℝ) * aseq n) / ((m : ℝ) * (n : ℝ)) by
          field_simp [hmp.ne', hnp.ne'],
      show 1 / (m : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + (m : ℝ)) / ((m : ℝ) * (n : ℝ)) by
          field_simp [hmp.ne', hnp.ne'],
      abs_div, abs_of_pos (mul_pos hmp hnp)]
    exact div_le_div_of_nonneg_right h3 (mul_pos hmp hnp).le
  let qseq : ℕ → ℝ := fun n => aseq (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hcau : CauchySeq qseq := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hNm : 2 / ε < ((m + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ m + 1 by omega))
    have hNn : 2 / ε < ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n + 1 by omega))
    have h1 : 1 / ((m + 1 : ℕ) : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hNm]
    have h2 : 1 / ((n + 1 : ℕ) : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hε).mp hNn]
    rw [Real.dist_eq]; linarith [hpair (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)]
  let ρ : ℝ := limUnder atTop qseq
  have hlim : Tendsto qseq atTop (nhds ρ) := hcau.tendsto_limUnder
  have haseq_bd : ∀ N : ℕ, |aseq N - (N : ℝ) * ρ| ≤ 1 := fun N => by
    cases N with
    | zero => simp [aseq]
    | succ m =>
      have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hinv : Tendsto (fun n : ℕ => 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ))
          atTop (nhds (1 / ((m + 1 : ℕ) : ℝ) + 0)) :=
        tendsto_const_nhds.add (by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
          exact h0.congr fun n => by push_cast; rfl)
      rw [add_zero] at hinv
      have hle : |aseq (m + 1) / ((m + 1 : ℕ) : ℝ) - ρ| ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
        le_of_tendsto_of_tendsto
          (continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hlim))
          hinv (Filter.Eventually.of_forall fun n =>
            hpair (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n))
      have hmul' := mul_le_mul_of_nonneg_left hle hmp.le
      have hr1 : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by field_simp [hmp.ne']
      have hl1 : ((m + 1 : ℕ) : ℝ) * |aseq (m + 1) / ((m + 1 : ℕ) : ℝ) - ρ| =
          |aseq (m + 1) - ((m + 1 : ℕ) : ℝ) * ρ| := by
        conv_lhs => arg 1; rw [← abs_of_pos hmp]
        rw [← abs_mul]; congr 1; field_simp [hmp.ne']
      rwa [hl1, hr1] at hmul'
  refine ⟨ρ, fun N s => ?_, fun a k hk hρ => ?_⟩
  · have h1 := hdisp N s; have h2 := haseq_bd N
    rw [abs_le] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  · by_contra hno; push Not at hno
    let δf : ℝ → ℝ := fun s => f^[k] s - s - (a : ℝ)
    have hδc : Continuous δf := ((hit_cont k).sub continuous_id).sub continuous_const
    have hδne : ∀ s : ℝ, δf s ≠ 0 := fun s h => hno s (by dsimp only [δf] at h; linarith)
    obtain ⟨smin, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
      (continuous_abs.comp hδc).continuousOn
    let η : ℝ := |δf smin|
    have hη : 0 < η := abs_pos.mpr (hδne smin)
    have hη_le : ∀ s : ℝ, η ≤ |δf s| := fun s => by
      have h1 : η ≤ |δf (Int.fract s)| := hmin ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      have h2 : δf (Int.fract s + (⌊s⌋ : ℝ)) = δf (Int.fract s) := by
        dsimp only [δf]; rw [hit_pZ]; ring
      rw [Int.fract_add_floor] at h2; rwa [← h2] at h1
    have hkρ : (k : ℝ) * ρ = (a : ℝ) := by
      have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [hρ]; field_simp [hkp]
    obtain ⟨q, hq⟩ := exists_nat_gt (2 / η)
    have hqη : 2 < (q : ℝ) * η := by linarith [(div_lt_iff₀ hη).mp hq]
    rcases lt_or_gt_of_ne (hδne 0) with hneg | hpos
    · have hall : ∀ s : ℝ, δf s ≤ -η := fun s => by
        have hlt : δf s < 0 := by
          by_contra hge; push Not at hge
          obtain ⟨u, _, hu⟩ := intermediate_value_uIcc hδc.continuousOn
            (show (0 : ℝ) ∈ Set.uIcc (δf 0) (δf s) from Set.mem_uIcc.mpr (Or.inl ⟨hneg.le, hge⟩))
          exact hδne u hu
        have := hη_le s; rw [abs_of_neg hlt] at this; linarith
      have hind : ∀ r : ℕ, aseq (r * k) ≤ (r : ℝ) * (a : ℝ) - (r : ℝ) * η := fun r => by
        induction r with
        | zero => simp [aseq]
        | succ r ihr =>
          have hstep : aseq ((r + 1) * k) = f^[k] (aseq (r * k)) := by
            rw [Nat.succ_mul, add_comm]; exact Function.iterate_add_apply f k (r * k) 0
          have hd := hall (aseq (r * k)); dsimp only [δf] at hd
          rw [hstep, Nat.cast_succ]; linarith
      have h2 := (abs_le.mp (haseq_bd (q * k))).1
      rw [Nat.cast_mul, mul_assoc, hkρ] at h2; linarith [hind q]
    · have hall : ∀ s : ℝ, η ≤ δf s := fun s => by
        have hgt : 0 < δf s := by
          by_contra hle; push Not at hle
          obtain ⟨u, _, hu⟩ := intermediate_value_uIcc hδc.continuousOn
            (show (0 : ℝ) ∈ Set.uIcc (δf s) (δf 0) from Set.mem_uIcc.mpr (Or.inl ⟨hle, hpos.le⟩))
          exact hδne u hu
        have := hη_le s; rwa [abs_of_pos hgt] at this
      have hind : ∀ r : ℕ, (r : ℝ) * (a : ℝ) + (r : ℝ) * η ≤ aseq (r * k) := fun r => by
        induction r with
        | zero => simp [aseq]
        | succ r ihr =>
          have hstep : aseq ((r + 1) * k) = f^[k] (aseq (r * k)) := by
            rw [Nat.succ_mul, add_comm]; exact Function.iterate_add_apply f k (r * k) 0
          have hd := hall (aseq (r * k)); dsimp only [δf] at hd
          rw [hstep, Nat.cast_succ]; linarith
      have h2 := (abs_le.mp (haseq_bd (q * k))).2
      rw [Nat.cast_mul, mul_assoc, hkρ] at h2; linarith [hind q]

/-- Given the Siegel global first-return map `(τ, fRet)` on `c` with orthogonal partner
`Eperp = -I * Λ = latVec n₀ (-m₀)` and a forward hit of a shifted transversal from
`hRefl (c 0) + I`, the irrational Poincare rotation ray contradicts glide-reflection equivariance. -/
lemma kneser_return_contradiction
    {U : ℂ → ℂ} {L εb : ℝ} (hL : 0 < L) (hUunit : ∀ z : ℂ, ‖U z‖ = 1)
    (hLip : ∀ z₁ z₂ : ℂ, ‖U z₁ - U z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hεb : εb = 1 ∨ εb = -1) (hUb : ∀ z : ℂ, U (hRefl z + I) = εb • hRefl (U z))
    (hU2 : ∀ z : ℂ, U (z + 2) = U z) (hU2I : ∀ z : ℂ, U (z + 2 * I) = U z)
    {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦd : ∀ t z, HasDerivAt (fun s => Φ s z) (U (Φ t z)) t)
    (hΦadd : ∀ t s z, Φ (t + s) z = Φ t (Φ s z))
    (hno_lat : ∀ z : ℂ, ∀ T : ℝ, 0 < T → ∀ Λ ∈ EvenLat, Φ T z ≠ z + Λ)
    {c : ℝ → ℂ} {m₀ n₀ : ℤ} (hmn_ne : m₀ ≠ 0 ∨ n₀ ≠ 0)
    {Λ Eperp : ℂ} (hΛ_def : Λ = latVec m₀ n₀) (hEp_eq : Eperp = latVec n₀ (-m₀))
    (hΛ_pos : 0 < ‖Λ‖) (hc_perZ : ∀ (k : ℤ) (s : ℝ), c (s + (k : ℝ)) = c s + (k : ℂ) * Λ)
    {Cc : ℝ} (hc_fract_bd : ∀ s : ℝ, ‖c (Int.fract s)‖ ≤ Cc)
    (hc_decomp : ∀ s : ℝ, c s = c (Int.fract s) + (⌊s⌋ : ℂ) * Λ)
    {τ fRet : ℝ → ℝ} (hτ_pos : ∀ s, 0 < τ s) (hτ_cont : Continuous τ)
    (hτ_per : ∀ s, τ (s + 1) = τ s)
    (hf_cont : Continuous fRet) (hf_mono : StrictMono fRet)
    (hf_per : ∀ s, fRet (s + 1) = fRet s + 1)
    (hret_eq : ∀ s : ℝ, Φ (τ s) (c s) = c (fRet s) - Eperp)
    {t₀ sR : ℝ} {m₁ : ℤ}
    (hhitR : Φ t₀ (hRefl (c 0) + I) = c sR + (m₁ : ℂ) * Eperp) : False := by
  have hΛ_mem : Λ ∈ EvenLat := ⟨m₀, n₀, hΛ_def⟩
  have hEp_mem : Eperp ∈ EvenLat := ⟨n₀, -m₀, hEp_eq⟩
  have hf_perZ : ∀ (k : ℤ) (s : ℝ), fRet (s + (k : ℝ)) = fRet s + (k : ℝ) := by
    have hnat : ∀ (n : ℕ) (s : ℝ), fRet (s + (n : ℝ)) = fRet s + (n : ℝ) := fun n => by
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Nat.cast_succ, show s + ((n : ℝ) + 1) = (s + (n : ℝ)) + 1 by ring, hf_per, ih]; ring
    intro k s; cases k with
    | ofNat n => simpa using hnat n s
    | negSucc n =>
      have h1 := hnat (n + 1) (s + (Int.negSucc n : ℝ))
      rw [show s + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s by
        rw [Int.cast_negSucc]; push_cast; ring] at h1
      rw [Int.cast_negSucc]; push_cast at h1 ⊢; linarith
  have hf_surj : Function.Surjective fRet := fun y => by
    obtain ⟨k, hk⟩ := exists_nat_gt (|y - fRet 0| + 1)
    have hab := abs_le.mp (show |y - fRet 0| ≤ (k : ℝ) by linarith)
    have hlo : fRet (-(k : ℝ)) ≤ y := by
      have := hf_perZ (-(k : ℤ)) 0; simp at this; linarith
    have hhi : y ≤ fRet (k : ℝ) := by
      have := hf_perZ (k : ℤ) 0; simp at this; linarith
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith [Nat.cast_nonneg (α := ℝ) k])
      hf_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨s, hs⟩
  have hf_iter_surj : ∀ n : ℕ, Function.Surjective (fRet^[n]) := fun n => by
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih => simpa only [Function.iterate_succ'] using hf_surj.comp ih
  obtain ⟨s_tmin, _, hτmin_on⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    hτ_cont.continuousOn
  obtain ⟨s_tmax, _, hτmax_on⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    hτ_cont.continuousOn
  let τmin : ℝ := τ s_tmin
  let τmax : ℝ := τ s_tmax
  have hτmin_pos : 0 < τmin := hτ_pos s_tmin
  have hτ_perZ : ∀ (k : ℤ) (s : ℝ), τ (s + (k : ℝ)) = τ s := by
    have hnat : ∀ (n : ℕ) (s : ℝ), τ (s + (n : ℝ)) = τ s := fun n => by
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s; rw [Nat.cast_succ, show s + ((n : ℝ) + 1) = (s + (n : ℝ)) + 1 by ring, hτ_per, ih]
    intro k s; cases k with
    | ofNat n => simpa using hnat n s
    | negSucc n =>
      have h1 := hnat (n + 1) (s + (Int.negSucc n : ℝ))
      rw [show s + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s by
        rw [Int.cast_negSucc]; push_cast; ring] at h1
      exact h1.symm
  have hτ_bounds : ∀ s : ℝ, τmin ≤ τ s ∧ τ s ≤ τmax := fun s => by
    rw [show τ s = τ (Int.fract s) by
      have := hτ_perZ ⌊s⌋ (Int.fract s); rwa [Int.fract_add_floor] at this]
    exact ⟨hτmin_on ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      hτmax_on ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩
  have hτmax_pos : 0 < τmax := lt_of_lt_of_le (hτ_pos 0) (hτ_bounds 0).2
  let τSum : ℕ → ℝ → ℝ := fun n s => Nat.rec 0 (fun j acc => acc + τ (fRet^[j] s)) n
  have hτSum_zero : ∀ s, τSum 0 s = 0 := fun _ => rfl
  have hτSum_succ : ∀ n s, τSum (n + 1) s = τSum n s + τ (fRet^[n] s) := fun _ _ => rfl
  have hτSum_bd : ∀ (n : ℕ) (s : ℝ), (n : ℝ) * τmin ≤ τSum n s ∧ τSum n s ≤ (n : ℝ) * τmax := by
    intro n; induction n with
    | zero => intro s; simp [hτSum_zero]
    | succ n ih =>
      intro s; rw [hτSum_succ, Nat.cast_succ]
      exact ⟨by linarith [(ih s).1, (hτ_bounds (fRet^[n] s)).1],
        by linarith [(ih s).2, (hτ_bounds (fRet^[n] s)).2]⟩
  have hτSum_flow : ∀ (n : ℕ) (s : ℝ), Φ (τSum n s) (c s) = c (fRet^[n] s) - (n : ℂ) * Eperp := by
    intro n; induction n with
    | zero => intro s; simp [hτSum_zero, hΦ0]
    | succ n ih =>
      intro s
      have hnEp : -((n : ℂ) * Eperp) ∈ EvenLat :=
        neg_mem_evenLat (by simpa using zmul_mem_evenLat (n : ℤ) hEp_mem)
      rw [hτSum_succ, add_comm, hΦadd, ih s, sub_eq_add_neg,
        evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd hnEp,
        hret_eq, Function.iterate_succ', Function.comp_apply, Nat.cast_succ]
      ring
  obtain ⟨ρ, hρ_bd, hρ_rat⟩ := exists_rotation_number hf_cont hf_mono hf_per
  have hρ_irr : ∀ (a b : ℤ), b ≠ 0 → ρ ≠ (a : ℝ) / (b : ℝ) := by
    intro a b hb hρ
    obtain ⟨a', k, hk, heq⟩ :
        ∃ (a' : ℤ) (k : ℕ), 0 < k ∧ (a : ℝ) / (b : ℝ) = (a' : ℝ) / (k : ℝ) := by
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
        refine ⟨-a, k, by omega, ?_⟩
        rw [show (b : ℝ) = -(k : ℝ) by rw [show b = -(k : ℤ) by omega]; simp,
          Int.cast_neg, div_neg, neg_div]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hgt.le
        exact ⟨a, k, by omega, by simp⟩
    obtain ⟨s₀, hs₀⟩ := hρ_rat a' k hk (hρ.trans heq)
    have hfl := hτSum_flow k s₀; rw [hs₀, hc_perZ] at hfl
    have hlat : (a' : ℂ) * Λ - (k : ℂ) * Eperp ∈ EvenLat :=
      sub_mem_evenLat (zmul_mem_evenLat a' hΛ_mem)
        (by simpa using zmul_mem_evenLat (k : ℤ) hEp_mem)
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact hno_lat (c s₀) (τSum k s₀) (lt_of_lt_of_le (mul_pos hkp hτmin_pos) (hτSum_bd k s₀).1)
      _ hlat (by linear_combination hfl)
  let vDir : ℂ := (ρ : ℂ) * Λ - Eperp
  have hv_re_ne : vDir.re ≠ 0 := fun h0 => by
    rw [show vDir.re = 2 * (ρ * (m₀ : ℝ) - (n₀ : ℝ)) by
      simp only [vDir, hEp_eq, hΛ_def, sub_re, mul_re, ofReal_re, ofReal_im, latVec_re, latVec_im]
      ring] at h0
    by_cases hm0 : m₀ = 0
    · simp [hm0] at h0
      exact hmn_ne.elim (fun f => f hm0) (fun f => f h0)
    · have hmr : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm0
      exact hρ_irr n₀ m₀ hm0 ((eq_div_iff hmr).mpr (by linarith))
  have hv_im_ne : vDir.im ≠ 0 := fun h0 => by
    rw [show vDir.im = 2 * (ρ * (n₀ : ℝ) + (m₀ : ℝ)) by
      simp only [vDir, hEp_eq, hΛ_def, sub_im, mul_im, ofReal_re, ofReal_im, latVec_re, latVec_im,
        Int.cast_neg]
      ring] at h0
    by_cases hn0 : n₀ = 0
    · simp [hn0] at h0
      exact hmn_ne.elim (fun f => f h0) (fun f => f hn0)
    · have hnr : (n₀ : ℝ) ≠ 0 := by exact_mod_cast hn0
      exact hρ_irr (-m₀) n₀ hn0 ((eq_div_iff hnr).mpr (by push_cast; linarith))
  have hv_ne : vDir ≠ 0 := fun h => hv_re_ne (by simp [h])
  have hv_pos : 0 < ‖vDir‖ := norm_pos_iff.mpr hv_ne
  have hray_iter : ∀ (n : ℕ) (s : ℝ),
      ‖(Φ (τSum n s) (c s) - c s) - (n : ℂ) * vDir‖ ≤
        Cc + ‖c s‖ + (|s| + 3) * ‖Λ‖ := fun n s => by
    rw [hτSum_flow, hc_decomp (fRet^[n] s)]
    set fl : ℤ := ⌊fRet^[n] s⌋
    rw [show (c (Int.fract (fRet^[n] s)) + (fl : ℂ) * Λ - (n : ℂ) * Eperp - c s) -
      (n : ℂ) * vDir =
      c (Int.fract (fRet^[n] s)) - c s + (((fl : ℝ) - (n : ℝ) * ρ : ℝ) : ℂ) * Λ by
      dsimp only [vDir]; push_cast; ring]
    have hfl_err : |(fl : ℝ) - (n : ℝ) * ρ| ≤ |s| + 3 := by
      have h1 := abs_le.mp (hρ_bd n s)
      have h2 := Int.floor_le (fRet^[n] s); have h3 := Int.lt_floor_add_one (fRet^[n] s)
      exact abs_le.mpr ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    have ha := norm_add_le (c (Int.fract (fRet^[n] s)) - c s)
      ((((fl : ℝ) - (n : ℝ) * ρ : ℝ) : ℂ) * Λ)
    have hb := norm_sub_le (c (Int.fract (fRet^[n] s))) (c s)
    have hc : ‖(((fl : ℝ) - (n : ℝ) * ρ : ℝ) : ℂ) * Λ‖ ≤ (|s| + 3) * ‖Λ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hfl_err hΛ_pos.le
    linarith [hc_fract_bd (fRet^[n] s)]
  have hstep_idx : ∀ (s t : ℝ), 0 ≤ t → ∃ k : ℕ,
      τSum k s ≤ t ∧ t ≤ τSum k s + τmax ∧ t / τmax - 1 ≤ (k : ℝ) := fun s t ht => by
    classical
    obtain ⟨K, hK⟩ := exists_nat_gt (t / τmin)
    have hex : ∃ m : ℕ, t < τSum m s :=
      ⟨K, lt_of_lt_of_le ((div_lt_iff₀ hτmin_pos).mp hK) (hτSum_bd K s).1⟩
    let m := Nat.find hex
    have hms : t < τSum m s := Nat.find_spec hex
    have hmp : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, hτSum_zero] at hms; linarith
    let k := m - 1
    have hk_le : τSum k s ≤ t := not_lt.mp (Nat.find_min hex (by omega : k < m))
    have hk_hi : t ≤ τSum k s + τmax := by
      rw [show m = k + 1 by omega, hτSum_succ] at hms; linarith [(hτ_bounds (fRet^[k] s)).2]
    have hk_lb : t / τmax - 1 ≤ (k : ℝ) := by
      have := (div_le_iff₀ hτmax_pos).mpr
        (show t ≤ ((k : ℝ) + 1) * τmax by have := (hτSum_bd k s).2; linarith)
      linarith
    exact ⟨k, hk_le, hk_hi, hk_lb⟩
  have hray_forw : ∀ (s : ℝ) (ts : ℕ → ℝ), Tendsto ts atTop atTop →
      Tendsto (fun n => ‖Φ (ts n) (c s) - c s‖) atTop atTop ∧
      Tendsto (fun n => (Φ (ts n) (c s) - c s) / (‖Φ (ts n) (c s) - c s‖ : ℂ))
        atTop (nhds (vDir / (‖vDir‖ : ℂ))) := fun s ts hts => by
    classical
    let kn : ℕ → ℕ := fun n =>
      if h : 0 ≤ ts n then Classical.choose (hstep_idx s (ts n) h) else 0
    have hkn_top : Tendsto kn atTop atTop := Filter.tendsto_atTop.mpr fun B => by
      filter_upwards [hts.eventually (Filter.eventually_ge_atTop (0 : ℝ)),
        hts.eventually (Filter.eventually_ge_atTop (((B : ℝ) + 1) * τmax))] with n hn0 hnB
      have hspec := Classical.choose_spec (hstep_idx s (ts n) hn0)
      have h1 := (le_div_iff₀ hτmax_pos).mpr hnB
      have h2 : (B : ℝ) ≤ (kn n : ℝ) := by
        rw [show kn n = Classical.choose (hstep_idx s (ts n) hn0) from dif_pos hn0]
        linarith [hspec.2.2]
      exact_mod_cast h2
    let Ctot : ℝ := Cc + ‖c s‖ + (|s| + 3) * ‖Λ‖ + τmax
    have hbdd : ∀ᶠ n in atTop,
        ‖(Φ (ts n) (c s) - c s) - (kn n : ℂ) * vDir‖ ≤ Ctot := by
      filter_upwards [hts.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with n hn0
      obtain ⟨hlo, hhi, _⟩ := Classical.choose_spec (hstep_idx s (ts n) hn0)
      have hkeq : kn n = Classical.choose (hstep_idx s (ts n) hn0) := dif_pos hn0
      rw [← hkeq] at hlo hhi
      have h1 : ‖Φ (ts n) (c s) - Φ (τSum (kn n) s) (c s)‖ ≤ τmax := by
        have := flow_unit_lip hUunit hΦd (ts n) (τSum (kn n) s) (c s)
        rw [abs_of_nonneg (by linarith)] at this; linarith
      have h3 := norm_sub_le_norm_sub_add_norm_sub (Φ (ts n) (c s) - c s)
        (Φ (τSum (kn n) s) (c s) - c s) ((kn n : ℂ) * vDir)
      rw [show (Φ (ts n) (c s) - c s) - (Φ (τSum (kn n) s) (c s) - c s) =
        Φ (ts n) (c s) - Φ (τSum (kn n) s) (c s) by ring] at h3
      dsimp only [Ctot]; linarith [hray_iter (kn n) s]
    have hbinf : Tendsto (fun n => ‖(kn n : ℂ) * vDir‖) atTop atTop := by
      rw [show (fun n => ‖(kn n : ℂ) * vDir‖) = fun n => (kn n : ℝ) * ‖vDir‖ by
        ext n; rw [norm_mul, Complex.norm_natCast]]
      exact Filter.Tendsto.atTop_mul_const hv_pos (tendsto_natCast_atTop_atTop.comp hkn_top)
    refine ⟨Filter.tendsto_atTop.mpr fun R => ?_,
      tendsto_unit_of_bdd_diff hbdd hbinf (tendsto_const_nhds.congr' ?_)⟩
    · filter_upwards [hbdd, hbinf.eventually (Filter.eventually_ge_atTop (R + Ctot))] with n hb hi
      have := norm_sub_le_norm_sub_add_norm_sub ((kn n : ℂ) * vDir) (Φ (ts n) (c s) - c s) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at this; linarith
    · filter_upwards [hkn_top.eventually (Filter.eventually_ge_atTop (1 : ℕ))] with n hn
      have hnc : (kn n : ℂ) ≠ 0 := by exact_mod_cast (show kn n ≠ 0 by omega)
      have hvc : (‖vDir‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      rw [norm_mul, Complex.norm_natCast, Complex.ofReal_mul,
        show ((kn n : ℝ) : ℂ) = (kn n : ℂ) by simp]
      field_simp [hnc, hvc]
  have hΦ_refl : ∀ (t : ℝ) (z : ℂ), Φ t (hRefl z + I) = hRefl (Φ (εb * t) z) + I := fun t z =>
    ode_unique_global hL hLip (fun s => hΦd s (hRefl z + I))
      (fun s => by
        have h1 : HasDerivAt (fun u : ℝ => Φ (εb * u) z) (εb • U (Φ (εb * s) z)) s :=
          (hΦd (εb * s) z).scomp s (by simpa using (hasDerivAt_id' s).const_mul εb)
        let rCLM : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap
        have h2 : HasDerivAt (fun u : ℝ => hRefl (Φ (εb * u) z) + I)
            (hRefl (εb • U (Φ (εb * s) z))) s :=
          (rCLM.hasFDerivAt.comp_hasDerivAt s h1).add_const I
        rwa [hRefl_smul, ← hUb] at h2)
      (by simp [hΦ0]) t
  let zR : ℂ := hRefl (c 0) + I
  have hzR_forw : ∀ ts : ℕ → ℝ, Tendsto ts atTop atTop →
      Tendsto (fun n => (Φ (ts n) zR - zR) / (‖Φ (ts n) zR - zR‖ : ℂ))
        atTop (nhds (vDir / (‖vDir‖ : ℂ))) := fun ts hts => by
    let ts' : ℕ → ℝ := fun n => ts n - t₀
    obtain ⟨hinf, hdir⟩ := hray_forw sR ts'
      (Filter.tendsto_atTop_add_const_right atTop (-t₀) hts)
    refine tendsto_unit_of_bdd_diff (b := fun n => Φ (ts' n) (c sR) - c sR)
      (C := ‖c sR + (m₁ : ℂ) * Eperp - zR‖) (Filter.Eventually.of_forall fun n => ?_) hinf hdir
    have : Φ (ts n) zR = Φ (ts' n) (c sR) + (m₁ : ℂ) * Eperp := by
      rw [show ts n = ts' n + t₀ by dsimp only [ts']; ring, hΦadd, hhitR,
        evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd (zmul_mem_evenLat m₁ hEp_mem)]
    rw [this, show Φ (ts' n) (c sR) + (m₁ : ℂ) * Eperp - zR - (Φ (ts' n) (c sR) - c sR) =
      c sR + (m₁ : ℂ) * Eperp - zR by ring]
  have hnorm_hRefl : ∀ w : ℂ, ‖hRefl w‖ = ‖w‖ := fun w => by simp [hRefl]
  have hcont_hRefl : Continuous hRefl := by unfold hRefl; fun_prop
  have hRefl_div_real : ∀ (w : ℂ) (r : ℝ), hRefl (w / (r : ℂ)) = hRefl w / (r : ℂ) := fun w r => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm w, mul_comm (hRefl w),
      ← Complex.real_smul, ← Complex.real_smul, hRefl_smul]
  rcases hεb with rfl | rfl
  · let ts : ℕ → ℝ := fun n => τSum n 0
    have hts : Tendsto ts atTop atTop := Filter.tendsto_atTop.mpr fun R => by
      obtain ⟨N, hN⟩ := exists_nat_gt (R / τmin)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      exact le_trans (le_trans ((div_lt_iff₀ hτmin_pos).mp hN).le
        (mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn) hτmin_pos.le)) (hτSum_bd n 0).1
    have hlim2 : Tendsto (fun n => (Φ (ts n) zR - zR) / (‖Φ (ts n) zR - zR‖ : ℂ))
        atTop (nhds (hRefl (vDir / (‖vDir‖ : ℂ)))) :=
      (hcont_hRefl.continuousAt.tendsto.comp
        (tendsto_unit_linear hv_ne (fun n => hray_iter n 0))).congr fun n => by
        dsimp only [Function.comp_apply, zR, ts]
        rw [hΦ_refl, one_mul, add_sub_add_right_eq_sub, ← hRefl_sub, hnorm_hRefl, hRefl_div_real]
    have heq := tendsto_nhds_unique (hzR_forw ts hts) hlim2
    rw [hRefl_div_real] at heq
    have hveq : vDir = hRefl vDir :=
      (div_left_inj' (Complex.ofReal_ne_zero.mpr hv_pos.ne')).mp heq
    have hre := congrArg Complex.re hveq; rw [hRefl_re] at hre
    exact hv_re_ne (by linarith)
  · choose sn hsn using fun n : ℕ => hf_iter_surj n 0
    let ts : ℕ → ℝ := fun n => τSum n (sn n)
    have hts : Tendsto ts atTop atTop := Filter.tendsto_atTop.mpr fun R => by
      obtain ⟨N, hN⟩ := exists_nat_gt (R / τmin)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      exact le_trans (le_trans ((div_lt_iff₀ hτmin_pos).mp hN).le
        (mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn) hτmin_pos.le)) (hτSum_bd n (sn n)).1
    have hback_bd : ∀ n : ℕ,
        ‖(Φ (-ts n) (c 0) - c 0) - (n : ℂ) * (-vDir)‖ ≤ Cc + ‖c 0‖ + 3 * ‖Λ‖ := fun n => by
      have hfl : Φ (-ts n) (c 0) = c (sn n) + (n : ℂ) * Eperp := by
        have h1 := hτSum_flow n (sn n); rw [hsn n] at h1
        have hnEp : (n : ℂ) * Eperp ∈ EvenLat := by simpa using zmul_mem_evenLat (n : ℤ) hEp_mem
        rw [show c 0 = Φ (ts n) (c (sn n)) + (n : ℂ) * Eperp by
            dsimp only [ts]; linear_combination -h1,
          evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd hnEp, ← hΦadd, neg_add_cancel, hΦ0]
      rw [hfl, hc_decomp (sn n)]
      set fl : ℤ := ⌊sn n⌋
      rw [show (c (Int.fract (sn n)) + (fl : ℂ) * Λ + (n : ℂ) * Eperp - c 0) -
        (n : ℂ) * (-vDir) =
        c (Int.fract (sn n)) - c 0 + (((fl : ℝ) + (n : ℝ) * ρ : ℝ) : ℂ) * Λ by
        dsimp only [vDir]; push_cast; ring]
      have hfl_err : |(fl : ℝ) + (n : ℝ) * ρ| ≤ 3 := by
        have h1 := hρ_bd n (sn n); rw [hsn n, zero_sub] at h1
        have h1' := abs_le.mp h1
        exact abs_le.mpr ⟨by linarith [Int.floor_le (sn n), Int.lt_floor_add_one (sn n)],
          by linarith [Int.floor_le (sn n), Int.lt_floor_add_one (sn n)]⟩
      have ha := norm_add_le (c (Int.fract (sn n)) - c 0)
        ((((fl : ℝ) + (n : ℝ) * ρ : ℝ) : ℂ) * Λ)
      have hb := norm_sub_le (c (Int.fract (sn n))) (c 0)
      have hc : ‖(((fl : ℝ) + (n : ℝ) * ρ : ℝ) : ℂ) * Λ‖ ≤ 3 * ‖Λ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hfl_err hΛ_pos.le
      linarith [hc_fract_bd (sn n)]
    have hlim2 : Tendsto (fun n => (Φ (ts n) zR - zR) / (‖Φ (ts n) zR - zR‖ : ℂ))
        atTop (nhds (hRefl ((-vDir) / (‖-vDir‖ : ℂ)))) :=
      (hcont_hRefl.continuousAt.tendsto.comp
        (tendsto_unit_linear (neg_ne_zero.mpr hv_ne) hback_bd)).congr fun n => by
        dsimp only [Function.comp_apply, zR]
        rw [hΦ_refl, neg_one_mul, add_sub_add_right_eq_sub, ← hRefl_sub, hnorm_hRefl, hRefl_div_real]
    have heq := tendsto_nhds_unique (hzR_forw ts hts) hlim2
    have hRefl_neg : ∀ w : ℂ, hRefl (-w) = -hRefl w := fun w => by
      apply Complex.ext <;> simp [hRefl]
    rw [norm_neg, neg_div, hRefl_neg, hRefl_div_real, ← neg_div] at heq
    have hveq : vDir = -hRefl vDir :=
      (div_left_inj' (Complex.ofReal_ne_zero.mpr hv_pos.ne')).mp heq
    have him := congrArg Complex.im hveq; simp only [neg_im, hRefl_im] at him
    exact hv_im_ne (by linarith)

theorem kneser_klein :
    ∀ k : ℕ, 0 < k → k < 2 → ∀ F : SmoothFoliation kleinAtlas k,
      ∃ Lf : Set KleinM, IsLeaf F Lf ∧ IsCompact Lf := by
  intro k hk0 hk2 F
  obtain rfl : k = 1 := by omega
  obtain ⟨U, εa, εb, L, hUc1, hUunit, hεa, hεb, hUa, hUb, hU2, hU2I, hL, hLip, hUtan⟩ :=
    exists_global_unit_vec F
  obtain ⟨Φ, hΦ0, hΦd, hΦadd, _, hΦcont⟩ := exists_global_flow hL hUc1.continuous hLip
  by_cases hper : ∃ (z₀ : ℂ) (T : ℝ) (m n : ℤ), 0 < T ∧ Φ T z₀ = z₀ + latVec m n
  · obtain ⟨z₀, T, m, n, hT, hp⟩ := hper
    exact compact_leaf_of_periodic F hL hLip hUtan hεa hεb hUa hUb hΦ0 hΦd hΦadd hT
      (by simpa only [latVec, add_assoc] using hp)
  exfalso
  have hno_per : ∀ z : ℂ, ∀ T : ℝ, 0 < T → ∀ m n : ℤ, Φ T z ≠ z + latVec m n :=
    fun z T hT m n h => hper ⟨z, T, m, n, hT, h⟩
  have hno_lat : ∀ z : ℂ, ∀ T : ℝ, 0 < T → ∀ Λ ∈ EvenLat, Φ T z ≠ z + Λ := by
    rintro z T hT _ ⟨m, n, rfl⟩; exact hno_per z T hT m n
  obtain ⟨c, m₀, n₀, hmn_ne, hc_per, hc_hd, hc_dc, hc_tr, hc_inj⟩ :=
    exists_torus_transversal hL hUc1 hUunit hLip hU2 hU2I hΦ0 hΦd hΦadd hΦcont hno_per
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun s => (hc_hd s).continuousAt
  let Λ : ℂ := latVec m₀ n₀
  have hΛ_mem : Λ ∈ EvenLat := ⟨m₀, n₀, rfl⟩
  have hΛ_ne : Λ ≠ 0 := fun h => by
    obtain ⟨hm, hn⟩ := latVec_inj (h.trans latVec_zero.symm)
    exact hmn_ne.elim (fun f => f hm) (fun f => f hn)
  have hΛ_pos : 0 < ‖Λ‖ := norm_pos_iff.mpr hΛ_ne
  have hc_perZ : ∀ (k : ℤ) (s : ℝ), c (s + (k : ℝ)) = c s + (k : ℂ) * Λ := quasiPer_int hc_per
  have hc_only_inj : Function.Injective c := fun s₁ s₂ heq => by
    obtain ⟨k, hks, hm, hn⟩ := hc_inj s₁ s₂ 0 0 (by simpa [latVec_zero] using heq)
    have hk0 : k = 0 := hmn_ne.elim
      (fun h1 => (mul_eq_zero.mp hm.symm).resolve_right h1)
      (fun h1 => (mul_eq_zero.mp hn.symm).resolve_right h1)
    rw [hk0] at hks; simp at hks; linarith
  let Eperp : ℂ := -I * Λ
  have hEp_eq : Eperp = latVec n₀ (-m₀) := by apply Complex.ext <;> simp [Eperp, Λ, latVec]
  have hEp_mem : Eperp ∈ EvenLat := ⟨n₀, -m₀, hEp_eq⟩
  let linPi : ℂ → ℂ := fun z =>
    ((I * z / Λ).re : ℂ) + ((2 * Real.pi * (I * z / Λ).im : ℝ) : ℂ) * I
  let linInv : ℂ → ℂ := fun w =>
    Eperp * ((w.re : ℂ) + ((w.im / (2 * Real.pi) : ℝ) : ℂ) * I)
  have hlin_add : ∀ z₁ z₂, linPi (z₁ + z₂) = linPi z₁ + linPi z₂ := fun z₁ z₂ => by
    dsimp only [linPi]; rw [mul_add, add_div]; apply Complex.ext <;> simp; ring
  have hlin_sub : ∀ z₁ z₂, linPi (z₁ - z₂) = linPi z₁ - linPi z₂ := fun z₁ z₂ => by
    dsimp only [linPi]; rw [mul_sub, sub_div]; apply Complex.ext <;> simp; ring
  have hlin_real : ∀ (r : ℝ) (z : ℂ), linPi ((r : ℂ) * z) = (r : ℂ) * linPi z := fun r z => by
    dsimp only [linPi]
    rw [show I * ((r : ℂ) * z) / Λ = (r : ℂ) * (I * z / Λ) by ring]
    apply Complex.ext <;> simp; ring
  have hlin_Ep : linPi Eperp = 1 := by
    dsimp only [linPi]
    rw [show I * Eperp / Λ = 1 by dsimp only [Eperp]; field_simp [hΛ_ne]; simp]; simp
  have hlin_Λ : linPi Λ = 2 * (Real.pi : ℂ) * I := by
    dsimp only [linPi]; rw [show I * Λ / Λ = I by field_simp [hΛ_ne]]; simp
  have hlin_right : ∀ w, linPi (linInv w) = w := fun w => by
    dsimp only [linInv]
    rw [mul_add, show Eperp * (w.re : ℂ) = (w.re : ℂ) * Eperp by ring,
      show Eperp * (((w.im / (2 * Real.pi) : ℝ) : ℂ) * I) =
        ((w.im / (2 * Real.pi) : ℝ) : ℂ) * Λ by
        dsimp only [Eperp]
        calc -I * Λ * (((w.im / (2 * Real.pi) : ℝ) : ℂ) * I)
            = -(I * I) * (((w.im / (2 * Real.pi) : ℝ) : ℂ) * Λ) := by ring
          _ = ((w.im / (2 * Real.pi) : ℝ) : ℂ) * Λ := by simp,
      hlin_add, hlin_real, hlin_real, hlin_Ep, hlin_Λ]
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    rw [mul_one, show ((w.im / (2 * Real.pi) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) =
      (((w.im / (2 * Real.pi) * (2 * Real.pi) : ℝ) : ℂ)) * I by push_cast; ring,
      div_mul_cancel₀ _ h2pi, Complex.re_add_im]
  have hlin_left : ∀ z, linInv (linPi z) = z := fun z => by
    have hre : (linPi z).re = (I * z / Λ).re := by simp [linPi]
    have him : (linPi z).im / (2 * Real.pi) = (I * z / Λ).im := by
      rw [show (linPi z).im = 2 * Real.pi * (I * z / Λ).im by simp [linPi]]
      field_simp [Real.pi_pos.ne']
    dsimp only [linInv]; rw [hre, him, Complex.re_add_im]
    dsimp only [Eperp]; field_simp [hΛ_ne]; simp
  have hlin_inj : Function.Injective linPi := fun z₁ z₂ h => by
    rw [← hlin_left z₁, ← hlin_left z₂, h]
  have hlin_hd : ∀ {f : ℝ → ℂ} {v : ℂ} {s : ℝ}, HasDerivAt f v s →
      HasDerivAt (fun t => linPi (f t)) (linPi v) s := fun {f v s} hf => by
    have hq : HasDerivAt (fun t => I * f t / Λ) (I * v / Λ) s := (hf.const_mul I).div_const Λ
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hq)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hq).const_mul (2 * Real.pi))).mul_const I)
  have hlin_det : ∀ v₁ v₂ : ℂ,
      det2 (linPi v₁) (linPi v₂) = (2 * Real.pi / ‖Λ‖ ^ 2) * det2 v₁ v₂ := fun v₁ v₂ => by
    have h1 : det2 (linPi v₁) (linPi v₂) =
        2 * Real.pi * det2 (I * v₁ / Λ) (I * v₂ / Λ) := by
      simp only [linPi, det2_eq]; simp; ring
    rw [h1, show I * v₁ / Λ = (I / Λ) * v₁ by ring, show I * v₂ / Λ = (I / Λ) * v₂ by ring,
      det2_mul_same, norm_div, Complex.norm_I, one_div, inv_pow]; ring
  let covPi : ℂ → ℂ := fun z => exp (linPi z)
  have hcov_ne : ∀ z, covPi z ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hcov_add : ∀ z₁ z₂, covPi (z₁ + z₂) = covPi z₁ * covPi z₂ := fun z₁ z₂ => by
    simp only [covPi, hlin_add, exp_add]
  have hcov_per : ∀ (k : ℤ) (z : ℂ), covPi (z + (k : ℂ) * Λ) = covPi z := fun k z => by
    have hk : (k : ℂ) = ((k : ℝ) : ℂ) := by simp
    rw [hcov_add]; dsimp only [covPi]
    rw [hk, hlin_real, hlin_Λ, ← hk, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcov_scale : ∀ (m : ℤ) (z : ℂ),
      covPi (z + (m : ℂ) * Eperp) = (Real.exp (m : ℝ) : ℂ) * covPi z := fun m z => by
    have hm : (m : ℂ) = ((m : ℝ) : ℂ) := by simp
    rw [hcov_add, mul_comm]; congr 1; dsimp only [covPi]
    rw [hm, hlin_real, hlin_Ep, mul_one, Complex.ofReal_exp]
  have hcov_eq : ∀ z₁ z₂ : ℂ, covPi z₁ = covPi z₂ ↔ ∃ k : ℤ, z₁ - z₂ = (k : ℂ) * Λ := by
    intro z₁ z₂; constructor
    · intro h
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
      refine ⟨k, hlin_inj ?_⟩
      have hk' : (k : ℂ) = ((k : ℝ) : ℂ) := by simp
      rw [hlin_sub, hk', hlin_real, hlin_Λ, ← hk']; linear_combination hk
    · rintro ⟨k, hk⟩
      rw [show z₁ = z₂ + (k : ℂ) * Λ by linear_combination hk, hcov_per]
  have hcov_hd : ∀ {f : ℝ → ℂ} {v : ℂ} {s : ℝ}, HasDerivAt f v s →
      HasDerivAt (fun t => covPi (f t)) (covPi (f s) * linPi v) s := fun hf => by
    simpa only [covPi, mul_comm] using (hlin_hd hf).cexp
  let covSec : ℂ → ℂ := fun w => linInv (Complex.log w)
  have hsec_right : ∀ {w : ℂ}, w ≠ 0 → covPi (covSec w) = w := fun hw => by
    dsimp only [covPi, covSec]; rw [hlin_right, Complex.exp_log hw]
  have hsec_U : ∀ {z : ℂ}, U (covSec (covPi z)) = U z := fun {z} => by
    obtain ⟨k, hk⟩ := (hcov_eq _ _).mp (hsec_right (hcov_ne z))
    rw [show covSec (covPi z) = z + (k : ℂ) * Λ by linear_combination hk]
    exact evenLat_period_U hU2 hU2I (zmul_mem_evenLat k hΛ_mem) z
  have hsec_flow : ∀ (t : ℝ) (z : ℂ), covPi (Φ t (covSec (covPi z))) = covPi (Φ t z) := fun t z => by
    obtain ⟨k, hk⟩ := (hcov_eq _ _).mp (hsec_right (hcov_ne z))
    rw [show covSec (covPi z) = z + (k : ℂ) * Λ by linear_combination hk,
      evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd (zmul_mem_evenLat k hΛ_mem), hcov_per]
  have hloc_sec : ∀ w₀ : ℂ, w₀ ≠ 0 → ∃ σ : ℂ → ℂ,
      ContinuousOn σ (ball w₀ ‖w₀‖) ∧ ∀ w ∈ ball w₀ ‖w₀‖, w ≠ 0 ∧ covPi (σ w) = w := by
    intro w₀ hw₀
    have hwn : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
    let σ : ℂ → ℂ := fun w => covSec w₀ + linInv (Complex.log (w / w₀))
    have hslit : ∀ w ∈ ball w₀ ‖w₀‖, w / w₀ ∈ Complex.slitPlane := fun w hw => by
      rw [mem_ball, dist_eq_norm] at hw
      refine Or.inl ?_
      have h1 : ‖(w - w₀) / w₀‖ < 1 := by rw [norm_div]; exact (div_lt_one hwn).mpr hw
      have h2 := neg_le_of_abs_le (Complex.abs_re_le_norm ((w - w₀) / w₀))
      rw [show w / w₀ = 1 + (w - w₀) / w₀ by field_simp [hw₀]; ring, add_re, one_re]; linarith
    have hlinInv_c : Continuous linInv := by dsimp only [linInv]; fun_prop
    refine ⟨σ, (fun w hw => (continuousAt_const.add (hlinInv_c.continuousAt.comp
      (ContinuousAt.comp (g := Complex.log) (f := fun z : ℂ => z / w₀)
        (Complex.hasDerivAt_log (hslit w hw)).continuousAt (continuousAt_id.div_const w₀)))).continuousWithinAt), fun w hw => ?_⟩
    have hw_ne : w ≠ 0 := fun h0 => by rw [mem_ball, h0, dist_zero_left] at hw; linarith
    refine ⟨hw_ne, ?_⟩
    dsimp only [σ]; rw [hcov_add, hsec_right hw₀]
    dsimp only [covPi]; rw [hlin_right, Complex.exp_log (div_ne_zero hw_ne hw₀)]
    field_simp [hw₀]
  have hlinc : Continuous linPi := by dsimp only [linPi]; fun_prop
  obtain ⟨PFp, hDp, hnp_p, hVp_cov, hψp_cov⟩ :
      ∃ PFp : PlanarFlow, PFp.D = ({0}ᶜ : Set ℂ) ∧ PFp.NoPeriodic ∧
        (∀ z : ℂ, PFp.V (covPi z) = covPi z * linPi (U z)) ∧
        (∀ (t : ℝ) (z : ℂ), PFp.ψ t (covPi z) = covPi (Φ t z)) := by
    let PFp : PlanarFlow :=
      { D := ({0}ᶜ : Set ℂ)
        isOpen_D := isOpen_compl_singleton
        V := fun w => w * linPi (U (covSec w))
        contOn_V := fun w₀ hw₀ => by
          obtain ⟨σ, hσc, hσp⟩ := hloc_sec w₀ hw₀
          have hc : ContinuousOn (fun w => w * linPi (U (σ w))) (ball w₀ ‖w₀‖) :=
            continuousOn_id.mul (hlinc.comp_continuousOn (hUc1.continuous.comp_continuousOn hσc))
          exact ((hc.congr fun w hw => by
            have hsw : U (covSec w) = U (σ w) := by conv_lhs => rw [← (hσp w hw).2, hsec_U]
            exact congrArg (fun u => w * linPi u) hsw).continuousAt
            (Metric.ball_mem_nhds w₀ (norm_pos_iff.mpr hw₀))).continuousWithinAt
        ne_zero := fun w hw => mul_ne_zero hw fun h0 => by
          have hUz : U (covSec w) = 0 := hlin_inj (by rw [h0]; simp [linPi])
          have := hUunit (covSec w); rw [hUz, norm_zero] at this; norm_num at this
        ψ := fun t w => covPi (Φ t (covSec w))
        maps := fun _ _ _ => hcov_ne _
        zero := fun w hw => by rw [hΦ0, hsec_right hw]
        add := fun t s w _ => by rw [hsec_flow, hΦadd]
        hasDeriv := fun t w _ => by
          have h := hcov_hd (hΦd t (covSec w))
          rwa [← hsec_U (z := Φ t (covSec w))] at h
        cont := fun p hp => by
          have hw₀ : p.2 ≠ 0 := hp.2
          obtain ⟨σ, hσc, hσp⟩ := hloc_sec p.2 hw₀
          have hc : ContinuousOn (fun q : ℝ × ℂ => covPi (Φ q.1 (σ q.2)))
              (univ ×ˢ ball p.2 ‖p.2‖) :=
            (Complex.continuous_exp.comp hlinc).comp_continuousOn (hΦcont.comp_continuousOn
              (continuousOn_fst.prodMk (hσc.comp continuousOn_snd fun _ h => h.2)))
          exact ((hc.congr fun q hq => by
            have hsq : covPi (Φ q.1 (covSec q.2)) = covPi (Φ q.1 (σ q.2)) := by
              conv_lhs => rw [← (hσp q.2 hq.2).2, hsec_flow]
            exact hsq).continuousAt
            ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
              ⟨trivial, mem_ball_self (norm_pos_iff.mpr hw₀)⟩)).continuousWithinAt }
    have hnp_p : PFp.NoPeriodic := fun w hw T hT heq => by
      change covPi (Φ T (covSec w)) = w at heq
      conv_rhs at heq => rw [← hsec_right hw]
      obtain ⟨k, hk⟩ := (hcov_eq _ _).mp heq
      exact hno_lat (covSec w) T hT ((k : ℂ) * Λ) (zmul_mem_evenLat k hΛ_mem)
        (by linear_combination hk)
    exact ⟨PFp, rfl, hnp_p, fun z => by dsimp only [PFp]; rw [hsec_U],
      fun t z => hsec_flow t z⟩
  clear covSec hsec_right hsec_U hsec_flow hloc_sec
  let Γ : ℤ → ℝ → ℂ := fun m s => covPi (c s + (m : ℂ) * Eperp)
  have hΓ_ne : ∀ m s, Γ m s ≠ 0 := fun _ _ => hcov_ne _
  have hΓ_scale : ∀ m s, Γ m s = (Real.exp (m : ℝ) : ℂ) * Γ 0 s := fun m s => by
    dsimp only [Γ]; rw [hcov_scale]; simp
  have hΓ_hd : ∀ m s, HasDerivAt (Γ m) (Γ m s * linPi (deriv c s)) s := fun m s =>
    hcov_hd ((hc_hd s).add_const _)
  have hΓ_deriv : ∀ m s, deriv (Γ m) s = Γ m s * linPi (deriv c s) := fun m s => (hΓ_hd m s).deriv
  have hΓ_tr : ∀ m s, 0 < det2 (deriv (Γ m) s) (PFp.V (Γ m s)) := fun m s => by
    have hV : PFp.V (Γ m s) = Γ m s * linPi (U (c s)) := by
      dsimp only [Γ]; rw [hVp_cov, evenLat_period_U hU2 hU2I (zmul_mem_evenLat m hEp_mem)]
    rw [hΓ_deriv, hV, det2_mul_same, hlin_det]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (hΓ_ne m s)))
      (mul_pos (div_pos (by positivity) (sq_pos_of_pos hΛ_pos)) (hc_tr s))
  have hΓ_sc : ∀ m : ℤ, SimpleClosedC1 (Γ m) := fun m =>
    { periodic := fun s => by
        dsimp only [Γ]
        rw [hc_per, show c s + Λ + (m : ℂ) * Eperp =
          (c s + (m : ℂ) * Eperp) + ((1 : ℤ) : ℂ) * Λ by push_cast; ring, hcov_per]
      deriv_cont := by
        rw [show deriv (Γ m) = fun s => Γ m s * linPi (deriv c s) from funext (hΓ_deriv m)]
        exact (continuous_iff_continuousAt.mpr fun s => (hΓ_hd m s).continuousAt).mul
          (hlinc.comp hc_dc)
      hasDeriv := fun s => by rw [hΓ_deriv]; exact hΓ_hd m s
      deriv_ne := fun s h => (hΓ_tr m s).ne' (by rw [h]; simp [det2_eq])
      inj_mod1 := fun s₁ s₂ heq => by
        obtain ⟨k, hk⟩ := (hcov_eq _ _).mp heq
        obtain ⟨k', hk', _, _⟩ := hc_inj s₁ s₂ (k * m₀) (k * n₀)
          (by rw [← latVec_zmul]; dsimp only [Λ] at hk; linear_combination hk)
        exact ⟨k', hk'⟩ }
  have hΓ_w0 : ∀ m : ℤ, curveWind (Γ m) 0 = 1 := fun m => by
    have hq : ∀ s : ℝ, deriv (Γ m) s / (Γ m s - 0) = linPi (deriv c s) := fun s => by
      rw [sub_zero, hΓ_deriv, mul_div_cancel_left₀ _ (hΓ_ne m s)]
    have hint : (∫ s in (0 : ℝ)..1, deriv (Γ m) s / (Γ m s - 0)) = 2 * (Real.pi : ℂ) * I := by
      simp only [hq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun s _ => (hlin_hd (hc_hd s)).continuousAt.continuousWithinAt) (fun s _ => hlin_hd (hc_hd s))
        ((hlinc.comp hc_dc).intervalIntegrable 0 1), ← hlin_sub,
        show c 1 - c 0 = Λ by have := hc_per 0; rw [zero_add] at this; linear_combination this,
        hlin_Λ]
    unfold curveWind; rw [hint, show (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi by simp,
      div_self (by positivity)]
  have hΓ_wscale : ∀ (m : ℤ) (w : ℂ),
      curveWind (Γ m) w = curveWind (Γ 0) ((Real.exp (-(m : ℝ)) : ℂ) * w) := fun m w => by
    have hq : ∀ s : ℝ, deriv (Γ m) s / (Γ m s - w) =
        deriv (Γ 0) s / (Γ 0 s - (Real.exp (-(m : ℝ)) : ℂ) * w) := fun s => by
      rw [hΓ_deriv m s, hΓ_deriv 0 s, hΓ_scale m s]
      set em : ℂ := (Real.exp (m : ℝ) : ℂ)
      set emn : ℂ := (Real.exp (-(m : ℝ)) : ℂ)
      have hmul : em * emn = 1 := by
        dsimp only [em, emn]
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      have hem_ne : em ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      rw [show em * Γ 0 s - w = em * (Γ 0 s - emn * w) by rw [mul_sub, ← mul_assoc, hmul, one_mul],
        mul_assoc, mul_div_mul_left _ _ hem_ne]
    unfold curveWind; simp only [hq]
  have hΓ_disj : ∀ {m₁ m₂ : ℤ}, m₁ ≠ m₂ → ∀ s₁ s₂ : ℝ, Γ m₁ s₁ ≠ Γ m₂ s₂ := by
    intro m₁ m₂ hne s₁ s₂ heq
    obtain ⟨k, hk⟩ := (hcov_eq _ _).mp heq
    have hcs : c s₁ = c s₂ + ((k : ℂ) * Λ + ((m₂ - m₁ : ℤ) : ℂ) * Eperp) := by
      push_cast; linear_combination hk
    have hlat : (k : ℂ) * Λ + ((m₂ - m₁ : ℤ) : ℂ) * Eperp =
        latVec (k * m₀ + (m₂ - m₁) * n₀) (k * n₀ + (m₂ - m₁) * (-m₀)) := by
      rw [hEp_eq, latVec_zmul, latVec_zmul, latVec_add]
    obtain ⟨k', _, hm', hn'⟩ := hc_inj s₁ s₂ _ _ (hlat ▸ hcs)
    have hvec : ((m₂ - m₁ : ℤ) : ℂ) * Eperp = ((k' - k : ℤ) : ℂ) * Λ := by
      have hlv : (k : ℂ) * Λ + ((m₂ - m₁ : ℤ) : ℂ) * Eperp = (k' : ℂ) * Λ := by
        rw [hlat, hm', hn', ← latVec_zmul]
      push_cast at hlv ⊢; linear_combination hlv
    have hd := congrArg (fun z => det2 z Λ) hvec
    rw [show ((m₂ - m₁ : ℤ) : ℂ) = (((m₂ - m₁ : ℤ) : ℝ) : ℂ) by simp,
      show ((k' - k : ℤ) : ℂ) = (((k' - k : ℤ) : ℝ) : ℂ) by simp,
      det2_mul_real_left, det2_mul_real_left, det2_self, mul_zero, det2_neg_I_mul_self] at hd
    have hmz : ((m₂ - m₁ : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hd).resolve_right (sq_pos_of_pos hΛ_pos).ne'
    have hmz' : m₂ - m₁ = 0 := by exact_mod_cast hmz
    exact hne (by omega)
  have hΓ_w_neg1 : ∀ s : ℝ, curveWind (Γ (-1)) (Γ 0 s) = 0 := by
    obtain ⟨_, ⟨smax, rfl⟩, hmax⟩ := (hΓ_sc 0).isCompact_range.exists_isMaxOn
      ⟨Γ 0 0, 0, rfl⟩ continuous_norm.continuousOn
    have hconst : ∀ s : ℝ, curveWind (Γ (-1)) (Γ 0 s) = curveWind (Γ (-1)) (Γ 0 smax) := fun s =>
      curveWind_const_on (hΓ_sc (-1))
        (isPreconnected_univ.image (Γ 0) (hΓ_sc 0).continuous.continuousOn)
        (by rintro _ ⟨u, _, rfl⟩ ⟨v, hv⟩; exact hΓ_disj (by omega) v u hv)
        _ ⟨s, trivial, rfl⟩ _ ⟨smax, trivial, rfl⟩
    intro s; rw [hconst s, hΓ_wscale (-1)]
    simp only [Int.cast_neg, Int.cast_one, neg_neg]
    let ray : ℝ → ℂ := fun t => (Real.exp t : ℂ) * Γ 0 smax
    have hnm : 0 < ‖Γ 0 smax‖ := norm_pos_iff.mpr (hΓ_ne 0 smax)
    have hray_out : ∀ t : ℝ, 1 ≤ t → ray t ∉ range (Γ 0) := by
      rintro t ht ⟨u, hu⟩
      have h1 : ‖Γ 0 u‖ ≤ ‖Γ 0 smax‖ := hmax ⟨u, rfl⟩
      have h2 : ‖ray t‖ = Real.exp t * ‖Γ 0 smax‖ := by
        dsimp only [ray]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      have h3 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr (by linarith)
      rw [hu] at h1; nlinarith
    obtain ⟨R, hR, _, hR0⟩ := curveWind_eq_zero_of_large (hΓ_sc 0)
    let tbig : ℝ := max 1 (Real.log (R / ‖Γ 0 smax‖) + 1)
    have hray_big : R ≤ ‖ray tbig‖ := by
      dsimp only [ray]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h2 := Real.exp_le_exp.mpr
        (show Real.log (R / ‖Γ 0 smax‖) ≤ tbig by
          linarith [le_max_right (1 : ℝ) (Real.log (R / ‖Γ 0 smax‖) + 1)])
      rw [Real.exp_log (div_pos hR hnm)] at h2
      exact (div_le_iff₀ hnm).mp h2
    rw [← (hR0 _ hray_big).2]
    exact curveWind_const_on (hΓ_sc 0)
      (isPreconnected_Ici.image ray (by dsimp only [ray]; fun_prop))
      (by rintro _ ⟨t, ht, rfl⟩; exact hray_out t ht)
      _ ⟨1, (le_rfl : (1 : ℝ) ≤ 1), rfl⟩ _ ⟨tbig, (le_max_left _ _ : (1 : ℝ) ≤ tbig), rfl⟩
  obtain ⟨hj_neg1, hforw_neg1⟩ := PFp.punctured_transversal_k0 hDp hnp_p (hΓ_sc (-1))
    (hΓ_ne (-1)) (hΓ_tr (-1)) (hΓ_w0 (-1))
  obtain ⟨_, hforw_0⟩ := PFp.punctured_transversal_k0 hDp hnp_p (hΓ_sc 0)
    (hΓ_ne 0) (hΓ_tr 0) (hΓ_w0 0)
  have hΓ0_eq : ∀ s, Γ 0 s = covPi (c s) := fun s => by simp [Γ]
  have hΓm1_eq : ∀ u, Γ (-1) u = covPi (c u - Eperp) := fun u => by simp [Γ, sub_eq_add_neg]
  have hret_ex : ∀ s : ℝ, ∃ (t u : ℝ), 0 < t ∧ Φ t (c s) = c u - Eperp := fun s => by
    obtain ⟨t, ht0, u₀, hu₀⟩ := PFp.punctured_annulus_hit hDp hnp_p
      (hΓ_sc (-1)) (hΓ_sc 0) (hΓ_ne (-1)) (hΓ_ne 0) (hΓ_tr 0) (hΓ_w0 (-1)) (hΓ_w0 0)
      (hΓ_ne 0 s) (Or.inl ⟨s, rfl⟩) (Or.inr (by rw [hΓ_w_neg1 s]; norm_num))
    have htp : 0 < t := lt_of_le_of_ne ht0 fun h0 => by
      rw [← h0, PFp.zero _ (hDp ▸ hΓ_ne 0 s)] at hu₀
      exact hΓ_disj (by omega) u₀ s hu₀
    have hcov_hit : covPi (Φ t (c s)) = covPi (c u₀ - Eperp) := by
      have h1 : PFp.ψ t (Γ 0 s) = covPi (Φ t (c s)) := by rw [hΓ0_eq]; exact hψp_cov t (c s)
      rw [← h1, ← hΓm1_eq, hu₀]
    obtain ⟨k, hk⟩ := (hcov_eq _ _).mp hcov_hit
    exact ⟨t, u₀ + (k : ℝ), htp, by rw [hc_perZ]; linear_combination hk⟩
  have hret_t_uniq : ∀ (s t₁ t₂ : ℝ), 0 < t₁ → 0 < t₂ →
      PFp.ψ t₁ (Γ 0 s) ∈ range (Γ (-1)) → PFp.ψ t₂ (Γ 0 s) ∈ range (Γ (-1)) → t₁ = t₂ := by
    intro s t₁ t₂ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim ((hforw_neg1 u₁ (t₂ - t₁) (sub_pos.mpr hlt)).1
        ⟨u₂, by rw [hu₁, ← PFp.add _ _ _ (hDp ▸ hΓ_ne 0 s), sub_add_cancel, hu₂]⟩)
    · rfl
    · exact False.elim ((hforw_neg1 u₂ (t₁ - t₂) (sub_pos.mpr hgt)).1
        ⟨u₁, by rw [hu₂, ← PFp.add _ _ _ (hDp ▸ hΓ_ne 0 s), sub_add_cancel, hu₁]⟩)
  choose τ fRet hτ_pos hret_eq using hret_ex
  have hret_p : ∀ s : ℝ, PFp.ψ (τ s) (Γ 0 s) = Γ (-1) (fRet s) := fun s => by
    rw [hΓ0_eq]; rw [hψp_cov, hret_eq, hΓm1_eq]
  have hret_uniq : ∀ (s t u : ℝ), 0 < t → Φ t (c s) = c u - Eperp →
      t = τ s ∧ u = fRet s := fun s t u ht heq => by
    have hp : PFp.ψ t (Γ 0 s) = Γ (-1) u := by
      rw [hΓ0_eq]; rw [hψp_cov, heq, hΓm1_eq]
    have hteq : t = τ s :=
      hret_t_uniq s t (τ s) ht (hτ_pos s) ⟨u, hp.symm⟩ ⟨fRet s, (hret_p s).symm⟩
    exact ⟨hteq, hc_only_inj (by rw [hteq, hret_eq] at heq; linear_combination -heq)⟩
  have hper_ret : ∀ s : ℝ, τ (s + 1) = τ s ∧ fRet (s + 1) = fRet s + 1 := fun s => by
    obtain ⟨h1, h2⟩ := hret_uniq (s + 1) (τ s) (fRet s + 1) (hτ_pos s) (by
      rw [hc_per s, evenLat_period_flow hL hLip hU2 hU2I hΦ0 hΦd hΛ_mem, hret_eq s, hc_per]; ring)
    exact ⟨h1.symm, h2.symm⟩
  have hτ_per : ∀ s : ℝ, τ (s + 1) = τ s := fun s => (hper_ret s).1
  have hf_per : ∀ s : ℝ, fRet (s + 1) = fRet s + 1 := fun s => (hper_ret s).2
  have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun s₀ =>
    Metric.continuousAt_iff.mpr fun ε hε => by
      obtain ⟨δ₁, hδ₁, hj⟩ := hj_neg1 (fRet s₀)
      let η : ℝ := min (ε / 2) (min (δ₁ / 2) (τ s₀ / 2))
      have hη : 0 < η := lt_min (half_pos hε) (lt_min (half_pos hδ₁) (half_pos (hτ_pos s₀)))
      obtain ⟨hp_out, hm_out, hm_w, hp_w⟩ := hj η
        ⟨hη, lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁)⟩
      let gm : ℝ → ℂ := fun s => PFp.ψ (τ s₀ - η) (Γ 0 s)
      let gp : ℝ → ℂ := fun s => PFp.ψ (τ s₀ + η) (Γ 0 s)
      have hgmc : Continuous gm := PFp.cont.comp_continuous
        (continuous_const.prodMk (hΓ_sc 0).continuous) fun s => ⟨trivial, hDp ▸ hΓ_ne 0 s⟩
      have hgpc : Continuous gp := PFp.cont.comp_continuous
        (continuous_const.prodMk (hΓ_sc 0).continuous) fun s => ⟨trivial, hDp ▸ hΓ_ne 0 s⟩
      have hgm0 : gm s₀ = PFp.ψ (-η) (Γ (-1) (fRet s₀)) := by
        dsimp only [gm]; rw [← hret_p s₀, ← PFp.add _ _ _ (hDp ▸ hΓ_ne 0 s₀)]; congr 1; ring
      have hgp0 : gp s₀ = PFp.ψ η (Γ (-1) (fRet s₀)) := by
        dsimp only [gp]; rw [← hret_p s₀, ← PFp.add _ _ _ (hDp ▸ hΓ_ne 0 s₀)]; congr 1; ring
      have hopen_c : IsOpen (range (Γ (-1)))ᶜ := (hΓ_sc (-1)).isClosed_range.isOpen_compl
      have hwc : ContinuousOn (curveWind (Γ (-1))) (range (Γ (-1)))ᶜ :=
        continuousOn_curveWind (hΓ_sc (-1))
      have hev_m : ∀ᶠ s in nhds s₀,
          gm s ∉ range (Γ (-1)) ∧ |curveWind (Γ (-1)) (gm s)| < 1 / 2 := by
        have h1 := hgmc.continuousAt.eventually (hopen_c.mem_nhds (hgm0 ▸ hm_out))
        have h2 : ContinuousAt (fun s => curveWind (Γ (-1)) (gm s)) s₀ :=
          (hwc.continuousAt (hopen_c.mem_nhds (hgm0 ▸ hm_out))).comp hgmc.continuousAt
        have h3 := h2.eventually
          (Metric.ball_mem_nhds (curveWind (Γ (-1)) (gm s₀)) (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [h1, h3] with s hs1 hs3
        change dist (curveWind (Γ (-1)) (gm s)) (curveWind (Γ (-1)) (gm s₀)) < 1 / 2 at hs3
        rw [hgm0, hm_w, Real.dist_eq, sub_zero] at hs3
        exact ⟨hs1, hs3⟩
      have hev_p : ∀ᶠ s in nhds s₀,
          gp s ∉ range (Γ (-1)) ∧ |curveWind (Γ (-1)) (gp s) - 1| < 1 / 2 := by
        have h1 := hgpc.continuousAt.eventually (hopen_c.mem_nhds (hgp0 ▸ hp_out))
        have h2 : ContinuousAt (fun s => curveWind (Γ (-1)) (gp s)) s₀ :=
          (hwc.continuousAt (hopen_c.mem_nhds (hgp0 ▸ hp_out))).comp hgpc.continuousAt
        have h3 := h2.eventually
          (Metric.ball_mem_nhds (curveWind (Γ (-1)) (gp s₀)) (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [h1, h3] with s hs1 hs3
        change dist (curveWind (Γ (-1)) (gp s)) (curveWind (Γ (-1)) (gp s₀)) < 1 / 2 at hs3
        rw [hgp0, hp_w, Real.dist_eq] at hs3
        exact ⟨hs1, hs3⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_m.and hev_p)
      refine ⟨ρ, hρ, fun s hs => ?_⟩
      obtain ⟨⟨hms_out, hms_w⟩, ⟨hps_out, hps_w⟩⟩ := hball hs
      have hlo : τ s₀ - η < τ s := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hms_out ⟨fRet s, by dsimp only [gm]; rw [← heq, hret_p s]⟩
        · have hw1 : curveWind (Γ (-1)) (gm s) = 1 := by
            rw [show gm s = PFp.ψ (τ s₀ - η - τ s) (Γ (-1) (fRet s)) by
              dsimp only [gm]; rw [← hret_p s, ← PFp.add _ _ _ (hDp ▸ hΓ_ne 0 s)]; congr 1; ring]
            exact (hforw_neg1 (fRet s) _ (by linarith)).2
          rw [hw1] at hms_w; norm_num at hms_w
      have hhi : τ s < τ s₀ + η := by
        by_contra hle; push Not at hle
        have hfree : ∀ t ∈ Icc (0 : ℝ) (τ s₀ + η), PFp.ψ t (Γ 0 s) ∉ range (Γ (-1)) := by
          intro t ht hmem
          rcases eq_or_lt_of_le ht.1 with rfl | htp
          · obtain ⟨u, hu⟩ := hmem
            rw [PFp.zero _ (hDp ▸ hΓ_ne 0 s)] at hu; exact hΓ_disj (by omega) u s hu
          · have hteq := hret_t_uniq s t (τ s) htp (hτ_pos s) hmem ⟨fRet s, (hret_p s).symm⟩
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact hps_out hmem
            · linarith
        have hw0 : curveWind (Γ (-1)) (gp s) = 0 := by
          have hΓ0D : Γ 0 s ∈ PFp.D := by rw [hDp]; exact hΓ_ne 0 s
          have hz0 : Γ 0 s = PFp.ψ 0 (Γ 0 s) := (PFp.zero (Γ 0 s) hΓ0D).symm
          rw [← hΓ_w_neg1 s]
          conv_rhs => arg 2; rw [hz0]
          exact curveWind_const_on (hΓ_sc (-1))
            (isPreconnected_Icc.image (fun t => PFp.ψ t (Γ 0 s))
              (continuous_iff_continuousAt.mpr fun t =>
                (PFp.hasDeriv t _ hΓ0D).continuousAt).continuousOn)
            (by rintro _ ⟨t, ht, rfl⟩; exact hfree t ht)
            _ ⟨τ s₀ + η, ⟨by linarith [hτ_pos s₀], le_rfl⟩, rfl⟩
            _ ⟨0, ⟨le_rfl, by linarith [hτ_pos s₀]⟩, rfl⟩
        rw [hw0] at hps_w; norm_num at hps_w
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [show η ≤ ε / 2 from min_le_left _ _],
        by linarith [show η ≤ ε / 2 from min_le_left _ _]⟩
  obtain ⟨u_cmax, _, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    (continuous_norm.comp hcc).continuousOn
  let Cc : ℝ := ‖c u_cmax‖
  have hc_fract_bd : ∀ s : ℝ, ‖c (Int.fract s)‖ ≤ Cc := fun s =>
    hc_max ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hc_decomp : ∀ s : ℝ, c s = c (Int.fract s) + (⌊s⌋ : ℂ) * Λ := fun s => by
    have := hc_perZ ⌊s⌋ (Int.fract s); rwa [Int.fract_add_floor] at this
  have hc_proper : ∀ s : ℝ, |s| * ‖Λ‖ - (Cc + ‖Λ‖) ≤ ‖c s‖ := fun s => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub ((⌊s⌋ : ℂ) * Λ) (c s) 0
    have hdiff : (⌊s⌋ : ℂ) * Λ - c s = -c (Int.fract s) := by rw [hc_decomp s]; ring
    rw [sub_zero, sub_zero, hdiff, norm_neg, norm_mul, Complex.norm_intCast] at h1
    have hfl : |s| - 1 ≤ |(⌊s⌋ : ℝ)| := by
      have ha := Int.floor_le s; have hb := Int.lt_floor_add_one s
      rcases abs_cases s with ⟨hs, _⟩ | ⟨hs, _⟩
      · linarith [le_abs_self (⌊s⌋ : ℝ)]
      · linarith [neg_abs_le (⌊s⌋ : ℝ)]
    have hflm : (|s| - 1) * ‖Λ‖ ≤ |(⌊s⌋ : ℝ)| * ‖Λ‖ := mul_le_mul_of_nonneg_right hfl hΛ_pos.le
    linarith [hc_fract_bd s, hflm]
  have hcf_cont : Continuous (fun s => c (fRet s)) := by
    rw [show (fun s => c (fRet s)) = fun s => Φ (τ s) (c s) + Eperp from
      funext fun s => by linear_combination -(hret_eq s)]
    exact (hΦcont.comp (hτ_cont.prodMk hcc)).add continuous_const
  have hf_cont : Continuous fRet := continuous_iff_continuousAt.mpr fun s₀ =>
    Metric.continuousAt_iff.mpr fun ε hε => by
      obtain ⟨smax, _, hmax_cf⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).exists_isMaxOn
        ⟨s₀, by linarith, by linarith⟩ (continuous_norm.comp hcf_cont).continuousOn
      let Mf : ℝ := ‖c (fRet smax)‖
      let B : ℝ := (Mf + Cc + ‖Λ‖) / ‖Λ‖ + |fRet s₀| + 1
      have hf_inB : ∀ s ∈ Icc (s₀ - 1) (s₀ + 1), fRet s ∈ Icc (-B) B := fun s hs => by
        have h1 : ‖c (fRet s)‖ ≤ Mf := hmax_cf hs
        have h3 : |fRet s| ≤ (Mf + Cc + ‖Λ‖) / ‖Λ‖ :=
          (le_div_iff₀ hΛ_pos).mpr (by linarith [hc_proper (fRet s)])
        exact abs_le.mp (by dsimp only [B]; linarith [abs_nonneg (fRet s₀)])
      let Kbad : Set ℝ := Icc (-B) B ∩ (Ioo (fRet s₀ - ε) (fRet s₀ + ε))ᶜ
      have hKbad_c : IsCompact Kbad := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter isOpen_Ioo.isClosed_compl) inter_subset_left
      have hnot_bad : c (fRet s₀) ∉ c '' Kbad := by
        rintro ⟨u, ⟨_, hu2⟩, heq⟩
        exact hu2 (by rw [hc_only_inj heq]; exact ⟨by linarith, by linarith⟩)
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hcf_cont.continuousAt.eventually
        ((hKbad_c.image hcc).isClosed.isOpen_compl.mem_nhds hnot_bad))
      refine ⟨min ρ 1, lt_min hρ one_pos, fun s hs => ?_⟩
      have hs1 : s ∈ Icc (s₀ - 1) (s₀ + 1) := by
        have h := lt_of_lt_of_le hs (min_le_right _ _)
        rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
      have hout : c (fRet s) ∉ c '' Kbad := hball (lt_of_lt_of_le hs (min_le_left _ _))
      have hin : fRet s ∈ Ioo (fRet s₀ - ε) (fRet s₀ + ε) := by
        by_contra hni; exact hout ⟨fRet s, ⟨hf_inB s hs1, hni⟩, rfl⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
  have hf_inj : Function.Injective fRet := fun s₁ s₂ heq => by
    have hsame : Φ (τ s₁) (c s₁) = Φ (τ s₂) (c s₂) := by rw [hret_eq, hret_eq, heq]
    rcases lt_trichotomy (τ s₁) (τ s₂) with hlt | hteq | hgt
    · exfalso
      have h1 : Φ (τ s₂ - τ s₁) (c s₂) = c s₁ := by
        rw [sub_eq_neg_add, hΦadd, ← hsame, ← hΦadd, neg_add_cancel, hΦ0]
      have h2 : PFp.ψ (τ s₂ - τ s₁) (Γ 0 s₂) = Γ 0 s₁ := by
        rw [hΓ0_eq, hΓ0_eq]; rw [hψp_cov, h1]
      exact (hforw_0 s₂ _ (sub_pos.mpr hlt)).1 ⟨s₁, h2.symm⟩
    · exact hc_only_inj (by
        calc c s₁ = Φ (-τ s₁) (Φ (τ s₁) (c s₁)) := by rw [← hΦadd, neg_add_cancel, hΦ0]
          _ = Φ (-τ s₂) (Φ (τ s₂) (c s₂)) := by rw [hsame, hteq]
          _ = c s₂ := by rw [← hΦadd, neg_add_cancel, hΦ0])
    · exfalso
      have h1 : Φ (τ s₁ - τ s₂) (c s₁) = c s₂ := by
        rw [sub_eq_neg_add, hΦadd, hsame, ← hΦadd, neg_add_cancel, hΦ0]
      have h2 : PFp.ψ (τ s₁ - τ s₂) (Γ 0 s₁) = Γ 0 s₂ := by
        rw [hΓ0_eq, hΓ0_eq]; rw [hψp_cov, h1]
      exact (hforw_0 s₁ _ (sub_pos.mpr hgt)).1 ⟨s₂, h2.symm⟩
  have hf_mono : StrictMono fRet := fun s₁ s₂ hlt => by
    by_contra hle; push Not at hle
    have hgt : fRet s₂ < fRet s₁ := lt_of_le_of_ne hle fun h => hlt.ne (hf_inj h.symm)
    let q : ℝ → ℝ := fun t => fRet ((1 - t) * s₂ + t) - fRet ((1 - t) * s₁)
    have hqc : Continuous q := by dsimp only [q]; fun_prop
    have hq0 : q 0 < 0 := by simp [q]; linarith
    have hq1 : 0 < q 1 := by simp [q]; have := hf_per 0; rw [zero_add] at this; linarith
    obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc zero_le_one hqc.continuousOn ⟨hq0.le, hq1.le⟩
    have heq := hf_inj (sub_eq_zero.mp hqt)
    have h0eq : (1 - t) * (s₂ - s₁) + t = 0 := by linarith
    have h1 : 0 ≤ (1 - t) * (s₂ - s₁) := mul_nonneg (by linarith [ht.2]) (by linarith)
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · simp at h0eq; linarith
    · linarith
  let zR : ℂ := hRefl (c 0) + I
  let wR : ℂ := covPi zR
  have hwR_ne : wR ≠ 0 := hcov_ne zR
  have hwR_pos : 0 < ‖wR‖ := norm_pos_iff.mpr hwR_ne
  obtain ⟨r₀, hr₀, hr₀d⟩ := Metric.isOpen_iff.mp (hΓ_sc 0).isClosed_range.isOpen_compl 0
    (by rintro ⟨s, hs⟩; exact hΓ_ne 0 s hs)
  obtain ⟨R₀, hR₀, _, hR₀w⟩ := curveWind_eq_zero_of_large (hΓ_sc 0)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.log (‖wR‖ / r₀) + 1)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (Real.log (R₀ / ‖wR‖) + 1)
  let m₂ : ℤ := (M₂ : ℤ)
  let m₁ : ℤ := -(M₁ : ℤ)
  have hsmall2 : ‖(Real.exp (-(m₂ : ℝ)) : ℂ) * wR‖ < r₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.log (‖wR‖ / r₀) < (m₂ : ℝ) := by dsimp only [m₂]; push_cast; linarith
    have h2 : Real.exp (-(m₂ : ℝ)) < r₀ / ‖wR‖ := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (div_pos hr₀ hwR_pos), inv_div]
      exact (Real.log_lt_iff_lt_exp (div_pos hwR_pos hr₀)).mp h1
    have := mul_lt_mul_of_pos_right h2 hwR_pos
    rwa [div_mul_cancel₀ _ hwR_pos.ne'] at this
  have hbig1 : R₀ ≤ ‖(Real.exp (-(m₁ : ℝ)) : ℂ) * wR‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 := Real.exp_le_exp.mpr
      (show Real.log (R₀ / ‖wR‖) ≤ -(m₁ : ℝ) by dsimp only [m₁]; push_cast; linarith)
    rw [Real.exp_log (div_pos hR₀ hwR_pos)] at h2
    exact (div_le_iff₀ hwR_pos).mp h2
  have hin2 : wR ∉ range (Γ m₂) ∧ curveWind (Γ m₂) wR = 1 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs⟩
      exact hr₀d (by rwa [mem_ball, dist_zero_right]) ⟨s, by
        rw [← hs, hΓ_scale m₂ s, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]⟩
    · rw [hΓ_wscale m₂, ← hΓ_w0 0]
      exact curveWind_const_on (hΓ_sc 0) (convex_ball 0 r₀).isPreconnected hr₀d
        _ (by rwa [mem_ball, dist_zero_right]) 0 (mem_ball_self hr₀)
  obtain ⟨t₀, _, u_hit, hu_hit⟩ := PFp.punctured_annulus_hit hDp hnp_p
    (hΓ_sc m₁) (hΓ_sc m₂) (hΓ_ne m₁) (hΓ_ne m₂) (hΓ_tr m₂) (hΓ_w0 m₁) (hΓ_w0 m₂)
    hwR_ne (Or.inr hin2) (Or.inr (by rw [hΓ_wscale m₁, (hR₀w _ hbig1).2]; norm_num))
  have hcov_hitR : covPi (Φ t₀ zR) = covPi (c u_hit + (m₁ : ℂ) * Eperp) := by
    rw [← hψp_cov t₀ zR]; exact hu_hit.symm
  obtain ⟨kR, hkR⟩ := (hcov_eq _ _).mp hcov_hitR
  let sR : ℝ := u_hit + (kR : ℝ)
  have hhitR : Φ t₀ zR = c sR + (m₁ : ℂ) * Eperp := by
    dsimp only [sR]; rw [hc_perZ]; linear_combination hkR
  exact kneser_return_contradiction hL hUunit hLip hεb hUb hU2 hU2I hΦ0 hΦd hΦadd hno_lat
    hmn_ne rfl hEp_eq hΛ_pos hc_perZ hc_fract_bd hc_decomp hτ_pos hτ_cont hτ_per
    hf_cont hf_mono hf_per hret_eq hhitR

/-- Final assembly resolving MathOverflow 415247: taking `M = N = KleinM` (dimension `2`),
both `M` and `N` are compact connected second-countable Hausdorff smooth manifolds admitting
smooth `1`-dimensional foliations, every non-trivial smooth foliation of `M` and of `N` has a
compact leaf by `kneser_klein`, and `M × N` admits the smooth `1`-dimensional foliation
`kleinIrrFoliation` without any compact leaf. -/
theorem solution_main :
    ∃ (m n : ℕ)
      (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (AM : SmoothAtlas m M)
      (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (AN : SmoothAtlas n N)
      (AP : SmoothAtlas (m + n) (M × N)),
      IsProductAtlas AM AN AP ∧
      (∃ k : ℕ, 0 < k ∧ k < m ∧ Nonempty (SmoothFoliation AM k)) ∧
      (∃ k : ℕ, 0 < k ∧ k < n ∧ Nonempty (SmoothFoliation AN k)) ∧
      (∀ k : ℕ, 0 < k → k < m → ∀ F : SmoothFoliation AM k,
        ∃ L : Set M, IsLeaf F L ∧ IsCompact L) ∧
      (∀ k : ℕ, 0 < k → k < n → ∀ F : SmoothFoliation AN k,
        ∃ L : Set N, IsLeaf F L ∧ IsCompact L) ∧
      (∃ (k : ℕ) (F : SmoothFoliation AP k),
        0 < k ∧ k < m + n ∧ ∀ L : Set (M × N), IsLeaf F L → ¬ IsCompact L) :=
  ⟨2, 2,
    KleinM, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, kleinAtlas,
    KleinM, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, kleinAtlas,
    kleinProdAtlas,
    isProductAtlas_kleinProdAtlas,
    ⟨1, by omega, by omega, ⟨kleinVertFoliation⟩⟩,
    ⟨1, by omega, by omega, ⟨kleinVertFoliation⟩⟩,
    kneser_klein,
    kneser_klein,
    ⟨1, kleinIrrFoliation, by omega, by omega, kleinIrrFoliation_no_compact_leaf⟩⟩

end MO415247

theorem OMA.solution : type_of% @OMA.S_mo_415247.main :=
  MO415247.solution_main
