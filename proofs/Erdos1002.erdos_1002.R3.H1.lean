import OMAReductions.R_Erdos1002_erdos_1002_R3
import Mathlib
-- Problem: Erdős Problem 1002, step R3.H1
-- Credit: @gearashi
-- Source: https://github.com/ronut01/erdos1002-lean/tree/60c60f2af44d6d57f8ec80889ae834064e0c7b72
-- Source: https://github.com/ShouqiaoW/erdos/tree/d28713ac8245ca86a686b8c67370a8d19d81b242
/-!
# Large deviations of the continuants

A port of a part of the public Lean development erdos1002-lean, which formalizes Sangyoon Kwon's proof (first source, Apache
License 2.0). It includes files by Shouqiao Wang (second source, MIT License, notice below).
Outline. log q_r differs from the sum of -log over the first r iterates of the Gauss map by at most log 2. The terms are
centered with Lévy's constant, which is the Gauss mean of -log, and capped at a level of order log (r+1); the excess over
the cap is bounded with the product bound for large digits. Each capped term is replaced by a function of W digits, and the
sum of these is cut into blocks of length 2W. Blocks of one parity nearly decouple by the mixing of the digits, the
covariance decay of the capped terms bounds the second moment of a block, and this gives an exponential moment bound for the
whole sum. Markov's inequality finishes the proof.

Changes to the sources: ported from Lean 4.35 to this Mathlib version, only the needed parts, joined in one file, slow
arithmetic steps sped up. The lemmas whose names start with z and the last theorem are new; they
bring the result to the wording of the step.

Notice for the parts from the second source: MIT License, Copyright (c) 2026 Shouqiao Wang. Permission is hereby granted,
free of charge, to any person obtaining a copy of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do
so, subject to the following conditions: The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software. THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
OTHER DEALINGS IN THE SOFTWARE.
-/
noncomputable section
namespace Kwon1002
section
open Set
def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹
def gaussIter (α : ℝ) (j : ℕ) : ℝ := gaussMap^[j] α
def digit (α : ℝ) (j : ℕ) : ℕ := ⌊(gaussIter α j)⁻¹⌋.toNat
@[simp] lemma gaussIter_zero (α : ℝ) : gaussIter α 0 = α := rfl
lemma gaussIter_succ (α : ℝ) (j : ℕ) :
    gaussIter α (j + 1) = gaussMap (gaussIter α j) := by
  simp [gaussIter, Function.iterate_succ_apply']
lemma gaussMap_irrational {x : ℝ} (hirr : Irrational x) :
    Irrational (gaussMap x) := by
  have h : gaussMap x = x⁻¹ - (⌊x⁻¹⌋ : ℝ) := rfl
  rw [h]
  exact Irrational.sub_intCast (Irrational.inv hirr) ⌊x⁻¹⌋
lemma gaussIter_irrational {α : ℝ} (hirr : Irrational α) (j : ℕ) :
    Irrational (gaussIter α j) := by
  induction j with
  | zero => simpa using hirr
  | succ j ih => rw [gaussIter_succ]; exact gaussMap_irrational ih
lemma gaussMap_mem_Ioo {x : ℝ} (hirr : Irrational x) :
    gaussMap x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨(Int.fract_nonneg _).lt_of_ne' ?_, Int.fract_lt_one _⟩
  intro h0
  have hd : x⁻¹ - (⌊x⁻¹⌋ : ℝ) = 0 := h0
  exact (hirr.inv.ne_int ⌊x⁻¹⌋) (by linarith)
lemma gaussIter_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (j : ℕ) : gaussIter α j ∈ Ioo (0 : ℝ) 1 := by
  cases j with
  | zero => simpa using hα
  | succ j =>
    rw [gaussIter_succ]
    exact gaussMap_mem_Ioo (gaussIter_irrational hirr j)
lemma one_le_digit {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (j : ℕ) : 1 ≤ digit α j := by
  have hj := gaussIter_mem_Ioo hα hirr j
  have h1 : (1 : ℝ) ≤ (gaussIter α j)⁻¹ := by
    rw [le_inv_comm₀ one_pos hj.1]
    simpa using hj.2.le
  have hfl : (1 : ℤ) ≤ ⌊(gaussIter α j)⁻¹⌋ := by
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h1)
  simpa [digit] using Int.toNat_le_toNat hfl
lemma inv_gaussIter_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (j : ℕ) :
    (gaussIter α j)⁻¹ = (digit α j : ℝ) + gaussIter α (j + 1) := by
  have hj := gaussIter_mem_Ioo hα hirr j
  have hfl : (0 : ℤ) ≤ ⌊(gaussIter α j)⁻¹⌋ :=
    Int.floor_nonneg.mpr (inv_nonneg.mpr hj.1.le)
  have hcast : ((⌊(gaussIter α j)⁻¹⌋.toNat : ℕ) : ℝ)
      = ((⌊(gaussIter α j)⁻¹⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl
  rw [gaussIter_succ]
  unfold gaussMap digit
  rw [hcast]
  unfold Int.fract
  ring
end
section
open Filter Set
def betaProd (α : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range (j + 1), gaussIter α i
lemma betaProd_zero (α : ℝ) : betaProd α 0 = gaussIter α 0 := by
  unfold betaProd
  simp
lemma betaProd_succ (α : ℝ) (j : ℕ) :
    betaProd α (j + 1) = betaProd α j * gaussIter α (j + 1) := by
  unfold betaProd
  rw [Finset.prod_range_succ]
end
def denom (α : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => digit α 0
  | j + 2 => digit α (j + 1) * denom α (j + 1) + denom α j
section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Erdos1002
def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)
theorem unitClamp_nonneg (x : ℝ) : 0 ≤ unitClamp x := by
  exact le_max_left _ _
theorem unitClamp_mono : Monotone unitClamp := by
  intro x y hxy
  unfold unitClamp
  exact max_le_max_left 0 (min_le_min_right 1 hxy)
theorem unitClamp_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitClamp x = x := by
  simp [unitClamp, hx.1, hx.2]
theorem unitClamp_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    unitClamp x = 0 := by
  simp [unitClamp, hx]
theorem unitClamp_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    unitClamp x = 1 := by
  simp [unitClamp, hx]
def gaussCDF (x : ℝ) : ℝ :=
  Real.log (1 + unitClamp x) / Real.log 2
theorem continuous_gaussCDF : Continuous gaussCDF := by
  unfold gaussCDF
  have hc : Continuous (fun x : ℝ ↦ 1 + unitClamp x) := by
    unfold unitClamp
    fun_prop
  exact (hc.log (fun x ↦ ne_of_gt (by
    linarith [unitClamp_nonneg x]))).div_const _
theorem gaussCDF_mono : Monotone gaussCDF := by
  intro x y hxy
  have hclamp : unitClamp x ≤ unitClamp y := unitClamp_mono hxy
  have hxpos : 0 < 1 + unitClamp x := by
    linarith [unitClamp_nonneg x]
  have hypos : 0 < 1 + unitClamp y := by
    linarith [unitClamp_nonneg y]
  have hlog : Real.log (1 + unitClamp x) ≤
      Real.log (1 + unitClamp y) := by
    exact (Real.strictMonoOn_log.le_iff_le
      (a := 1 + unitClamp x) (b := 1 + unitClamp y) hxpos hypos).mpr
        (by linarith)
  exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
def gaussStieltjes : StieltjesFunction ℝ where
  toFun := gaussCDF
  mono' := gaussCDF_mono
  right_continuous' := fun _ ↦ continuous_gaussCDF.continuousWithinAt
theorem gaussCDF_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    gaussCDF x = 0 := by
  rw [gaussCDF, unitClamp_eq_zero_of_le hx]
  simp
theorem gaussCDF_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    gaussCDF x = 1 := by
  rw [gaussCDF, unitClamp_eq_one_of_le hx]
  norm_num
theorem tendsto_gaussCDF_atBot : Tendsto gaussCDF atBot (nhds 0) := by
  have h : gaussCDF =ᶠ[atBot] fun _ ↦ 0 := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact gaussCDF_eq_zero_of_le hx
  rw [tendsto_congr' h]
  exact tendsto_const_nhds
theorem tendsto_gaussCDF_atTop : Tendsto gaussCDF atTop (nhds 1) := by
  have h : gaussCDF =ᶠ[atTop] fun _ ↦ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact gaussCDF_eq_one_of_le hx
  rw [tendsto_congr' h]
  exact tendsto_const_nhds
def gaussMeasure : Measure ℝ := gaussStieltjes.measure
instance gaussMeasure_isProbabilityMeasure : IsProbabilityMeasure gaussMeasure where
  measure_univ := by
    rw [gaussMeasure, gaussStieltjes.measure_univ
      tendsto_gaussCDF_atBot tendsto_gaussCDF_atTop]
    norm_num
theorem gaussMeasure_real_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioc a b) =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hdiff : 0 ≤ gaussCDF b - gaussCDF a :=
    sub_nonneg.mpr (gaussCDF_mono hab)
  rw [measureReal_def, gaussMeasure, gaussStieltjes.measure_Ioc,
    show ((gaussStieltjes : ℝ → ℝ) b - (gaussStieltjes : ℝ → ℝ) a) =
      gaussCDF b - gaussCDF a by rfl,
    ENNReal.toReal_ofReal hdiff]
  rw [gaussCDF, gaussCDF, unitClamp_eq_of_mem_Icc haI,
    unitClamp_eq_of_mem_Icc hbI]
  ring
def firstDigitCylinder (q : ℕ) : Set ℝ :=
  Ioc (1 / ((q + 1 : ℕ) : ℝ)) (1 / (q : ℝ))
def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹
def gaussFirstDigit (x : ℝ) : ℤ := ⌊x⁻¹⌋
def gaussInverseBranch (q : ℕ) (y : ℝ) : ℝ :=
  1 / ((q : ℝ) + y)
theorem measurable_gaussMap : Measurable gaussMap := by
  exact measurable_inv.fract
theorem measurable_gaussInverseBranch (q : ℕ) :
    Measurable (gaussInverseBranch q) :=
  measurable_const.div (measurable_const.add measurable_id)
theorem gaussFirstDigit_eq_iff_mem_firstDigitCylinder
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussFirstDigit x = (q : ℤ) ↔ x ∈ firstDigitCylinder q := by
  have hx0 : 0 < x := hx.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1R : (0 : ℝ) < (q + 1 : ℕ) := by positivity
  rw [gaussFirstDigit, Int.floor_eq_iff]
  constructor
  · rintro ⟨hl, hu⟩
    rw [firstDigitCylinder]
    constructor
    · apply (one_div_lt hq1R hx0).2
      simpa only [one_div, Nat.cast_add, Nat.cast_one, Int.cast_natCast] using hu
    · apply (le_one_div hx0 hqR).2
      simpa only [one_div, Int.cast_natCast] using hl
  · rintro ⟨hl, hu⟩
    constructor
    · have h := (le_one_div hx0 hqR).1 hu
      simpa only [one_div, Int.cast_natCast] using h
    · have h := (one_div_lt hq1R hx0).1 hl
      simpa only [one_div, Nat.cast_add, Nat.cast_one, Int.cast_natCast] using h
theorem firstDigitCylinder_subset_unit (q : ℕ) (hq : 0 < q) :
    firstDigitCylinder q ⊆ Ioc (0 : ℝ) 1 := by
  intro x hx
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq_one : (1 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((q + 1 : ℕ) : ℝ)) hx.1.le
  · exact hx.2.trans ((div_le_one hqR).2 hq_one)
theorem gaussInverseBranch_mem_firstDigitCylinder
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q y ∈ firstDigitCylinder q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) + y := add_pos_of_pos_of_nonneg hqR hy.1
  rw [gaussInverseBranch, firstDigitCylinder]
  constructor
  · apply one_div_lt_one_div_of_lt hden
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith [hy.2]
  · exact one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hy.1)
theorem gaussMap_gaussInverseBranch
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussMap (gaussInverseBranch q y) = y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (q : ℝ) + y ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hqR hy.1)
  rw [gaussMap, gaussInverseBranch]
  simp only [one_div, inv_inv]
  rw [Int.fract_natCast_add]
  exact Int.fract_eq_self.mpr hy
theorem gaussInverseBranch_gaussMap
    {x : ℝ} {q : ℕ} (hq : 0 < q) (hx : x ∈ firstDigitCylinder q) :
    gaussInverseBranch q (gaussMap x) = x := by
  have hxunit := firstDigitCylinder_subset_unit q hq hx
  have hdigit :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit q hq).2 hx
  have hxne : x ≠ 0 := ne_of_gt hxunit.1
  change ⌊x⁻¹⌋ = (q : ℤ) at hdigit
  unfold gaussInverseBranch gaussMap
  rw [Int.fract, hdigit]
  norm_num only [Int.cast_natCast]
  field_simp
  ring
theorem gaussMap_preimage_inter_firstDigitCylinder
    (s : Set ℝ) (q : ℕ) (hq : 0 < q) :
    gaussMap ⁻¹' s ∩ firstDigitCylinder q =
      gaussInverseBranch q '' (s ∩ Ico (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨hxs, hxcyl⟩
    refine ⟨gaussMap x, ⟨hxs, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    exact gaussInverseBranch_gaussMap hq hxcyl
  · rintro ⟨y, ⟨hys, hyunit⟩, rfl⟩
    exact ⟨by simpa [gaussMap_gaussInverseBranch hyunit q hq] using hys,
      gaussInverseBranch_mem_firstDigitCylinder hyunit q hq⟩
theorem strictAntiOn_gaussInverseBranch (q : ℕ) (hq : 0 < q) :
    StrictAntiOn (gaussInverseBranch q) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold gaussInverseBranch
  apply one_div_lt_one_div_of_lt
  · exact add_pos_of_pos_of_nonneg hqR ha.1
  · linarith
theorem gaussInverseBranch_image_Ioc
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q '' Ioc a b =
      Ico (gaussInverseBranch q b) (gaussInverseBranch q a) := by
  have hanti := strictAntiOn_gaussInverseBranch q hq
  have hab_unit : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨ha.trans hy.1, hy.2.trans hb.le⟩
  apply le_antisymm
  · exact (hanti.mono hab_unit).image_Ioc_subset
  · intro x hx
    have ha_unit : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb.le⟩
    have hb_unit : b ∈ Ico (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
    have hb_cyl := gaussInverseBranch_mem_firstDigitCylinder hb_unit q hq
    have hba : gaussInverseBranch q a ≤ gaussInverseBranch q 0 :=
      hanti.antitoneOn (by simp) ha_unit ha
    have hba' : gaussInverseBranch q a ≤ 1 / (q : ℝ) := by
      simpa [gaussInverseBranch] using hba
    have hxcyl : x ∈ firstDigitCylinder q := by
      rw [firstDigitCylinder] at hb_cyl ⊢
      constructor
      · exact hb_cyl.1.trans_le hx.1
      · exact hx.2.le.trans hba'
    let y := gaussMap x
    have hy_unit : y ∈ Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hy_unit_cc : y ∈ Icc (0 : ℝ) 1 := ⟨hy_unit.1, hy_unit.2.le⟩
    have hb_unit_cc : b ∈ Icc (0 : ℝ) 1 := ⟨hb_unit.1, hb_unit.2.le⟩
    have hbranch : gaussInverseBranch q y = x :=
      gaussInverseBranch_gaussMap hq hxcyl
    refine ⟨y, ?_, hbranch⟩
    constructor
    · by_contra hay
      have hya : y ≤ a := le_of_not_gt hay
      have hle : gaussInverseBranch q a ≤ gaussInverseBranch q y :=
        hanti.antitoneOn hy_unit_cc ha_unit hya
      rw [hbranch] at hle
      exact (not_le_of_gt hx.2) hle
    · by_contra hyb
      have hby : b < y := lt_of_not_ge hyb
      have hlt : gaussInverseBranch q y < gaussInverseBranch q b :=
        hanti hb_unit_cc hy_unit_cc hby
      rw [hbranch] at hlt
      exact (not_lt_of_ge hx.1) hlt
theorem gaussInverseBranch_image_Icc_zero
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q '' Icc (0 : ℝ) b =
      Icc (gaussInverseBranch q b) (gaussInverseBranch q 0) := by
  have hle : gaussInverseBranch q b ≤ gaussInverseBranch q 0 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simpa [gaussInverseBranch] using
      (one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hb0))
  rw [← Ioc_insert_left hb0, Set.image_insert_eq,
    gaussInverseBranch_image_Ioc (a := 0) (b := b) (by positivity) hb0 hb1 q hq,
    Ico_insert_right hle]
theorem pairwise_disjoint_firstDigitCylinder :
    Pairwise fun m n : ℕ =>
      Disjoint (firstDigitCylinder (m + 1)) (firstDigitCylinder (n + 1)) := by
  intro m n hmn
  apply Set.disjoint_left.2
  intro x hxm hxn
  have hxm_unit := firstDigitCylinder_subset_unit (m + 1) (by omega) hxm
  have hdm :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxm_unit (m + 1) (by omega)).2 hxm
  have hdn :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxm_unit (n + 1) (by omega)).2 hxn
  apply hmn
  exact Nat.add_right_cancel (by exact_mod_cast hdm.symm.trans hdn)
theorem iUnion_firstDigitCylinder :
    (⋃ n : ℕ, firstDigitCylinder (n + 1)) = Ioc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    exact firstDigitCylinder_subset_unit (n + 1) (by omega) hn
  · intro hx
    have hxinv : (1 : ℝ) ≤ x⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hx.1]
      simpa only [inv_one] using hx.2
    have hz1 : (1 : ℤ) ≤ ⌊x⁻¹⌋ := by
      apply Int.le_floor.mpr
      simpa only [Int.cast_one] using hxinv
    have hz0 : (0 : ℤ) ≤ ⌊x⁻¹⌋ := zero_le_one.trans hz1
    let k : ℕ := ⌊x⁻¹⌋.toNat
    have hk1 : 1 ≤ k := by
      rw [← Int.ofNat_le]
      simpa only [k, Int.toNat_of_nonneg hz0, Nat.cast_one] using hz1
    have hkcast : (k : ℤ) = ⌊x⁻¹⌋ := Int.toNat_of_nonneg hz0
    apply Set.mem_iUnion.2
    refine ⟨k - 1, ?_⟩
    have hksucc : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hksucc]
    apply (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hx k (by omega)).1
    exact hkcast.symm
theorem gaussMap_preimage_inter_unit (s : Set ℝ) :
    gaussMap ⁻¹' s ∩ Ioc (0 : ℝ) 1 =
      ⋃ n : ℕ, gaussInverseBranch (n + 1) '' (s ∩ Ico (0 : ℝ) 1) := by
  rw [← iUnion_firstDigitCylinder, inter_iUnion]
  congr 1
  funext n
  exact gaussMap_preimage_inter_firstDigitCylinder s (n + 1) (by omega)
theorem gaussMap_preimage_Iic_inter_unit
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1 =
      ⋃ n : ℕ, Icc (gaussInverseBranch (n + 1) b)
        (gaussInverseBranch (n + 1) 0) := by
  rw [gaussMap_preimage_inter_unit]
  have hinter : Iic b ∩ Ico (0 : ℝ) 1 = Icc 0 b := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨hyb, hy0, -⟩
      exact ⟨hy0, hyb⟩
    · rintro ⟨hy0, hyb⟩
      exact ⟨hyb, hy0, hyb.trans_lt hb1⟩
  rw [hinter]
  congr 1
  funext n
  exact gaussInverseBranch_image_Icc_zero hb0 hb1 (n + 1) (by omega)
theorem gaussLog_telescope (b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) -
       (Real.log ((k : ℝ) + b + 2) - Real.log ((k : ℝ) + b + 1)))) =
      (Real.log ((n : ℝ) + 1) - Real.log 1) -
       (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1)) := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) n
  have h₂ := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + b + 1)) n
  have h₁' : (∑ k ∈ Finset.range n,
      (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1))) =
      Real.log ((n : ℝ) + 1) - Real.log 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc, add_comm, add_left_comm,
      one_add_one_eq_two, zero_add] using h₁
  have h₂' : (∑ k ∈ Finset.range n,
      (Real.log ((k : ℝ) + b + 2) - Real.log ((k : ℝ) + b + 1))) =
      Real.log ((n : ℝ) + b + 1) - Real.log (b + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc, add_comm, add_left_comm,
      one_add_one_eq_two, zero_add] using h₂
  rw [h₁', h₂']
theorem gaussMeasure_singleton (x : ℝ) : gaussMeasure {x} = 0 := by
  rw [gaussMeasure, gaussStieltjes.measure_singleton]
  have hleft : Function.leftLim gaussCDF x = gaussCDF x :=
    continuous_gaussCDF.continuousAt.continuousWithinAt.leftLim_eq
  change ENNReal.ofReal (gaussCDF x - Function.leftLim gaussCDF x) = 0
  rw [hleft, sub_self, ENNReal.ofReal_zero]
theorem gaussMeasure_real_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Icc a b) =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  rw [← Ioc_insert_left hab, insert_eq, measureReal_union
    (disjoint_singleton_left.2 fun h => (lt_irrefl a h.1)) measurableSet_Ioc]
  rw [measureReal_def, gaussMeasure_singleton, ENNReal.toReal_zero, zero_add]
  exact gaussMeasure_real_Ioc ha hab hb
theorem gaussMeasure_real_inverseBranch_Icc
    {b : ℝ} (hb0 : 0 ≤ b) (q : ℕ) (hq : 0 < q) :
    gaussMeasure.real
        (Icc (gaussInverseBranch q b) (gaussInverseBranch q 0)) =
      ((Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) -
        (Real.log ((q : ℝ) + b + 1) - Real.log ((q : ℝ) + b))) /
        Real.log 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqb : 0 < (q : ℝ) + b := add_pos_of_pos_of_nonneg hqR hb0
  have habr : gaussInverseBranch q b ≤ gaussInverseBranch q 0 := by
    simpa [gaussInverseBranch] using
      (one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hb0))
  rw [gaussMeasure_real_Icc (by simp [gaussInverseBranch, hqb.le]) habr (by
    simp only [gaussInverseBranch, add_zero]
    exact (div_le_one hqR).2 (by exact_mod_cast hq))]
  have h₁ : 1 + gaussInverseBranch q 0 = ((q : ℝ) + 1) / (q : ℝ) := by
    simp only [gaussInverseBranch, add_zero]
    field_simp
  have h₂ : 1 + gaussInverseBranch q b =
      ((q : ℝ) + b + 1) / ((q : ℝ) + b) := by
    unfold gaussInverseBranch
    field_simp
  rw [h₁, h₂, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
private theorem inverseBranch_Icc_subset_firstDigitCylinder
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (q : ℕ) (hq : 0 < q) :
    Icc (gaussInverseBranch q b) (gaussInverseBranch q 0) ⊆
      firstDigitCylinder q := by
  intro x hx
  have hbmem : b ∈ Ico (0 : ℝ) 1 := ⟨hb0, hb1⟩
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by simp
  have hbcyl := gaussInverseBranch_mem_firstDigitCylinder hbmem q hq
  have h0cyl := gaussInverseBranch_mem_firstDigitCylinder h0mem q hq
  rw [firstDigitCylinder] at hbcyl h0cyl ⊢
  exact ⟨hbcyl.1.trans_le hx.1, hx.2.trans h0cyl.2⟩
private theorem pairwise_disjoint_inverseBranch_Icc
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Pairwise fun m n : ℕ => Disjoint
      (Icc (gaussInverseBranch (m + 1) b) (gaussInverseBranch (m + 1) 0))
      (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)) := by
  intro m n hmn
  exact (pairwise_disjoint_firstDigitCylinder hmn).mono
    (inverseBranch_Icc_subset_firstDigitCylinder hb0 hb1 (m + 1) (by omega))
    (inverseBranch_Icc_subset_firstDigitCylinder hb0 hb1 (n + 1) (by omega))
theorem gaussMeasure_real_preimage_Iic_inter_unit
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
      ∑' n : ℕ, gaussMeasure.real
        (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)) := by
  rw [gaussMap_preimage_Iic_inter_unit hb0 hb1, measureReal_def,
    measure_iUnion (pairwise_disjoint_inverseBranch_Icc hb0 hb1)
      (fun _ => measurableSet_Icc), ENNReal.tsum_toReal_eq (fun _ => by finiteness)]
  rfl
theorem gaussMeasure_real_preimage_Iic_inter_unit_eq
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
      Real.log (1 + b) / Real.log 2 := by
  rw [gaussMeasure_real_preimage_Iic_inter_unit hb0 hb1]
  have hsum : HasSum (fun n : ℕ => gaussMeasure.real
      (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)))
      (Real.log (1 + b) / Real.log 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg)]
    have hpartial (n : ℕ) :
        (∑ k ∈ Finset.range n, gaussMeasure.real
          (Icc (gaussInverseBranch (k + 1) b) (gaussInverseBranch (k + 1) 0))) =
        ((Real.log ((n : ℝ) + 1) - Real.log 1) -
          (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1))) / Real.log 2 := by
      calc
        _ = ∑ k ∈ Finset.range n,
            (((Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) -
              (Real.log (((k + 1 : ℕ) : ℝ) + b + 1) -
                Real.log (((k + 1 : ℕ) : ℝ) + b))) / Real.log 2) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact gaussMeasure_real_inverseBranch_Icc hb0 (k + 1) (by omega)
        _ = _ := by
          rw [← Finset.sum_div]
          congr 1
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm,
            one_add_one_eq_two] using gaussLog_telescope b n
    simp_rw [hpartial]
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlog := (Real.tendsto_log_comp_add_sub_log b).comp hn
    have hmain : Tendsto (fun n : ℕ =>
        ((Real.log ((n : ℝ) + 1) - Real.log 1) -
          (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1))))
        atTop (𝓝 (Real.log (1 + b))) := by
      convert hlog.neg.add_const (Real.log (b + 1)) using 1
      · funext n
        simp only [Function.comp_apply, Real.log_one, sub_zero]
        ring_nf
      · simp [add_comm]
    exact hmain.div_const (Real.log 2)
  exact hsum.tsum_eq
theorem gaussMeasure_unit : gaussMeasure (Ioc (0 : ℝ) 1) = 1 := by
  have hreal := gaussMeasure_real_Ioc (a := 0) (b := 1)
    (by positivity) (by norm_num) (by norm_num)
  rw [measureReal_def] at hreal
  norm_num at hreal
  exact (ENNReal.toReal_eq_one_iff _).mp hreal
theorem gaussMeasure_unit_ae : ∀ᵐ x ∂gaussMeasure, x ∈ Ioc (0 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ioc).2 gaussMeasure_unit
theorem gaussCDF_nonneg (x : ℝ) : 0 ≤ gaussCDF x := by
  unfold gaussCDF
  exact div_nonneg (Real.log_nonneg (by linarith [unitClamp_nonneg x]))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
theorem gaussMeasure_real_Iic_eq_gaussCDF (x : ℝ) :
    gaussMeasure.real (Iic x) = gaussCDF x := by
  rw [measureReal_def, gaussMeasure,
    gaussStieltjes.measure_Iic tendsto_gaussCDF_atBot]
  change (ENNReal.ofReal (gaussCDF x - 0)).toReal = gaussCDF x
  rw [sub_zero, ENNReal.toReal_ofReal (gaussCDF_nonneg x)]
theorem gaussMeasure_real_preimage_Iic_eq_gaussCDF (b : ℝ) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b) = gaussCDF b := by
  rcases lt_trichotomy b 0 with hbneg | hbzero | hbpos
  · have hempty : gaussMap ⁻¹' Iic b = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, gaussMap]
      exact not_le_of_gt (hbneg.trans_le (Int.fract_nonneg x⁻¹))
    rw [hempty, measureReal_empty, gaussCDF_eq_zero_of_le hbneg.le]
  · subst b
    have hrestrict := gaussMeasure_real_preimage_Iic_inter_unit_eq
      (b := 0) (by positivity) (by norm_num)
    have hinter : gaussMeasure (gaussMap ⁻¹' Iic 0 ∩ Ioc (0 : ℝ) 1) =
        gaussMeasure (gaussMap ⁻¹' Iic 0) := by
      simpa [inter_comm] using
        (Measure.measure_inter_eq_of_ae (s := gaussMap ⁻¹' Iic 0) gaussMeasure_unit_ae)
    rw [measureReal_def, hinter] at hrestrict
    rw [measureReal_def, gaussCDF,
      unitClamp_eq_of_mem_Icc (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
    simpa using hrestrict
  · by_cases hb1 : b < 1
    · have hrestrict := gaussMeasure_real_preimage_Iic_inter_unit_eq hbpos.le hb1
      have hinter : gaussMeasure (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
          gaussMeasure (gaussMap ⁻¹' Iic b) := by
        simpa [inter_comm] using
          (Measure.measure_inter_eq_of_ae (s := gaussMap ⁻¹' Iic b) gaussMeasure_unit_ae)
      rw [measureReal_def, hinter] at hrestrict
      rw [measureReal_def, gaussCDF,
        unitClamp_eq_of_mem_Icc ⟨hbpos.le, hb1.le⟩]
      exact hrestrict
    · have hb1' : 1 ≤ b := le_of_not_gt hb1
      have huniv : gaussMap ⁻¹' Iic b = Set.univ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (Int.fract_lt_one x⁻¹).le.trans hb1'
      rw [huniv, gaussCDF_eq_one_of_le hb1']
      exact probReal_univ
theorem map_gaussMap_gaussMeasure :
    Measure.map gaussMap gaussMeasure = gaussMeasure := by
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply measurable_gaussMap measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change gaussMeasure.real (gaussMap ⁻¹' Iic b) = gaussMeasure.real (Iic b)
  rw [gaussMeasure_real_preimage_Iic_eq_gaussCDF,
    gaussMeasure_real_Iic_eq_gaussCDF]
end Erdos1002
end
section
open MeasureTheory Set Filter
open scoped Topology
def torusChar (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
def lyapunov : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
lemma betaProd_one_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) :
    betaProd α 1 = 1 - (digit α 0 : ℝ) * betaProd α 0 := by
  have h := inv_gaussIter_eq hα hirr 0
  have hx : gaussIter α 0 ≠ 0 := ne_of_gt (gaussIter_mem_Ioo hα hirr 0).1
  have h2 : gaussIter α 1 = (gaussIter α 0)⁻¹ - (digit α 0 : ℝ) := by rw [h]; ring
  rw [betaProd_succ α 0, betaProd_zero, h2, mul_sub, mul_inv_cancel₀ hx]
  ring
lemma betaProd_add_two {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (k : ℕ) :
    betaProd α (k + 2) = betaProd α k - (digit α (k + 1) : ℝ) * betaProd α (k + 1) := by
  have h := inv_gaussIter_eq hα hirr (k + 1)
  have hx : gaussIter α (k + 1) ≠ 0 := ne_of_gt (gaussIter_mem_Ioo hα hirr (k + 1)).1
  have h2 : gaussIter α (k + 2) = (gaussIter α (k + 1))⁻¹ - (digit α (k + 1) : ℝ) := by
    rw [h]; ring
  have hb : betaProd α (k + 2) = betaProd α (k + 1) * gaussIter α (k + 2) :=
    betaProd_succ α (k + 1)
  rw [hb, h2, betaProd_succ α k, mul_sub, mul_assoc, mul_inv_cancel₀ hx]
  ring
def numer (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j + 2 => digit α (j + 1) * numer α (j + 1) + numer α j
lemma betaProd_eq_convergent {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) (k : ℕ) :
    betaProd α k = (-1 : ℝ) ^ k * ((denom α k : ℝ) * α - (numer α k : ℝ)) := by
  have key : ∀ k : ℕ,
      (betaProd α k = (-1 : ℝ) ^ k * ((denom α k : ℝ) * α - (numer α k : ℝ)))
      ∧ (betaProd α (k + 1)
          = (-1 : ℝ) ^ (k + 1) * ((denom α (k + 1) : ℝ) * α - (numer α (k + 1) : ℝ))) := by
    intro k
    induction k with
    | zero =>
      have hd0 : denom α 0 = 1 := rfl
      have hn0 : numer α 0 = 0 := rfl
      have hd1 : denom α 1 = digit α 0 := rfl
      have hn1 : numer α 1 = 1 := rfl
      refine ⟨?_, ?_⟩
      · have : betaProd α 0 = α := by rw [betaProd_zero]; rfl
        rw [this, hd0, hn0]
        push_cast
        ring
      · have hb : betaProd α 0 = α := by rw [betaProd_zero]; rfl
        rw [betaProd_one_eq hα hirr, hb, hd1, hn1]
        push_cast
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hd : denom α (k + 2) = digit α (k + 1) * denom α (k + 1) + denom α k := rfl
      have hn : numer α (k + 2) = digit α (k + 1) * numer α (k + 1) + numer α k := rfl
      rw [show k + 1 + 1 = k + 2 from rfl, betaProd_add_two hα hirr k, ih.1, ih.2, hd, hn]
      push_cast
      ring
  exact (key k).1
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos1002
def gaussFirstDigitNat (x : ℝ) : ℕ :=
  (gaussFirstDigit x).toNat
theorem gaussFirstDigit_pos_of_mem_unit
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < gaussFirstDigit x := by
  have hxinv : (1 : ℝ) ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hx.1]
    simpa only [inv_one] using hx.2
  have hfloor : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by simpa using hxinv)
  simpa only [gaussFirstDigit] using lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hfloor
theorem gaussFirstDigitNat_cast
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (gaussFirstDigitNat x : ℤ) = gaussFirstDigit x := by
  unfold gaussFirstDigitNat
  exact Int.toNat_of_nonneg (gaussFirstDigit_pos_of_mem_unit hx).le
theorem gaussFirstDigitNat_pos
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < gaussFirstDigitNat x := by
  rw [← Int.ofNat_lt]
  simpa only [Int.ofNat_zero, gaussFirstDigitNat_cast hx] using
    gaussFirstDigit_pos_of_mem_unit hx
end Erdos1002
end
section
open Filter MeasureTheory Set
open scoped ENNReal Topology Interval
namespace Erdos1002
def gaussDensityReal (x : ℝ) : ℝ :=
  1 / (Real.log 2 * (1 + x))
def gaussDensityCore (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussDensityReal x)
def gaussDensity (x : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator gaussDensityCore x
def lebesgueOverGaussDensityReal (x : ℝ) : ℝ :=
  Real.log 2 * (1 + x)
def lebesgueOverGaussDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lebesgueOverGaussDensityReal x)
theorem measurable_gaussDensityReal : Measurable gaussDensityReal := by
  unfold gaussDensityReal
  fun_prop
theorem measurable_gaussDensity : Measurable gaussDensity := by
  unfold gaussDensity gaussDensityCore
  exact measurable_gaussDensityReal.ennreal_ofReal.indicator measurableSet_Ioc
theorem continuous_lebesgueOverGaussDensityReal :
    Continuous lebesgueOverGaussDensityReal := by
  unfold lebesgueOverGaussDensityReal
  fun_prop
theorem measurable_lebesgueOverGaussDensityReal :
    Measurable lebesgueOverGaussDensityReal :=
  continuous_lebesgueOverGaussDensityReal.measurable
theorem measurable_lebesgueOverGaussDensity :
    Measurable lebesgueOverGaussDensity := by
  exact measurable_lebesgueOverGaussDensityReal.ennreal_ofReal
theorem lebesgueOverGaussDensityReal_bounds {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log 2 ≤ lebesgueOverGaussDensityReal x ∧
      lebesgueOverGaussDensityReal x ≤ 2 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lebesgueOverGaussDensityReal
  constructor <;> nlinarith [hx.1, hx.2]
theorem gaussDensityReal_nonneg_on_unit {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ gaussDensityReal x := by
  unfold gaussDensityReal
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.log 2 * (1 + x) := mul_pos hlog (by linarith [hx.1])
  exact (one_div_nonneg.mpr hden.le)
private theorem integral_gaussDensityReal_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, gaussDensityReal x =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  unfold gaussDensityReal
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  calc
    ∫ x in a..b, 1 / (Real.log 2 * (1 + x))
        = (Real.log 2)⁻¹ * ∫ x in a..b, (1 + x)⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro x _
            field_simp
    _ = (Real.log 2)⁻¹ *
        (Real.log (1 + b) - Real.log (1 + a)) := by
          rw [intervalIntegral.integral_comp_add_left,
            integral_inv_of_pos]
          · rw [Real.log_div (ne_of_gt (by linarith))
              (ne_of_gt (by linarith))]
          · linarith
          · linarith
    _ = (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
          field_simp
private theorem intervalIntegrable_gaussDensityReal {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable gaussDensityReal volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold gaussDensityReal
  have hxpos : 0 < 1 + x := by linarith [ha, hx.1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : Real.log 2 * (1 + x) ≠ 0 := ne_of_gt (mul_pos hlog hxpos)
  exact continuousAt_const.div
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hden
private theorem lintegral_gaussDensityCore_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ x in Ioc a b, gaussDensityCore x ∂volume =
      ENNReal.ofReal
        ((Real.log (1 + b) - Real.log (1 + a)) / Real.log 2) := by
  have hint : IntegrableOn gaussDensityReal (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_gaussDensityReal ha hab)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] gaussDensityReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply gaussDensityReal_nonneg_on_unit
    exact ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  unfold gaussDensityCore
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le hab,
    integral_gaussDensityReal_Ioc ha hab]
private theorem gaussMeasure_Iic_eq_ofReal_gaussCDF (x : ℝ) :
    gaussMeasure (Iic x) = ENNReal.ofReal (gaussCDF x) := by
  rw [gaussMeasure, gaussStieltjes.measure_Iic tendsto_gaussCDF_atBot]
  change ENNReal.ofReal (gaussCDF x - 0) = ENNReal.ofReal (gaussCDF x)
  simp
theorem gaussMeasure_eq_volume_withDensity :
    gaussMeasure = volume.withDensity gaussDensity := by
  rw [show volume.withDensity gaussDensity =
      (volume.restrict (Ioc (0 : ℝ) 1)).withDensity gaussDensityCore by
    exact MeasureTheory.withDensity_indicator measurableSet_Ioc gaussDensityCore]
  apply Measure.ext_of_Iic
  intro x
  rw [gaussMeasure_Iic_eq_ofReal_gaussCDF,
    MeasureTheory.withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hy
      linarith
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure,
      gaussCDF_eq_zero_of_le hx.le, ENNReal.ofReal_zero]
  · have hinter : Iic (0 : ℝ) ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hy
      exact (not_lt_of_ge hy.1) hy.2.1
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure,
      gaussCDF_eq_zero_of_le (le_refl 0), ENNReal.ofReal_zero]
  · by_cases hx1 : x < 1
    · have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 x := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · intro hy
          exact ⟨hy.2.1, hy.1⟩
        · intro hy
          exact ⟨hy.2, hy.1, (hy.2.trans_lt hx1).le⟩
      rw [hinter, lintegral_gaussDensityCore_Ioc (a := 0) (b := x)
        (by norm_num) hx.le hx1.le]
      unfold gaussCDF
      rw [unitClamp_eq_of_mem_Icc ⟨hx.le, hx1.le⟩]
      simp
    · have hx1' : 1 ≤ x := le_of_not_gt hx1
      have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · exact fun hy ↦ hy.2
        · intro hy
          exact ⟨hy.2.trans hx1', hy⟩
      rw [hinter, lintegral_gaussDensityCore_Ioc (a := 0) (b := 1)
        (by norm_num) (by norm_num) (by norm_num), gaussCDF_eq_one_of_le hx1']
      norm_num
theorem gaussDensity_eq_ofReal_on_unit {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    gaussDensity x = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) := by
  simp [gaussDensity, gaussDensityCore, gaussDensityReal, hx]
private theorem gaussDensity_mul_lebesgueOverGaussDensity :
    gaussDensity * lebesgueOverGaussDensity =
      (Ioc (0 : ℝ) 1).indicator 1 := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [Pi.mul_apply, gaussDensity, indicator_of_mem hx,
      gaussDensityCore, lebesgueOverGaussDensity]
    rw [← ENNReal.ofReal_mul (gaussDensityReal_nonneg_on_unit hx)]
    have hprod :
        gaussDensityReal x * lebesgueOverGaussDensityReal x = 1 := by
      unfold gaussDensityReal lebesgueOverGaussDensityReal
      have hxp : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
      field_simp [hxp]
    rw [hprod]
    simp
  · simp [gaussDensity, hx]
theorem gaussMeasure_withDensity_lebesgueOverGaussDensity :
    gaussMeasure.withDensity lebesgueOverGaussDensity =
      volume.restrict (Ioc (0 : ℝ) 1) := by
  calc
    gaussMeasure.withDensity lebesgueOverGaussDensity =
        (volume.withDensity gaussDensity).withDensity
          lebesgueOverGaussDensity := by
            rw [gaussMeasure_eq_volume_withDensity]
    _ = volume.withDensity
        (gaussDensity * lebesgueOverGaussDensity) := by
          exact (MeasureTheory.withDensity_mul volume measurable_gaussDensity
            measurable_lebesgueOverGaussDensity).symm
    _ = volume.withDensity ((Ioc (0 : ℝ) 1).indicator 1) := by
          rw [gaussDensity_mul_lebesgueOverGaussDensity]
    _ = volume.restrict (Ioc (0 : ℝ) 1) := by
          exact MeasureTheory.withDensity_indicator_one measurableSet_Ioc
end Erdos1002
end
section
open Filter Set
open scoped Topology
namespace Erdos1002
def gaussInverseWord : List ℕ → ℝ → ℝ
  | [], x => x
  | q :: qs, x => gaussInverseBranch q (gaussInverseWord qs x)
def gaussWordPairDepth : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | _ :: _ :: qs => gaussWordPairDepth qs + 1
theorem gaussWordPairDepth_eq_length_div_two (qs : List ℕ) :
    gaussWordPairDepth qs = qs.length / 2 := by
  induction qs using List.twoStepInduction with
  | nil => simp [gaussWordPairDepth]
  | singleton q => simp [gaussWordPairDepth]
  | cons_cons q r qs ih =>
      simp only [gaussWordPairDepth, List.length_cons, ih]
      omega
theorem abs_gaussInverseBranch_sub
    (q : ℕ) (hq : 0 < q) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |gaussInverseBranch q x - gaussInverseBranch q y| =
      |x - y| / (((q : ℝ) + x) * ((q : ℝ) + y)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxden : 0 < (q : ℝ) + x := add_pos_of_pos_of_nonneg hqR hx
  have hyden : 0 < (q : ℝ) + y := add_pos_of_pos_of_nonneg hqR hy
  unfold gaussInverseBranch
  rw [show 1 / ((q : ℝ) + x) - 1 / ((q : ℝ) + y) =
      (y - x) / (((q : ℝ) + x) * ((q : ℝ) + y)) by
        field_simp
        ring,
    abs_div, abs_mul, abs_of_pos hxden, abs_of_pos hyden,
    abs_sub_comm]
theorem gaussInverseBranch_mem_Icc
    (q : ℕ) (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussInverseBranch q x ∈ Icc (0 : ℝ) 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold gaussInverseBranch
  constructor
  · exact (one_div_pos.mpr (add_pos_of_pos_of_nonneg hqR hx.1)).le
  · apply (div_le_one (add_pos_of_pos_of_nonneg hqR hx.1)).2
    exact hqOne.trans (le_add_of_nonneg_right hx.1)
theorem dist_gaussInverseBranch_le
    (q : ℕ) (hq : 0 < q) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseBranch q x) (gaussInverseBranch q y) ≤ dist x y := by
  rw [Real.dist_eq, Real.dist_eq,
    abs_gaussInverseBranch_sub q hq hx.1 hy.1]
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 1 ≤ ((q : ℝ) + x) * ((q : ℝ) + y) := by
    nlinarith [hx.1, hy.1]
  exact div_le_self (abs_nonneg _) hden
theorem dist_gaussInverseBranch_pair_le
    (q r : ℕ) (hq : 0 < q) (hr : 0 < r) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseBranch q (gaussInverseBranch r x))
        (gaussInverseBranch q (gaussInverseBranch r y)) ≤
      (1 / 4 : ℝ) * dist x y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hqx : 0 < (q : ℝ) * ((r : ℝ) + x) + 1 := by
    nlinarith [hx.1]
  have hqy : 0 < (q : ℝ) * ((r : ℝ) + y) + 1 := by
    nlinarith [hy.1]
  rw [Real.dist_eq, Real.dist_eq]
  unfold gaussInverseBranch
  rw [show 1 / ((q : ℝ) + 1 / ((r : ℝ) + x)) -
      1 / ((q : ℝ) + 1 / ((r : ℝ) + y)) =
      (x - y) /
        (((q : ℝ) * ((r : ℝ) + x) + 1) *
          ((q : ℝ) * ((r : ℝ) + y) + 1)) by
        have hxden : (r : ℝ) + x ≠ 0 := ne_of_gt (by nlinarith [hx.1])
        have hyden : (r : ℝ) + y ≠ 0 := ne_of_gt (by nlinarith [hy.1])
        field_simp
        ring,
    abs_div, abs_mul, abs_of_pos hqx, abs_of_pos hqy]
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden :
      4 ≤ ((q : ℝ) * ((r : ℝ) + x) + 1) *
        ((q : ℝ) * ((r : ℝ) + y) + 1) := by
    have hrx : (1 : ℝ) ≤ (r : ℝ) + x :=
      hrOne.trans (le_add_of_nonneg_right hx.1)
    have hry : (1 : ℝ) ≤ (r : ℝ) + y :=
      hrOne.trans (le_add_of_nonneg_right hy.1)
    have hfacx : (2 : ℝ) ≤ (q : ℝ) * ((r : ℝ) + x) + 1 := by
      have := one_le_mul_of_one_le_of_one_le hqOne hrx
      linarith
    have hfacy : (2 : ℝ) ≤ (q : ℝ) * ((r : ℝ) + y) + 1 := by
      have := one_le_mul_of_one_le_of_one_le hqOne hry
      linarith
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hfacx) (sub_nonneg.mpr hfacy)]
  have hnonneg : 0 ≤ |x - y| := abs_nonneg _
  calc
    |x - y| /
        (((q : ℝ) * ((r : ℝ) + x) + 1) *
          ((q : ℝ) * ((r : ℝ) + y) + 1))
        ≤ |x - y| / 4 := div_le_div_of_nonneg_left hnonneg (by positivity) hden
    _ = (1 / 4 : ℝ) * |x - y| := by ring
theorem gaussInverseWord_mem_Icc
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussInverseWord qs x ∈ Icc (0 : ℝ) 1 := by
  induction qs with
  | nil => simpa [gaussInverseWord] using hx
  | cons q qs ih =>
      simp only [gaussInverseWord]
      apply gaussInverseBranch_mem_Icc q (hpos q (by simp))
      apply ih
      intro r hr
      exact hpos r (by simp [hr])
theorem dist_gaussInverseWord_le
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseWord qs x) (gaussInverseWord qs y) ≤
      (1 / 4 : ℝ) ^ gaussWordPairDepth qs * dist x y := by
  induction qs using List.twoStepInduction generalizing x y with
  | nil => simp [gaussInverseWord, gaussWordPairDepth]
  | singleton q =>
      simpa [gaussInverseWord, gaussWordPairDepth] using
        dist_gaussInverseBranch_le q (hpos q (by simp)) hx hy
  | cons_cons q r qs ih =>
      have hq : 0 < q := hpos q (by simp)
      have hr : 0 < r := hpos r (by simp)
      have htail : ∀ s ∈ qs, 0 < s := by
        intro s hs
        exact hpos s (by simp [hs])
      have hxi := gaussInverseWord_mem_Icc htail hx
      have hyi := gaussInverseWord_mem_Icc htail hy
      calc
        dist (gaussInverseWord (q :: r :: qs) x)
            (gaussInverseWord (q :: r :: qs) y)
            ≤ (1 / 4 : ℝ) *
                dist (gaussInverseWord qs x) (gaussInverseWord qs y) := by
              simpa only [gaussInverseWord] using
                dist_gaussInverseBranch_pair_le q r hq hr hxi hyi
        _ ≤ (1 / 4 : ℝ) *
              ((1 / 4 : ℝ) ^ gaussWordPairDepth qs * dist x y) :=
            mul_le_mul_of_nonneg_left (ih htail hx hy) (by positivity)
        _ = (1 / 4 : ℝ) ^ gaussWordPairDepth (q :: r :: qs) * dist x y := by
            simp only [gaussWordPairDepth, pow_succ]
            ring
theorem dist_gaussInverseWord_le_length
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseWord qs x) (gaussInverseWord qs y) ≤
      (1 / 4 : ℝ) ^ (qs.length / 2) * dist x y := by
  rw [← gaussWordPairDepth_eq_length_div_two]
  exact dist_gaussInverseWord_le hpos hx hy
end Erdos1002
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Erdos1002
def PositiveDigitWord (b : ℕ) :=
  {qs : List ℕ // qs.length = b ∧ ∀ q ∈ qs, 0 < q}
instance (b : ℕ) : Countable (PositiveDigitWord b) := by
  unfold PositiveDigitWord
  infer_instance
def defaultPositiveDigitWord (b : ℕ) : PositiveDigitWord b :=
  ⟨List.replicate b 1, by simp, by simp⟩
def gaussHalfOpenPrefixCylinder : List ℕ → Set ℝ
  | [] => Ico (0 : ℝ) 1
  | q :: qs => firstDigitCylinder q ∩
      gaussMap ⁻¹' gaussHalfOpenPrefixCylinder qs
theorem measurableSet_gaussHalfOpenPrefixCylinder (qs : List ℕ) :
    MeasurableSet (gaussHalfOpenPrefixCylinder qs) := by
  induction qs with
  | nil => exact measurableSet_Ico
  | cons q qs ih =>
      exact measurableSet_Ioc.inter
        (ih.preimage measurable_gaussMap)
theorem disjoint_gaussHalfOpenPrefixCylinder_of_sameLength
    {qs rs : List ℕ} (hlen : qs.length = rs.length)
    (hqpos : ∀ q ∈ qs, 0 < q) (hrpos : ∀ r ∈ rs, 0 < r)
    (hne : qs ≠ rs) :
    Disjoint (gaussHalfOpenPrefixCylinder qs)
      (gaussHalfOpenPrefixCylinder rs) := by
  induction qs generalizing rs with
  | nil =>
      cases rs with
      | nil => exact (hne rfl).elim
      | cons r rs => simp at hlen
  | cons q qs ih =>
      cases rs with
      | nil => simp at hlen
      | cons r rs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          by_cases hqr : q = r
          · subst r
            have htailne : qs ≠ rs := by
              intro h
              exact hne (by simp [h])
            have htail := ih hlen
              (fun s hs ↦ hqpos s (by simp [hs]))
              (fun s hs ↦ hrpos s (by simp [hs])) htailne
            rw [Set.disjoint_left]
            intro x hxq hxr
            exact (Set.disjoint_left.mp htail hxq.2) hxr.2
          · rw [Set.disjoint_left]
            intro x hxq hxr
            have hqunit := firstDigitCylinder_subset_unit q
              (hqpos q (by simp)) hxq.1
            have hdq :=
              (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hqunit q
                (hqpos q (by simp))).2 hxq.1
            have hdru := firstDigitCylinder_subset_unit r
              (hrpos r (by simp)) hxr.1
            have hdr :=
              (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hdru r
                (hrpos r (by simp))).2 hxr.1
            have hcast : (q : ℤ) = (r : ℤ) := hdq.symm.trans hdr
            exact hqr (by exact_mod_cast hcast)
def positivePrefixCylinder (b : ℕ) (w : PositiveDigitWord b) : Set ℝ :=
  gaussHalfOpenPrefixCylinder w.1
theorem measurableSet_positivePrefixCylinder
    (b : ℕ) (w : PositiveDigitWord b) :
    MeasurableSet (positivePrefixCylinder b w) :=
  measurableSet_gaussHalfOpenPrefixCylinder w.1
theorem pairwise_disjoint_positivePrefixCylinder (b : ℕ) :
    Pairwise fun w v : PositiveDigitWord b =>
      Disjoint (positivePrefixCylinder b w) (positivePrefixCylinder b v) := by
  intro w v hwv
  apply disjoint_gaussHalfOpenPrefixCylinder_of_sameLength
  · exact w.2.1.trans v.2.1.symm
  · exact w.2.2
  · exact v.2.2
  · intro h
    exact hwv (Subtype.ext h)
def positivePrefixDomain (b : ℕ) : Set ℝ :=
  ⋃ w : PositiveDigitWord b, positivePrefixCylinder b w
theorem measurableSet_positivePrefixDomain (b : ℕ) :
    MeasurableSet (positivePrefixDomain b) := by
  exact MeasurableSet.iUnion fun w => measurableSet_positivePrefixCylinder b w
theorem existsUnique_mem_positivePrefixCylinder
    {b : ℕ} {x : ℝ} (hx : x ∈ positivePrefixDomain b) :
    ∃! w : PositiveDigitWord b, x ∈ positivePrefixCylinder b w := by
  rcases mem_iUnion.mp hx with ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  intro v hv
  by_contra hvw
  exact (Set.disjoint_left.mp
    (pairwise_disjoint_positivePrefixCylinder b hvw) hv) hw
def gaussPrefixExceptional (b : ℕ) : Set ℝ :=
  (Ioc (0 : ℝ) 1 ∩
    ⋃ k : Fin b, (gaussMap^[k.1]) ⁻¹' ({0} : Set ℝ)) ∪ {1}
theorem measurableSet_gaussPrefixExceptional (b : ℕ) :
    MeasurableSet (gaussPrefixExceptional b) := by
  apply MeasurableSet.union
  · apply MeasurableSet.inter measurableSet_Ioc
    apply MeasurableSet.iUnion
    intro k
    exact (measurableSet_singleton 0).preimage
      (measurable_gaussMap.iterate k.1)
  · exact measurableSet_singleton 1
theorem exists_positiveDigitWord_of_no_early_zero
    {b : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hzero : ∀ k < b, (gaussMap^[k]) x ≠ 0) :
    ∃ w : PositiveDigitWord b, x ∈ positivePrefixCylinder b w := by
  induction b generalizing x with
  | zero =>
      refine ⟨defaultPositiveDigitWord 0, ?_⟩
      simpa [positivePrefixCylinder, defaultPositiveDigitWord,
        gaussHalfOpenPrefixCylinder] using hx
  | succ b ih =>
      have hx0 : x ≠ 0 := hzero 0 (by omega)
      have hxIoc : x ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2.le⟩
      have hxUnion : x ∈ ⋃ n : ℕ, firstDigitCylinder (n + 1) := by
        rw [iUnion_firstDigitCylinder]
        exact hxIoc
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxUnion
      let q := n + 1
      have hq : 0 < q := by omega
      have hyIco : gaussMap x ∈ Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have htailzero : ∀ k < b, (gaussMap^[k]) (gaussMap x) ≠ 0 := by
        intro k hk
        rw [← Function.iterate_succ_apply]
        exact hzero (k + 1) (by omega)
      obtain ⟨v, hv⟩ := ih hyIco htailzero
      let w : PositiveDigitWord (b + 1) :=
        ⟨q :: v.1, by simp [v.2.1], by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact hq
          · exact v.2.2 r hr⟩
      refine ⟨w, ?_⟩
      exact ⟨hn, hv⟩
theorem unit_diff_positivePrefixDomain_subset_exceptional (b : ℕ) :
    Ioc (0 : ℝ) 1 \ positivePrefixDomain b ⊆ gaussPrefixExceptional b := by
  intro x hx
  by_contra hnot
  have hxne1 : x ≠ 1 := by
    intro h
    apply hnot
    exact Or.inr h
  have hxIco : x ∈ Ico (0 : ℝ) 1 :=
    ⟨hx.1.1.le, lt_of_le_of_ne hx.1.2 hxne1⟩
  have hzero : ∀ k < b, (gaussMap^[k]) x ≠ 0 := by
    intro k hk heq
    apply hnot
    left
    refine ⟨hx.1, mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩⟩
    simpa only [mem_preimage, mem_singleton_iff] using heq
  obtain ⟨w, hw⟩ := exists_positiveDigitWord_of_no_early_zero hxIco hzero
  exact hx.2 (mem_iUnion.2 ⟨w, hw⟩)
theorem map_gaussMap_iterate_gaussMeasure (k : ℕ) :
    Measure.map (gaussMap^[k]) gaussMeasure = gaussMeasure := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ]
      rw [← Measure.map_map (measurable_gaussMap.iterate k) measurable_gaussMap,
        map_gaussMap_gaussMeasure, ih]
theorem gaussMeasure_preimage_iterate_singleton_zero (k : ℕ) :
    gaussMeasure ((gaussMap^[k]) ⁻¹' ({0} : Set ℝ)) = 0 := by
  have h := congrArg (fun μ : Measure ℝ => μ ({0} : Set ℝ))
    (map_gaussMap_iterate_gaussMeasure k)
  change (Measure.map (gaussMap^[k]) gaussMeasure) ({0} : Set ℝ) =
    gaussMeasure ({0} : Set ℝ) at h
  rw [Measure.map_apply (measurable_gaussMap.iterate k)
    (measurableSet_singleton 0), gaussMeasure_singleton] at h
  exact h
theorem gaussMeasure_gaussPrefixExceptional (b : ℕ) :
    gaussMeasure (gaussPrefixExceptional b) = 0 := by
  apply MeasureTheory.measure_union_null
  · apply MeasureTheory.measure_mono_null inter_subset_right
    exact MeasureTheory.measure_iUnion_null fun k =>
      gaussMeasure_preimage_iterate_singleton_zero k.1
  · exact gaussMeasure_singleton 1
theorem volume_gaussPrefixExceptional (b : ℕ) :
    volume (gaussPrefixExceptional b) = 0 := by
  have hweighted :
      gaussMeasure.withDensity lebesgueOverGaussDensity
          (gaussPrefixExceptional b) = 0 :=
    (withDensity_absolutelyContinuous gaussMeasure
      lebesgueOverGaussDensity) (gaussMeasure_gaussPrefixExceptional b)
  rw [gaussMeasure_withDensity_lebesgueOverGaussDensity,
    Measure.restrict_apply (measurableSet_gaussPrefixExceptional b)] at hweighted
  have hsub : gaussPrefixExceptional b ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · have hx1 : x = 1 := by simpa only [mem_singleton_iff] using hx
      subst x
      norm_num
  simpa [inter_eq_left.mpr hsub] using hweighted
theorem volume_unit_diff_positivePrefixDomain (b : ℕ) :
    volume (Ioc (0 : ℝ) 1 \ positivePrefixDomain b) = 0 :=
  MeasureTheory.measure_mono_null
    (unit_diff_positivePrefixDomain_subset_exceptional b)
    (volume_gaussPrefixExceptional b)
abbrev GaussPrefixPartitionIndex (b : ℕ) := Option (PositiveDigitWord b)
def gaussPrefixPartitionCell (b : ℕ) :
    GaussPrefixPartitionIndex b → Set ℝ
  | none => Ioc (0 : ℝ) 1 \ positivePrefixDomain b
  | some w => Ioc (0 : ℝ) 1 ∩ positivePrefixCylinder b w
theorem measurableSet_gaussPrefixPartitionCell
    (b : ℕ) (i : GaussPrefixPartitionIndex b) :
    MeasurableSet (gaussPrefixPartitionCell b i) := by
  cases i with
  | none =>
      exact measurableSet_Ioc.diff (measurableSet_positivePrefixDomain b)
  | some w =>
      exact measurableSet_Ioc.inter (measurableSet_positivePrefixCylinder b w)
theorem pairwise_disjoint_gaussPrefixPartitionCell (b : ℕ) :
    Pairwise fun i j : GaussPrefixPartitionIndex b =>
      Disjoint (gaussPrefixPartitionCell b i)
        (gaussPrefixPartitionCell b j) := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some w =>
          rw [Set.disjoint_left]
          intro x hxnone hxw
          exact hxnone.2 (mem_iUnion.2 ⟨w, hxw.2⟩)
  | some v =>
      cases j with
      | none =>
          rw [Set.disjoint_left]
          intro x hxv hxnone
          exact hxnone.2 (mem_iUnion.2 ⟨v, hxv.2⟩)
      | some w =>
          have hvw : v ≠ w := by
            intro hvw
            exact hij (by simp [hvw])
          exact (pairwise_disjoint_positivePrefixCylinder b hvw).mono
            inter_subset_right inter_subset_right
theorem iUnion_gaussPrefixPartitionCell (b : ℕ) :
    (⋃ i : GaussPrefixPartitionIndex b, gaussPrefixPartitionCell b i) =
      Ioc (0 : ℝ) 1 := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    cases i with
    | none => exact hi.1
    | some w => exact hi.1
  · intro hx
    by_cases hdom : x ∈ positivePrefixDomain b
    · obtain ⟨w, hw, _⟩ := existsUnique_mem_positivePrefixCylinder hdom
      exact mem_iUnion.2 ⟨some w, hx, hw⟩
    · exact mem_iUnion.2 ⟨none, hx, hdom⟩
theorem volume_gaussPrefixPartitionCell_none (b : ℕ) :
    volume (gaussPrefixPartitionCell b none) = 0 :=
  volume_unit_diff_positivePrefixDomain b
end Erdos1002
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal symmDiff
namespace Erdos1002
def gaussOrbit (n : ℕ) (x : ℝ) : ℝ :=
  (gaussMap^[n]) x
def gaussDigitAt (n : ℕ) (x : ℝ) : ℕ :=
  gaussFirstDigitNat (gaussOrbit n x)
theorem gaussOrbit_zero (x : ℝ) : gaussOrbit 0 x = x := by
  simp [gaussOrbit]
theorem gaussOrbit_succ (n : ℕ) (x : ℝ) :
    gaussOrbit (n + 1) x = gaussMap (gaussOrbit n x) := by
  simp [gaussOrbit, Function.iterate_succ_apply']
theorem measurable_gaussOrbit (n : ℕ) : Measurable (gaussOrbit n) := by
  exact measurable_gaussMap.iterate n
end Erdos1002
end
section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace Erdos1002
def gaussBranchRatio (q : ℕ) (y : ℝ) : ℝ :=
  (1 + y) / (((q : ℝ) + y) * ((q : ℝ) + y + 1))
theorem measurable_gaussBranchRatio (q : ℕ) :
    Measurable (gaussBranchRatio q) := by
  unfold gaussBranchRatio
  fun_prop
theorem measurable_ofReal_gaussBranchRatio (q : ℕ) :
    Measurable fun y => ENNReal.ofReal (gaussBranchRatio q y) :=
  (measurable_gaussBranchRatio q).ennreal_ofReal
theorem gaussBranchRatio_pos {q : ℕ} (hq : 0 < q)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < gaussBranchRatio q y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnum : 0 < 1 + y := by linarith [hy.1]
  have hden₁ : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hden₂ : 0 < (q : ℝ) + y + 1 := by linarith
  unfold gaussBranchRatio
  exact div_pos hnum (mul_pos hden₁ hden₂)
theorem one_div_digit_succ_mul_succ_le_gaussBranchRatio
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) ≤ gaussBranchRatio q y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith
  have hqy_sq : 0 ≤ (q : ℝ) ^ 2 * y := mul_nonneg (sq_nonneg _) hy.1
  have hqy_mul : 0 ≤ (q : ℝ) * y := mul_nonneg hqR.le hy.1
  have hyone : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hq1 hq2) (mul_pos hqy hqy1)]
  nlinarith
theorem gaussBranchRatio_le_two_div_digit_mul_succ
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 2 / ((q : ℝ) * ((q : ℝ) + 1)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith
  have hq_sq_one : 0 ≤ (q : ℝ) ^ 2 * (1 - y) :=
    mul_nonneg (sq_nonneg _) (by linarith [hy.2])
  have hqy_mul : 0 ≤ (q : ℝ) * y := mul_nonneg hqR.le hy.1
  have hy_sq : 0 ≤ y ^ 2 := sq_nonneg y
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hqy hqy1) (mul_pos hqR hq1)]
  nlinarith
theorem two_div_digit_mul_succ_le_six_div_succ_mul_succ
    {q : ℕ} (hq : 0 < q) :
    2 / ((q : ℝ) * ((q : ℝ) + 1)) ≤
      6 * (1 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  have h : 2 / ((q : ℝ) * ((q : ℝ) + 1)) ≤
      6 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (mul_pos hqR hq1) (mul_pos hq1 hq2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (q : ℝ) + 1)
      (by linarith : 0 ≤ 2 * (q : ℝ) - 2)]
  simpa only [div_eq_mul_inv, one_mul] using h
theorem gaussBranchRatio_le_six_mul
    {q : ℕ} (hq : 0 < q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 6 * gaussBranchRatio q z := by
  calc
    gaussBranchRatio q y ≤
        2 / ((q : ℝ) * ((q : ℝ) + 1)) :=
      gaussBranchRatio_le_two_div_digit_mul_succ hq hy
    _ ≤ 6 * (1 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) :=
      two_div_digit_mul_succ_le_six_div_succ_mul_succ hq
    _ ≤ 6 * gaussBranchRatio q z := by
      gcongr
      exact one_div_digit_succ_mul_succ_le_gaussBranchRatio hq hz
theorem gaussBranchRatio_succ_eq_telescoping
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    gaussBranchRatio (n + 1) y =
      (1 + y) *
        (1 / ((n : ℝ) + 1 + y) - 1 / ((n : ℝ) + 2 + y)) := by
  have h₁ : (n : ℝ) + 1 + y ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 + y ≠ 0 := by positivity
  unfold gaussBranchRatio
  norm_num only [Nat.cast_add, Nat.cast_one]
  field_simp
  ring
theorem hasSum_gaussBranchRatio (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => gaussBranchRatio (n + 1) y) 1 := by
  have hbase : HasSum
      (fun n : ℕ =>
        1 / ((n : ℝ) + 1 + y) - 1 / ((n : ℝ) + 2 + y))
      (1 / (1 + y)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htail : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + y))
          atTop (nhds 0) := by
        have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1 + y)
            atTop atTop := by
          simpa only [add_assoc] using
            (tendsto_atTop_add_const_right _ (1 + y)
              tendsto_natCast_atTop_atTop)
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
      have htel :
          (fun N : ℕ => ∑ n ∈ Finset.range N,
            (1 / ((n : ℝ) + 1 + y) -
              1 / ((n : ℝ) + 2 + y))) =
            fun N : ℕ => 1 / (1 + y) - 1 / ((N : ℝ) + 1 + y) := by
        funext N
        calc
          (∑ n ∈ Finset.range N,
              (1 / ((n : ℝ) + 1 + y) -
                1 / ((n : ℝ) + 2 + y))) =
              ∑ n ∈ Finset.range N,
                (1 / ((n : ℝ) + 1 + y) -
                  1 / (((n + 1 : ℕ) : ℝ) + 1 + y)) := by
            apply Finset.sum_congr rfl
            intro n _hn
            congr 2
            norm_num [Nat.cast_add]
            ring
          _ = 1 / (((0 : ℕ) : ℝ) + 1 + y) -
              1 / ((N : ℝ) + 1 + y) :=
            Finset.sum_range_sub'
              (fun n : ℕ => 1 / ((n : ℝ) + 1 + y)) N
          _ = 1 / (1 + y) - 1 / ((N : ℝ) + 1 + y) := by norm_num
      rw [htel]
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub htail :
          Tendsto (fun N : ℕ =>
            1 / (1 + y) - 1 / ((N : ℝ) + 1 + y))
            atTop (nhds (1 / (1 + y) - 0)))
    · intro n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h₁ : 0 < (n : ℝ) + 1 + y := by linarith [hy.1]
      have hle : (n : ℝ) + 1 + y ≤ (n : ℝ) + 2 + y := by linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h₁ hle)
  have hscaled := hbase.mul_left (1 + y)
  convert! hscaled using 1
  · funext n
    exact gaussBranchRatio_succ_eq_telescoping n hy.1
  · have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
    field_simp
def gaussTransfer (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ,
    gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y)
def gaussBranchDensityReal (q : ℕ) (y : ℝ) : ℝ :=
  1 / (Real.log 2 * ((q : ℝ) + y) * ((q : ℝ) + y + 1))
theorem gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchDensityReal q y =
      gaussBranchRatio q y * gaussDensityReal y := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hqy : (q : ℝ) + y ≠ 0 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    linarith [hy.1]
  have hqy1 : (q : ℝ) + y + 1 ≠ 0 := by linarith [hy.1]
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  unfold gaussBranchDensityReal gaussBranchRatio gaussDensityReal
  field_simp
theorem hasDerivAt_gaussInverseBranch
    {q : ℕ} {y : ℝ} (hden : (q : ℝ) + y ≠ 0) :
    HasDerivAt (gaussInverseBranch q)
      (-1 / (((q : ℝ) + y) ^ 2)) y := by
  unfold gaussInverseBranch
  convert! (hasDerivAt_const y (1 : ℝ)).div
    ((hasDerivAt_const y (q : ℝ)).add (hasDerivAt_id y)) hden using 1
  simp only [Pi.add_apply, id_eq]
  field_simp [hden]
  ring
theorem antitoneOn_gaussInverseBranch_of_subset_unit
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    AntitoneOn (gaussInverseBranch q) s :=
  (strictAntiOn_gaussInverseBranch q hq).antitoneOn.mono hs
theorem inverseBranchJacobian_mul_gaussDensityReal
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (((q : ℝ) + y) ^ 2) *
        gaussDensityReal (gaussInverseBranch q y) =
      gaussBranchDensityReal q y := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqy : (q : ℝ) + y ≠ 0 := by linarith [hy.1]
  have hqy1 : (q : ℝ) + y + 1 ≠ 0 := by linarith [hy.1]
  unfold gaussDensityReal gaussInverseBranch gaussBranchDensityReal
  field_simp
theorem gaussInverseBranch_image_subset_unit
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussInverseBranch q '' s ⊆ Ioc (0 : ℝ) 1 := by
  rintro _ ⟨y, hy, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) + y := by linarith [(hs hy).1]
  unfold gaussInverseBranch
  constructor
  · exact one_div_pos.mpr hden
  · exact (div_le_one hden).2 (by linarith [(hs hy).1])
theorem measurableSet_gaussInverseBranch_image
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    MeasurableSet (gaussInverseBranch q '' s) :=
  hsM.image_of_antitoneOn
    (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
theorem gaussMeasure_gaussInverseBranch_image
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) =
      ∫⁻ y in s, ENNReal.ofReal (gaussBranchDensityReal q y) ∂volume := by
  have himageM := measurableSet_gaussInverseBranch_image hq hsM hs
  have himage := gaussInverseBranch_image_subset_unit hq hs
  rw [gaussMeasure_eq_volume_withDensity,
    MeasureTheory.withDensity_apply _ himageM]
  calc
    (∫⁻ x in gaussInverseBranch q '' s, gaussDensity x ∂volume) =
        ∫⁻ x in gaussInverseBranch q '' s,
          ENNReal.ofReal (gaussDensityReal x) ∂volume := by
      apply setLIntegral_congr_fun himageM
      intro x hx
      exact gaussDensity_eq_ofReal_on_unit (himage hx)
    _ = ∫⁻ y in s,
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
          ENNReal.ofReal (gaussDensityReal (gaussInverseBranch q y))
          ∂volume := by
      have hchange :=
        lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
          (f := gaussInverseBranch q)
          (f' := fun y : ℝ => -1 / (((q : ℝ) + y) ^ 2)) hsM
          (fun y hy => by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq
            exact (hasDerivAt_gaussInverseBranch
              (q := q) (y := y) (by linarith [(hs hy).1])).hasDerivWithinAt)
          (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
          (fun x => ENNReal.ofReal (gaussDensityReal x))
      simpa only [neg_div, neg_neg] using hchange
    _ = ∫⁻ y in s, ENNReal.ofReal (gaussBranchDensityReal q y) ∂volume := by
      apply setLIntegral_congr_fun hsM
      intro y hy
      have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
      change ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
        ENNReal.ofReal (gaussDensityReal (gaussInverseBranch q y)) =
          ENNReal.ofReal (gaussBranchDensityReal q y)
      rw [← ENNReal.ofReal_mul (by positivity :
        0 ≤ 1 / (((q : ℝ) + y) ^ 2))]
      congr 1
      exact inverseBranchJacobian_mul_gaussDensityReal hq hycc
theorem gaussMeasure_Ico_unit :
    gaussMeasure (Ico (0 : ℝ) 1) = 1 := by
  have h0 : ∀ᵐ x ∂gaussMeasure, x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 0)
  have h1 : ∀ᵐ x ∂gaussMeasure, x ∉ ({1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 1)
  calc
    gaussMeasure (Ico (0 : ℝ) 1) = gaussMeasure (Ioc (0 : ℝ) 1) := by
      apply measure_congr
      filter_upwards [h0, h1] with x hx0 hx1
      simp only [mem_singleton_iff] at hx0 hx1
      apply propext
      constructor
      · intro hx
        exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2.le⟩
      · intro hx
        exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hx1⟩
    _ = 1 := gaussMeasure_unit
theorem gaussInverseBranch_image_Ico_eq_firstDigitCylinder
    {q : ℕ} (hq : 0 < q) :
    gaussInverseBranch q '' Ico (0 : ℝ) 1 = firstDigitCylinder q := by
  simpa using
    (gaussMap_preimage_inter_firstDigitCylinder univ q hq).symm
theorem gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) =
      ∫⁻ y in s, ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
  rw [gaussMeasure_gaussInverseBranch_image hq hsM hs,
    gaussMeasure_eq_volume_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      measurable_gaussDensity (measurable_ofReal_gaussBranchRatio q) hsM]
  have hzero : volume.restrict s ({0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null inter_subset_left (measure_singleton 0)
  have hae0 : ∀ᵐ y ∂volume.restrict s, y ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hsM, hae0] with y hy hy0
  have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
  have hyne : y ≠ 0 := by simpa only [mem_singleton_iff] using hy0
  have hyunit : y ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hycc.1 (Ne.symm hyne), hycc.2⟩
  change ENNReal.ofReal (gaussBranchDensityReal q y) =
    gaussDensity y * ENNReal.ofReal (gaussBranchRatio q y)
  rw [gaussDensity_eq_ofReal_on_unit hyunit]
  change ENNReal.ofReal (gaussBranchDensityReal q y) =
    ENNReal.ofReal (gaussDensityReal y) *
      ENNReal.ofReal (gaussBranchRatio q y)
  rw [← ENNReal.ofReal_mul (gaussDensityReal_nonneg_on_unit
    hyunit)]
  congr 1
  rw [gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal hq hycc]
  ring
theorem gaussMeasure_firstDigitCylinder_eq_ratio_lintegral
    {q : ℕ} (hq : 0 < q) :
    gaussMeasure (firstDigitCylinder q) =
      ∫⁻ y in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
  rw [← gaussInverseBranch_image_Ico_eq_firstDigitCylinder hq]
  exact gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral hq
    measurableSet_Ico (fun y hy => ⟨hy.1, hy.2.le⟩)
theorem ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (gaussBranchRatio q y) ≤
      6 * gaussMeasure (firstDigitCylinder q) := by
  calc
    ENNReal.ofReal (gaussBranchRatio q y) =
        ∫⁻ _z in Ico (0 : ℝ) 1,
          ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
      simp [gaussMeasure_Ico_unit]
    _ ≤ ∫⁻ z in Ico (0 : ℝ) 1,
        6 * ENNReal.ofReal (gaussBranchRatio q z) ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
      have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.le⟩
      rw [show (6 : ℝ≥0∞) = ENNReal.ofReal (6 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      exact ENNReal.ofReal_le_ofReal (gaussBranchRatio_le_six_mul hq hy hzcc)
    _ = 6 * (∫⁻ z in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio q z) ∂gaussMeasure) := by
      rw [lintegral_const_mul]
      exact measurable_ofReal_gaussBranchRatio q
    _ = 6 * gaussMeasure (firstDigitCylinder q) := by
      rw [gaussMeasure_firstDigitCylinder_eq_ratio_lintegral hq]
theorem gaussMeasure_gaussInverseBranch_image_le
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) ≤
      6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure s := by
  rw [gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral hq hsM hs]
  calc
    (∫⁻ y in s, ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure) ≤
        ∫⁻ _y in s,
          6 * gaussMeasure (firstDigitCylinder q) ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hsM] with y hy
      exact ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure hq (hs hy)
    _ = 6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure s := by
      simp
theorem gaussMeasure_firstDigitCylinder_inter_preimage_le
    {q : ℕ} (hq : 0 < q) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure (firstDigitCylinder q ∩ gaussMap ⁻¹' B) ≤
      6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure B := by
  rw [inter_comm, gaussMap_preimage_inter_firstDigitCylinder B q hq]
  calc
    gaussMeasure (gaussInverseBranch q '' (B ∩ Ico (0 : ℝ) 1)) ≤
        6 * gaussMeasure (firstDigitCylinder q) *
          gaussMeasure (B ∩ Ico (0 : ℝ) 1) := by
      apply gaussMeasure_gaussInverseBranch_image_le hq
      · exact hBM.inter measurableSet_Ico
      · exact fun _ hy => ⟨hy.2.1, hy.2.2.le⟩
    _ ≤ 6 * gaussMeasure (firstDigitCylinder q) * gaussMeasure B := by
      gcongr
      exact inter_subset_left
def selectedGaussDigitCylinder (digits : Set ℕ) (n : ℕ) : Set ℝ :=
  by
    classical
    exact if n + 1 ∈ digits then firstDigitCylinder (n + 1) else ∅
theorem measurableSet_selectedGaussDigitCylinder
    (digits : Set ℕ) (n : ℕ) :
    MeasurableSet (selectedGaussDigitCylinder digits n) := by
  unfold selectedGaussDigitCylinder
  split_ifs
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty
theorem pairwise_disjoint_selectedGaussDigitCylinder (digits : Set ℕ) :
    Pairwise fun m n : ℕ =>
      Disjoint (selectedGaussDigitCylinder digits m)
        (selectedGaussDigitCylinder digits n) := by
  intro m n hmn
  unfold selectedGaussDigitCylinder
  split_ifs
  · exact pairwise_disjoint_firstDigitCylinder hmn
  all_goals simp
theorem iUnion_selectedGaussDigitCylinder (digits : Set ℕ) :
    (⋃ n : ℕ, selectedGaussDigitCylinder digits n) =
      Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hmem : n + 1 ∈ digits := by
      by_contra hnot
      simp [selectedGaussDigitCylinder, hnot] at hn
    have hxcyl : x ∈ firstDigitCylinder (n + 1) := by
      simpa [selectedGaussDigitCylinder, hmem] using hn
    have hxunit := firstDigitCylinder_subset_unit (n + 1) (by omega) hxcyl
    have hdigitInt :=
      (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit (n + 1)
        (by omega)).2 hxcyl
    have hdigitNat : gaussFirstDigitNat x = n + 1 := by
      have hcast := gaussFirstDigitNat_cast hxunit
      exact_mod_cast hcast.trans hdigitInt
    exact ⟨hxunit, by simpa [hdigitNat] using hmem⟩
  · rintro ⟨hxunit, hxdigit⟩
    have hq : 0 < gaussFirstDigitNat x := gaussFirstDigitNat_pos hxunit
    let n := gaussFirstDigitNat x - 1
    have hnq : n + 1 = gaussFirstDigitNat x := by
      dsimp [n]
      omega
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    have hmem : n + 1 ∈ digits := by simpa [hnq] using hxdigit
    simp only [selectedGaussDigitCylinder, if_pos hmem]
    apply (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit (n + 1)
      (by omega)).1
    rw [hnq, gaussFirstDigitNat_cast hxunit]
theorem gaussMeasure_oneDigitEvent_eq_tsum (digits : Set ℕ) :
    gaussMeasure (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) =
      ∑' n : ℕ, gaussMeasure (selectedGaussDigitCylinder digits n) := by
  rw [← iUnion_selectedGaussDigitCylinder digits,
    measure_iUnion (pairwise_disjoint_selectedGaussDigitCylinder digits)
      (measurableSet_selectedGaussDigitCylinder digits)]
theorem gaussMeasure_selectedDigitCylinder_inter_preimage_le
    (digits : Set ℕ) (n : ℕ) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure
        (selectedGaussDigitCylinder digits n ∩ gaussMap ⁻¹' B) ≤
      6 * gaussMeasure (selectedGaussDigitCylinder digits n) *
        gaussMeasure B := by
  classical
  unfold selectedGaussDigitCylinder
  split_ifs with hmem
  · exact gaussMeasure_firstDigitCylinder_inter_preimage_le (by omega) hBM
  · simp
theorem gaussMeasure_oneDigitEvent_inter_preimage_le
    (digits : Set ℕ) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure
        ((Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) ∩
          gaussMap ⁻¹' B) ≤
      6 * gaussMeasure
          (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) *
        gaussMeasure B := by
  have hset :
      (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) ∩
          gaussMap ⁻¹' B =
        ⋃ n : ℕ, selectedGaussDigitCylinder digits n ∩ gaussMap ⁻¹' B := by
    rw [← iUnion_selectedGaussDigitCylinder digits, iUnion_inter]
  rw [hset, measure_iUnion]
  · calc
      (∑' n : ℕ, gaussMeasure
          (selectedGaussDigitCylinder digits n ∩ gaussMap ⁻¹' B)) ≤
          ∑' n : ℕ, 6 * gaussMeasure
            (selectedGaussDigitCylinder digits n) * gaussMeasure B :=
        ENNReal.tsum_le_tsum fun n =>
          gaussMeasure_selectedDigitCylinder_inter_preimage_le digits n hBM
      _ = 6 * (∑' n : ℕ,
          gaussMeasure (selectedGaussDigitCylinder digits n)) *
            gaussMeasure B := by
        simp_rw [mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = 6 * gaussMeasure
          (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) *
            gaussMeasure B := by
        rw [gaussMeasure_oneDigitEvent_eq_tsum digits]
  · intro m n hmn
    exact (pairwise_disjoint_selectedGaussDigitCylinder digits hmn).mono
      inter_subset_left inter_subset_left
  · intro n
    exact (measurableSet_selectedGaussDigitCylinder digits n).inter
      (hBM.preimage measurable_gaussMap)
end Erdos1002
end
section
open MeasureTheory Set
open scoped ENNReal
lemma gaussIter_succ' (x : ℝ) (j : ℕ) :
    gaussIter x (j + 1) = gaussIter (Erdos1002.gaussMap x) j :=
  Function.iterate_succ_apply gaussMap j x
lemma digit_succ' (x : ℝ) (j : ℕ) :
    digit x (j + 1) = digit (Erdos1002.gaussMap x) j := by
  unfold digit
  rw [gaussIter_succ']
lemma measurable_digit_real (j : ℕ) :
    Measurable (fun x : ℝ => (digit x j : ℝ)) := by
  have h1 : Measurable (fun x : ℝ => gaussIter x j) :=
    Erdos1002.measurable_gaussMap.iterate j
  have h2 : Measurable (fun x : ℝ => ⌊(gaussIter x j)⁻¹⌋) := h1.inv.floor
  exact (measurable_of_countable (fun n : ℤ => (n.toNat : ℝ))).comp h2
def digitEvent (f : ℕ → ℝ) (J : Finset ℕ) : Set ℝ :=
  {x : ℝ | ∀ j ∈ J, f j ≤ (digit x j : ℝ)}
lemma measurableSet_digitEvent (f : ℕ → ℝ) (J : Finset ℕ) :
    MeasurableSet (digitEvent f J) := by
  have h : digitEvent f J = ⋂ j ∈ (J : Set ℕ), {x : ℝ | f j ≤ (digit x j : ℝ)} := by
    ext x; simp [digitEvent]
  rw [h]
  exact MeasurableSet.biInter J.countable_toSet
    (fun j _ => measurableSet_le measurable_const (measurable_digit_real j))
lemma gaussMeasure_firstDigit_ge_le {c : ℝ} (hc : 1 ≤ c) :
    Erdos1002.gaussMeasure
        (Ioc (0 : ℝ) 1 ∩ Erdos1002.gaussFirstDigitNat ⁻¹' {m : ℕ | c ≤ (m : ℝ)})
      ≤ ENNReal.ofReal (2 * c⁻¹) := by
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have hcinv_pos : (0 : ℝ) < c⁻¹ := inv_pos.mpr hc0
  have hcinv_le : c⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact hc
  have hsub :
      Ioc (0 : ℝ) 1 ∩ Erdos1002.gaussFirstDigitNat ⁻¹' {m : ℕ | c ≤ (m : ℝ)}
        ⊆ Ioc (0 : ℝ) c⁻¹ := by
    rintro x ⟨hx, hdx⟩
    have hdx' : c ≤ ((Erdos1002.gaussFirstDigitNat x : ℕ) : ℝ) := hdx
    have hnat : 1 ≤ Erdos1002.gaussFirstDigitNat x := by
      by_contra hcon
      have h0 : Erdos1002.gaussFirstDigitNat x = 0 := by omega
      rw [h0] at hdx'
      simp at hdx'
      linarith
    have hint : (1 : ℤ) ≤ ⌊x⁻¹⌋ := by
      have : Erdos1002.gaussFirstDigitNat x = (⌊x⁻¹⌋).toNat := rfl
      omega
    have hcast : ((Erdos1002.gaussFirstDigitNat x : ℕ) : ℝ) = ((⌊x⁻¹⌋ : ℤ) : ℝ) := by
      have h : ((Erdos1002.gaussFirstDigitNat x : ℕ) : ℤ) = ⌊x⁻¹⌋ := by
        have : Erdos1002.gaussFirstDigitNat x = (⌊x⁻¹⌋).toNat := rfl
        omega
      exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) h
    have hle : c ≤ x⁻¹ := by
      rw [hcast] at hdx'
      exact hdx'.trans (Int.floor_le _)
    exact ⟨hx.1, (le_inv_comm₀ hc0 hx.1).mp hle⟩
  refine le_trans (measure_mono hsub) ?_
  have hfin : Erdos1002.gaussMeasure (Ioc (0 : ℝ) c⁻¹) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : (Erdos1002.gaussMeasure (Ioc (0 : ℝ) c⁻¹)).toReal
      = (Real.log (1 + c⁻¹) - Real.log (1 + 0)) / Real.log 2 :=
    Erdos1002.gaussMeasure_real_Ioc le_rfl hcinv_pos.le hcinv_le
  rw [hval]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogle : Real.log (1 + c⁻¹) ≤ c⁻¹ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + c⁻¹)
    linarith
  rw [show (1 : ℝ) + 0 = 1 by ring, Real.log_one, sub_zero,
    div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
  nlinarith [hcinv_pos]
lemma gaussMeasure_preimage (A : Set ℝ) (hA : MeasurableSet A) :
    Erdos1002.gaussMeasure (Erdos1002.gaussMap ⁻¹' A)
      = Erdos1002.gaussMeasure A := by
  conv_rhs => rw [← Erdos1002.map_gaussMap_gaussMeasure]
  rw [Measure.map_apply Erdos1002.measurable_gaussMap hA]
lemma gaussMeasure_compl_unit : Erdos1002.gaussMeasure ((Ioc (0 : ℝ) 1)ᶜ) = 0 := by
  rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), Erdos1002.gaussMeasure_unit,
    measure_univ, tsub_self]
lemma gaussMeasure_digitEvent_le :
    ∀ (n : ℕ) (J : Finset ℕ) (f : ℕ → ℝ), (∀ j ∈ J, j < n) → (∀ j, 1 ≤ f j) →
      Erdos1002.gaussMeasure (digitEvent f J)
        ≤ ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro J f hJ _
    have hempty : J = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => ?_)
      exact absurd (hJ j hj) (by omega)
    subst hempty
    have huniv : digitEvent f ∅ = univ := by ext x; simp [digitEvent]
    rw [huniv, Finset.prod_empty, measure_univ]
  | succ n ih =>
    intro J f hJ hf
    set J₁ : Finset ℕ := (J.erase 0).image (fun j => j - 1) with hJ₁def
    set f₁ : ℕ → ℝ := fun k => f (k + 1) with hf₁def
    set B : Set ℝ := digitEvent f₁ J₁ with hBdef
    have hBM : MeasurableSet B := measurableSet_digitEvent _ _
    have hJ₁lt : ∀ k ∈ J₁, k < n := by
      intro k hk
      rw [hJ₁def, Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have := hJ j hjJ
      omega
    have hIH := ih J₁ f₁ hJ₁lt (fun k => hf (k + 1))
    have hshift : digitEvent f (J.erase 0) = Erdos1002.gaussMap ⁻¹' B := by
      ext x
      simp only [hBdef, digitEvent, mem_setOf_eq, mem_preimage, hJ₁def, hf₁def,
        Finset.mem_image]
      constructor
      · rintro h k ⟨j, hj, rfl⟩
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hjj : j - 1 + 1 = j := by omega
        rw [← digit_succ' x (j - 1), hjj]
        exact h j hj
      · intro h j hj
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hjj : j - 1 + 1 = j := by omega
        have hmem : ∃ a ∈ J.erase 0, a - 1 = j - 1 := ⟨j, hj, rfl⟩
        have := h (j - 1) hmem
        rw [← digit_succ' x (j - 1), hjj] at this
        exact this
    have hprodshift : ∏ k ∈ J₁, ENNReal.ofReal (12 * (f₁ k)⁻¹)
        = ∏ j ∈ J.erase 0, ENNReal.ofReal (12 * (f j)⁻¹) := by
      rw [hJ₁def, Finset.prod_image ?inj]
      case inj =>
        intro a ha b hb hab
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
        have hab' : a - 1 = b - 1 := hab
        omega
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hjj : j - 1 + 1 = j := by omega
      rw [hf₁def]
      simp only [hjj]
    by_cases h0 : (0 : ℕ) ∈ J
    ·
      set digits : Set ℕ := {m : ℕ | f 0 ≤ (m : ℝ)} with hdigitsdef
      set G : Set ℝ := Ioc (0 : ℝ) 1 ∩ Erdos1002.gaussFirstDigitNat ⁻¹' digits with hGdef
      have hsub : digitEvent f J ⊆ (G ∩ Erdos1002.gaussMap ⁻¹' B) ∪ (Ioc (0 : ℝ) 1)ᶜ := by
        intro x hx
        by_cases hxu : x ∈ Ioc (0 : ℝ) 1
        · left
          refine ⟨⟨hxu, ?_⟩, ?_⟩
          · show f 0 ≤ ((Erdos1002.gaussFirstDigitNat x : ℕ) : ℝ)
            exact hx 0 h0
          · have hx' : x ∈ digitEvent f (J.erase 0) :=
              fun j hj => hx j (Finset.mem_of_mem_erase hj)
            rw [hshift] at hx'
            exact hx'
        · right; exact hxu
      have hGle : Erdos1002.gaussMeasure G ≤ ENNReal.ofReal (2 * (f 0)⁻¹) :=
        gaussMeasure_firstDigit_ge_le (hf 0)
      calc Erdos1002.gaussMeasure (digitEvent f J)
          ≤ Erdos1002.gaussMeasure
              ((G ∩ Erdos1002.gaussMap ⁻¹' B) ∪ (Ioc (0 : ℝ) 1)ᶜ) := measure_mono hsub
        _ ≤ Erdos1002.gaussMeasure (G ∩ Erdos1002.gaussMap ⁻¹' B)
              + Erdos1002.gaussMeasure ((Ioc (0 : ℝ) 1)ᶜ) := measure_union_le _ _
        _ = Erdos1002.gaussMeasure (G ∩ Erdos1002.gaussMap ⁻¹' B) := by
              rw [gaussMeasure_compl_unit, add_zero]
        _ ≤ 6 * Erdos1002.gaussMeasure G * Erdos1002.gaussMeasure B :=
              Erdos1002.gaussMeasure_oneDigitEvent_inter_preimage_le digits hBM
        _ ≤ 6 * ENNReal.ofReal (2 * (f 0)⁻¹)
              * ∏ k ∈ J₁, ENNReal.ofReal (12 * (f₁ k)⁻¹) :=
              mul_le_mul' (mul_le_mul' le_rfl hGle) hIH
        _ = ENNReal.ofReal (12 * (f 0)⁻¹)
              * ∏ j ∈ J.erase 0, ENNReal.ofReal (12 * (f j)⁻¹) := by
              rw [hprodshift]
              congr 1
              rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
              congr 1
              ring
        _ = ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) :=
              Finset.mul_prod_erase J (fun j => ENNReal.ofReal (12 * (f j)⁻¹)) h0
    ·
      have herase : J.erase 0 = J := Finset.erase_eq_of_notMem h0
      have heq : digitEvent f J = Erdos1002.gaussMap ⁻¹' B := by
        rw [← herase]; exact hshift
      rw [heq, gaussMeasure_preimage B hBM, hBdef]
      calc Erdos1002.gaussMeasure (digitEvent f₁ J₁)
          ≤ ∏ k ∈ J₁, ENNReal.ofReal (12 * (f₁ k)⁻¹) := hIH
        _ = ∏ j ∈ J.erase 0, ENNReal.ofReal (12 * (f j)⁻¹) := hprodshift
        _ = ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by rw [herase]
theorem digit_tail_product :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (js : Fin s → ℕ) (A : Fin s → ℝ),
      Function.Injective js → (∀ i, 1 ≤ A i) →
      (MeasureTheory.volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i, A i ≤ (digit α (js i) : ℝ)}).toReal
        ≤ C ^ s * ∏ i, (A i)⁻¹ := by
  refine ⟨24, by norm_num, ?_⟩
  intro s js A hinj hA
  have hApos : ∀ i, (0 : ℝ) < A i := fun i => lt_of_lt_of_le zero_lt_one (hA i)
  have hprodnn : (0 : ℝ) ≤ ∏ i, (A i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => (inv_pos.mpr (hApos i)).le)
  set S : Set ℝ := {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, A i ≤ (digit α (js i) : ℝ)} with hSdef
  rcases Nat.eq_zero_or_pos s with hs | hs
  ·
    subst hs
    have hsub : S ⊆ Ioo (0 : ℝ) 1 := fun x hx => hx.1
    have : volume S ≤ 1 := by
      refine le_trans (measure_mono hsub) ?_
      rw [Real.volume_Ioo]
      simp
    calc (volume S).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono (by simp) this
      _ = 1 := by simp
      _ ≤ (24 : ℝ) ^ 0 * ∏ i : Fin 0, (A i)⁻¹ := by simp
  set J : Finset ℕ := Finset.image js Finset.univ with hJdef
  set f : ℕ → ℝ := Function.extend js A (fun _ => 1) with hfdef
  have hfjs : ∀ i, f (js i) = A i := fun i => hinj.extend_apply A (fun _ => 1) i
  have hf1 : ∀ j, 1 ≤ f j := by
    intro j
    by_cases h : ∃ i, js i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hfjs i]; exact hA i
    · rw [hfdef, Function.extend_apply' _ _ _ h]
  set E : Set ℝ := Ioc (0 : ℝ) 1 ∩ digitEvent f J with hEdef
  have hEM : MeasurableSet E := measurableSet_Ioc.inter (measurableSet_digitEvent _ _)
  have hEsub : E ⊆ Ioc (0 : ℝ) 1 := inter_subset_left
  have hSE : S ⊆ E := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨⟨hx1.1, hx1.2.le⟩, ?_⟩
    intro j hj
    rw [hJdef, Finset.mem_image] at hj
    obtain ⟨i, -, rfl⟩ := hj
    rw [hfjs i]
    exact hx2 i
  have hgauss : Erdos1002.gaussMeasure E ≤ ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by
    refine le_trans (measure_mono inter_subset_right) ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ j ∈ J, j < n := by
      refine ⟨(J.sup id) + 1, fun j hj => ?_⟩
      have h := Finset.le_sup (f := id) hj
      simp only [id_eq] at h
      omega
    exact gaussMeasure_digitEvent_le n J f hn hf1
  have hae : ∀ᵐ x ∂(Erdos1002.gaussMeasure.restrict E),
      Erdos1002.lebesgueOverGaussDensity x ≤ 2 := by
    refine (ae_restrict_iff' hEM).mpr (Filter.Eventually.of_forall (fun x hx => ?_))
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨(hEsub hx).1.le, (hEsub hx).2⟩
    have hb := (Erdos1002.lebesgueOverGaussDensityReal_bounds hx1).2
    have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc Erdos1002.lebesgueOverGaussDensity x
        = ENNReal.ofReal (Erdos1002.lebesgueOverGaussDensityReal x) := rfl
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 := by simp
  have hleb : volume E ≤ 2 * Erdos1002.gaussMeasure E := by
    have h1 : volume E = (volume.restrict (Ioc (0 : ℝ) 1)) E := by
      rw [Measure.restrict_apply hEM, inter_eq_self_of_subset_left hEsub]
    rw [h1, ← Erdos1002.gaussMeasure_withDensity_lebesgueOverGaussDensity,
      withDensity_apply _ hEM]
    calc ∫⁻ x in E, Erdos1002.lebesgueOverGaussDensity x ∂Erdos1002.gaussMeasure
        ≤ ∫⁻ _ in E, 2 ∂Erdos1002.gaussMeasure := lintegral_mono_ae hae
      _ = 2 * Erdos1002.gaussMeasure E := setLIntegral_const _ _
  have hprodJ : ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹)
      = ∏ i, ENNReal.ofReal (12 * (A i)⁻¹) := by
    rw [hJdef, Finset.prod_image (fun a _ b _ hab => hinj hab)]
    exact Finset.prod_congr rfl (fun i _ => by rw [hfjs i])
  have hprodReal : ∏ i, ENNReal.ofReal (12 * (A i)⁻¹)
      = ENNReal.ofReal (12 ^ s * ∏ i, (A i)⁻¹) := by
    rw [← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => by have := hApos i; positivity), Finset.prod_mul_distrib,
      Finset.prod_const]
    simp
  have hfinal : volume S ≤ ENNReal.ofReal (2 * (12 ^ s * ∏ i, (A i)⁻¹)) := by
    calc volume S ≤ volume E := measure_mono hSE
      _ ≤ 2 * Erdos1002.gaussMeasure E := hleb
      _ ≤ 2 * ∏ j ∈ J, ENNReal.ofReal (12 * (f j)⁻¹) := by
            exact mul_le_mul' le_rfl hgauss
      _ = 2 * ENNReal.ofReal (12 ^ s * ∏ i, (A i)⁻¹) := by rw [hprodJ, hprodReal]
      _ = ENNReal.ofReal (2 * (12 ^ s * ∏ i, (A i)⁻¹)) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have htoReal : (volume S).toReal ≤ 2 * (12 ^ s * ∏ i, (A i)⁻¹) := by
    refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal) ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  refine le_trans htoReal ?_
  have h2 : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have hpow : (2 : ℝ) * 12 ^ s ≤ 24 ^ s := by
    have h12 : (0 : ℝ) < 12 ^ s := by positivity
    calc (2 : ℝ) * 12 ^ s ≤ 2 ^ s * 12 ^ s := by nlinarith
      _ = 24 ^ s := by rw [← mul_pow]; norm_num
  calc 2 * (12 ^ s * ∏ i, (A i)⁻¹) = (2 * 12 ^ s) * ∏ i, (A i)⁻¹ := by ring
    _ ≤ 24 ^ s * ∏ i, (A i)⁻¹ := by
        exact mul_le_mul_of_nonneg_right hpow hprodnn
end
section
open Set MeasureTheory Filter
namespace LargeDeviation
lemma one_lt_lyapunov : 1 < lyapunov := by
  have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [lyapunov, lt_div_iff₀ (by positivity)]
  nlinarith
lemma lyapunov_lt_two : lyapunov < 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rw [lyapunov, div_lt_iff₀ (by positivity)]
  nlinarith
lemma lyapunov_pos' : 0 < lyapunov := lt_trans one_pos one_lt_lyapunov
def flog (x : ℝ) : ℝ := -Real.log x - lyapunov
def capLog (u x : ℝ) : ℝ :=
  -Real.log (max x (Real.exp (-(u + lyapunov)))) - lyapunov
lemma measurable_capLog (u : ℝ) : Measurable (capLog u) := by
  have h : Measurable fun x : ℝ => max x (Real.exp (-(u + lyapunov))) :=
    measurable_id.max measurable_const
  exact (h.log.neg).sub measurable_const
lemma capLog_eq_min {u x : ℝ} (hx : 0 < x) : capLog u x = min (flog x) u := by
  rcases le_total (Real.exp (-(u + lyapunov))) x with h | h
  · have hle : Real.exp (-(u + lyapunov)) ≤ x := h
    have hlog : -(u + lyapunov) ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at this
    simp only [capLog, flog, max_eq_left hle]
    rw [min_eq_left]
    linarith
  · have hlog : Real.log x ≤ -(u + lyapunov) := by
      have := Real.log_le_log hx h
      rwa [Real.log_exp] at this
    simp only [capLog, flog, max_eq_right h, Real.log_exp]
    rw [min_eq_right]
    · ring
    · linarith
lemma capLog_le_cap (u x : ℝ) : capLog u x ≤ u := by
  have h : Real.exp (-(u + lyapunov)) ≤ max x (Real.exp (-(u + lyapunov))) :=
    le_max_right _ _
  have := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at this
  unfold capLog
  linarith
lemma capLog_le_flog {u x : ℝ} (hx : 0 < x) : capLog u x ≤ flog x := by
  rw [capLog_eq_min hx]; exact min_le_left _ _
lemma neg_lyapunov_le_capLog {u : ℝ} (hu : 0 ≤ u) {x : ℝ} (hx : x ≤ 1) :
    -lyapunov ≤ capLog u x := by
  have hexp : Real.exp (-(u + lyapunov)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := lyapunov_pos'
    linarith
  have hmax : max x (Real.exp (-(u + lyapunov))) ≤ 1 := max_le hx hexp
  have hpos : 0 < max x (Real.exp (-(u + lyapunov))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have := Real.log_nonpos hpos.le hmax
  unfold capLog
  linarith
lemma abs_capLog_le {u : ℝ} (hu : 0 ≤ u) {x : ℝ} (hx : x ≤ 1) :
    |capLog u x| ≤ u + lyapunov := by
  rw [abs_le]
  constructor
  · have := neg_lyapunov_le_capLog hu hx
    linarith
  · have := capLog_le_cap u x
    have := lyapunov_pos'
    linarith
lemma abs_capLog_sub_capLog_le (u : ℝ) (x y : ℝ) :
    |capLog u x - capLog u y| ≤ Real.exp (u + lyapunov) * |x - y| := by
  set t : ℝ := Real.exp (-(u + lyapunov)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hax : t ≤ max x t := le_max_right _ _
  have hay : t ≤ max y t := le_max_right _ _
  have hxpos : 0 < max x t := lt_of_lt_of_le ht0 hax
  have hypos : 0 < max y t := lt_of_lt_of_le ht0 hay
  have hkey : ∀ a b : ℝ, t ≤ a → t ≤ b → b ≤ a →
      Real.log a - Real.log b ≤ (a - b) / t := by
    intro a b hta htb hba
    have hb0 : 0 < b := lt_of_lt_of_le ht0 htb
    have ha0 : 0 < a := lt_of_lt_of_le ht0 hta
    have hdiv : Real.log a - Real.log b = Real.log (a / b) :=
      (Real.log_div (ne_of_gt ha0) (ne_of_gt hb0)).symm
    rw [hdiv]
    have h1 : Real.log (a / b) ≤ a / b - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    have h3 : (a - b) / b ≤ (a - b) / t := by
      gcongr
    linarith
  have hmax : |max x t - max y t| ≤ |x - y| := abs_max_sub_max_le_abs x y t
  have habs : |Real.log (max x t) - Real.log (max y t)| ≤ |max x t - max y t| / t := by
    rcases le_total (max y t) (max x t) with hc | hc
    · rw [abs_of_nonneg (by
        have := Real.log_le_log hypos hc
        linarith), abs_of_nonneg (by linarith)]
      exact hkey _ _ hax hay hc
    · rw [abs_sub_comm, abs_sub_comm (max x t)]
      rw [abs_of_nonneg (by
        have := Real.log_le_log hxpos hc
        linarith), abs_of_nonneg (by linarith)]
      exact hkey _ _ hay hax hc
  have hcap : capLog u x - capLog u y
      = -(Real.log (max x t) - Real.log (max y t)) := by
    unfold capLog
    rw [← ht]
    ring
  rw [hcap, abs_neg]
  have hinv : (1 : ℝ) / t = Real.exp (u + lyapunov) := by
    rw [ht, Real.exp_neg, one_div, inv_inv]
  calc |Real.log (max x t) - Real.log (max y t)|
      ≤ |max x t - max y t| / t := habs
    _ ≤ |x - y| / t := by gcongr
    _ = Real.exp (u + lyapunov) * |x - y| := by
        rw [div_eq_mul_inv, mul_comm, ← one_div, hinv]
lemma capLog_mono_cap {u u' : ℝ} (h : u ≤ u') (x : ℝ) :
    capLog u x ≤ capLog u' x := by
  have hexp : Real.exp (-(u' + lyapunov)) ≤ Real.exp (-(u + lyapunov)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmax : max x (Real.exp (-(u' + lyapunov))) ≤ max x (Real.exp (-(u + lyapunov))) :=
    max_le_max le_rfl hexp
  have hpos : 0 < max x (Real.exp (-(u' + lyapunov))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have := Real.log_le_log hpos hmax
  unfold capLog
  linarith
lemma gaussIter_eq_gaussOrbit (α : ℝ) (j : ℕ) :
    gaussIter α j = Erdos1002.gaussOrbit j α := rfl
lemma gaussOrbit_add (m n : ℕ) (x : ℝ) :
    Erdos1002.gaussOrbit (m + n) x
      = Erdos1002.gaussOrbit m (Erdos1002.gaussOrbit n x) := by
  unfold Erdos1002.gaussOrbit
  rw [Function.iterate_add_apply]
lemma gaussMeasure_absCont : Erdos1002.gaussMeasure ≪ (volume : Measure ℝ) := by
  rw [Erdos1002.gaussMeasure_eq_volume_withDensity]
  exact withDensity_absolutelyContinuous _ _
lemma ae_irrational_volume : ∀ᵐ x : ℝ ∂volume, Irrational x := by
  rw [ae_iff]
  have h : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp [Irrational]
  rw [h]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
lemma ae_gauss_unit_irrational :
    ∀ᵐ x ∂Erdos1002.gaussMeasure, x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x := by
  have h1 : ∀ᵐ x ∂Erdos1002.gaussMeasure, x ∈ Ioc (0 : ℝ) 1 :=
    Erdos1002.gaussMeasure_unit_ae
  have h2 : ∀ᵐ x ∂Erdos1002.gaussMeasure, Irrational x :=
    gaussMeasure_absCont.ae_le ae_irrational_volume
  filter_upwards [h1, h2] with x hx hirr
  refine ⟨⟨hx.1, lt_of_le_of_ne hx.2 ?_⟩, hirr⟩
  intro h1eq
  exact hirr.ne_int 1 (by simpa using h1eq)
lemma volume_le_two_gaussMeasure {E : Set ℝ} (hEM : MeasurableSet E)
    (hEsub : E ⊆ Ioo (0 : ℝ) 1) :
    volume E ≤ 2 * Erdos1002.gaussMeasure E := by
  have hae : ∀ᵐ x ∂(Erdos1002.gaussMeasure.restrict E),
      Erdos1002.lebesgueOverGaussDensity x ≤ 2 := by
    refine (ae_restrict_iff' hEM).mpr (Eventually.of_forall (fun x hx => ?_))
    have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨(hEsub hx).1.le, (hEsub hx).2.le⟩
    have hb := (Erdos1002.lebesgueOverGaussDensityReal_bounds hx1).2
    have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    calc Erdos1002.lebesgueOverGaussDensity x
        = ENNReal.ofReal (Erdos1002.lebesgueOverGaussDensityReal x) := rfl
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 := by simp
  have h1 : volume E = (volume.restrict (Ioc (0 : ℝ) 1)) E := by
    rw [Measure.restrict_apply hEM,
      inter_eq_self_of_subset_left (hEsub.trans Ioo_subset_Ioc_self)]
  rw [h1, ← Erdos1002.gaussMeasure_withDensity_lebesgueOverGaussDensity,
    withDensity_apply _ hEM]
  calc ∫⁻ x in E, Erdos1002.lebesgueOverGaussDensity x ∂Erdos1002.gaussMeasure
      ≤ ∫⁻ _ in E, 2 ∂Erdos1002.gaussMeasure := lintegral_mono_ae hae
    _ = 2 * Erdos1002.gaussMeasure E := setLIntegral_const _ _
lemma integral_comp_gaussOrbit (q : ℕ) (φ : ℝ → ℝ)
    (hφ : AEStronglyMeasurable φ Erdos1002.gaussMeasure) :
    ∫ x, φ (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure
      = ∫ x, φ x ∂Erdos1002.gaussMeasure := by
  have hmap : Measure.map (Erdos1002.gaussOrbit q) Erdos1002.gaussMeasure
      = Erdos1002.gaussMeasure := Erdos1002.map_gaussMap_iterate_gaussMeasure q
  calc ∫ x, φ (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure
      = ∫ y, φ y ∂(Measure.map (Erdos1002.gaussOrbit q) Erdos1002.gaussMeasure) := by
        rw [integral_map (Erdos1002.measurable_gaussOrbit q).aemeasurable
          (by rwa [hmap])]
    _ = ∫ x, φ x ∂Erdos1002.gaussMeasure := by rw [hmap]
end LargeDeviation
end
section
open Set MeasureTheory
namespace LargeDeviation
private lemma integrableOn_neg_log_unit :
    IntegrableOn (fun x : ℝ => -Real.log x) (Ioc (0 : ℝ) 1) volume := by
  have h : IntegrableOn Real.log (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  exact h.neg
private lemma integrableOn_neg_log_mul_pow (n : ℕ) :
    IntegrableOn (fun x : ℝ => (-Real.log x) * x ^ n) (Ioc (0 : ℝ) 1) volume := by
  apply Integrable.mono' integrableOn_neg_log_unit
    ((by fun_prop : Measurable fun x : ℝ => (-Real.log x) * x ^ n).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  have hp0 : 0 ≤ x ^ n := pow_nonneg hx.1.le n
  have hp1 : x ^ n ≤ 1 := pow_le_one₀ hx.1.le hx.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl, abs_of_nonneg hp0]
  nlinarith
private lemma gaussMeasure_le_smul_L :
    Erdos1002.gaussMeasure
      ≤ ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [Erdos1002.gaussMeasure_eq_volume_withDensity,
    show Erdos1002.gaussDensity
        = (Ioc (0 : ℝ) 1).indicator Erdos1002.gaussDensityCore from rfl,
    withDensity_indicator measurableSet_Ioc]
  calc (volume.restrict (Ioc (0 : ℝ) 1)).withDensity Erdos1002.gaussDensityCore
      ≤ (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
          (fun _ => ENNReal.ofReal (3 / 2)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        show Erdos1002.gaussDensityCore x ≤ ENNReal.ofReal (3 / 2)
        rw [show Erdos1002.gaussDensityCore x
            = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) from rfl]
        apply ENNReal.ofReal_le_ofReal
        have hl := Real.log_two_gt_d9
        have hd : (2 : ℝ) / 3 ≤ Real.log 2 * (1 + x) := by nlinarith [hx.1, hx.2]
        calc 1 / (Real.log 2 * (1 + x)) ≤ 1 / ((2 : ℝ) / 3) :=
              one_div_le_one_div_of_le (by norm_num) hd
          _ = 3 / 2 := by norm_num
    _ = ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1) :=
        withDensity_const _
private lemma integrable_gauss_L {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc (0 : ℝ) 1) volume) :
    Integrable f Erdos1002.gaussMeasure :=
  Integrable.of_measure_le_smul ENNReal.ofReal_ne_top gaussMeasure_le_smul_L hf
theorem integrable_neg_log_gauss :
    Integrable (fun x => -Real.log x) Erdos1002.gaussMeasure :=
  integrable_gauss_L integrableOn_neg_log_unit
private lemma moment_integral (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (-Real.log x) * x ^ n = 1 / ((n : ℝ) + 1) ^ 2 := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun y : ℝ => y ^ (n + 1) * (-Real.log y) / ((n : ℝ) + 1)
        + y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      ((-Real.log x) * x ^ n) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1 : HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
      have h := hasDerivAt_pow (n + 1) x
      push_cast at h
      simpa using h
    have h2 : HasDerivAt (fun y : ℝ => -Real.log y) (-x⁻¹) x :=
      (Real.hasDerivAt_log hx0).neg
    have h5 := ((h1.mul h2).div_const ((n : ℝ) + 1)).add
      (h1.div_const (((n : ℝ) + 1) ^ 2))
    convert! h5 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun y : ℝ => (-Real.log y) * y ^ n) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_neg_log_mul_pow n
  have ht0 : Filter.Tendsto
      (fun y : ℝ => y ^ (n + 1) * (-Real.log y) / ((n : ℝ) + 1)
        + y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hpow : Filter.Tendsto (fun y : ℝ => Real.log y * y ^ (n + 1))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hrp := tendsto_log_mul_rpow_nhdsGT_zero
        (r := (n : ℝ) + 1) (by positivity)
      apply hrp.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hterm1 : Filter.Tendsto
        (fun y : ℝ => y ^ (n + 1) * (-Real.log y) / ((n : ℝ) + 1))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h := (hpow.neg).div_const ((n : ℝ) + 1)
      simp only [neg_zero, zero_div] at h
      exact h.congr fun y => by ring
    have hterm2 : Filter.Tendsto
        (fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
        fun_prop
      have h := hc.tendsto 0
      have h0 : (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 = 0 := by
        rw [zero_pow (Nat.succ_ne_zero n), zero_div]
      rw [h0] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    simpa using hterm1.add hterm2
  have ht1 : Filter.Tendsto
      (fun y : ℝ => y ^ (n + 1) * (-Real.log y) / ((n : ℝ) + 1)
        + y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (nhdsWithin 1 (Iio 1)) (nhds (1 / ((n : ℝ) + 1) ^ 2)) := by
    have hpow : ContinuousAt (fun y : ℝ => y ^ (n + 1)) 1 :=
      (continuous_pow (n + 1)).continuousAt
    have hlog : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hc : ContinuousAt
        (fun y : ℝ => y ^ (n + 1) * (-Real.log y) / ((n : ℝ) + 1)
          + y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) 1 :=
      ((hpow.mul hlog.neg).div_const _).add (hpow.div_const _)
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [Real.log_one] using hc.tendsto
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hderiv hint ht0 ht1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    key, sub_zero]
private lemma inv_sq_diff_nonneg (k : ℕ) :
    0 ≤ 1 / (2 * (k : ℝ) + 1) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by positivity
  have h3 : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
  have := one_div_le_one_div_of_le h1 h3
  linarith
private lemma hasSum_inv_sq_diff :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2)
      (Real.pi ^ 2 / 12) := by
  have h6 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two
  have hg : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 24) := by
    have h := h6.mul_left (1 / 4)
    have hfun : (fun k : ℕ => (1 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2))
        = fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := by
      funext k; push_cast; ring
    have hval : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
    rw [hfun, hval] at h
    exact h
  have hodd_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    have hi : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b hab => by
      dsimp only at hab
      omega
    exact h6.summable.comp_injective hi
  obtain ⟨T, hT⟩ := hodd_sum
  have hcomb : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 24 + T) :=
    HasSum.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hg hT
  have hTval : T = Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 := by
    have := h6.unique hcomb
    linarith
  have he2 : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 24) := by
    have h := (hasSum_nat_add_iff'
      (f := fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) 1).mpr hg
    simpa using h
  have hodd : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24) := hTval ▸ hT
  have hdiff := hodd.sub he2
  have hfun : (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
        - (1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ) ^ 2)
      = fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2 := by
    funext k; push_cast; ring
  have hval : Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 - Real.pi ^ 2 / 24
      = Real.pi ^ 2 / 12 := by ring
  rw [hfun, hval] at hdiff
  exact hdiff
private lemma hasSum_pointwise {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => (-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1))
      ((-Real.log x) / (1 + x)) := by
  have hsq0 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have hsq1 : x ^ 2 < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hsq0 hsq1).mul_left ((-Real.log x) * (1 - x))
  have hfun : (fun k : ℕ => ((-Real.log x) * (1 - x)) * (x ^ 2) ^ k)
      = fun k : ℕ => (-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1) := by
    funext k
    rw [← pow_mul]
    ring
  have hne1 : (1 : ℝ) - x ≠ 0 := ne_of_gt (by linarith)
  have hne2 : (1 : ℝ) + x ≠ 0 := ne_of_gt (by linarith)
  have hval : ((-Real.log x) * (1 - x)) * ((1 : ℝ) - x ^ 2)⁻¹
      = (-Real.log x) / (1 + x) := by
    rw [show (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) by ring]
    field_simp
  rw [hfun, hval] at h
  exact h
private lemma lintegral_neg_log_gauss :
    ∫⁻ x, ENNReal.ofReal (-Real.log x) ∂Erdos1002.gaussMeasure
      = ENNReal.ofReal lyapunov := by
  have hmg : Measurable fun x : ℝ => ENNReal.ofReal (-Real.log x) :=
    Real.measurable_log.neg.ennreal_ofReal
  rw [Erdos1002.gaussMeasure_eq_volume_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume Erdos1002.measurable_gaussDensity hmg]
  have hind : (Erdos1002.gaussDensity * fun x => ENNReal.ofReal (-Real.log x))
      = (Ioc (0 : ℝ) 1).indicator
          (fun x => Erdos1002.gaussDensityCore x * ENNReal.ofReal (-Real.log x)) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · simp only [Pi.mul_apply, Erdos1002.gaussDensity, Set.indicator_of_mem hx]
    · simp only [Pi.mul_apply, Erdos1002.gaussDensity, Set.indicator_of_notMem hx,
        zero_mul]
  rw [hind, lintegral_indicator measurableSet_Ioc,
    setLIntegral_congr ((Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm)]
  have hpt : EqOn
      (fun x => Erdos1002.gaussDensityCore x * ENNReal.ofReal (-Real.log x))
      (fun x => ENNReal.ofReal (1 / Real.log 2) * ∑' k : ℕ,
        ENNReal.ofReal ((-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1)))
      (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1x : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have hl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    have hden : (0 : ℝ) ≤ 1 / (Real.log 2 * (1 + x)) :=
      div_nonneg zero_le_one (by positivity)
    have hs := hasSum_pointwise hx.1 hx.2
    have hnn : ∀ k : ℕ,
        0 ≤ (-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1) := by
      intro k
      have hp : x ^ (2 * k + 1) ≤ x ^ (2 * k) :=
        pow_le_pow_of_le_one hx.1.le hx.2.le (Nat.le_succ (2 * k))
      nlinarith [mul_nonneg hl (sub_nonneg.mpr hp)]
    calc Erdos1002.gaussDensityCore x * ENNReal.ofReal (-Real.log x)
        = ENNReal.ofReal (1 / (Real.log 2 * (1 + x)) * (-Real.log x)) := by
          rw [show Erdos1002.gaussDensityCore x
              = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) from rfl,
            ← ENNReal.ofReal_mul hden]
      _ = ENNReal.ofReal (1 / Real.log 2 * ((-Real.log x) / (1 + x))) := by
          congr 1
          field_simp
      _ = ENNReal.ofReal (1 / Real.log 2) * ENNReal.ofReal ((-Real.log x) / (1 + x)) :=
          ENNReal.ofReal_mul (div_nonneg zero_le_one hlog2.le)
      _ = ENNReal.ofReal (1 / Real.log 2) * ∑' k : ℕ,
            ENNReal.ofReal ((-Real.log x) * x ^ (2 * k)
              - (-Real.log x) * x ^ (2 * k + 1)) := by
          rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (fun k : ℕ =>
      ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal
        ((-Real.log x) * x ^ (2 * k)
          - (-Real.log x) * x ^ (2 * k + 1)))).aemeasurable)]
  have hterm : ∀ k : ℕ,
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal
          ((-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1))
        = ENNReal.ofReal (1 / (2 * (k : ℝ) + 1) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) := by
    intro k
    have hint1 : IntegrableOn (fun x : ℝ => (-Real.log x) * x ^ (2 * k))
        (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_neg_log_mul_pow (2 * k)).mono_set Ioo_subset_Ioc_self
    have hint2 : IntegrableOn (fun x : ℝ => (-Real.log x) * x ^ (2 * k + 1))
        (Ioo (0 : ℝ) 1) volume :=
      (integrableOn_neg_log_mul_pow (2 * k + 1)).mono_set Ioo_subset_Ioc_self
    have hnn' : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x => (-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
      have hp : x ^ (2 * k + 1) ≤ x ^ (2 * k) :=
        pow_le_pow_of_le_one hx.1.le hx.2.le (Nat.le_succ (2 * k))
      simp only [Pi.zero_apply]
      nlinarith [mul_nonneg hl (sub_nonneg.mpr hp)]
    have hintd : IntegrableOn
        (fun x : ℝ => (-Real.log x) * x ^ (2 * k) - (-Real.log x) * x ^ (2 * k + 1))
        (Ioo (0 : ℝ) 1) volume := hint1.sub hint2
    rw [← ofReal_integral_eq_lintegral_ofReal hintd hnn']
    congr 1
    rw [integral_sub hint1 hint2, moment_integral (2 * k), moment_integral (2 * k + 1)]
    push_cast
    ring
  rw [tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg inv_sq_diff_nonneg hasSum_inv_sq_diff.summable,
    hasSum_inv_sq_diff.tsum_eq,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (Real.log_pos (by norm_num)).le)]
  congr 1
  rw [lyapunov]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
theorem integral_neg_log_gauss :
    ∫ x, -Real.log x ∂Erdos1002.gaussMeasure = lyapunov := by
  have hnn : 0 ≤ᵐ[Erdos1002.gaussMeasure] fun x => -Real.log x := by
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
      Real.measurable_log.neg.aestronglyMeasurable,
    lintegral_neg_log_gauss, ENNReal.toReal_ofReal lyapunov_pos'.le]
private lemma integrable_flog_gauss : Integrable flog Erdos1002.gaussMeasure := by
  have h : Integrable (fun x : ℝ => -Real.log x - lyapunov) Erdos1002.gaussMeasure :=
    integrable_neg_log_gauss.sub (integrable_const _)
  exact h
theorem integral_flog_gauss :
    ∫ x, flog x ∂Erdos1002.gaussMeasure = 0 := by
  have h : ∫ x, flog x ∂Erdos1002.gaussMeasure
      = ∫ x, (-Real.log x - lyapunov) ∂Erdos1002.gaussMeasure := rfl
  rw [h, integral_sub integrable_neg_log_gauss (integrable_const _),
    integral_neg_log_gauss, integral_const]
  simp
theorem integrable_capLog_gauss (u : ℝ) :
    Integrable (capLog u) Erdos1002.gaussMeasure := by
  apply Integrable.mono' (integrable_flog_gauss.abs.add (integrable_const |u|))
    ((measurable_capLog u).aestronglyMeasurable)
  filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
  rw [Real.norm_eq_abs, capLog_eq_min hx.1]
  simp only [Pi.add_apply]
  rcases min_choice (flog x) u with h | h <;> rw [h]
  · linarith [abs_nonneg u]
  · linarith [abs_nonneg (flog x), le_abs_self u]
theorem integral_excess_le (u : ℝ) (hu : 0 ≤ u) :
    ∫ x, (flog x - capLog u x) ∂Erdos1002.gaussMeasure ≤ Real.exp (-u / 2) := by
  have hlyap := lyapunov_pos'
  set ε := Real.exp (-(u + lyapunov)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := by
    rw [hε, Real.exp_lt_one_iff]
    linarith
  have hlogε : Real.log ε = -(u + lyapunov) := by rw [hε, Real.log_exp]
  have hsub : Ioo (0 : ℝ) ε ⊆ Ioc (0 : ℝ) 1 :=
    fun x hx => ⟨hx.1, le_of_lt (lt_trans hx.2 hε1)⟩
  have hgb : ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖(Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y) x‖
        ≤ (u + lyapunov) + (-Real.log x) := by
    intro x hx
    have hlx : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    by_cases hmem : x ∈ Ioo (0 : ℝ) ε
    · rw [Set.indicator_of_mem hmem]
      have hlt : Real.log x < -(u + lyapunov) := by
        rw [← hlogε]
        exact Real.log_lt_log hmem.1 hmem.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      linarith
  have hgOn : IntegrableOn
      ((Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y))
      (Ioc (0 : ℝ) 1) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => u + lyapunov) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegrable_const
    apply Integrable.mono' (hconst.add integrableOn_neg_log_unit)
      (((measurable_const.sub Real.measurable_log).indicator
        measurableSet_Ioo).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hgb x hx
  have hgγ : Integrable
      ((Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y))
      Erdos1002.gaussMeasure := integrable_gauss_L hgOn
  have hnn : ∀ x : ℝ,
      0 ≤ (Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y) x := by
    intro x
    apply Set.indicator_nonneg
    intro y hy
    have hlt : Real.log y < -(u + lyapunov) := by
      rw [← hlogε]
      exact Real.log_lt_log hy.1 hy.2
    linarith
  have h1 : ∫ x, (flog x - capLog u x) ∂Erdos1002.gaussMeasure
      ≤ ∫ x, (Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y) x
          ∂Erdos1002.gaussMeasure := by
    have hfc : Integrable (fun x => flog x - capLog u x) Erdos1002.gaussMeasure :=
      integrable_flog_gauss.sub (integrable_capLog_gauss u)
    apply integral_mono_ae hfc hgγ
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
    rw [capLog_eq_min hx.1]
    rcases lt_or_ge x ε with hxe | hxe
    · have hmem : x ∈ Ioo (0 : ℝ) ε := ⟨hx.1, hxe⟩
      rw [Set.indicator_of_mem hmem]
      have hlt : Real.log x < -(u + lyapunov) := by
        rw [← hlogε]
        exact Real.log_lt_log hx.1 hxe
      have hfl : u ≤ flog x := by
        simp only [flog]
        linarith
      rw [min_eq_right hfl]
      simp only [flog]
      linarith
    · have hge : -(u + lyapunov) ≤ Real.log x := by
        rw [← hlogε]
        exact Real.log_le_log hε0 hxe
      have hfl : flog x ≤ u := by
        simp only [flog]
        linarith
      have hmem : x ∉ Ioo (0 : ℝ) ε := fun hmem => absurd hmem.2 (not_lt.mpr hxe)
      rw [min_eq_left hfl, sub_self, Set.indicator_of_notMem hmem]
  have h2 : ∫ x, (Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y) x
        ∂Erdos1002.gaussMeasure
      ≤ ∫ x, (Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y) x
          ∂(ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1)) :=
    integral_mono_measure gaussMeasure_le_smul_L (Filter.Eventually.of_forall hnn)
      (hgOn.smul_measure ENNReal.ofReal_ne_top)
  have h3 : ∫ x, (Ioo (0 : ℝ) ε).indicator (fun y => -(u + lyapunov) - Real.log y) x
        ∂(ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1)) = 3 / 2 * ε := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
      smul_eq_mul, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε0.le,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_const, integral_log, hlogε]
    simp only [smul_eq_mul]
    ring
  have h4 : (3 : ℝ) / 2 * ε ≤ Real.exp (-u / 2) := by
    have e1 : ε = Real.exp (-u) * Real.exp (-lyapunov) := by
      rw [hε, ← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-lyapunov) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith [one_lt_lyapunov])
    have e3 : Real.exp (-1) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      have ha : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hi : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
      have hmul : Real.exp 1 * (Real.exp 1)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.exp_pos 1).ne'
      nlinarith
    have e4 : Real.exp (-u) ≤ Real.exp (-u / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have e5 : (0 : ℝ) < Real.exp (-u) := Real.exp_pos _
    have e6 : Real.exp (-u) * Real.exp (-lyapunov) ≤ Real.exp (-u) * (2 / 3) :=
      mul_le_mul_of_nonneg_left (e2.trans e3) e5.le
    calc (3 : ℝ) / 2 * ε = 3 / 2 * (Real.exp (-u) * Real.exp (-lyapunov)) := by
          rw [e1]
      _ ≤ 3 / 2 * (Real.exp (-u) * (2 / 3)) := by linarith
      _ = Real.exp (-u) := by ring
      _ ≤ Real.exp (-u / 2) := e4
  linarith
theorem integral_capLog_nonpos (u : ℝ) (hu : 0 ≤ u) :
    ∫ x, capLog u x ∂Erdos1002.gaussMeasure ≤ 0 := by
  have hae : capLog u ≤ᵐ[Erdos1002.gaussMeasure] flog := by
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
    exact capLog_le_flog hx.1
  have h := integral_mono_ae (integrable_capLog_gauss u) integrable_flog_gauss hae
  rwa [integral_flog_gauss] at h
theorem neg_exp_le_integral_capLog (u : ℝ) (hu : 0 ≤ u) :
    -Real.exp (-u / 2) ≤ ∫ x, capLog u x ∂Erdos1002.gaussMeasure := by
  have h8 := integral_excess_le u hu
  rw [integral_sub integrable_flog_gauss (integrable_capLog_gauss u),
    integral_flog_gauss] at h8
  linarith
private lemma sum_half_pow_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 - (1 / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
    linarith
private lemma layer_pointwise (τ : ℕ → ℝ) (hmono : ∀ j, τ (j + 1) ≤ τ j)
    {v : ℝ} (hv : v ≤ τ 0) (n : ℕ) :
    v ≤ τ n + ∑ j ∈ Finset.range n,
      (τ j - τ (j + 1)) * (if τ (j + 1) < v then (1 : ℝ) else 0) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hnn : (0 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (τ j - τ (j + 1)) * (if τ (j + 1) < v then (1 : ℝ) else 0) := by
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hj : τ (j + 1) < v
      · rw [if_pos hj]
        have := hmono j
        linarith
      · rw [if_neg hj]
        simp
    by_cases hc : τ (n + 1) < v
    · rw [if_pos hc]
      linarith
    · rw [if_neg hc]
      push_neg at hc
      linarith
private lemma excess_sum_le {r J : ℕ} (hr : r ≤ 2 ^ (J + 1)) {w B : ℝ}
    (hB : 0 < B) (hw : 0 ≤ w) (e : ℕ → ℝ)
    (hcount : ∀ j < J + 2,
      ((Finset.range r).filter (fun i => w / (2 ^ j * B) < e i)).card < 2 ^ j) :
    ∑ i ∈ Finset.range r, e i ≤ ((J : ℝ) + 2) * (w / B) := by
  have hτdiff : ∀ j : ℕ,
      w / (2 ^ j * B) - w / (2 ^ (j + 1) * B) = w / (2 ^ (j + 1) * B) := by
    intro j
    have h1 : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    have h2 : B ≠ 0 := ne_of_gt hB
    field_simp
    ring
  have hτnn : ∀ j : ℕ, 0 ≤ w / (2 ^ j * B) := fun j => div_nonneg hw (by positivity)
  have hτmono : ∀ j : ℕ, w / (2 ^ (j + 1) * B) ≤ w / (2 ^ j * B) := by
    intro j
    have h1 := hτdiff j
    have h2 := hτnn (j + 1)
    linarith
  have h0 : ∀ i ∈ Finset.range r, e i ≤ w / (2 ^ 0 * B) := by
    intro i hi
    by_contra hlt
    push_neg at hlt
    have hmem : i ∈ (Finset.range r).filter (fun i => w / (2 ^ 0 * B) < e i) :=
      Finset.mem_filter.mpr ⟨hi, hlt⟩
    have hc := hcount 0 (by omega)
    rw [Nat.pow_zero] at hc
    rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hc)] at hmem
    simp at hmem
  have hpoint : ∀ i ∈ Finset.range r,
      e i ≤ w / (2 ^ (J + 1) * B) + ∑ j ∈ Finset.range (J + 1),
        (w / (2 ^ j * B) - w / (2 ^ (j + 1) * B)) *
          (if w / (2 ^ (j + 1) * B) < e i then (1 : ℝ) else 0) :=
    fun i hi => layer_pointwise (fun j => w / (2 ^ j * B)) hτmono (h0 i hi) (J + 1)
  have hstep1 : (r : ℝ) * (w / (2 ^ (J + 1) * B)) ≤ w / B := by
    have hrle : (r : ℝ) ≤ (2 : ℝ) ^ (J + 1) := by exact_mod_cast hr
    calc (r : ℝ) * (w / (2 ^ (J + 1) * B))
        ≤ (2 : ℝ) ^ (J + 1) * (w / (2 ^ (J + 1) * B)) :=
          mul_le_mul_of_nonneg_right hrle (hτnn (J + 1))
      _ = w / B := by
          have h1 : ((2 : ℝ) ^ (J + 1)) ≠ 0 := by positivity
          have h2 : B ≠ 0 := ne_of_gt hB
          field_simp
  have hstep2 : ∀ j ∈ Finset.range (J + 1),
      (w / (2 ^ j * B) - w / (2 ^ (j + 1) * B)) *
        (((Finset.range r).filter (fun i => w / (2 ^ (j + 1) * B) < e i)).card : ℝ)
      ≤ w / B := by
    intro j hj
    rw [hτdiff j]
    have hcard : (((Finset.range r).filter
        (fun i => w / (2 ^ (j + 1) * B) < e i)).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      have h1 := (hcount (j + 1) (by rw [Finset.mem_range] at hj; omega)).le
      have h2 := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at h2
      exact h2
    calc w / (2 ^ (j + 1) * B) * (((Finset.range r).filter
          (fun i => w / (2 ^ (j + 1) * B) < e i)).card : ℝ)
        ≤ w / (2 ^ (j + 1) * B) * (2 : ℝ) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left hcard (hτnn (j + 1))
      _ = w / B := by
          have h1 : ((2 : ℝ) ^ (j + 1)) ≠ 0 := by positivity
          have h2 : B ≠ 0 := ne_of_gt hB
          field_simp
  calc ∑ i ∈ Finset.range r, e i
      ≤ ∑ i ∈ Finset.range r, (w / (2 ^ (J + 1) * B) + ∑ j ∈ Finset.range (J + 1),
          (w / (2 ^ j * B) - w / (2 ^ (j + 1) * B)) *
            (if w / (2 ^ (j + 1) * B) < e i then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpoint
    _ = (r : ℝ) * (w / (2 ^ (J + 1) * B)) + ∑ j ∈ Finset.range (J + 1),
          (w / (2 ^ j * B) - w / (2 ^ (j + 1) * B)) *
            (((Finset.range r).filter
              (fun i => w / (2 ^ (j + 1) * B) < e i)).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ w / B + ∑ j ∈ Finset.range (J + 1), w / B :=
        add_le_add hstep1 (Finset.sum_le_sum hstep2)
    _ = ((J : ℝ) + 2) * (w / B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
lemma exp_le_digit_of_flog {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) {i : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : t < flog (gaussIter α i)) :
    Real.exp t ≤ (digit α i : ℝ) := by
  have hx : gaussIter α i ∈ Ioo (0 : ℝ) 1 := gaussIter_mem_Ioo hα hirr i
  have hx1 : gaussIter α (i + 1) ∈ Ioo (0 : ℝ) 1 := gaussIter_mem_Ioo hα hirr (i + 1)
  have hlog : Real.log (gaussIter α i) < -(t + lyapunov) := by
    simp only [flog] at h
    linarith
  have hxlt : gaussIter α i < Real.exp (-(t + lyapunov)) := by
    have h1 : Real.exp (Real.log (gaussIter α i)) < Real.exp (-(t + lyapunov)) :=
      Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log hx.1] at h1
  have hinv : Real.exp (t + lyapunov) < (gaussIter α i)⁻¹ := by
    rw [lt_inv_comm₀ (Real.exp_pos _) hx.1]
    rwa [← Real.exp_neg]
  have hdig : (gaussIter α i)⁻¹ = (digit α i : ℝ) + gaussIter α (i + 1) :=
    inv_gaussIter_eq hα hirr i
  have hexpt : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hexpl : 2 < Real.exp lyapunov := by
    have h1 := Real.add_one_le_exp lyapunov
    have h2 := one_lt_lyapunov
    linarith
  have hsplit : Real.exp (t + lyapunov) = Real.exp t * Real.exp lyapunov :=
    Real.exp_add t lyapunov
  have hmul : Real.exp t * 2 < Real.exp t * Real.exp lyapunov :=
    mul_lt_mul_of_pos_left hexpl (Real.exp_pos t)
  linarith [hx1.2]
theorem excess_tail :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ r : ℕ, 1 ≤ r → ∀ u w : ℝ,
      Real.log (C₀ * (r + 1 : ℕ)) ≤ u → 0 < w →
      (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α ∧
          w < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}).toReal
        ≤ 3 * Real.exp (-w / (8 * (Real.log (r + 1 : ℕ) + 2))) := by
  obtain ⟨C, hCpos, hprod⟩ := digit_tail_product
  refine ⟨2 * max C 1, by linarith [le_max_right C 1], ?_⟩
  intro r hr u w hu hw
  have hmax1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hC1 : C ≤ max C 1 := le_max_left _ _
  have hRpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  have hR2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hr
  have hX1 : (1 : ℝ) < 2 * max C 1 * ((r + 1 : ℕ) : ℝ) := by
    have h4 : 2 * max C 1 * 2 ≤ 2 * max C 1 * ((r + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hR2 (by linarith)
    linarith
  have hXpos : (0 : ℝ) < 2 * max C 1 * ((r + 1 : ℕ) : ℝ) := lt_trans one_pos hX1
  have hupos : (0 : ℝ) < u := lt_of_lt_of_le (Real.log_pos hX1) hu
  set J := Nat.log 2 r with hJdef
  set B : ℝ := 2 * ((J : ℝ) + 2) with hBdef
  have hBpos : (0 : ℝ) < B := by rw [hBdef]; positivity
  have hτpos : ∀ j : ℕ, 0 < w / (2 ^ j * B) :=
    fun j => div_pos hw (mul_pos (pow_pos two_pos j) hBpos)
  have hrJ : r ≤ 2 ^ (J + 1) := (Nat.lt_pow_succ_log_self (by norm_num) r).le
  have hexpu : Real.exp (-u) ≤ (2 * max C 1 * ((r + 1 : ℕ) : ℝ))⁻¹ := by
    have h1 : Real.exp (-u)
        ≤ Real.exp (Real.log ((2 * max C 1 * ((r + 1 : ℕ) : ℝ))⁻¹)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_inv]
      exact neg_le_neg hu
    rwa [Real.exp_log (inv_pos.mpr hXpos)] at h1
  have hhalf : ((r + 1 : ℕ) : ℝ) * C * Real.exp (-u) ≤ 1 / 2 := by
    have hnn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * C := mul_nonneg hRpos.le hCpos.le
    calc ((r + 1 : ℕ) : ℝ) * C * Real.exp (-u)
        ≤ ((r + 1 : ℕ) : ℝ) * C * (2 * max C 1 * ((r + 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hexpu hnn
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hXpos]
          nlinarith [mul_nonneg (sub_nonneg.mpr hC1) hRpos.le]
  set E : ℕ → Set ℝ := fun j => {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α ∧
    2 ^ j ≤ ((Finset.range r).filter
      (fun i => w / (2 ^ j * B) < max (flog (gaussIter α i) - u) 0)).card} with hEdef
  set F : ℕ → Finset ℕ → Set ℝ := fun j S => {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
    ∀ i ∈ S, Real.exp (u + w / (2 ^ j * B)) ≤ (digit α i : ℝ)} with hFdef
  have hsub1 : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α ∧
      w < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}
      ⊆ ⋃ j ∈ Finset.range (J + 2), E j := by
    intro α hα
    obtain ⟨h1, h2, h3⟩ := hα
    by_contra hnot
    rw [Set.mem_iUnion₂] at hnot
    push_neg at hnot
    have hcount : ∀ j < J + 2, ((Finset.range r).filter
        (fun i => w / (2 ^ j * B) < max (flog (gaussIter α i) - u) 0)).card < 2 ^ j := by
      intro j hj
      by_contra hge
      push_neg at hge
      exact hnot j (Finset.mem_range.mpr hj) ⟨h1, h2, hge⟩
    have hle : ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0
        ≤ ((J : ℝ) + 2) * (w / B) :=
      excess_sum_le hrJ hBpos hw.le _ hcount
    have hJ2 : ((J : ℝ) + 2) ≠ 0 := by positivity
    have hhalfw : ((J : ℝ) + 2) * (w / B) = w / 2 := by
      rw [hBdef]
      field_simp
    linarith
  have hsub2 : ∀ j : ℕ,
      E j ⊆ ⋃ S ∈ Finset.powersetCard (2 ^ j) (Finset.range r), F j S := by
    intro j α hα
    obtain ⟨h1, h2, hcard⟩ := hα
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    have hSsub' : S ⊆ Finset.range r := hSsub.trans (Finset.filter_subset _ _)
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub', hScard⟩, h1, ?_⟩
    intro i hi
    have hfilt := Finset.mem_filter.mp (hSsub hi)
    have hτlt : w / (2 ^ j * B) < flog (gaussIter α i) - u := by
      rcases lt_max_iff.mp hfilt.2 with hcase | hcase
      · exact hcase
      · exact absurd hcase (not_lt.mpr (hτpos j).le)
    exact exp_le_digit_of_flog h1 h2 (by linarith [hτpos j, hupos]) (by linarith)
  have hFbound : ∀ j : ℕ, ∀ S ∈ Finset.powersetCard (2 ^ j) (Finset.range r),
      volume (F j S) ≤ ENNReal.ofReal
        ((C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j) := by
    intro j S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSsub, hScard⟩ := hS
    set js : Fin (2 ^ j) → ℕ := fun i => ((S.orderIsoOfFin hScard i : ℕ)) with hjs
    set A : Fin (2 ^ j) → ℝ := fun _ => Real.exp (u + w / (2 ^ j * B)) with hA
    have hinj : Function.Injective js := fun a b hab =>
      (S.orderIsoOfFin hScard).injective (Subtype.ext hab)
    have hA1 : ∀ i, 1 ≤ A i :=
      fun i => Real.one_le_exp (by linarith [hτpos j, hupos])
    have hbig := hprod (2 ^ j) js A hinj hA1
    have hPfin : volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i, A i ≤ (digit α (js i) : ℝ)} ≠ ⊤ := by
      apply ne_top_of_le_ne_top ENNReal.one_ne_top
      refine le_trans (measure_mono fun α hα => hα.1) ?_
      rw [Real.volume_Ioo]
      simp
    have hsub : F j S ⊆ {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i, A i ≤ (digit α (js i) : ℝ)} := by
      intro α hα
      exact ⟨hα.1, fun i => hα.2 _ ((S.orderIsoOfFin hScard i).2)⟩
    calc volume (F j S)
        ≤ volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
            ∀ i, A i ≤ (digit α (js i) : ℝ)} := measure_mono hsub
      _ = ENNReal.ofReal ((volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
            ∀ i, A i ≤ (digit α (js i) : ℝ)}).toReal) :=
          (ENNReal.ofReal_toReal hPfin).symm
      _ ≤ ENNReal.ofReal ((C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j) := by
          apply ENNReal.ofReal_le_ofReal
          refine le_trans hbig ?_
          have hAprod : ∏ i : Fin (2 ^ j), (A i)⁻¹
              = ((Real.exp (u + w / (2 ^ j * B)))⁻¹) ^ 2 ^ j := by
            simp only [hA]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hAprod, ← Real.exp_neg, ← mul_pow]
  have hperj : ∀ j : ℕ,
      ((r.choose (2 ^ j) : ℕ) : ℝ) * (C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j
        ≤ (1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B) := by
    intro j
    have hfact : (1 : ℝ) ≤ ((2 ^ j).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hchoose : ((r.choose (2 ^ j) : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 ^ j := by
      calc ((r.choose (2 ^ j) : ℕ) : ℝ)
          ≤ (r : ℝ) ^ 2 ^ j / ((2 ^ j).factorial : ℝ) :=
            Nat.choose_le_pow_div (2 ^ j) r
        _ ≤ (r : ℝ) ^ 2 ^ j := div_le_self (by positivity) hfact
        _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 ^ j := by
            apply pow_le_pow_left₀ (Nat.cast_nonneg r)
            push_cast
            linarith
    have hsplit : (C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j
        = (C * Real.exp (-u)) ^ 2 ^ j * Real.exp (-(w / (2 ^ j * B))) ^ 2 ^ j := by
      rw [show -(u + w / (2 ^ j * B)) = -u + -(w / (2 ^ j * B)) by ring, Real.exp_add,
        ← mul_assoc, mul_pow]
    have hτpow : Real.exp (-(w / (2 ^ j * B))) ^ 2 ^ j = Real.exp (-w / B) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have h2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
      rw [h2]
      have h1 : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have h2' : B ≠ 0 := ne_of_gt hBpos
      field_simp
    have hbase : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * C * Real.exp (-u) :=
      mul_nonneg (mul_nonneg hRpos.le hCpos.le) (Real.exp_pos _).le
    have hj1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    calc ((r.choose (2 ^ j) : ℕ) : ℝ) * (C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j
        = ((r.choose (2 ^ j) : ℕ) : ℝ) *
            ((C * Real.exp (-u)) ^ 2 ^ j * Real.exp (-w / B)) := by
          rw [hsplit, hτpow]
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 ^ j *
            ((C * Real.exp (-u)) ^ 2 ^ j * Real.exp (-w / B)) := by
          apply mul_le_mul_of_nonneg_right hchoose
          exact mul_nonneg
            (pow_nonneg (mul_nonneg hCpos.le (Real.exp_pos _).le) _) (Real.exp_pos _).le
      _ = (((r + 1 : ℕ) : ℝ) * C * Real.exp (-u)) ^ 2 ^ j * Real.exp (-w / B) := by
          ring
      _ ≤ (1 / 2 : ℝ) ^ 2 ^ j * Real.exp (-w / B) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase hhalf _) (Real.exp_pos _).le
      _ ≤ (1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1) (Real.exp_pos _).le
  have hEj : ∀ j : ℕ, volume (E j) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B)) := by
    intro j
    calc volume (E j)
        ≤ volume (⋃ S ∈ Finset.powersetCard (2 ^ j) (Finset.range r), F j S) :=
          measure_mono (hsub2 j)
      _ ≤ ∑ S ∈ Finset.powersetCard (2 ^ j) (Finset.range r), volume (F j S) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ Finset.powersetCard (2 ^ j) (Finset.range r),
            ENNReal.ofReal ((C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j) :=
          Finset.sum_le_sum (hFbound j)
      _ = ENNReal.ofReal (((r.choose (2 ^ j) : ℕ) : ℝ) *
            (C * Real.exp (-(u + w / (2 ^ j * B)))) ^ 2 ^ j) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B)) :=
          ENNReal.ofReal_le_ofReal (hperj j)
  have hBle8 : B ≤ 8 * (Real.log ((r + 1 : ℕ) : ℝ) + 2) := by
    have hJr : 2 ^ J ≤ r := Nat.pow_log_le_self 2 (by omega)
    have h2J : ((2 : ℝ)) ^ J ≤ ((r + 1 : ℕ) : ℝ) := by
      have h1 := (Nat.cast_le (α := ℝ)).mpr hJr
      push_cast at h1 ⊢
      linarith
    have hlogJ : (J : ℝ) * Real.log 2 ≤ Real.log ((r + 1 : ℕ) : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ J) ≤ Real.log ((r + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) h2J
      rwa [Real.log_pow] at h1
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hJnn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    rw [hBdef]
    linarith [mul_le_mul_of_nonneg_left hlog2.le hJnn]
  have hgeom : ∑ j ∈ Finset.range (J + 2), ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 := by
    have h1 := sum_half_pow_le (J + 2)
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 2) := by positivity
    linarith
  have hexpmono : Real.exp (-w / B) ≤
      Real.exp (-w / (8 * (Real.log ((r + 1 : ℕ) : ℝ) + 2))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hw.le hBpos hBle8)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α ∧
          w < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}
      ≤ volume (⋃ j ∈ Finset.range (J + 2), E j) := measure_mono hsub1
    _ ≤ ∑ j ∈ Finset.range (J + 2), volume (E j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (J + 2),
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B)) :=
        Finset.sum_le_sum fun j _ => hEj j
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (J + 2),
          (1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    _ ≤ ENNReal.ofReal (3 * Real.exp (-w / (8 * (Real.log ((r + 1 : ℕ) : ℝ) + 2)))) := by
        apply ENNReal.ofReal_le_ofReal
        calc ∑ j ∈ Finset.range (J + 2), (1 / 2 : ℝ) ^ (j + 1) * Real.exp (-w / B)
            = (∑ j ∈ Finset.range (J + 2), (1 / 2 : ℝ) ^ (j + 1)) * Real.exp (-w / B) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * Real.exp (-w / B) :=
              mul_le_mul_of_nonneg_right hgeom (Real.exp_pos _).le
          _ = Real.exp (-w / B) := one_mul _
          _ ≤ Real.exp (-w / (8 * (Real.log ((r + 1 : ℕ) : ℝ) + 2))) := hexpmono
          _ ≤ 3 * Real.exp (-w / (8 * (Real.log ((r + 1 : ℕ) : ℝ) + 2))) := by
              linarith [Real.exp_pos (-w / (8 * (Real.log ((r + 1 : ℕ) : ℝ) + 2)))]
end LargeDeviation
end
section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
namespace Erdos1002
theorem hasDerivAt_gaussBranchRatio
    {q : ℕ} {y : ℝ} (hqy : (q : ℝ) + y ≠ 0)
    (hqy1 : (q : ℝ) + y + 1 ≠ 0) :
    HasDerivAt (gaussBranchRatio q)
      (((q : ℝ) ^ 2 - (q : ℝ) - (y + 1) ^ 2) /
        (((q : ℝ) + y) ^ 2 * ((q : ℝ) + y + 1) ^ 2)) y := by
  unfold gaussBranchRatio
  have h := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).div
      (((hasDerivAt_const y (q : ℝ)).add (hasDerivAt_id y)).mul
        (((hasDerivAt_const y (q : ℝ)).add (hasDerivAt_id y)).add_const 1))
      (mul_ne_zero hqy hqy1)
  convert! h using 1
  simp only [Pi.add_apply, Pi.mul_apply, id_eq]
  field_simp [hqy, hqy1]
  ring
theorem abs_gaussBranchRatio_one_sub_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio 1 y - gaussBranchRatio 1 z| ≤
      (1 / 4 : ℝ) * |y - z| := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gaussBranchRatio 1) x := by
    intro x hx
    exact (hasDerivAt_gaussBranchRatio
      (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (gaussBranchRatio 1) x‖₊ ≤ (1 / 4 : ℝ≥0) := by
    intro x hx
    rw [(hasDerivAt_gaussBranchRatio
      (q := 1) (y := x) (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).deriv]
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num only [Nat.cast_one, one_pow]
    have hx2 : 2 ≤ 2 + x := by linarith [hx.1]
    have hx2pos : 0 < 2 + x := by linarith [hx.1]
    have h1xpos : 0 < 1 + x := by linarith [hx.1]
    have hdenpos : 0 < (1 + x) ^ 2 * (1 + x + 1) ^ 2 := by positivity
    rw [abs_div, abs_sub_comm, sub_zero, abs_of_nonneg (sq_nonneg _),
      abs_of_pos hdenpos, div_le_iff₀ hdenpos]
    have hsq : (4 : ℝ) ≤ (2 + x) ^ 2 := by
      nlinarith only [mul_nonneg hx.1 (by linarith [hx.1] : 0 ≤ x + 4), hx, hx2]
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 + x))
    nlinarith
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
  simpa only [Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] using hlip.norm_sub_le hy hz
theorem abs_gaussBranchRatio_two_sub_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio 2 y - gaussBranchRatio 2 z| ≤
      (1 / 18 : ℝ) * |y - z| := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gaussBranchRatio 2) x := by
    intro x hx
    exact (hasDerivAt_gaussBranchRatio
      (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (gaussBranchRatio 2) x‖₊ ≤ (1 / 18 : ℝ≥0) := by
    intro x hx
    rw [(hasDerivAt_gaussBranchRatio
      (q := 2) (y := x) (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).deriv]
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num only [Nat.cast_ofNat]
    have hsquare : (x + 1) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)
        (by linarith [hx.1] : 0 ≤ 3 + x)]
    have hnum : |(2 : ℝ) - (x + 1) ^ 2| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x + 1)]
    have hden1 : 2 ≤ 2 + x := by linarith [hx.1]
    have hden2 : 3 ≤ 2 + x + 1 := by linarith [hx.1]
    have hdenpos : 0 < (2 + x) ^ 2 * (2 + x + 1) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hdenpos, div_le_iff₀ hdenpos]
    calc
      |(2 : ℝ) - (x + 1) ^ 2| ≤ 2 := hnum
      _ ≤ (1 / 18 : ℝ) *
          ((2 + x) ^ 2 * (2 + x + 1) ^ 2) := by
        have hsq1 : (4 : ℝ) ≤ (2 + x) ^ 2 := by nlinarith
        have hsq2 : (9 : ℝ) ≤ (2 + x + 1) ^ 2 := by nlinarith
        nlinarith [mul_le_mul hsq1 hsq2 (by norm_num : (0 : ℝ) ≤ 9)
          (sq_nonneg (2 + x))]
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
  simpa only [Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] using hlip.norm_sub_le hy hz
theorem abs_gaussBranchRatio_sub_le_of_three_le
    {q : ℕ} (hq : 3 ≤ q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio q y - gaussBranchRatio q z| ≤
      (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) *
        |y - z| := by
  let C : ℝ := ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hC : 0 ≤ C := by
    dsimp [C]
    have hq0 : (0 : ℝ) < q := by positivity
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    exact div_nonneg (by linarith) (mul_nonneg hq0.le (sq_nonneg _))
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gaussBranchRatio q) x := by
    intro x hx
    exact (hasDerivAt_gaussBranchRatio
      (by linarith [hx.1]) (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (gaussBranchRatio q) x‖₊ ≤ C.toNNReal := by
    intro x hx
    rw [(hasDerivAt_gaussBranchRatio
      (q := q) (y := x) (by linarith [hx.1])
      (by linarith [hx.1])).deriv]
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal C hC]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hsquare : (x + 1) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x)
        (by linarith : 0 ≤ 3 + x)]
    have hnum0 : 0 ≤ (q : ℝ) ^ 2 - q - (x + 1) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (q : ℝ) - 3)
        (by linarith : 0 ≤ (q : ℝ) + 2)]
    have hnum : (q : ℝ) ^ 2 - q - (x + 1) ^ 2 ≤
        (q : ℝ) ^ 2 - q := by nlinarith only [sq_nonneg (x + 1)]
    have hden1 : (q : ℝ) ≤ q + x := by linarith [hx.1]
    have hden2 : (q : ℝ) + 1 ≤ q + x + 1 := by linarith [hx.1]
    have hqx : 0 < (q : ℝ) + x := by linarith
    have hqx1 : 0 < (q : ℝ) + x + 1 := by linarith
    have hdenpos : 0 < (q + x) ^ 2 * (q + x + 1) ^ 2 :=
      mul_pos (sq_pos_of_pos hqx) (sq_pos_of_pos hqx1)
    rw [abs_div, abs_of_nonneg hnum0, abs_of_pos hdenpos,
      div_le_iff₀ hdenpos]
    have hsq1 : (q : ℝ) ^ 2 ≤ (q + x) ^ 2 := by nlinarith
    have hsq2 : ((q : ℝ) + 1) ^ 2 ≤ (q + x + 1) ^ 2 := by nlinarith only [hx0, hsq1]
    have hprod : (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 ≤
        (q + x) ^ 2 * (q + x + 1) ^ 2 :=
      mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    dsimp [C]
    have hbase : 0 < (q : ℝ) * ((q : ℝ) + 1) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hbase]
    calc
      ((q : ℝ) ^ 2 - q - (x + 1) ^ 2) *
          ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ≤
          ((q : ℝ) ^ 2 - q) *
            ((q : ℝ) * ((q : ℝ) + 1) ^ 2) := by
        gcongr
      _ = ((q : ℝ) - 1) *
          ((q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2) := by ring
      _ ≤ ((q : ℝ) - 1) *
          ((q + x) ^ 2 * (q + x + 1) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hprod (by linarith)
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal C hC, C] using
    hlip.norm_sub_le hy hz
def gaussTransferLipschitzMajorant (n : ℕ) : ℝ :=
  if n = 0 then 3 / 4
  else if n = 1 then 7 / 90
  else
    (1 / ((n + 1 : ℕ) : ℝ) ^ 3 -
      1 / ((n + 2 : ℕ) : ℝ) ^ 3) +
    (1 / ((n + 1 : ℕ) : ℝ) ^ 2 -
      1 / ((n + 2 : ℕ) : ℝ) ^ 2)
theorem gaussTransferLipschitzMajorant_zero :
    gaussTransferLipschitzMajorant 0 = 3 / 4 := by
  simp [gaussTransferLipschitzMajorant]
theorem gaussTransferLipschitzMajorant_one :
    gaussTransferLipschitzMajorant 1 = 7 / 90 := by
  simp [gaussTransferLipschitzMajorant]
theorem gaussTransferLipschitzMajorant_add_two (n : ℕ) :
    gaussTransferLipschitzMajorant (n + 2) =
      (1 / ((n + 3 : ℕ) : ℝ) ^ 3 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 3) +
      (1 / ((n + 3 : ℕ) : ℝ) ^ 2 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 2) := by
  simp only [gaussTransferLipschitzMajorant, if_neg (by omega : n + 2 ≠ 0),
    if_neg (by omega : n + 2 ≠ 1)]
theorem sum_range_gaussTransferLipschitzMajorant_add_two (R : ℕ) :
    (∑ n ∈ Finset.range (R + 2), gaussTransferLipschitzMajorant n) =
      3 / 4 + 7 / 90 +
        (1 / (3 : ℝ) ^ 3 - 1 / ((R + 3 : ℕ) : ℝ) ^ 3) +
        (1 / (3 : ℝ) ^ 2 - 1 / ((R + 3 : ℕ) : ℝ) ^ 2) := by
  rw [show R + 2 = 2 + R by omega]
  rw [Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    gaussTransferLipschitzMajorant_zero,
    gaussTransferLipschitzMajorant_one]
  simp_rw [show ∀ n : ℕ, gaussTransferLipschitzMajorant (2 + n) =
      (1 / ((n + 3 : ℕ) : ℝ) ^ 3 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 3) +
      (1 / ((n + 3 : ℕ) : ℝ) ^ 2 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 2) by
    intro n
    rw [add_comm]
    exact gaussTransferLipschitzMajorant_add_two n]
  rw [Finset.sum_add_distrib]
  have h3 := Finset.sum_range_sub'
    (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ) ^ 3) R
  have h2 := Finset.sum_range_sub'
    (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ) ^ 2) R
  simp only [Nat.zero_add] at h3 h2
  rw [h3, h2]
  norm_num [Nat.cast_add]
  ring
theorem sum_range_gaussTransferLipschitzMajorant_le (R : ℕ) :
    (∑ n ∈ Finset.range R, gaussTransferLipschitzMajorant n) ≤
      (527 / 540 : ℝ) := by
  cases R with
  | zero => norm_num
  | succ R =>
      cases R with
      | zero => norm_num [gaussTransferLipschitzMajorant]
      | succ R =>
          rw [show R + 1 + 1 = R + 2 by omega,
            sum_range_gaussTransferLipschitzMajorant_add_two]
          have hpow3 : 0 ≤ 1 / (((R : ℝ) + 3) ^ 3) := by positivity
          have hpow2 : 0 ≤ 1 / (((R : ℝ) + 3) ^ 2) := by positivity
          norm_num [Nat.cast_add]
          have hc : (149 / 180 : ℝ) + 1 / 27 + 1 / 9 = 527 / 540 := by
            norm_num
          rw [← hc]
          simp only [one_div] at hpow3 hpow2
          linarith
theorem gaussBranchRatio_one_le_half
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 1 y ≤ (1 / 2 : ℝ) := by
  have h1 : 0 < 1 + y := by linarith [hy.1]
  have h2 : 0 < 1 + y + 1 := by linarith [hy.1]
  unfold gaussBranchRatio
  norm_num only [Nat.cast_one]
  have heq : (1 + y) / ((1 + y) * (1 + y + 1)) =
      1 / (2 + y) := by
    field_simp [ne_of_gt h1, show 2 + y ≠ 0 by linarith [hy.1]]
    ring
  rw [heq]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [hy.1])
theorem gaussBranchRatio_two_le_one_fifth
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 2 y ≤ (1 / 5 : ℝ) := by
  have h2 : 0 < 2 + y := by linarith [hy.1]
  have h3 : 0 < 2 + y + 1 := by linarith [hy.1]
  unfold gaussBranchRatio
  norm_num only [Nat.cast_ofNat]
  rw [div_le_iff₀ (mul_pos h2 h3)]
  nlinarith only [sq_nonneg y]
theorem gaussBranchRatio_le_endpoint_of_three_le
    {q : ℕ} (hq : 3 ≤ q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤
      2 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith [hy.1]
  have hq1 : 0 < (q : ℝ) + 1 := by linarith
  have hq2 : 0 < (q : ℝ) + 2 := by linarith
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hqy hqy1) (mul_pos hq1 hq2)]
  have hyupper : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hqthree : 0 ≤ (q : ℝ) - 3 := by linarith
  nlinarith only [mul_nonneg hy.1 hyupper, mul_nonneg hqthree hyupper, hyupper, hqthree]
theorem gaussBranchMotionCoefficient_one_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 1 y /
        (((1 : ℝ) + y) * ((1 : ℝ) + z)) ≤ 1 / 2 := by
  have hden : 1 ≤ ((1 : ℝ) + y) * ((1 : ℝ) + z) := by
    nlinarith [hy.1, hz.1, mul_nonneg hy.1 hz.1]
  exact (div_le_self (gaussBranchRatio_pos (by omega) hy).le hden).trans
    (gaussBranchRatio_one_le_half hy)
theorem gaussBranchMotionCoefficient_two_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 2 y /
        (((2 : ℝ) + y) * ((2 : ℝ) + z)) ≤ 1 / 20 := by
  have hden : 4 ≤ ((2 : ℝ) + y) * ((2 : ℝ) + z) := by
    nlinarith [hy.1, hz.1, mul_nonneg hy.1 hz.1]
  calc
    gaussBranchRatio 2 y / (((2 : ℝ) + y) * ((2 : ℝ) + z)) ≤
        gaussBranchRatio 2 y / 4 := by
      exact div_le_div_of_nonneg_left
        (gaussBranchRatio_pos (by omega) hy).le (by norm_num) hden
    _ ≤ (1 / 5 : ℝ) / 4 := by
      gcongr
      exact gaussBranchRatio_two_le_one_fifth hy
    _ = 1 / 20 := by norm_num
theorem gaussBranchMotionCoefficient_le_cube_sub
    {q : ℕ} (hq : 3 ≤ q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y /
        (((q : ℝ) + y) * ((q : ℝ) + z)) ≤
      1 / (q : ℝ) ^ 3 - 1 / ((q : ℝ) + 1) ^ 3 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hyz : 0 ≤ y + z := add_nonneg hy.1 hz.1
  have hden : (q : ℝ) ^ 2 ≤
      ((q : ℝ) + y) * ((q : ℝ) + z) := by
    nlinarith [hy.1, hz.1, mul_nonneg hy.1 hz.1,
      mul_nonneg (by linarith : 0 ≤ (q : ℝ)) hyz]
  have hratio := gaussBranchRatio_le_endpoint_of_three_le hq hy
  have hleft : gaussBranchRatio q y /
      (((q : ℝ) + y) * ((q : ℝ) + z)) ≤
      (2 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) / (q : ℝ) ^ 2 := by
    calc
      gaussBranchRatio q y /
          (((q : ℝ) + y) * ((q : ℝ) + z)) ≤
          gaussBranchRatio q y / (q : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_left
          (gaussBranchRatio_pos (by omega) hy).le (by positivity) hden
      _ ≤ (2 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) /
          (q : ℝ) ^ 2 := by gcongr
  refine hleft.trans ?_
  have hq0 : 0 < (q : ℝ) := by positivity
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  field_simp
  nlinarith only [sq_nonneg ((q : ℝ) - 1), hqR]
theorem gaussBranchWeightCoefficient_le_square_sub
    {q : ℕ} (hq : 3 ≤ q) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) /
        ((q : ℝ) + z) ≤
      1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqz : (q : ℝ) ≤ q + z := by linarith [hz.1]
  have hnonneg : 0 ≤
      ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2) := by
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  calc
    (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) /
        ((q : ℝ) + z) ≤
      (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) /
        (q : ℝ) := by
      exact div_le_div_of_nonneg_left hnonneg (by positivity) hqz
    _ ≤ 1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2 := by
      field_simp
      nlinarith only [hqR]
def GaussUnitLipschitzBound (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → ∀ ⦃y⦄, y ∈ Icc (0 : ℝ) 1 →
    |f x - f y| ≤ K * |x - y|
theorem abs_gaussTransfer_branchTerm_sub_le
    {q : ℕ} (hq : 0 < q) {K A D : ℝ} {f : ℝ → ℝ}
    (hK : 0 ≤ K) (hD0 : 0 ≤ D) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hA : gaussBranchRatio q y /
      (((q : ℝ) + y) * ((q : ℝ) + z)) ≤ A)
    (hD : |gaussBranchRatio q y - gaussBranchRatio q z| ≤
      D * |y - z|) :
    |gaussBranchRatio q y * f (gaussInverseBranch q y) -
        gaussBranchRatio q z * f (gaussInverseBranch q z)| ≤
      K * |y - z| * (A + D / ((q : ℝ) + z)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : 0 < (q : ℝ) + z := by linarith [hz.1]
  have hden : 0 < ((q : ℝ) + y) * ((q : ℝ) + z) := by
    exact mul_pos (by linarith [hy.1]) hqz
  have hyi := gaussInverseBranch_mem_Icc q hq hy
  have hzi := gaussInverseBranch_mem_Icc q hq hz
  have hfdiff := hf hyi hzi
  rw [abs_gaussInverseBranch_sub q hq hy.1 hz.1] at hfdiff
  have hfz0 := hf hzi (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hinvpos : 0 < gaussInverseBranch q z := by
    unfold gaussInverseBranch
    positivity
  have hinvabs : |gaussInverseBranch q z - 0| =
      1 / ((q : ℝ) + z) := by
    rw [sub_zero, abs_of_pos hinvpos]
    rfl
  rw [hf0, hinvabs] at hfz0
  simp only [sub_zero] at hfz0
  have hky0 : 0 ≤ gaussBranchRatio q y :=
    (gaussBranchRatio_pos hq hy).le
  have hfirst :
      |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z))| ≤
        K * |y - z| * A := by
    calc
      |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z))| =
          gaussBranchRatio q y *
            |f (gaussInverseBranch q y) - f (gaussInverseBranch q z)| := by
        rw [abs_mul, abs_of_nonneg hky0]
      _ ≤ gaussBranchRatio q y *
          (K * (|y - z| /
            (((q : ℝ) + y) * ((q : ℝ) + z)))) := by
        exact mul_le_mul_of_nonneg_left hfdiff hky0
      _ = K * |y - z| *
          (gaussBranchRatio q y /
            (((q : ℝ) + y) * ((q : ℝ) + z))) := by ring
      _ ≤ K * |y - z| * A := by
        exact mul_le_mul_of_nonneg_left hA
          (mul_nonneg hK (abs_nonneg _))
  have hDyz0 : 0 ≤ D * |y - z| := mul_nonneg hD0 (abs_nonneg _)
  have hKdiv0 : 0 ≤ K * (1 / ((q : ℝ) + z)) := by positivity
  have hsecond :
      |(gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| ≤
        K * |y - z| * (D / ((q : ℝ) + z)) := by
    calc
      |(gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| =
          |gaussBranchRatio q y - gaussBranchRatio q z| *
            |f (gaussInverseBranch q z)| := abs_mul _ _
      _ ≤ (D * |y - z|) * (K * (1 / ((q : ℝ) + z))) := by
        exact mul_le_mul hD hfz0 (abs_nonneg _) hDyz0
      _ = K * |y - z| * (D / ((q : ℝ) + z)) := by ring
  calc
    |gaussBranchRatio q y * f (gaussInverseBranch q y) -
        gaussBranchRatio q z * f (gaussInverseBranch q z)| =
      |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z)) +
        (gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| := by
        congr 1
        ring
    _ ≤ |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z))| +
        |(gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| := abs_add_le _ _
    _ ≤ K * |y - z| * A +
        K * |y - z| * (D / ((q : ℝ) + z)) :=
      add_le_add hfirst hsecond
    _ = K * |y - z| * (A + D / ((q : ℝ) + z)) := by ring
theorem abs_gaussTransfer_branchTerm_sub_le_majorant
    (n : ℕ) {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio (n + 1) y *
          f (gaussInverseBranch (n + 1) y) -
        gaussBranchRatio (n + 1) z *
          f (gaussInverseBranch (n + 1) z)| ≤
      K * |y - z| * gaussTransferLipschitzMajorant n := by
  rcases n with (_ | _ | n)
  · have hbase := abs_gaussTransfer_branchTerm_sub_le
      (q := 1) (K := K) (A := 1 / 2) (D := 1 / 4)
      (by omega) hK (by norm_num) hf0 hf hy hz
      (by
        norm_num only [Nat.cast_one]
        exact gaussBranchMotionCoefficient_one_le hy hz)
      (abs_gaussBranchRatio_one_sub_le hy hz)
    have hden : (1 : ℝ) ≤ 1 + z := by linarith [hz.1]
    have hdiv : (1 / 4 : ℝ) / (1 + z) ≤ 1 / 4 :=
      div_le_self (by norm_num) hden
    calc
      |gaussBranchRatio (0 + 1) y *
            f (gaussInverseBranch (0 + 1) y) -
          gaussBranchRatio (0 + 1) z *
            f (gaussInverseBranch (0 + 1) z)| ≤
          K * |y - z| * (1 / 2 + (1 / 4) / (1 + z)) := by
        norm_num only [zero_add] at hbase ⊢
        exact hbase
      _ ≤ K * |y - z| * (3 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (abs_nonneg _))
        linarith
      _ = K * |y - z| * gaussTransferLipschitzMajorant 0 := by
        rw [gaussTransferLipschitzMajorant_zero]
  · have hbase := abs_gaussTransfer_branchTerm_sub_le
      (q := 2) (K := K) (A := 1 / 20) (D := 1 / 18)
      (by omega) hK (by norm_num) hf0 hf hy hz
      (gaussBranchMotionCoefficient_two_le hy hz)
      (abs_gaussBranchRatio_two_sub_le hy hz)
    have hden : (2 : ℝ) ≤ 2 + z := by linarith [hz.1]
    have hdiv : (1 / 18 : ℝ) / (2 + z) ≤ 1 / 36 := by
      calc
        (1 / 18 : ℝ) / (2 + z) ≤ (1 / 18 : ℝ) / 2 := by
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ = 1 / 36 := by norm_num
    calc
      |gaussBranchRatio (1 + 1) y *
            f (gaussInverseBranch (1 + 1) y) -
          gaussBranchRatio (1 + 1) z *
            f (gaussInverseBranch (1 + 1) z)| ≤
          K * |y - z| * (1 / 20 + (1 / 18) / (2 + z)) := by
        norm_num at hbase ⊢
        exact hbase
      _ ≤ K * |y - z| * (7 / 90) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (abs_nonneg _))
        norm_num at hdiv ⊢
        linarith only [hdiv]
      _ = K * |y - z| * gaussTransferLipschitzMajorant 1 := by
        rw [gaussTransferLipschitzMajorant_one]
  · let q : ℕ := n + 3
    have hq : 3 ≤ q := by dsimp [q]; omega
    let A : ℝ := 1 / (q : ℝ) ^ 3 - 1 / ((q : ℝ) + 1) ^ 3
    let D : ℝ := ((q : ℝ) - 1) /
      ((q : ℝ) * ((q : ℝ) + 1) ^ 2)
    have hD0 : 0 ≤ D := by
      dsimp [D]
      exact div_nonneg (by
        have : (3 : ℝ) ≤ q := by exact_mod_cast hq
        linarith) (by
          have hq0 : (0 : ℝ) < q := by positivity
          exact mul_nonneg hq0.le (sq_nonneg _))
    have hbase := abs_gaussTransfer_branchTerm_sub_le
      (q := q) (K := K) (A := A) (D := D)
      (by dsimp [q]; omega) hK hD0 hf0 hf hy hz
      (by
        dsimp [A]
        exact gaussBranchMotionCoefficient_le_cube_sub hq hy hz)
      (by
        dsimp [D]
        exact abs_gaussBranchRatio_sub_le_of_three_le hq hy hz)
    have hweight : D / ((q : ℝ) + z) ≤
        1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2 := by
      dsimp [D]
      exact gaussBranchWeightCoefficient_le_square_sub hq hz
    calc
      |gaussBranchRatio (n + 2 + 1) y *
            f (gaussInverseBranch (n + 2 + 1) y) -
          gaussBranchRatio (n + 2 + 1) z *
            f (gaussInverseBranch (n + 2 + 1) z)| ≤
          K * |y - z| * (A + D / ((q : ℝ) + z)) := by
        simpa [q] using hbase
      _ ≤ K * |y - z| *
          (A + (1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (abs_nonneg _))
        linarith
      _ = K * |y - z| * gaussTransferLipschitzMajorant (n + 2) := by
        rw [gaussTransferLipschitzMajorant_add_two]
        dsimp [A, q]
        have hcast3 : (((n + 3 : ℕ) : ℝ) + 1) =
            ((n + 4 : ℕ) : ℝ) := by
          norm_num [Nat.cast_add]
          ring
        rw [hcast3]
def gaussTransferPartial (R : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range R,
    gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y)
theorem abs_gaussTransferPartial_sub_le
    (R : ℕ) {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussTransferPartial R f y - gaussTransferPartial R f z| ≤
      (527 / 540 : ℝ) * K * |y - z| := by
  unfold gaussTransferPartial
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ n ∈ Finset.range R,
        (gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y) -
          gaussBranchRatio (n + 1) z * f (gaussInverseBranch (n + 1) z))| ≤
      ∑ n ∈ Finset.range R,
        |gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y) -
          gaussBranchRatio (n + 1) z * f (gaussInverseBranch (n + 1) z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range R,
        K * |y - z| * gaussTransferLipschitzMajorant n := by
      apply Finset.sum_le_sum
      intro n hn
      exact abs_gaussTransfer_branchTerm_sub_le_majorant n hK hf0 hf hy hz
    _ = K * |y - z| *
        (∑ n ∈ Finset.range R, gaussTransferLipschitzMajorant n) := by
      rw [Finset.mul_sum]
    _ ≤ K * |y - z| * (527 / 540 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (sum_range_gaussTransferLipschitzMajorant_le R)
        (mul_nonneg hK (abs_nonneg _))
    _ = (527 / 540 : ℝ) * K * |y - z| := by ring
theorem summable_gaussTransfer_branch_of_centered_lipschitz
    {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y) := by
  have hweights : Summable fun n : ℕ => gaussBranchRatio (n + 1) y :=
    (hasSum_gaussBranchRatio y hy).summable
  have hmajor : Summable fun n : ℕ =>
      K * gaussBranchRatio (n + 1) y := hweights.mul_left K
  apply Summable.of_norm_bounded hmajor
  intro n
  have hn : 0 < n + 1 := by omega
  have hi := gaussInverseBranch_mem_Icc (n + 1) hn hy
  have hfbound := hf hi (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  simp only [hf0, sub_zero] at hfbound
  have hinvnonneg : 0 ≤ gaussInverseBranch (n + 1) y := hi.1
  have hinvle : |gaussInverseBranch (n + 1) y| ≤ 1 := by
    rw [abs_of_nonneg hinvnonneg]
    exact hi.2
  have hfone : |f (gaussInverseBranch (n + 1) y)| ≤ K := by
    calc
      |f (gaussInverseBranch (n + 1) y)| ≤
          K * |gaussInverseBranch (n + 1) y| := hfbound
      _ ≤ K * 1 := by
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [sub_zero] using hinvle
      _ = K := mul_one _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussBranchRatio_pos hn hy).le]
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_left hfone
      (gaussBranchRatio_pos hn hy).le)
theorem tendsto_gaussTransferPartial
    {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun R : ℕ => gaussTransferPartial R f y) atTop
      (𝓝 (gaussTransfer f y)) := by
  have hs := summable_gaussTransfer_branch_of_centered_lipschitz
    hK hf0 hf hy
  unfold gaussTransferPartial gaussTransfer
  exact hs.hasSum.tendsto_sum_nat
theorem gaussTransfer_strict_lipschitz_contraction
    {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f) :
    GaussUnitLipschitzBound ((527 / 540 : ℝ) * K) (gaussTransfer f) := by
  intro y hy z hz
  have hyT := tendsto_gaussTransferPartial hK hf0 hf hy
  have hzT := tendsto_gaussTransferPartial hK hf0 hf hz
  have hlim : Tendsto
      (fun R : ℕ => |gaussTransferPartial R f y -
        gaussTransferPartial R f z|) atTop
      (𝓝 |gaussTransfer f y - gaussTransfer f z|) :=
    (hyT.sub hzT).abs
  exact le_of_tendsto' hlim fun R =>
    abs_gaussTransferPartial_sub_le R hK hf0 hf hy hz
end Erdos1002
end
section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace Erdos1002
theorem gaussBranch_lintegral_change
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) (u : ℝ → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in gaussInverseBranch q '' s, u x ∂gaussMeasure) =
      ∫⁻ y in s,
        ENNReal.ofReal (gaussBranchRatio q y) *
          u (gaussInverseBranch q y) ∂gaussMeasure := by
  have himageM := measurableSet_gaussInverseBranch_image hq hsM hs
  have himage := gaussInverseBranch_image_subset_unit hq hs
  have hcomp : Measurable fun y =>
      ENNReal.ofReal (gaussBranchRatio q y) *
        u (gaussInverseBranch q y) :=
    (measurable_ofReal_gaussBranchRatio q).mul
      (hu.comp (measurable_gaussInverseBranch q))
  rw [gaussMeasure_eq_volume_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      measurable_gaussDensity hu himageM]
  calc
    (∫⁻ x in gaussInverseBranch q '' s,
        (gaussDensity * u) x ∂volume) =
      ∫⁻ y in s,
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
          ((gaussDensity * u) (gaussInverseBranch q y)) ∂volume := by
      have hchange :=
        lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
          (f := gaussInverseBranch q)
          (f' := fun y : ℝ => -1 / (((q : ℝ) + y) ^ 2)) hsM
          (fun y hy => by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq
            exact (hasDerivAt_gaussInverseBranch
              (q := q) (y := y) (by linarith [(hs hy).1])).hasDerivWithinAt)
          (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
          (gaussDensity * u)
      simpa only [neg_div, neg_neg] using hchange
    _ = ∫⁻ y in s,
        gaussDensity y *
          (ENNReal.ofReal (gaussBranchRatio q y) *
            u (gaussInverseBranch q y)) ∂volume := by
      have hzero : volume.restrict s ({0} : Set ℝ) = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton 0)]
        exact measure_mono_null inter_subset_left (measure_singleton 0)
      have hae0 : ∀ᵐ y ∂volume.restrict s, y ∉ ({0} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.mp hzero
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hsM, hae0] with y hy hy0
      have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
      have hyne : y ≠ 0 := by
        simpa only [mem_singleton_iff] using hy0
      have hyunit : y ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hycc.1 (Ne.symm hyne), hycc.2⟩
      have hyinv := gaussInverseBranch_image_subset_unit hq hs
        ⟨y, hy, rfl⟩
      simp only [Pi.mul_apply]
      rw [gaussDensity_eq_ofReal_on_unit hyunit,
        gaussDensity_eq_ofReal_on_unit hyinv]
      have hcore :
          ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
              ENNReal.ofReal
                (gaussDensityReal (gaussInverseBranch q y)) =
            ENNReal.ofReal (gaussDensityReal y) *
              ENNReal.ofReal (gaussBranchRatio q y) := by
        rw [← ENNReal.ofReal_mul (by positivity :
            0 ≤ 1 / (((q : ℝ) + y) ^ 2)),
          inverseBranchJacobian_mul_gaussDensityReal hq hycc,
          gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal hq hycc,
          ENNReal.ofReal_mul (gaussBranchRatio_pos hq hycc).le]
        rw [mul_comm]
      calc
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
            (ENNReal.ofReal
                (gaussDensityReal (gaussInverseBranch q y)) *
              u (gaussInverseBranch q y)) =
            (ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
              ENNReal.ofReal
                (gaussDensityReal (gaussInverseBranch q y))) *
              u (gaussInverseBranch q y) := by rw [mul_assoc]
        _ = (ENNReal.ofReal (gaussDensityReal y) *
              ENNReal.ofReal (gaussBranchRatio q y)) *
              u (gaussInverseBranch q y) := by rw [hcore]
        _ = ENNReal.ofReal (gaussDensityReal y) *
              (ENNReal.ofReal (gaussBranchRatio q y) *
                u (gaussInverseBranch q y)) := by rw [mul_assoc]
    _ = ∫⁻ y in s,
        ENNReal.ofReal (gaussBranchRatio q y) *
          u (gaussInverseBranch q y) ∂volume.withDensity gaussDensity := by
      have hwith := setLIntegral_withDensity_eq_setLIntegral_mul volume
        measurable_gaussDensity hcomp hsM
      exact hwith.symm
def gaussTransferENN (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ,
    ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
      f (gaussInverseBranch (n + 1) y)
theorem measurable_gaussTransferENN {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (gaussTransferENN f) := by
  unfold gaussTransferENN
  apply Measurable.ennreal_tsum
  intro n
  exact (measurable_ofReal_gaussBranchRatio (n + 1)).mul
    (hf.comp (measurable_gaussInverseBranch (n + 1)))
theorem gaussMeasure_Ico_ae :
    ∀ᵐ y ∂gaussMeasure, y ∈ Ico (0 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ico).2 gaussMeasure_Ico_unit
theorem pairwise_disjoint_gaussInverseBranch_images
    (s : Set ℝ) :
    Pairwise fun m n : ℕ =>
      Disjoint
        (gaussInverseBranch (m + 1) '' (s ∩ Ico (0 : ℝ) 1))
        (gaussInverseBranch (n + 1) '' (s ∩ Ico (0 : ℝ) 1)) := by
  intro m n hmn
  apply (pairwise_disjoint_firstDigitCylinder hmn).mono
  · rw [← gaussMap_preimage_inter_firstDigitCylinder s (m + 1) (by omega)]
    exact inter_subset_right
  · rw [← gaussMap_preimage_inter_firstDigitCylinder s (n + 1) (by omega)]
    exact inter_subset_right
theorem setLIntegral_gaussTransferENN
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {s : Set ℝ} (hsM : MeasurableSet s) :
    (∫⁻ y in s, gaussTransferENN f y ∂gaussMeasure) =
      ∫⁻ x in gaussMap ⁻¹' s, f x ∂gaussMeasure := by
  let tail : Set ℝ := s ∩ Ico (0 : ℝ) 1
  have htailM : MeasurableSet tail := hsM.inter measurableSet_Ico
  have htail : tail ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨hy.2.1, hy.2.2.le⟩
  have hsAE : s =ᵐ[gaussMeasure] tail := by
    filter_upwards [gaussMeasure_Ico_ae] with y hy
    apply propext
    constructor
    · intro hys
      exact ⟨hys, hy⟩
    · intro hytail
      exact hytail.1
  have hpreAE : (gaussMap ⁻¹' s : Set ℝ) =ᵐ[gaussMeasure]
      ((gaussMap ⁻¹' s) ∩ Ioc (0 : ℝ) 1 : Set ℝ) := by
    filter_upwards [gaussMeasure_unit_ae] with x hx
    apply propext
    constructor
    · intro hxs
      exact ⟨hxs, hx⟩
    · intro hxinter
      exact hxinter.1
  have himageM : ∀ n : ℕ, MeasurableSet
      (gaussInverseBranch (n + 1) '' tail) := by
    intro n
    exact measurableSet_gaussInverseBranch_image (by omega) htailM htail
  calc
    (∫⁻ y in s, gaussTransferENN f y ∂gaussMeasure) =
        ∫⁻ y in tail, gaussTransferENN f y ∂gaussMeasure := by
      rw [Measure.restrict_congr_set hsAE]
    _ = ∫⁻ y in tail, ∑' n : ℕ,
          ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
            f (gaussInverseBranch (n + 1) y) ∂gaussMeasure := rfl
    _ = ∑' n : ℕ, ∫⁻ y in tail,
          ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
            f (gaussInverseBranch (n + 1) y) ∂gaussMeasure := by
      rw [lintegral_tsum]
      intro n
      exact ((measurable_ofReal_gaussBranchRatio (n + 1)).mul
        (hf.comp (measurable_gaussInverseBranch (n + 1)))).aemeasurable
    _ = ∑' n : ℕ,
        ∫⁻ x in gaussInverseBranch (n + 1) '' tail,
          f x ∂gaussMeasure := by
      apply tsum_congr
      intro n
      exact (gaussBranch_lintegral_change (q := n + 1) (by omega)
        htailM htail f hf).symm
    _ = ∫⁻ x in ⋃ n : ℕ,
        gaussInverseBranch (n + 1) '' tail, f x ∂gaussMeasure := by
      exact (lintegral_iUnion himageM
        (pairwise_disjoint_gaussInverseBranch_images s) f).symm
    _ = ∫⁻ x in gaussMap ⁻¹' s ∩ Ioc (0 : ℝ) 1,
        f x ∂gaussMeasure := by
      rw [gaussMap_preimage_inter_unit]
    _ = ∫⁻ x in gaussMap ⁻¹' s, f x ∂gaussMeasure := by
      rw [Measure.restrict_congr_set hpreAE]
theorem measurable_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measurable ((gaussTransferENN^[m]) f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact measurable_gaussTransferENN ih
theorem setLIntegral_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ)
    {s : Set ℝ} (hsM : MeasurableSet s) :
    (∫⁻ y in s, (gaussTransferENN^[m]) f y ∂gaussMeasure) =
      ∫⁻ x in (gaussOrbit m) ⁻¹' s, f x ∂gaussMeasure := by
  induction m generalizing s with
  | zero =>
      have horbit : gaussOrbit 0 = id := by
        funext x
        exact gaussOrbit_zero x
      rw [horbit, Set.preimage_id]
      rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      rw [setLIntegral_gaussTransferENN
        (measurable_gaussTransferENN_iterate hf m) hsM]
      rw [ih (hsM.preimage measurable_gaussMap)]
      have hset : (gaussOrbit m) ⁻¹' (gaussMap ⁻¹' s) =
          (gaussOrbit (m + 1)) ⁻¹' s := by
        ext x
        change (gaussMap (gaussOrbit m x) ∈ s) ↔
          (gaussOrbit (m + 1) x ∈ s)
        rw [gaussOrbit_succ]
      rw [hset]
def GaussUnitNonnegative (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → 0 ≤ f x
def GaussUnitUpperBound (A : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → f x ≤ A
theorem summable_gaussTransfer_branch_of_unit_bounds
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y *
        f (gaussInverseBranch (n + 1) y) := by
  have hweights : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y :=
    (hasSum_gaussBranchRatio y hy).summable
  have hmajor : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y * A := hweights.mul_right A
  apply Summable.of_norm_bounded hmajor
  intro n
  have hn : 0 < n + 1 := by omega
  have hi := gaussInverseBranch_mem_Icc (n + 1) hn hy
  have hratio : 0 ≤ gaussBranchRatio (n + 1) y :=
    (gaussBranchRatio_pos hn hy).le
  have hterm : 0 ≤ gaussBranchRatio (n + 1) y *
      f (gaussInverseBranch (n + 1) y) :=
    mul_nonneg hratio (hf0 hi)
  rw [Real.norm_eq_abs, abs_of_nonneg hterm]
  exact mul_le_mul_of_nonneg_left (hfA hi) hratio
theorem gaussTransfer_nonnegative_of_unit_bounds
    {f : ℝ → ℝ} (hf0 : GaussUnitNonnegative f) :
    GaussUnitNonnegative (gaussTransfer f) := by
  intro y hy
  unfold gaussTransfer
  exact tsum_nonneg fun n => mul_nonneg
    (gaussBranchRatio_pos (by omega) hy).le
    (hf0 (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy))
theorem gaussTransfer_upperBound_of_unit_bounds
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f) :
    GaussUnitUpperBound A (gaussTransfer f) := by
  intro y hy
  have hs := summable_gaussTransfer_branch_of_unit_bounds hf0 hfA hy
  have hweights : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y :=
    (hasSum_gaussBranchRatio y hy).summable
  unfold gaussTransfer
  calc
    (∑' n : ℕ, gaussBranchRatio (n + 1) y *
        f (gaussInverseBranch (n + 1) y)) ≤
      ∑' n : ℕ, gaussBranchRatio (n + 1) y * A := by
        exact Summable.tsum_le_tsum (fun n =>
          mul_le_mul_of_nonneg_left
            (hfA (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy))
            (gaussBranchRatio_pos (by omega) hy).le)
          hs (hweights.mul_right A)
    _ = A * ∑' n : ℕ, gaussBranchRatio (n + 1) y := by
      simp_rw [mul_comm (gaussBranchRatio _ _) A]
      rw [tsum_mul_left]
    _ = A := by rw [(hasSum_gaussBranchRatio y hy).tsum_eq, mul_one]
theorem ofReal_gaussTransfer_eq_gaussTransferENN
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (gaussTransfer f y) =
      gaussTransferENN (fun x => ENNReal.ofReal (f x)) y := by
  have hs := summable_gaussTransfer_branch_of_unit_bounds hf0 hfA hy
  unfold gaussTransfer gaussTransferENN
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · apply tsum_congr
    intro n
    have hn : 0 < n + 1 := by omega
    have hi := gaussInverseBranch_mem_Icc (n + 1) hn hy
    rw [ENNReal.ofReal_mul (gaussBranchRatio_pos hn hy).le]
  · intro n
    exact mul_nonneg (gaussBranchRatio_pos (by omega) hy).le
      (hf0 (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy))
  · exact hs
theorem gaussTransfer_iterate_unit_bounds
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) :
    GaussUnitNonnegative ((gaussTransfer^[m]) f) ∧
      GaussUnitUpperBound A ((gaussTransfer^[m]) f) := by
  induction m with
  | zero => exact ⟨hf0, hfA⟩
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨gaussTransfer_nonnegative_of_unit_bounds ih.1,
        gaussTransfer_upperBound_of_unit_bounds ih.1 ih.2⟩
theorem ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal ((gaussTransfer^[m]) f y) =
      (gaussTransferENN^[m]) (fun x => ENNReal.ofReal (f x)) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hb := gaussTransfer_iterate_unit_bounds hf0 hfA m
      rw [ofReal_gaussTransfer_eq_gaussTransferENN hb.1 hb.2 hy]
      unfold gaussTransferENN
      apply tsum_congr
      intro n
      congr 1
      exact ih (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy)
theorem gaussTransfer_eq_centered_add
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussTransfer f y =
      gaussTransfer (fun x => f x - f 0) y + f 0 := by
  let g : ℝ → ℝ := fun x => f x - f 0
  let c : ℕ → ℝ := fun n => gaussBranchRatio (n + 1) y * f 0
  have hsf := summable_gaussTransfer_branch_of_unit_bounds hf0 hfA hy
  have hsc : Summable c :=
    ((hasSum_gaussBranchRatio y hy).summable.mul_right (f 0))
  have hsg : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y * g (gaussInverseBranch (n + 1) y) := by
    have hsub := hsf.sub hsc
    apply hsub.congr
    intro n
    dsimp only [g, c]
    ring
  unfold gaussTransfer
  calc
    (∑' n : ℕ, gaussBranchRatio (n + 1) y *
        f (gaussInverseBranch (n + 1) y)) =
      ∑' n : ℕ,
        (gaussBranchRatio (n + 1) y *
            g (gaussInverseBranch (n + 1) y) + c n) := by
      apply tsum_congr
      intro n
      dsimp only [g, c]
      ring
    _ = (∑' n : ℕ, gaussBranchRatio (n + 1) y *
          g (gaussInverseBranch (n + 1) y)) + ∑' n : ℕ, c n := by
      exact hsg.tsum_add hsc
    _ = (∑' n : ℕ, gaussBranchRatio (n + 1) y *
          g (gaussInverseBranch (n + 1) y)) + f 0 := by
      rw [show (∑' n : ℕ, c n) = f 0 by
        dsimp only [c]
        rw [tsum_mul_right, (hasSum_gaussBranchRatio y hy).tsum_eq,
          one_mul]]
theorem gaussTransfer_strict_lipschitz_contraction_general
    {A K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (hf : GaussUnitLipschitzBound K f) :
    GaussUnitLipschitzBound ((527 / 540 : ℝ) * K)
      (gaussTransfer f) := by
  let g : ℝ → ℝ := fun x => f x - f 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg : GaussUnitLipschitzBound K g := by
    intro y hy z hz
    simpa only [g, sub_sub_sub_cancel_right] using hf hy hz
  have hcontract := gaussTransfer_strict_lipschitz_contraction hK hg0 hg
  intro y hy z hz
  rw [gaussTransfer_eq_centered_add hf0 hfA hy,
    gaussTransfer_eq_centered_add hf0 hfA hz]
  simpa only [g, add_sub_add_right_eq_sub] using hcontract hy hz
theorem gaussTransfer_iterate_lipschitz
    {A K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (hf : GaussUnitLipschitzBound K f) (m : ℕ) :
    GaussUnitLipschitzBound ((527 / 540 : ℝ) ^ m * K)
      ((gaussTransfer^[m]) f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hb := gaussTransfer_iterate_unit_bounds hf0 hfA m
      have hstep := gaussTransfer_strict_lipschitz_contraction_general
        (mul_nonneg (by positivity) hK) hb.1 hb.2 ih
      convert hstep using 1
      ring
theorem map_gaussOrbit_withDensity_eq_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measure.map (gaussOrbit m) (gaussMeasure.withDensity f) =
      gaussMeasure.withDensity ((gaussTransferENN^[m]) f) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_gaussOrbit m) hs,
    withDensity_apply f (hs.preimage (measurable_gaussOrbit m)),
    withDensity_apply ((gaussTransferENN^[m]) f) hs]
  exact (setLIntegral_gaussTransferENN_iterate hf m hs).symm
theorem integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate
    {A : ℝ} {f g : ℝ → ℝ}
    (hfM : Measurable f) (hgM : Measurable g)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) :
    (∫ x, f x * g (gaussOrbit m x) ∂gaussMeasure) =
      ∫ y, ((gaussTransfer^[m]) f y) * g y ∂gaussMeasure := by
  let fE : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let ν : Measure ℝ := gaussMeasure.withDensity fE
  let hE : ℝ → ℝ≥0∞ := (gaussTransferENN^[m]) fE
  have hfEM : Measurable fE := hfM.ennreal_ofReal
  have hhEM : Measurable hE :=
    measurable_gaussTransferENN_iterate hfEM m
  have hfEtop : ∀ᵐ x ∂gaussMeasure, fE x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hhEtop : ∀ᵐ y ∂gaussMeasure, hE y < ∞ := by
    filter_upwards [gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    dsimp only [hE, fE]
    rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      hf0 hfA m hycc]
    exact ENNReal.ofReal_lt_top
  calc
    (∫ x, f x * g (gaussOrbit m x) ∂gaussMeasure) =
        ∫ x, g (gaussOrbit m x) ∂ν := by
      unfold ν
      rw [integral_withDensity_eq_integral_toReal_smul
        hfEM hfEtop]
      apply integral_congr_ae
      filter_upwards [gaussMeasure_unit_ae] with x hx
      have hxcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      dsimp only [fE]
      rw [ENNReal.toReal_ofReal (hf0 hxcc)]
      simp only [smul_eq_mul]
    _ = ∫ y, g y ∂Measure.map (gaussOrbit m) ν := by
      exact (integral_map (measurable_gaussOrbit m).aemeasurable
        hgM.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂gaussMeasure.withDensity hE := by
      rw [show Measure.map (gaussOrbit m) ν =
          gaussMeasure.withDensity hE by
        unfold ν hE fE
        exact map_gaussOrbit_withDensity_eq_gaussTransferENN_iterate
          hfM.ennreal_ofReal m]
    _ = ∫ y, (hE y).toReal * g y ∂gaussMeasure := by
      rw [integral_withDensity_eq_integral_toReal_smul hhEM hhEtop]
      simp only [smul_eq_mul]
    _ = ∫ y, ((gaussTransfer^[m]) f y) * g y ∂gaussMeasure := by
      apply integral_congr_ae
      filter_upwards [gaussMeasure_unit_ae] with y hy
      have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      dsimp only [hE, fE]
      rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
        hf0 hfA m hycc,
        ENNReal.toReal_ofReal
          ((gaussTransfer_iterate_unit_bounds hf0 hfA m).1 hycc)]
theorem integrable_gaussTransfer_iterate_of_unit_bounds
    {A : ℝ} {f : ℝ → ℝ} (hfM : Measurable f)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) :
    Integrable ((gaussTransfer^[m]) f) gaussMeasure := by
  let fE : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let hE : ℝ → ℝ≥0∞ := (gaussTransferENN^[m]) fE
  have hfEM : Measurable fE := hfM.ennreal_ofReal
  have hhEM : Measurable hE :=
    measurable_gaussTransferENN_iterate hfEM m
  have hbounds := gaussTransfer_iterate_unit_bounds hf0 hfA m
  have hae : (fun y => (hE y).toReal) =ᵐ[gaussMeasure]
      ((gaussTransfer^[m]) f) := by
    filter_upwards [gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    dsimp only [hE, fE]
    rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      hf0 hfA m hycc,
      ENNReal.toReal_ofReal (hbounds.1 hycc)]
  have hEint : Integrable (fun y => (hE y).toReal) gaussMeasure := by
    apply Integrable.of_bound hhEM.ennreal_toReal.aestronglyMeasurable |A|
    filter_upwards [gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    dsimp only [hE, fE]
    rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      hf0 hfA m hycc,
      ENNReal.toReal_ofReal (hbounds.1 hycc),
      Real.norm_eq_abs, abs_of_nonneg (hbounds.1 hycc)]
    exact (hbounds.2 hycc).trans (le_abs_self A)
  exact hEint.congr hae
theorem abs_sub_integral_gaussMeasure_le_of_unit_lipschitz
    {epsilon : ℝ} {h : ℝ → ℝ} (hepsilon : 0 ≤ epsilon)
    (hint : Integrable h gaussMeasure)
    (hlip : GaussUnitLipschitzBound epsilon h)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |h y - ∫ z, h z ∂gaussMeasure| ≤ epsilon := by
  have hpoint : ∀ᵐ z ∂gaussMeasure,
      h y - epsilon ≤ h z ∧ h z ≤ h y + epsilon := by
    filter_upwards [gaussMeasure_unit_ae] with z hz
    have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
    have hdist : |y - z| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, hzcc.1, hzcc.2]
    have hosc := hlip hy hzcc
    have hmul : epsilon * |y - z| ≤ epsilon := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hdist hepsilon
    rw [abs_le] at hosc
    constructor <;> linarith
  have hlower : h y - epsilon ≤ ∫ z, h z ∂gaussMeasure := by
    calc
      h y - epsilon = ∫ _z, h y - epsilon ∂gaussMeasure := by simp
      _ ≤ ∫ z, h z ∂gaussMeasure := by
        exact integral_mono_ae (integrable_const _) hint (hpoint.mono fun _ hz => hz.1)
  have hupper : (∫ z, h z ∂gaussMeasure) ≤ h y + epsilon := by
    calc
      (∫ z, h z ∂gaussMeasure) ≤ ∫ _z, h y + epsilon ∂gaussMeasure := by
        exact integral_mono_ae hint (integrable_const _) (hpoint.mono fun _ hz => hz.2)
      _ = h y + epsilon := by simp
  rw [abs_le]
  constructor <;> linarith
theorem abs_gaussTransfer_iterate_sub_integral_le
    {A K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hfM : Measurable f)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (hfLip : GaussUnitLipschitzBound K f)
    (m : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(gaussTransfer^[m]) f y - ∫ x, f x ∂gaussMeasure| ≤
      (527 / 540 : ℝ) ^ m * K := by
  have hInt := integrable_gaussTransfer_iterate_of_unit_bounds
    hfM hf0 hfA m
  have hLip := gaussTransfer_iterate_lipschitz hK hf0 hfA hfLip m
  have hmean :
      (∫ y, (gaussTransfer^[m]) f y ∂gaussMeasure) =
        ∫ x, f x ∂gaussMeasure := by
    have hcorr := integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate
      hfM measurable_const hf0 hfA m (g := fun _ => (1 : ℝ))
    simpa only [mul_one] using hcorr.symm
  rw [← hmean]
  exact abs_sub_integral_gaussMeasure_le_of_unit_lipschitz
    (mul_nonneg (by positivity) hK) hInt hLip hy
end Erdos1002
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Transfer
open Erdos1002
def blockProduct : List (ℕ × (ℝ → ℝ)) → ℝ → ℝ
  | [], _ => 1
  | p :: rest, x => p.2 (gaussOrbit p.1 x) * blockProduct rest (gaussOrbit p.1 x)
@[simp] theorem blockProduct_nil (x : ℝ) : blockProduct [] x = 1 := rfl
@[simp] theorem blockProduct_cons (p : ℕ × (ℝ → ℝ)) (rest : List (ℕ × (ℝ → ℝ)))
    (x : ℝ) :
    blockProduct (p :: rest) x =
      p.2 (gaussOrbit p.1 x) * blockProduct rest (gaussOrbit p.1 x) := rfl
def blockMean (blocks : List (ℕ × (ℝ → ℝ))) : ℝ :=
  (blocks.map (fun p => ∫ x, p.2 x ∂gaussMeasure)).prod
@[simp] theorem blockMean_nil : blockMean [] = 1 := rfl
@[simp] theorem blockMean_cons (p : ℕ × (ℝ → ℝ)) (rest : List (ℕ × (ℝ → ℝ))) :
    blockMean (p :: rest) = (∫ x, p.2 x ∂gaussMeasure) * blockMean rest := rfl
def condMean (S : Set ℝ) (F : ℝ → ℝ) : ℝ :=
  (∫ x in S, F x ∂gaussMeasure) / (gaussMeasure S).toReal
def IsCondDensity (S : Set ℝ) (d : ℕ) (φ : ℝ → ℝ) : Prop :=
  ∀ F : ℝ → ℝ, Measurable F →
    condMean S (fun α => F (gaussOrbit d α)) = ∫ y, φ y * F y ∂gaussMeasure
def kwonWeight (a b y : ℝ) : ℝ := (1 + y) / ((1 + a * y) * (1 + b * y))
theorem measurable_kwonWeight (a b : ℝ) : Measurable (kwonWeight a b) := by
  unfold kwonWeight
  fun_prop
theorem kwonWeight_bounds {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ kwonWeight a b y ∧ kwonWeight a b y ≤ 2 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hy0, hy1⟩ := hy
  have hay0 : (0 : ℝ) ≤ a * y := mul_nonneg ha0 hy0
  have hby0 : (0 : ℝ) ≤ b * y := mul_nonneg hb0 hy0
  have hay1 : a * y ≤ 1 := by nlinarith only [ha1, ha0, hy1]
  have hby1 : b * y ≤ 1 := by nlinarith only [hb1, hb0, hy1]
  have hd : (0 : ℝ) < (1 + a * y) * (1 + b * y) := by nlinarith only [hay0, hby0]
  have hd4 : (1 + a * y) * (1 + b * y) ≤ 4 := by
    nlinarith only [mul_nonneg hay0 (sub_nonneg.mpr hby1), hay1, hby1, hay0]
  constructor
  · rw [kwonWeight, le_div_iff₀ hd]; nlinarith only [hy0, hd4]
  · rw [kwonWeight, div_le_iff₀ hd]; nlinarith only [hy1, hay0, hby0]
theorem kwonWeight_lipschitz {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : GaussUnitLipschitzBound 6 (kwonWeight a b) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  intro y hy z hz
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  have hay0 : (0 : ℝ) ≤ a * y := mul_nonneg ha0 hy0
  have hby0 : (0 : ℝ) ≤ b * y := mul_nonneg hb0 hy0
  have haz0 : (0 : ℝ) ≤ a * z := mul_nonneg ha0 hz0
  have hbz0 : (0 : ℝ) ≤ b * z := mul_nonneg hb0 hz0
  have p1 : (0 : ℝ) < 1 + a * y := by linarith
  have p2 : (0 : ℝ) < 1 + b * y := by linarith
  have p3 : (0 : ℝ) < 1 + a * z := by linarith
  have p4 : (0 : ℝ) < 1 + b * z := by linarith
  have key : kwonWeight a b y - kwonWeight a b z
      = ((y - z) * (1 - (a + b) - a * b * (y + z) - a * b * y * z))
        / (((1 + a * y) * (1 + b * y)) * ((1 + a * z) * (1 + b * z))) := by
    unfold kwonWeight
    field_simp
    ring
  have hD : (1 : ℝ) ≤ ((1 + a * y) * (1 + b * y)) * ((1 + a * z) * (1 + b * z)) := by
    nlinarith only [mul_nonneg hay0 hby0, mul_nonneg haz0 hbz0,
      mul_nonneg (mul_nonneg hay0 hby0) (mul_nonneg haz0 hbz0), hay0, hby0, haz0, hbz0]
  have hDpos : (0 : ℝ) < ((1 + a * y) * (1 + b * y)) * ((1 + a * z) * (1 + b * z)) :=
    lt_of_lt_of_le zero_lt_one hD
  have hE : |1 - (a + b) - a * b * (y + z) - a * b * y * z| ≤ 4 := by
    have hab0 : (0 : ℝ) ≤ a * b := mul_nonneg ha0 hb0
    have hab1 : a * b ≤ 1 := by nlinarith only [ha1, ha0, hb1]
    have hyz0 : (0 : ℝ) ≤ y * z := mul_nonneg hy0 hz0
    have hyz1 : y * z ≤ 1 := by nlinarith only [hy1, hy0, hz1]
    have h1 : a * b * (y + z) ≤ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hab1 (add_nonneg hy0 hz0), hy1, hz1, hab1, hy0, hz0]
    have h2 : a * b * y * z ≤ 1 := by
      nlinarith only [mul_le_mul hab1 hyz1 hyz0 zero_le_one, hab1, hyz1, hyz0]
    have h1' : (0 : ℝ) ≤ a * b * (y + z) := mul_nonneg hab0 (add_nonneg hy0 hz0)
    have h2' : (0 : ℝ) ≤ a * b * y * z := mul_nonneg (mul_nonneg hab0 hy0) hz0
    rw [abs_le]
    constructor <;> linarith
  rw [key, abs_div, abs_mul, abs_of_pos hDpos, div_le_iff₀ hDpos]
  nlinarith only [mul_le_mul_of_nonneg_left hE (abs_nonneg (y - z)), abs_nonneg (y - z),
    mul_nonneg (abs_nonneg (y - z)) (sub_nonneg.mpr hD), hE, hD]
theorem integrable_kwonWeight {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : Integrable (kwonWeight a b) gaussMeasure := by
  refine Integrable.of_bound (measurable_kwonWeight a b).aestronglyMeasurable 2 ?_
  filter_upwards [gaussMeasure_unit_ae] with y hy
  have h := kwonWeight_bounds ha hb (⟨hy.1.le, hy.2⟩ : y ∈ Icc (0 : ℝ) 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1])]
  exact h.2
def kwonNorm (a b : ℝ) : ℝ := ∫ z, kwonWeight a b z ∂gaussMeasure
theorem kwonNorm_bounds {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    1 / 4 ≤ kwonNorm a b ∧ kwonNorm a b ≤ 2 := by
  have hint := integrable_kwonWeight ha hb
  constructor
  · have hb' : ∀ᵐ y ∂gaussMeasure, (1 / 4 : ℝ) ≤ kwonWeight a b y := by
      filter_upwards [gaussMeasure_unit_ae] with y hy
      exact (kwonWeight_bounds ha hb (⟨hy.1.le, hy.2⟩ : y ∈ Icc (0 : ℝ) 1)).1
    simpa [kwonNorm] using integral_mono_ae (integrable_const (1 / 4 : ℝ)) hint hb'
  · have hb' : ∀ᵐ y ∂gaussMeasure, kwonWeight a b y ≤ (2 : ℝ) := by
      filter_upwards [gaussMeasure_unit_ae] with y hy
      exact (kwonWeight_bounds ha hb (⟨hy.1.le, hy.2⟩ : y ∈ Icc (0 : ℝ) 1)).2
    simpa [kwonNorm] using integral_mono_ae hint (integrable_const (2 : ℝ)) hb'
def kwonDensity (a b : ℝ) : ℝ → ℝ := fun y => kwonWeight a b y / kwonNorm a b
theorem measurable_kwonDensity (a b : ℝ) : Measurable (kwonDensity a b) :=
  (measurable_kwonWeight a b).div_const _
theorem kwonDensity_nonneg {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : GaussUnitNonnegative (kwonDensity a b) := by
  intro y hy
  have h := kwonWeight_bounds ha hb hy
  have hZ := kwonNorm_bounds ha hb
  exact div_nonneg (by linarith [h.1]) (by linarith [hZ.1])
theorem kwonDensity_le {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    GaussUnitUpperBound 8 (kwonDensity a b) := by
  intro y hy
  have h := kwonWeight_bounds ha hb hy
  have hZ := kwonNorm_bounds ha hb
  have hZ0 : (0 : ℝ) < kwonNorm a b := by linarith [hZ.1]
  rw [kwonDensity, div_le_iff₀ hZ0]
  nlinarith only [h.2, hZ.1, h, hZ]
theorem kwonDensity_lipschitz {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : GaussUnitLipschitzBound 24 (kwonDensity a b) := by
  intro y hy z hz
  have hZ := kwonNorm_bounds ha hb
  have hZ0 : (0 : ℝ) < kwonNorm a b := by linarith [hZ.1]
  have hlip := kwonWeight_lipschitz ha hb hy hz
  have hrw : kwonDensity a b y - kwonDensity a b z
      = (kwonWeight a b y - kwonWeight a b z) / kwonNorm a b := by
    simp only [kwonDensity]; ring
  rw [hrw, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  nlinarith only [abs_nonneg (y - z), hZ.1, hlip, hZ]
theorem kwonDensity_integral_eq_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : (∫ y, kwonDensity a b y ∂gaussMeasure) = 1 := by
  have hZ := kwonNorm_bounds ha hb
  have hZ0 : kwonNorm a b ≠ 0 := ne_of_gt (by linarith [hZ.1])
  simp only [kwonDensity]
  rw [integral_div]
  exact div_self hZ0
end Transfer
end
section
open MeasureTheory Set
open scoped ENNReal
namespace TransferIdentity
open Erdos1002 Transfer
theorem gaussInverseBranch_mem_Ioo' {q : ℕ} (hq : 0 < q) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : gaussInverseBranch q y ∈ Ioo (0 : ℝ) 1 := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + y := by linarith [hy.1]
  constructor
  · exact one_div_pos.mpr hden
  · rw [gaussInverseBranch, div_lt_one hden]; linarith [hy.1]
theorem gaussTransfer_congr_Ioo {F G : ℝ → ℝ}
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, F z = G z) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussTransfer F y = gaussTransfer G y := by
  unfold gaussTransfer
  refine tsum_congr fun n => ?_
  rw [h _ (gaussInverseBranch_mem_Ioo' (q := n + 1) (by omega) hy)]
theorem gaussTransfer_iterate_congr_Ioo {F G : ℝ → ℝ}
    (h : ∀ z ∈ Ioo (0 : ℝ) 1, F z = G z) (d : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    (gaussTransfer^[d]) F y = (gaussTransfer^[d]) G y := by
  induction d generalizing F G with
  | zero => exact h y hy
  | succ d ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih (fun z hz => gaussTransfer_congr_Ioo h hz)
theorem firstDigitCylinder_eq_of_mem {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {x : ℝ} (hxq : x ∈ firstDigitCylinder q) (hxr : x ∈ firstDigitCylinder r) :
    q = r := by
  have hu := firstDigitCylinder_subset_unit q hq hxq
  have h1 := (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hu q hq).2 hxq
  have h2 := (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hu r hr).2 hxr
  have : (q : ℤ) = (r : ℤ) := h1.symm.trans h2
  exact_mod_cast this
theorem gaussTransfer_indicator_cons (q : ℕ) (hq : 0 < q) (v : List ℕ)
    (g : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussTransfer (fun x =>
        (gaussHalfOpenPrefixCylinder (q :: v)).indicator (fun _ => (1 : ℝ)) x * g x) y
      = gaussBranchRatio q y *
          ((gaussHalfOpenPrefixCylinder v).indicator (fun _ => (1 : ℝ)) y *
            g (gaussInverseBranch q y)) := by
  have hyIco : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  have hkey : ∀ n : ℕ, n ≠ q - 1 →
      gaussBranchRatio (n + 1) y *
        ((gaussHalfOpenPrefixCylinder (q :: v)).indicator (fun _ => (1 : ℝ))
            (gaussInverseBranch (n + 1) y) *
          g (gaussInverseBranch (n + 1) y)) = 0 := by
    intro n hn
    have hnot : gaussInverseBranch (n + 1) y ∉ gaussHalfOpenPrefixCylinder (q :: v) := by
      intro hmem
      have h1 : gaussInverseBranch (n + 1) y ∈ firstDigitCylinder (n + 1) :=
        gaussInverseBranch_mem_firstDigitCylinder hyIco (n + 1) (by omega)
      have h2 : gaussInverseBranch (n + 1) y ∈ firstDigitCylinder q := hmem.1
      have := firstDigitCylinder_eq_of_mem (by omega : 0 < n + 1) hq h1 h2
      omega
    rw [Set.indicator_of_notMem hnot]
    ring
  unfold gaussTransfer
  rw [tsum_eq_single (q - 1) hkey]
  have hq1 : q - 1 + 1 = q := by omega
  rw [hq1]
  have hmem1 : gaussInverseBranch q y ∈ firstDigitCylinder q :=
    gaussInverseBranch_mem_firstDigitCylinder hyIco q hq
  have hmap : gaussMap (gaussInverseBranch q y) = y :=
    gaussMap_gaussInverseBranch hyIco q hq
  by_cases hv : y ∈ gaussHalfOpenPrefixCylinder v
  · have hmem : gaussInverseBranch q y ∈ gaussHalfOpenPrefixCylinder (q :: v) := by
      refine ⟨hmem1, ?_⟩
      show gaussMap (gaussInverseBranch q y) ∈ gaussHalfOpenPrefixCylinder v
      rw [hmap]; exact hv
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
  · have hnot : gaussInverseBranch q y ∉ gaussHalfOpenPrefixCylinder (q :: v) := by
      intro hmem
      apply hv
      have : gaussMap (gaussInverseBranch q y) ∈ gaussHalfOpenPrefixCylinder v := hmem.2
      rwa [hmap] at this
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hv]
def branchJac : List ℕ → ℝ → ℝ
  | [], _ => 1
  | q :: v, y => gaussBranchRatio q (gaussInverseWord v y) * branchJac v y
@[simp] theorem branchJac_nil (y : ℝ) : branchJac [] y = 1 := rfl
@[simp] theorem branchJac_cons (q : ℕ) (v : List ℕ) (y : ℝ) :
    branchJac (q :: v) y =
      gaussBranchRatio q (gaussInverseWord v y) * branchJac v y := rfl
theorem transfer_iterate_indicator_mul (w : List ℕ) (hw : ∀ q ∈ w, 0 < q)
    (g : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (gaussTransfer^[w.length]) (fun x =>
        (gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ)) x * g x) y
      = branchJac w y * g (gaussInverseWord w y) := by
  induction w generalizing g y with
  | nil =>
      have hmem : y ∈ gaussHalfOpenPrefixCylinder ([] : List ℕ) := ⟨hy.1.le, hy.2⟩
      simp [Set.indicator_of_mem hmem, gaussInverseWord]
  | cons q v ih =>
      have hq : 0 < q := hw q (by simp)
      have hv : ∀ r ∈ v, 0 < r := fun r hr => hw r (by simp [hr])
      have hlen : (q :: v).length = v.length + 1 := rfl
      rw [hlen, Function.iterate_succ_apply]
      have hstep : ∀ z ∈ Ioo (0 : ℝ) 1,
          gaussTransfer (fun x =>
              (gaussHalfOpenPrefixCylinder (q :: v)).indicator (fun _ => (1 : ℝ)) x * g x) z
            = (gaussHalfOpenPrefixCylinder v).indicator (fun _ => (1 : ℝ)) z *
                (gaussBranchRatio q z * g (gaussInverseBranch q z)) := by
        intro z hz
        rw [gaussTransfer_indicator_cons q hq v g hz]
        ring
      rw [gaussTransfer_iterate_congr_Ioo hstep v.length hy,
        ih hv (fun z => gaussBranchRatio q z * g (gaussInverseBranch q z)) hy]
      show branchJac v y * _ = gaussBranchRatio q (gaussInverseWord v y) * branchJac v y *
        g (gaussInverseBranch q (gaussInverseWord v y))
      ring
theorem transfer_iterate_indicator (w : List ℕ) (hw : ∀ q ∈ w, 0 < q)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (gaussTransfer^[w.length])
        ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) y
      = branchJac w y := by
  have h := transfer_iterate_indicator_mul w hw (fun _ => (1 : ℝ)) hy
  simpa using h
structure Mob where
  P : ℝ
  P' : ℝ
  Q : ℝ
  Q' : ℝ
def mob : List ℕ → Mob
  | [] => ⟨0, 1, 1, 0⟩
  | q :: v => ⟨(mob v).Q, (mob v).Q', (q : ℝ) * (mob v).Q + (mob v).P,
      (q : ℝ) * (mob v).Q' + (mob v).P'⟩
@[simp] theorem mob_nil_P : (mob []).P = 0 := rfl
@[simp] theorem mob_nil_P' : (mob []).P' = 1 := rfl
@[simp] theorem mob_nil_Q : (mob []).Q = 1 := rfl
@[simp] theorem mob_nil_Q' : (mob []).Q' = 0 := rfl
@[simp] theorem mob_cons_P (q : ℕ) (v : List ℕ) : (mob (q :: v)).P = (mob v).Q := rfl
@[simp] theorem mob_cons_P' (q : ℕ) (v : List ℕ) : (mob (q :: v)).P' = (mob v).Q' := rfl
@[simp] theorem mob_cons_Q (q : ℕ) (v : List ℕ) :
    (mob (q :: v)).Q = (q : ℝ) * (mob v).Q + (mob v).P := rfl
@[simp] theorem mob_cons_Q' (q : ℕ) (v : List ℕ) :
    (mob (q :: v)).Q' = (q : ℝ) * (mob v).Q' + (mob v).P' := rfl
theorem mob_ok (w : List ℕ) (hw : ∀ q ∈ w, 0 < q) :
    0 ≤ (mob w).P ∧ 0 ≤ (mob w).P' ∧ 0 < (mob w).Q ∧ 0 ≤ (mob w).Q' ∧
      (mob w).Q' ≤ (mob w).Q ∧ (mob w).Q' + (mob w).P' ≤ (mob w).Q + (mob w).P := by
  induction w with
  | nil => norm_num
  | cons q v ih =>
      have hq : 0 < q := hw q (by simp)
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      obtain ⟨hP, hP', hQ, hQ', hQQ, hsum⟩ := ih (fun r hr => hw r (by simp [hr]))
      have hkey : (q : ℝ) * (mob v).Q' + (mob v).P'
          ≤ (q : ℝ) * (mob v).Q + (mob v).P := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (sub_nonneg.mpr hQQ)]
      simp only [mob_cons_P, mob_cons_P', mob_cons_Q, mob_cons_Q']
      exact ⟨hQ.le, hQ', by nlinarith, by nlinarith, hkey, by linarith⟩
theorem mob_denomP {w : List ℕ} (hw : ∀ q ∈ w, 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    0 < (mob w).Q + (mob w).Q' * y := by
  obtain ⟨_, _, hQ, hQ', _, _⟩ := mob_ok w hw
  nlinarith
theorem mob_denomM {w : List ℕ} (hw : ∀ q ∈ w, 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    0 < ((mob w).Q + (mob w).P) + ((mob w).Q' + (mob w).P') * y := by
  obtain ⟨hP, hP', hQ, hQ', _, _⟩ := mob_ok w hw
  nlinarith
theorem add_div_eq {t X N : ℝ} (hN : N ≠ 0) : t + X / N = (t * N + X) / N := by
  rw [add_div, mul_div_assoc, div_self hN, mul_one]
theorem gaussInverseWord_eq_mob (w : List ℕ) (hw : ∀ q ∈ w, 0 < q) {y : ℝ}
    (hy : 0 ≤ y) :
    gaussInverseWord w y
      = ((mob w).P + (mob w).P' * y) / ((mob w).Q + (mob w).Q' * y) := by
  induction w with
  | nil => simp [gaussInverseWord]
  | cons q v ih =>
      have hv : ∀ r ∈ v, 0 < r := fun r hr => hw r (by simp [hr])
      have hN : (0 : ℝ) < (mob v).Q + (mob v).Q' * y := mob_denomP hv hy
      have hN1 : (0 : ℝ) < (mob (q :: v)).Q + (mob (q :: v)).Q' * y :=
        mob_denomP hw hy
      have hN0 : (mob v).Q + (mob v).Q' * y ≠ 0 := ne_of_gt hN
      have hden : (q : ℝ) + ((mob v).P + (mob v).P' * y) / ((mob v).Q + (mob v).Q' * y)
          = ((q : ℝ) * (mob v).Q + (mob v).P
              + ((q : ℝ) * (mob v).Q' + (mob v).P') * y)
            / ((mob v).Q + (mob v).Q' * y) := by
        rw [add_div_eq hN0]
        congr 1
        ring
      show gaussInverseBranch q (gaussInverseWord v y) = _
      rw [gaussInverseBranch, ih hv, hden, one_div_div]
      simp only [mob_cons_P, mob_cons_P', mob_cons_Q, mob_cons_Q']
theorem mobius_step {N M N₁ M₁ u qr z : ℝ} (hN : N ≠ 0) (hM : M ≠ 0)
    (hN₁ : N₁ ≠ 0) (hM₁ : M₁ ≠ 0) (h1 : 1 + u = M / N) (h2 : qr + u = N₁ / N)
    (h3 : qr + u + 1 = M₁ / N) :
    (1 + u) / ((qr + u) * (qr + u + 1)) * (z / (M * N)) = z / (M₁ * N₁) := by
  rw [h3, h2, h1]
  field_simp
theorem branchJac_eq_mob (w : List ℕ) (hw : ∀ q ∈ w, 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    branchJac w y = (1 + y) /
      ((((mob w).Q + (mob w).P) + ((mob w).Q' + (mob w).P') * y) *
        ((mob w).Q + (mob w).Q' * y)) := by
  induction w with
  | nil =>
      have h : ((1 : ℝ) + y) ≠ 0 := by linarith
      show (1 : ℝ) = _
      simp only [mob_nil_P, mob_nil_P', mob_nil_Q, mob_nil_Q']
      rw [show ((1 : ℝ) + 0 + (0 + 1) * y) * (1 + 0 * y) = 1 + y by ring, div_self h]
  | cons q v ih =>
      have hq : 0 < q := hw q (by simp)
      have hv : ∀ r ∈ v, 0 < r := fun r hr => hw r (by simp [hr])
      set m := mob v with hm
      have hN : (0 : ℝ) < m.Q + m.Q' * y := mob_denomP hv hy
      have hM : (0 : ℝ) < (m.Q + m.P) + (m.Q' + m.P') * y := mob_denomM hv hy
      have hN1 : (0 : ℝ) < ((q : ℝ) * m.Q + m.P) + ((q : ℝ) * m.Q' + m.P') * y := by
        have := mob_denomP hw hy
        simpa using this
      have hM1 : (0 : ℝ) <
          (((q : ℝ) * m.Q + m.P) + m.Q) + (((q : ℝ) * m.Q' + m.P') + m.Q') * y := by
        have := mob_denomM hw hy
        simpa using this
      have hN0 : m.Q + m.Q' * y ≠ 0 := ne_of_gt hN
      have hu : gaussInverseWord v y = (m.P + m.P' * y) / (m.Q + m.Q' * y) :=
        gaussInverseWord_eq_mob v hv hy
      have h1 : 1 + gaussInverseWord v y
          = ((m.Q + m.P) + (m.Q' + m.P') * y) / (m.Q + m.Q' * y) := by
        rw [hu, add_div_eq hN0]; congr 1; ring
      have h2 : (q : ℝ) + gaussInverseWord v y
          = (((q : ℝ) * m.Q + m.P) + ((q : ℝ) * m.Q' + m.P') * y) / (m.Q + m.Q' * y) := by
        rw [hu, add_div_eq hN0]; congr 1; ring
      have h3 : (q : ℝ) + gaussInverseWord v y + 1
          = ((((q : ℝ) * m.Q + m.P) + m.Q) + (((q : ℝ) * m.Q' + m.P') + m.Q') * y)
              / (m.Q + m.Q' * y) := by
        have hre : (q : ℝ) + gaussInverseWord v y + 1
            = ((q : ℝ) + 1) + gaussInverseWord v y := by ring
        rw [hre, hu, add_div_eq hN0]; congr 1; ring
      rw [branchJac_cons, ih hv, gaussBranchRatio]
      simp only [mob_cons_P, mob_cons_P', mob_cons_Q, mob_cons_Q']
      exact mobius_step (ne_of_gt hN) (ne_of_gt hM) (ne_of_gt hN1) (ne_of_gt hM1)
        h1 h2 h3
theorem kwon_shape {Q R N M z : ℝ} (hQ : Q ≠ 0) (hR : R ≠ 0) (hN : N ≠ 0)
    (hM : M ≠ 0) :
    z / (M * N) = 1 / (Q * R) * (z / (N / Q * (M / R))) := by
  field_simp
theorem branchJac_eq_kwonWeight (w : List ℕ) (hw : ∀ q ∈ w, 0 < q) :
    ∃ a b c : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ 0 < c ∧
      ∀ y : ℝ, 0 ≤ y → branchJac w y = c * kwonWeight a b y := by
  obtain ⟨hP, hP', hQ, hQ', hQQ, hsum⟩ := mob_ok w hw
  have hQP : (0 : ℝ) < (mob w).Q + (mob w).P := by linarith
  refine ⟨(mob w).Q' / (mob w).Q,
    ((mob w).Q' + (mob w).P') / ((mob w).Q + (mob w).P),
    1 / ((mob w).Q * ((mob w).Q + (mob w).P)),
    ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, by positivity, ?_⟩
  · rw [div_le_one hQ]; exact hQQ
  · rw [div_le_one hQP]; exact hsum
  · intro y hy
    have hN : (0 : ℝ) < (mob w).Q + (mob w).Q' * y := mob_denomP hw hy
    have hM : (0 : ℝ) < (mob w).Q + (mob w).P + ((mob w).Q' + (mob w).P') * y :=
      mob_denomM hw hy
    have e1 : 1 + (mob w).Q' / (mob w).Q * y
        = ((mob w).Q + (mob w).Q' * y) / (mob w).Q := by
      rw [div_mul_eq_mul_div, add_div_eq (ne_of_gt hQ)]
      congr 1; ring
    have e2 : 1 + ((mob w).Q' + (mob w).P') / ((mob w).Q + (mob w).P) * y
        = ((mob w).Q + (mob w).P + ((mob w).Q' + (mob w).P') * y)
            / ((mob w).Q + (mob w).P) := by
      rw [div_mul_eq_mul_div, add_div_eq (ne_of_gt hQP)]
      congr 1; ring
    rw [branchJac_eq_mob w hw hy, kwonWeight, e1, e2]
    exact kwon_shape (ne_of_gt hQ) (ne_of_gt hQP) (ne_of_gt hN) (ne_of_gt hM)
theorem gaussMeasure_ae_Ioo : ∀ᵐ y ∂gaussMeasure, y ∈ Ioo (0 : ℝ) 1 := by
  have h1 : gaussMeasure {(1 : ℝ)} = 0 := by
    rw [gaussMeasure_eq_volume_withDensity]
    exact withDensity_absolutelyContinuous volume gaussDensity (by simp)
  have h2 : ∀ᵐ y ∂gaussMeasure, y ≠ (1 : ℝ) := by
    rw [ae_iff]; simpa using h1
  filter_upwards [gaussMeasure_unit_ae, h2] with y hy hy1
  exact ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
theorem cylinder_transfer_eq_kwonDensity_Ioo (w : List ℕ) (hw : ∀ q ∈ w, 0 < q) :
    ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      ∀ y ∈ Ioo (0 : ℝ) 1,
        (gaussTransfer^[w.length])
            ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) y
          = (gaussMeasure (gaussHalfOpenPrefixCylinder w)).toReal *
              kwonDensity a b y := by
  obtain ⟨a, b, c, ha, hb, hc, hid⟩ := branchJac_eq_kwonWeight w hw
  refine ⟨a, b, ha, hb, ?_⟩
  have hSm : MeasurableSet (gaussHalfOpenPrefixCylinder w) :=
    measurableSet_gaussHalfOpenPrefixCylinder w
  have hfM : Measurable
      ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hSm
  have hf0 : GaussUnitNonnegative
      ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) := fun x _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hf1 : GaussUnitUpperBound 1
      ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) := by
    intro x _
    by_cases hx : x ∈ gaussHalfOpenPrefixCylinder w
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hmass : (∫ y, (gaussTransfer^[w.length])
        ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) y ∂gaussMeasure)
      = (gaussMeasure (gaussHalfOpenPrefixCylinder w)).toReal := by
    have h := integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate hfM
      (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))) hf0 hf1 w.length
    simp only [mul_one] at h
    rw [← h, integral_indicator_const (1 : ℝ) hSm]
    simp [measureReal_def]
  have hZ := kwonNorm_bounds ha hb
  have hZ0 : (0 : ℝ) < kwonNorm a b := by linarith [hZ.1]
  have hint : (∫ y, (gaussTransfer^[w.length])
        ((gaussHalfOpenPrefixCylinder w).indicator (fun _ => (1 : ℝ))) y ∂gaussMeasure)
      = c * kwonNorm a b := by
    rw [kwonNorm, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gaussMeasure_ae_Ioo] with y hy
    rw [transfer_iterate_indicator w hw hy, hid y hy.1.le]
  have hcz : c * kwonNorm a b
      = (gaussMeasure (gaussHalfOpenPrefixCylinder w)).toReal := by
    rw [← hint, hmass]
  intro y hy
  rw [transfer_iterate_indicator w hw hy, hid y hy.1.le, ← hcz, kwonDensity]
  field_simp
theorem isCondDensity_of_transfer_eq_Ioo {S : Set ℝ} (hS : MeasurableSet S) {d : ℕ}
    (hSpos : 0 < (gaussMeasure S).toReal) {a b : ℝ}
    (hid : ∀ y ∈ Ioo (0 : ℝ) 1,
      (gaussTransfer^[d]) (S.indicator (fun _ => (1 : ℝ))) y
        = (gaussMeasure S).toReal * kwonDensity a b y) :
    IsCondDensity S d (kwonDensity a b) := by
  intro F hF
  set f : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ)) with hf
  have hfM : Measurable f := measurable_const.indicator hS
  have hf0 : GaussUnitNonnegative f := fun x _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hf1 : GaussUnitUpperBound 1 f := by
    intro x _
    by_cases hx : x ∈ S
    · simp [hf, Set.indicator_of_mem hx]
    · simp [hf, Set.indicator_of_notMem hx]
  have hind : ∀ x : ℝ,
      f x * F (gaussOrbit d x) = S.indicator (fun z => F (gaussOrbit d z)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp [hf, Set.indicator_of_mem hx]
    · simp [hf, Set.indicator_of_notMem hx]
  have h1 : (∫ x in S, F (gaussOrbit d x) ∂gaussMeasure)
      = ∫ x, f x * F (gaussOrbit d x) ∂gaussMeasure := by
    simp_rw [hind]
    exact (integral_indicator hS).symm
  have h2 : (∫ x, f x * F (gaussOrbit d x) ∂gaussMeasure)
      = ∫ y, ((gaussTransfer^[d]) f y) * F y ∂gaussMeasure :=
    integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate hfM hF hf0 hf1 d
  have h3 : (∫ y, ((gaussTransfer^[d]) f y) * F y ∂gaussMeasure)
      = (gaussMeasure S).toReal * ∫ y, kwonDensity a b y * F y ∂gaussMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gaussMeasure_ae_Ioo] with y hy
    rw [hid y hy]
    ring
  rw [condMean, h1, h2, h3, mul_comm, mul_div_assoc, div_self (ne_of_gt hSpos),
    mul_one]
theorem exists_cylinder_condDensity' (w : List ℕ) (hw : ∀ q ∈ w, 0 < q)
    (hpos : 0 < (gaussMeasure (gaussHalfOpenPrefixCylinder w)).toReal) :
    ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      IsCondDensity (gaussHalfOpenPrefixCylinder w) w.length (kwonDensity a b) := by
  obtain ⟨a, b, ha, hb, hid⟩ := cylinder_transfer_eq_kwonDensity_Ioo w hw
  exact ⟨a, b, ha, hb, isCondDensity_of_transfer_eq_Ioo
    (measurableSet_gaussHalfOpenPrefixCylinder w) hpos hid⟩
end TransferIdentity
end
section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace MixingBV
def gapSum (bs : List (ℕ × (ℝ → ℝ))) : ℕ := (bs.map Prod.fst).sum
@[simp] theorem gapSum_nil : gapSum [] = 0 := rfl
@[simp] theorem gapSum_cons (p : ℕ × (ℝ → ℝ)) (bs : List (ℕ × (ℝ → ℝ))) :
    gapSum (p :: bs) = p.1 + gapSum bs := rfl
structure GlobGood (A : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  le : ∀ x, g x ≤ A
  var : eVariationOn g (Ioo (0 : ℝ) 1) ≤ ENNReal.ofReal A
def blocks : (ℕ → ℕ) → (ℕ → ℝ → ℝ) → ℕ → ℕ → List (ℕ × (ℝ → ℝ))
  | _, _, _, 0 => []
  | t, G, prev, (n + 1) =>
      (t 0 - prev, G 0) :: blocks (fun i => t (i + 1)) (fun i => G (i + 1)) (t 0) n
@[simp] theorem blocks_zero (t : ℕ → ℕ) (G : ℕ → ℝ → ℝ) (prev : ℕ) :
    blocks t G prev 0 = [] := rfl
@[simp] theorem blocks_succ (t : ℕ → ℕ) (G : ℕ → ℝ → ℝ) (prev n : ℕ) :
    blocks t G prev (n + 1)
      = (t 0 - prev, G 0) :: blocks (fun i => t (i + 1)) (fun i => G (i + 1)) (t 0) n := rfl
def digitWord (d : ℕ) (w : ℕ → ℕ) : List ℕ := (List.range d).map w
@[simp] theorem digitWord_length (d : ℕ) (w : ℕ → ℕ) : (digitWord d w).length = d := by
  simp [digitWord]
theorem firstDigitCylinder_zero : Erdos1002.firstDigitCylinder 0 = (∅ : Set ℝ) := by
  rw [Erdos1002.firstDigitCylinder]
  rw [Set.Ioc_eq_empty]
  push_neg
  norm_num
theorem digit_eq_gaussDigitAt (α : ℝ) (i : ℕ) :
    digit α i = Erdos1002.gaussDigitAt i α := rfl
theorem mem_halfOpen_iff : ∀ (v : List ℕ) (α : ℝ),
    (∀ k : ℕ, Erdos1002.gaussOrbit k α ∈ Ioo (0 : ℝ) 1) →
      (α ∈ Erdos1002.gaussHalfOpenPrefixCylinder v
        ↔ ∀ i, ∀ h : i < v.length, Erdos1002.gaussDigitAt i α = v[i]'h) := by
  intro v
  induction v with
  | nil =>
      intro α hα
      constructor
      · intro _ i hi; simp at hi
      · intro _
        show α ∈ Ico (0 : ℝ) 1
        have h0 := hα 0
        rw [Erdos1002.gaussOrbit_zero] at h0
        exact ⟨h0.1.le, h0.2⟩
  | cons q qs ih =>
      intro α hα
      have h0 := hα 0
      rw [Erdos1002.gaussOrbit_zero] at h0
      have hunit : α ∈ Ioc (0 : ℝ) 1 := ⟨h0.1, h0.2.le⟩
      have hshift : ∀ k : ℕ, Erdos1002.gaussOrbit k (Erdos1002.gaussMap α)
          = Erdos1002.gaussOrbit (k + 1) α := by
        intro k
        simp [Erdos1002.gaussOrbit, Function.iterate_succ_apply]
      have hβ : ∀ k : ℕ, Erdos1002.gaussOrbit k (Erdos1002.gaussMap α) ∈ Ioo (0 : ℝ) 1 := by
        intro k; rw [hshift k]; exact hα (k + 1)
      have hdig : ∀ i : ℕ, Erdos1002.gaussDigitAt i (Erdos1002.gaussMap α)
          = Erdos1002.gaussDigitAt (i + 1) α := by
        intro i
        rw [Erdos1002.gaussDigitAt, Erdos1002.gaussDigitAt, hshift i]
      have hd0 : Erdos1002.gaussDigitAt 0 α = Erdos1002.gaussFirstDigitNat α := by
        rw [Erdos1002.gaussDigitAt, Erdos1002.gaussOrbit_zero]
      have hcast := Erdos1002.gaussFirstDigitNat_cast hunit
      have hfd : α ∈ Erdos1002.firstDigitCylinder q ↔ Erdos1002.gaussDigitAt 0 α = q := by
        constructor
        · intro hm
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · rw [firstDigitCylinder_zero] at hm
            exact absurd hm (Set.notMem_empty _)
          · have hfe :=
              (Erdos1002.gaussFirstDigit_eq_iff_mem_firstDigitCylinder hunit q hq).2 hm
            rw [hd0]
            exact_mod_cast hcast.trans hfe
        · intro hm
          rw [hd0] at hm
          have hq : 0 < q := by
            rw [← hm]; exact Erdos1002.gaussFirstDigitNat_pos hunit
          refine (Erdos1002.gaussFirstDigit_eq_iff_mem_firstDigitCylinder hunit q hq).1 ?_
          rw [← hcast, hm]
      have hunfold : Erdos1002.gaussHalfOpenPrefixCylinder (q :: qs)
          = Erdos1002.firstDigitCylinder q ∩
            Erdos1002.gaussMap ⁻¹' Erdos1002.gaussHalfOpenPrefixCylinder qs := rfl
      rw [hunfold]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        cases i with
        | zero => simpa using hfd.1 h1
        | succ j =>
            have hj : j < qs.length := by simpa using hi
            have hrec := (ih (Erdos1002.gaussMap α) hβ).1 h2 j hj
            rw [hdig j] at hrec
            simpa using hrec
      · intro h
        refine ⟨hfd.2 (h 0 (by simp)), ?_⟩
        refine (ih (Erdos1002.gaussMap α) hβ).2 (fun j hj => ?_)
        rw [hdig j]
        have hj1 := h (j + 1) (by simpa using hj)
        simpa using hj1
end MixingBV
end
section
open Set MeasureTheory
namespace LargeDeviation
def DigitDetermined (D : ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ∈ Ioo (0 : ℝ) 1 → Irrational x →
    y ∈ Ioo (0 : ℝ) 1 → Irrational y →
    (∀ i, i < D → digit x i = digit y i) → P x = P y
private theorem halfOpen_diff_Ioc_subset (v : List ℕ) (hv : ∀ q ∈ v, 0 < q) :
    Erdos1002.gaussHalfOpenPrefixCylinder v \ Ioc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) := by
  cases v with
  | nil =>
      intro x hx
      have h1 : x ∈ Ico (0 : ℝ) 1 := hx.1
      have h2 : x ∉ Ioc (0 : ℝ) 1 := hx.2
      have hx0 : x ≤ 0 := by
        by_contra h
        exact h2 ⟨lt_of_not_ge h, h1.2.le⟩
      have hx0' : x = 0 := le_antisymm hx0 h1.1
      simp [hx0']
  | cons q qs =>
      intro x hx
      exfalso
      have hq : 0 < q := hv q (List.mem_cons_self ..)
      have hcyl : Erdos1002.gaussHalfOpenPrefixCylinder (q :: qs)
          = Erdos1002.firstDigitCylinder q ∩
            Erdos1002.gaussMap ⁻¹' Erdos1002.gaussHalfOpenPrefixCylinder qs := rfl
      rw [hcyl] at hx
      have h1 : x ∈ Erdos1002.firstDigitCylinder q := hx.1.1
      have hfd : Erdos1002.firstDigitCylinder q
          = Ioc (1 / ((q + 1 : ℕ) : ℝ)) (1 / (q : ℝ)) := rfl
      rw [hfd] at h1
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hlow : (0 : ℝ) < 1 / ((q + 1 : ℕ) : ℝ) := by positivity
      have hup : 1 / (q : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      exact hx.2 ⟨lt_trans hlow h1.1, le_trans h1.2 hup⟩
private theorem cell_some_ae_eq (D : ℕ) (w : Erdos1002.PositiveDigitWord D) :
    Erdos1002.gaussPrefixPartitionCell D (some w)
      =ᵐ[Erdos1002.gaussMeasure] Erdos1002.gaussHalfOpenPrefixCylinder w.1 := by
  have hcell : Erdos1002.gaussPrefixPartitionCell D (some w)
      = Ioc (0 : ℝ) 1 ∩ Erdos1002.gaussHalfOpenPrefixCylinder w.1 := rfl
  have hnull : Erdos1002.gaussMeasure ({0} : Set ℝ) = 0 :=
    gaussMeasure_absCont Real.volume_singleton
  rw [hcell, ae_eq_set]
  constructor
  · exact measure_mono_null (fun x hx => absurd hx.1.2 hx.2) measure_empty
  · refine measure_mono_null (fun x hx => ?_) hnull
    exact halfOpen_diff_Ioc_subset w.1 w.2.2 ⟨hx.1, fun hI => hx.2 ⟨hI, hx.1⟩⟩
private theorem integral_eq_tsum_partition (D : ℕ) {g : ℝ → ℝ}
    (hg : Integrable g Erdos1002.gaussMeasure) :
    ∫ x, g x ∂Erdos1002.gaussMeasure
      = ∑' i : Erdos1002.GaussPrefixPartitionIndex D,
          ∫ x in Erdos1002.gaussPrefixPartitionCell D i, g x
            ∂Erdos1002.gaussMeasure := by
  have hcompl : Erdos1002.gaussMeasure (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    have h : Erdos1002.gaussMeasure {x : ℝ | x ∈ Ioc (0 : ℝ) 1}ᶜ = 0 :=
      mem_ae_iff.mp Erdos1002.gaussMeasure_unit_ae
    exact h
  have h1 : ∫ x, g x ∂Erdos1002.gaussMeasure
      = ∫ x in Ioc (0 : ℝ) 1, g x ∂Erdos1002.gaussMeasure := by
    have h2 := integral_add_compl
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)) hg
    rw [setIntegral_measure_zero _ hcompl, add_zero] at h2
    exact h2.symm
  rw [h1, ← Erdos1002.iUnion_gaussPrefixPartitionCell D]
  exact integral_iUnion
    (fun i => Erdos1002.measurableSet_gaussPrefixPartitionCell D i)
    (Erdos1002.pairwise_disjoint_gaussPrefixPartitionCell D)
    hg.integrableOn
private theorem gaussIter_comp (x : ℝ) (n i : ℕ) :
    gaussIter (gaussIter x n) i = gaussIter x (n + i) := by
  show gaussMap^[i] (gaussMap^[n] x) = gaussMap^[n + i] x
  rw [← Function.iterate_add_apply, Nat.add_comm i n]
private theorem digit_shift (x : ℝ) (n i : ℕ) :
    digit (Erdos1002.gaussOrbit n x) i = digit x (n + i) := by
  have h : gaussIter (Erdos1002.gaussOrbit n x) i = gaussIter x (n + i) := by
    rw [← gaussIter_eq_gaussOrbit x n]
    exact gaussIter_comp x n i
  simp only [digit, h]
private theorem isChain_head_le (V M : ℕ) :
    ∀ (l : List (ℕ × (ℝ → ℝ))) (a : ℕ × (ℝ → ℝ)),
      List.IsChain (fun p q : ℕ × (ℝ → ℝ) => p.1 + V + M ≤ q.1) (a :: l) →
      ∀ b ∈ l, a.1 + V + M ≤ b.1 := by
  intro l
  induction l with
  | nil => intro a _ b hb; simp at hb
  | cons c l ih =>
      intro a h b hb
      have hac : a.1 + V + M ≤ c.1 := h.rel_head
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hac
      · have hcb := ih c h.of_cons b hb'
        omega
private theorem measurable_orbitProd (τ : ℕ × (ℝ → ℝ) → ℕ) :
    ∀ l : List (ℕ × (ℝ → ℝ)), (∀ r ∈ l, Measurable r.2) →
      Measurable fun y =>
        (l.map (fun r => r.2 (Erdos1002.gaussOrbit (τ r) y))).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons r l ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact ((h r (List.mem_cons_self ..)).comp
        (Erdos1002.measurable_gaussOrbit (τ r))).mul
        (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
private theorem orbitProd_nonneg (τ : ℕ × (ℝ → ℝ) → ℕ)
    (l : List (ℕ × (ℝ → ℝ))) (h0 : ∀ r ∈ l, ∀ x, 0 ≤ r.2 x) (y : ℝ) :
    0 ≤ (l.map (fun r => r.2 (Erdos1002.gaussOrbit (τ r) y))).prod := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  exact h0 r hr _
private theorem orbitProd_le (τ : ℕ × (ℝ → ℝ) → ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∀ l : List (ℕ × (ℝ → ℝ)), (∀ r ∈ l, ∀ x, 0 ≤ r.2 x) →
      (∀ r ∈ l, ∀ x, r.2 x ≤ B) → ∀ y : ℝ,
      (l.map (fun r => r.2 (Erdos1002.gaussOrbit (τ r) y))).prod
        ≤ B ^ l.length := by
  intro l
  induction l with
  | nil => intro _ _ y; simp
  | cons r l ih =>
      intro h0 hbd y
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h1 : r.2 (Erdos1002.gaussOrbit (τ r) y) ≤ B :=
        hbd r (List.mem_cons_self ..) _
      have h2 := ih (fun s hs => h0 s (List.mem_cons_of_mem _ hs))
        (fun s hs => hbd s (List.mem_cons_of_mem _ hs)) y
      have h20 : 0 ≤ (l.map (fun r =>
          r.2 (Erdos1002.gaussOrbit (τ r) y))).prod :=
        orbitProd_nonneg τ l (fun s hs => h0 s (List.mem_cons_of_mem _ hs)) y
      have hB0 : (0 : ℝ) ≤ B := le_trans zero_le_one hB
      rw [pow_succ']
      exact mul_le_mul h1 h2 h20 hB0
theorem cylinder_future_decouple (w : List ℕ) (hw : ∀ q ∈ w, 0 < q)
    (hpos : 0 < (Erdos1002.gaussMeasure
      (Erdos1002.gaussHalfOpenPrefixCylinder w)).toReal)
    (M : ℕ) {Φ : ℝ → ℝ} (hΦm : Measurable Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    {B : ℝ} (hΦB : ∀ x, Φ x ≤ B) :
    ∫ α in Erdos1002.gaussHalfOpenPrefixCylinder w,
        Φ (Erdos1002.gaussOrbit (w.length + M) α) ∂Erdos1002.gaussMeasure
      ≤ (1 + 24 * (527 / 540 : ℝ) ^ M)
          * (Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w)).toReal
          * ∫ x, Φ x ∂Erdos1002.gaussMeasure := by
  obtain ⟨a, b, ha, hb, hrep⟩ :=
    TransferIdentity.exists_cylinder_condDensity' w hw hpos
  have hFm : Measurable fun y => Φ (Erdos1002.gaussOrbit M y) :=
    hΦm.comp (Erdos1002.measurable_gaussOrbit M)
  have hkey := hrep (fun y => Φ (Erdos1002.gaussOrbit M y)) hFm
  simp only [Transfer.condMean] at hkey
  have hnum := (div_eq_iff (ne_of_gt hpos)).mp hkey
  have hswap : ∫ α in Erdos1002.gaussHalfOpenPrefixCylinder w,
        Φ (Erdos1002.gaussOrbit (w.length + M) α) ∂Erdos1002.gaussMeasure
      = ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w,
          Φ (Erdos1002.gaussOrbit M (Erdos1002.gaussOrbit w.length x))
            ∂Erdos1002.gaussMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      show Φ (Erdos1002.gaussOrbit (w.length + M) x)
        = Φ (Erdos1002.gaussOrbit M (Erdos1002.gaussOrbit w.length x))
      rw [Nat.add_comm w.length M, gaussOrbit_add])
  have hadj : ∫ y, Transfer.kwonDensity a b y * Φ (Erdos1002.gaussOrbit M y)
        ∂Erdos1002.gaussMeasure
      = ∫ y, (Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b) y * Φ y
          ∂Erdos1002.gaussMeasure :=
    Erdos1002.integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate
      (Transfer.measurable_kwonDensity a b) hΦm
      (Transfer.kwonDensity_nonneg ha hb) (Transfer.kwonDensity_le ha hb) M
  have hb8 := Erdos1002.gaussTransfer_iterate_unit_bounds
    (Transfer.kwonDensity_nonneg ha hb) (Transfer.kwonDensity_le ha hb) M
  have hIntT : Integrable
      ((Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b))
      Erdos1002.gaussMeasure :=
    Erdos1002.integrable_gaussTransfer_iterate_of_unit_bounds
      (Transfer.measurable_kwonDensity a b)
      (Transfer.kwonDensity_nonneg ha hb) (Transfer.kwonDensity_le ha hb) M
  have hΦint : Integrable Φ Erdos1002.gaussMeasure :=
    Integrable.of_bound hΦm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 x)]; exact hΦB x)
  have hprodint : Integrable (fun y =>
      (Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b) y * Φ y)
      Erdos1002.gaussMeasure := by
    refine Integrable.of_bound
      (hIntT.aestronglyMeasurable.mul hΦm.aestronglyMeasurable) (8 * B) ?_
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb8.1 hycc),
      abs_of_nonneg (hΦ0 y)]
    exact mul_le_mul (hb8.2 hycc) (hΦB y) (hΦ0 y) (by norm_num)
  have hptwise : ∀ᵐ y ∂Erdos1002.gaussMeasure,
      (Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b) y * Φ y
        ≤ (1 + 24 * (527 / 540 : ℝ) ^ M) * Φ y := by
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have h1 := Erdos1002.abs_gaussTransfer_iterate_sub_integral_le
      (K := 24) (by norm_num) (Transfer.measurable_kwonDensity a b)
      (Transfer.kwonDensity_nonneg ha hb) (Transfer.kwonDensity_le ha hb)
      (Transfer.kwonDensity_lipschitz ha hb) M hycc
    rw [Transfer.kwonDensity_integral_eq_one ha hb] at h1
    have h2 := (abs_le.mp h1).2
    have h3 : (Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b) y
        ≤ 1 + 24 * (527 / 540 : ℝ) ^ M := by linarith
    exact mul_le_mul_of_nonneg_right h3 (hΦ0 y)
  have hmono : ∫ y,
        (Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b) y * Φ y
          ∂Erdos1002.gaussMeasure
      ≤ (1 + 24 * (527 / 540 : ℝ) ^ M)
          * ∫ x, Φ x ∂Erdos1002.gaussMeasure := by
    have h1 := integral_mono_ae hprodint (hΦint.const_mul _) hptwise
    rwa [integral_const_mul] at h1
  calc ∫ α in Erdos1002.gaussHalfOpenPrefixCylinder w,
        Φ (Erdos1002.gaussOrbit (w.length + M) α) ∂Erdos1002.gaussMeasure
      = (∫ y, Transfer.kwonDensity a b y * Φ (Erdos1002.gaussOrbit M y)
            ∂Erdos1002.gaussMeasure)
          * (Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w)).toReal := by
        rw [hswap]; exact hnum
    _ = (∫ y, (Erdos1002.gaussTransfer^[M]) (Transfer.kwonDensity a b) y * Φ y
            ∂Erdos1002.gaussMeasure)
          * (Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w)).toReal := by
        rw [hadj]
    _ ≤ ((1 + 24 * (527 / 540 : ℝ) ^ M) * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
          * (Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w)).toReal :=
        mul_le_mul_of_nonneg_right hmono ENNReal.toReal_nonneg
    _ = (1 + 24 * (527 / 540 : ℝ) ^ M)
          * (Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w)).toReal
          * ∫ x, Φ x ∂Erdos1002.gaussMeasure := by ring
theorem past_future_decouple (D M : ℕ) {P Φ : ℝ → ℝ}
    (hPm : Measurable P) (hP0 : ∀ x, 0 ≤ P x) {BP : ℝ} (hPB : ∀ x, P x ≤ BP)
    (hPdet : DigitDetermined D P)
    (hΦm : Measurable Φ) (hΦ0 : ∀ x, 0 ≤ Φ x) {BΦ : ℝ} (hΦB : ∀ x, Φ x ≤ BΦ) :
    ∫ α, P α * Φ (Erdos1002.gaussOrbit (D + M) α) ∂Erdos1002.gaussMeasure
      ≤ (1 + 24 * (527 / 540 : ℝ) ^ M)
          * (∫ x, P x ∂Erdos1002.gaussMeasure)
          * ∫ x, Φ x ∂Erdos1002.gaussMeasure := by
  classical
  have hBP0 : (0 : ℝ) ≤ BP := le_trans (hP0 0) (hPB 0)
  have hfm : Measurable fun α => P α * Φ (Erdos1002.gaussOrbit (D + M) α) :=
    hPm.mul (hΦm.comp (Erdos1002.measurable_gaussOrbit (D + M)))
  have hfint : Integrable
      (fun α => P α * Φ (Erdos1002.gaussOrbit (D + M) α))
      Erdos1002.gaussMeasure :=
    Integrable.of_bound hfm.aestronglyMeasurable (BP * BΦ)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP0 x) (hΦ0 _))]
        exact mul_le_mul (hPB x) (hΦB _) (hΦ0 _) hBP0)
  have hPint : Integrable P Erdos1002.gaussMeasure :=
    Integrable.of_bound hPm.aestronglyMeasurable BP
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hP0 x)]; exact hPB x)
  have hC0 : (0 : ℝ) ≤ 1 + 24 * (527 / 540 : ℝ) ^ M := by positivity
  have hcell : ∀ i : Erdos1002.GaussPrefixPartitionIndex D,
      ∫ x in Erdos1002.gaussPrefixPartitionCell D i,
          P x * Φ (Erdos1002.gaussOrbit (D + M) x) ∂Erdos1002.gaussMeasure
        ≤ ((1 + 24 * (527 / 540 : ℝ) ^ M)
              * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
            * ∫ x in Erdos1002.gaussPrefixPartitionCell D i, P x
                ∂Erdos1002.gaussMeasure := by
    intro i
    cases i with
    | none =>
        have h0cell : Erdos1002.gaussMeasure
            (Erdos1002.gaussPrefixPartitionCell D none) = 0 :=
          gaussMeasure_absCont
            (Erdos1002.volume_gaussPrefixPartitionCell_none D)
        rw [setIntegral_measure_zero _ h0cell,
          setIntegral_measure_zero _ h0cell, mul_zero]
    | some w =>
        have hae := cell_some_ae_eq D w
        rw [setIntegral_congr_set hae, setIntegral_congr_set hae]
        by_cases hH0 : Erdos1002.gaussMeasure
            (Erdos1002.gaussHalfOpenPrefixCylinder w.1) = 0
        · rw [setIntegral_measure_zero _ hH0,
            setIntegral_measure_zero _ hH0, mul_zero]
        · have hposH : 0 < (Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w.1)).toReal :=
            ENNReal.toReal_pos hH0 (measure_ne_top _ _)
          have hthm1 := cylinder_future_decouple w.1 w.2.2 hposH M hΦm hΦ0 hΦB
          rw [w.2.1] at hthm1
          have hGnull : Erdos1002.gaussMeasure
              {x : ℝ | ¬(x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x)} = 0 :=
            ae_iff.mp ae_gauss_unit_irrational
          have hHG : Erdos1002.gaussMeasure
              (Erdos1002.gaussHalfOpenPrefixCylinder w.1 ∩
                {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x}) ≠ 0 := by
            intro hzero
            apply hH0
            have hsub : Erdos1002.gaussHalfOpenPrefixCylinder w.1 ⊆
                (Erdos1002.gaussHalfOpenPrefixCylinder w.1 ∩
                  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x}) ∪
                {x : ℝ | ¬(x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x)} := by
              intro x hx
              by_cases hg : x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x
              · exact Set.mem_union_left _ ⟨hx, hg⟩
              · exact Set.mem_union_right _ hg
            have hle : Erdos1002.gaussMeasure
                  (Erdos1002.gaussHalfOpenPrefixCylinder w.1)
                ≤ Erdos1002.gaussMeasure
                    (Erdos1002.gaussHalfOpenPrefixCylinder w.1 ∩
                      {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x})
                  + Erdos1002.gaussMeasure
                      {x : ℝ | ¬(x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x)} :=
              (measure_mono hsub).trans (measure_union_le _ _)
            rw [hzero, hGnull, add_zero] at hle
            exact le_antisymm hle (zero_le)
          obtain ⟨α₀, hα₀⟩ := nonempty_of_measure_ne_zero hHG
          have horb : ∀ z : ℝ, z ∈ Ioo (0 : ℝ) 1 → Irrational z →
              ∀ k, Erdos1002.gaussOrbit k z ∈ Ioo (0 : ℝ) 1 := by
            intro z hz hirr k
            rw [← gaussIter_eq_gaussOrbit]
            exact gaussIter_mem_Ioo hz hirr k
          have hconst : ∀ x, x ∈ Erdos1002.gaussHalfOpenPrefixCylinder w.1 →
              x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x → P x = P α₀ := by
            intro x hxH hxG
            apply hPdet x α₀ hxG.1 hxG.2 hα₀.2.1 hα₀.2.2
            intro i hiD
            have hxd := (MixingBV.mem_halfOpen_iff w.1 x
              (horb x hxG.1 hxG.2)).mp hxH
            have hαd := (MixingBV.mem_halfOpen_iff w.1 α₀
              (horb α₀ hα₀.2.1 hα₀.2.2)).mp hα₀.1
            have hlen : i < w.1.length := by rw [w.2.1]; exact hiD
            rw [MixingBV.digit_eq_gaussDigitAt, MixingBV.digit_eq_gaussDigitAt,
              hxd i hlen, hαd i hlen]
          have hfH : ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1,
                P x * Φ (Erdos1002.gaussOrbit (D + M) x)
                  ∂Erdos1002.gaussMeasure
              = P α₀ * ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1,
                  Φ (Erdos1002.gaussOrbit (D + M) x)
                    ∂Erdos1002.gaussMeasure := by
            rw [← integral_const_mul]
            refine setIntegral_congr_ae
              (Erdos1002.measurableSet_gaussHalfOpenPrefixCylinder w.1) ?_
            filter_upwards [ae_gauss_unit_irrational] with x hxG hxH
            rw [hconst x hxH hxG]
          have hPH : ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1, P x
                ∂Erdos1002.gaussMeasure
              = P α₀ * (Erdos1002.gaussMeasure
                  (Erdos1002.gaussHalfOpenPrefixCylinder w.1)).toReal := by
            have h1 : ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1, P x
                  ∂Erdos1002.gaussMeasure
                = ∫ _ in Erdos1002.gaussHalfOpenPrefixCylinder w.1, P α₀
                    ∂Erdos1002.gaussMeasure := by
              refine setIntegral_congr_ae
                (Erdos1002.measurableSet_gaussHalfOpenPrefixCylinder w.1) ?_
              filter_upwards [ae_gauss_unit_irrational] with x hxG hxH
              rw [hconst x hxH hxG]
            rw [h1, setIntegral_const, smul_eq_mul, measureReal_def]
            ring
          calc ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1,
                P x * Φ (Erdos1002.gaussOrbit (D + M) x)
                  ∂Erdos1002.gaussMeasure
              = P α₀ * ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1,
                  Φ (Erdos1002.gaussOrbit (D + M) x)
                    ∂Erdos1002.gaussMeasure := hfH
            _ ≤ P α₀ * ((1 + 24 * (527 / 540 : ℝ) ^ M)
                  * (Erdos1002.gaussMeasure
                      (Erdos1002.gaussHalfOpenPrefixCylinder w.1)).toReal
                  * ∫ x, Φ x ∂Erdos1002.gaussMeasure) :=
                mul_le_mul_of_nonneg_left hthm1 (hP0 α₀)
            _ = ((1 + 24 * (527 / 540 : ℝ) ^ M)
                  * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
                  * (P α₀ * (Erdos1002.gaussMeasure
                      (Erdos1002.gaussHalfOpenPrefixCylinder w.1)).toReal) := by
                ring
            _ = ((1 + 24 * (527 / 540 : ℝ) ^ M)
                  * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
                  * ∫ x in Erdos1002.gaussHalfOpenPrefixCylinder w.1, P x
                      ∂Erdos1002.gaussMeasure := by
                rw [← hPH]
  have hm := fun i => Erdos1002.measurableSet_gaussPrefixPartitionCell D i
  have hd := Erdos1002.pairwise_disjoint_gaussPrefixPartitionCell D
  have hSf : Summable fun i : Erdos1002.GaussPrefixPartitionIndex D =>
      ∫ x in Erdos1002.gaussPrefixPartitionCell D i,
        P x * Φ (Erdos1002.gaussOrbit (D + M) x) ∂Erdos1002.gaussMeasure :=
    (hasSum_integral_iUnion hm hd hfint.integrableOn).summable
  have hSP : Summable fun i : Erdos1002.GaussPrefixPartitionIndex D =>
      ∫ x in Erdos1002.gaussPrefixPartitionCell D i, P x
        ∂Erdos1002.gaussMeasure :=
    (hasSum_integral_iUnion hm hd hPint.integrableOn).summable
  calc ∫ α, P α * Φ (Erdos1002.gaussOrbit (D + M) α) ∂Erdos1002.gaussMeasure
      = ∑' i : Erdos1002.GaussPrefixPartitionIndex D,
          ∫ x in Erdos1002.gaussPrefixPartitionCell D i,
            P x * Φ (Erdos1002.gaussOrbit (D + M) x)
              ∂Erdos1002.gaussMeasure :=
        integral_eq_tsum_partition D hfint
    _ ≤ ∑' i : Erdos1002.GaussPrefixPartitionIndex D,
          ((1 + 24 * (527 / 540 : ℝ) ^ M)
              * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
            * ∫ x in Erdos1002.gaussPrefixPartitionCell D i, P x
                ∂Erdos1002.gaussMeasure :=
        Summable.tsum_le_tsum hcell hSf (hSP.mul_left _)
    _ = ((1 + 24 * (527 / 540 : ℝ) ^ M)
            * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
          * ∑' i : Erdos1002.GaussPrefixPartitionIndex D,
              ∫ x in Erdos1002.gaussPrefixPartitionCell D i, P x
                ∂Erdos1002.gaussMeasure := tsum_mul_left
    _ = ((1 + 24 * (527 / 540 : ℝ) ^ M)
            * ∫ x, Φ x ∂Erdos1002.gaussMeasure)
          * ∫ x, P x ∂Erdos1002.gaussMeasure := by
        rw [← integral_eq_tsum_partition D hPint]
    _ = (1 + 24 * (527 / 540 : ℝ) ^ M)
          * (∫ x, P x ∂Erdos1002.gaussMeasure)
          * ∫ x, Φ x ∂Erdos1002.gaussMeasure := by ring
theorem separated_product_decouple (V M : ℕ)
    (bl : List (ℕ × (ℝ → ℝ)))
    (hmeas : ∀ p ∈ bl, Measurable p.2)
    (h0 : ∀ p ∈ bl, ∀ x, 0 ≤ p.2 x)
    {B : ℝ} (hB : 1 ≤ B) (hbd : ∀ p ∈ bl, ∀ x, p.2 x ≤ B)
    (hdet : ∀ p ∈ bl, DigitDetermined V p.2)
    (hsep : List.IsChain (fun p q : ℕ × (ℝ → ℝ) => p.1 + V + M ≤ q.1) bl) :
    ∫ α, (bl.map (fun p => p.2 (Erdos1002.gaussOrbit p.1 α))).prod
        ∂Erdos1002.gaussMeasure
      ≤ (1 + 24 * (527 / 540 : ℝ) ^ M) ^ bl.length
          * (bl.map (fun p => ∫ x, p.2 x ∂Erdos1002.gaussMeasure)).prod := by
  revert hmeas h0 hbd hdet hsep
  induction bl with
  | nil =>
      intro _ _ _ _ _
      simp
  | cons p rest ih =>
      intro hmeas h0 hbd hdet hsep
      have hpmem : p ∈ p :: rest := List.mem_cons_self ..
      have hmeas' : ∀ r ∈ rest, Measurable r.2 :=
        fun r hr => hmeas r (List.mem_cons_of_mem _ hr)
      have h0' : ∀ r ∈ rest, ∀ x, 0 ≤ r.2 x :=
        fun r hr => h0 r (List.mem_cons_of_mem _ hr)
      have hbd' : ∀ r ∈ rest, ∀ x, r.2 x ≤ B :=
        fun r hr => hbd r (List.mem_cons_of_mem _ hr)
      have hdet' : ∀ r ∈ rest, DigitDetermined V r.2 :=
        fun r hr => hdet r (List.mem_cons_of_mem _ hr)
      have hIH := ih hmeas' h0' hbd' hdet' hsep.of_cons
      have hS : ∀ r ∈ rest, p.1 + V + M ≤ r.1 :=
        isChain_head_le V M rest p hsep
      have hΨm : Measurable fun y => (rest.map (fun r =>
          r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M)) y))).prod :=
        measurable_orbitProd (fun r => r.1 - (p.1 + V + M)) rest hmeas'
      have hΨ0 : ∀ y, 0 ≤ (rest.map (fun r =>
          r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M)) y))).prod :=
        orbitProd_nonneg (fun r => r.1 - (p.1 + V + M)) rest h0'
      have hΨB : ∀ y, (rest.map (fun r =>
          r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M)) y))).prod
            ≤ B ^ rest.length :=
        orbitProd_le (fun r => r.1 - (p.1 + V + M)) hB rest h0' hbd'
      have hPbm : Measurable fun α => p.2 (Erdos1002.gaussOrbit p.1 α) :=
        (hmeas p hpmem).comp (Erdos1002.measurable_gaussOrbit p.1)
      have hPb0 : ∀ x, 0 ≤ p.2 (Erdos1002.gaussOrbit p.1 x) :=
        fun x => h0 p hpmem _
      have hPbB : ∀ x, p.2 (Erdos1002.gaussOrbit p.1 x) ≤ B :=
        fun x => hbd p hpmem _
      have hPbdet : DigitDetermined (p.1 + V)
          fun α => p.2 (Erdos1002.gaussOrbit p.1 α) := by
        intro x y hx hxirr hy hyirr hdig
        have hox : Erdos1002.gaussOrbit p.1 x ∈ Ioo (0 : ℝ) 1 := by
          rw [← gaussIter_eq_gaussOrbit]; exact gaussIter_mem_Ioo hx hxirr p.1
        have hoy : Erdos1002.gaussOrbit p.1 y ∈ Ioo (0 : ℝ) 1 := by
          rw [← gaussIter_eq_gaussOrbit]; exact gaussIter_mem_Ioo hy hyirr p.1
        have hix : Irrational (Erdos1002.gaussOrbit p.1 x) := by
          rw [← gaussIter_eq_gaussOrbit]; exact gaussIter_irrational hxirr p.1
        have hiy : Irrational (Erdos1002.gaussOrbit p.1 y) := by
          rw [← gaussIter_eq_gaussOrbit]; exact gaussIter_irrational hyirr p.1
        refine hdet p hpmem _ _ hox hix hoy hiy fun i hi => ?_
        rw [digit_shift, digit_shift]
        exact hdig (p.1 + i) (by omega)
      have hΨR : ∀ α, (rest.map (fun r =>
            r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M))
              (Erdos1002.gaussOrbit (p.1 + V + M) α)))).prod
          = (rest.map (fun r =>
              r.2 (Erdos1002.gaussOrbit r.1 α))).prod := by
        intro α
        congr 1
        refine List.map_congr_left fun r hr => ?_
        rw [← gaussOrbit_add, Nat.sub_add_cancel (hS r hr)]
      have hintPb : ∫ x, p.2 (Erdos1002.gaussOrbit p.1 x)
            ∂Erdos1002.gaussMeasure
          = ∫ x, p.2 x ∂Erdos1002.gaussMeasure :=
        integral_comp_gaussOrbit p.1 p.2 (hmeas p hpmem).aestronglyMeasurable
      have hintΨ : ∫ y, (rest.map (fun r =>
            r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M)) y))).prod
              ∂Erdos1002.gaussMeasure
          = ∫ α, (rest.map (fun r =>
              r.2 (Erdos1002.gaussOrbit r.1 α))).prod
                ∂Erdos1002.gaussMeasure := by
        rw [← integral_comp_gaussOrbit (p.1 + V + M) _
          hΨm.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun α => hΨR α)
      have hmain := past_future_decouple (p.1 + V) M hPbm hPb0 hPbB hPbdet
        hΨm hΨ0 hΨB
      have hgoal_lhs : ∫ α, ((p :: rest).map (fun q =>
            q.2 (Erdos1002.gaussOrbit q.1 α))).prod ∂Erdos1002.gaussMeasure
          = ∫ α, p.2 (Erdos1002.gaussOrbit p.1 α) *
              (rest.map (fun r =>
                r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M))
                  (Erdos1002.gaussOrbit (p.1 + V + M) α)))).prod
                ∂Erdos1002.gaussMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
        simp only [List.map_cons, List.prod_cons]
        rw [← hΨR α]
      have hintp0 : 0 ≤ ∫ x, p.2 x ∂Erdos1002.gaussMeasure :=
        integral_nonneg fun x => h0 p hpmem x
      have hC0 : (0 : ℝ) ≤ 1 + 24 * (527 / 540 : ℝ) ^ M := by positivity
      calc ∫ α, ((p :: rest).map (fun q =>
            q.2 (Erdos1002.gaussOrbit q.1 α))).prod ∂Erdos1002.gaussMeasure
          = ∫ α, p.2 (Erdos1002.gaussOrbit p.1 α) *
              (rest.map (fun r =>
                r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M))
                  (Erdos1002.gaussOrbit (p.1 + V + M) α)))).prod
                ∂Erdos1002.gaussMeasure := hgoal_lhs
        _ ≤ (1 + 24 * (527 / 540 : ℝ) ^ M)
              * (∫ x, p.2 (Erdos1002.gaussOrbit p.1 x)
                  ∂Erdos1002.gaussMeasure)
              * ∫ y, (rest.map (fun r =>
                  r.2 (Erdos1002.gaussOrbit (r.1 - (p.1 + V + M)) y))).prod
                    ∂Erdos1002.gaussMeasure := hmain
        _ = (1 + 24 * (527 / 540 : ℝ) ^ M)
              * (∫ x, p.2 x ∂Erdos1002.gaussMeasure)
              * ∫ α, (rest.map (fun r =>
                  r.2 (Erdos1002.gaussOrbit r.1 α))).prod
                    ∂Erdos1002.gaussMeasure := by
            rw [hintPb, hintΨ]
        _ ≤ (1 + 24 * (527 / 540 : ℝ) ^ M)
              * (∫ x, p.2 x ∂Erdos1002.gaussMeasure)
              * ((1 + 24 * (527 / 540 : ℝ) ^ M) ^ rest.length
                  * (rest.map (fun q =>
                      ∫ x, q.2 x ∂Erdos1002.gaussMeasure)).prod) :=
            mul_le_mul_of_nonneg_left hIH (mul_nonneg hC0 hintp0)
        _ = (1 + 24 * (527 / 540 : ℝ) ^ M) ^ (rest.length + 1)
              * ((∫ x, p.2 x ∂Erdos1002.gaussMeasure)
                  * (rest.map (fun q =>
                      ∫ x, q.2 x ∂Erdos1002.gaussMeasure)).prod) := by
            ring
        _ = (1 + 24 * (527 / 540 : ℝ) ^ M) ^ (p :: rest).length
              * ((p :: rest).map (fun q =>
                  ∫ x, q.2 x ∂Erdos1002.gaussMeasure)).prod := by
            simp [List.map_cons, List.prod_cons, List.length_cons]
end LargeDeviation
end
section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
namespace NatExtMixing
theorem gauss_correlation_le {A K : ℝ} {F : ℝ → ℝ} (hK : 0 ≤ K)
    (hFm : Measurable F) (hF0 : Erdos1002.GaussUnitNonnegative F)
    (hFA : Erdos1002.GaussUnitUpperBound A F)
    (hFL : Erdos1002.GaussUnitLipschitzBound K F)
    {G : ℝ → ℝ} (hGm : Measurable G) {M : ℝ} (hGb : ∀ x, |G x| ≤ M) (q : ℕ) :
    |(∫ x, F x * G (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
        - (∫ x, F x ∂Erdos1002.gaussMeasure) * ∫ x, G x ∂Erdos1002.gaussMeasure|
      ≤ (527 / 540 : ℝ) ^ q * K * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hGb 0)
  have hA0 : (0:ℝ) ≤ A := le_trans (hF0 (⟨le_refl 0, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1))
    (hFA (⟨le_refl 0, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1))
  have hadj := Erdos1002.integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate
    hFm hGm hF0 hFA q
  have hb := Erdos1002.gaussTransfer_iterate_unit_bounds hF0 hFA q
  have hIntT : Integrable ((Erdos1002.gaussTransfer^[q]) F) Erdos1002.gaussMeasure :=
    Erdos1002.integrable_gaussTransfer_iterate_of_unit_bounds hFm hF0 hFA q
  have hGint : Integrable G Erdos1002.gaussMeasure :=
    Integrable.of_bound hGm.aestronglyMeasurable M
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hGb x))
  have hprodint : Integrable
      (fun y => (Erdos1002.gaussTransfer^[q]) F y * G y) Erdos1002.gaussMeasure := by
    refine Integrable.of_bound (hIntT.aestronglyMeasurable.mul hGm.aestronglyMeasurable)
      (A * M) ?_
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hGb y) (abs_nonneg _) hA0
    rw [abs_of_nonneg (hb.1 hycc)]
    exact hb.2 hycc
  have hkey : ∀ y ∈ Icc (0:ℝ) 1,
      |(Erdos1002.gaussTransfer^[q]) F y - ∫ x, F x ∂Erdos1002.gaussMeasure|
        ≤ (527 / 540 : ℝ) ^ q * K :=
    fun y hy => Erdos1002.abs_gaussTransfer_iterate_sub_integral_le hK hFm hF0 hFA hFL q hy
  rw [hadj]
  have hdiff : (∫ y, (Erdos1002.gaussTransfer^[q]) F y * G y ∂Erdos1002.gaussMeasure)
        - (∫ x, F x ∂Erdos1002.gaussMeasure) * ∫ x, G x ∂Erdos1002.gaussMeasure
      = ∫ y, ((Erdos1002.gaussTransfer^[q]) F y - ∫ x, F x ∂Erdos1002.gaussMeasure)
          * G y ∂Erdos1002.gaussMeasure := by
    rw [← integral_const_mul, ← integral_sub hprodint (hGint.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall (fun y => by ring))
  rw [hdiff, ← Real.norm_eq_abs]
  have hcst : ∀ᵐ y ∂Erdos1002.gaussMeasure,
      ‖((Erdos1002.gaussTransfer^[q]) F y - ∫ x, F x ∂Erdos1002.gaussMeasure) * G y‖
        ≤ (527 / 540 : ℝ) ^ q * K * M := by
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0:ℝ) 1 := ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hkey y hycc) (hGb y) (abs_nonneg _) (by positivity)
  calc ‖∫ y, ((Erdos1002.gaussTransfer^[q]) F y - ∫ x, F x ∂Erdos1002.gaussMeasure)
          * G y ∂Erdos1002.gaussMeasure‖
      ≤ (527 / 540 : ℝ) ^ q * K * M
          * (Erdos1002.gaussMeasure univ).toReal := norm_integral_le_of_norm_le_const hcst
    _ = (527 / 540 : ℝ) ^ q * K * M := by
        rw [measure_univ]
        simp
end NatExtMixing
end
section
open Set MeasureTheory
namespace LargeDeviation
private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + -b| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le a (-b)
    _ = |a| + |b| := by rw [abs_neg]
private lemma ae_orbit_mem (q : ℕ) :
    ∀ᵐ x ∂Erdos1002.gaussMeasure, Erdos1002.gaussOrbit q x ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_gauss_unit_irrational] with x hx
  rw [← gaussIter_eq_gaussOrbit]
  exact gaussIter_mem_Ioo hx.1 hx.2 q
private lemma sq_log_le_rpow {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (Real.log x) ^ 2 ≤ 16 * x ^ (-(1 / 2) : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (-(1 / 4) : ℝ))
  rw [Real.log_rpow hx0] at h
  have hp : (0 : ℝ) < x ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hneg : -Real.log x ≤ 4 * x ^ (-(1 / 4) : ℝ) := by linarith
  have hl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  have hsq : (x ^ (-(1 / 4) : ℝ)) ^ 2 = x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (-(1 / 4) : ℝ)) 2, ← Real.rpow_mul hx0.le]
    norm_num
  have hmul : (-Real.log x) * (-Real.log x)
      ≤ (4 * x ^ (-(1 / 4) : ℝ)) * (4 * x ^ (-(1 / 4) : ℝ)) :=
    mul_le_mul hneg hneg hl (by positivity)
  calc (Real.log x) ^ 2 = (-Real.log x) * (-Real.log x) := by ring
    _ ≤ (4 * x ^ (-(1 / 4) : ℝ)) * (4 * x ^ (-(1 / 4) : ℝ)) := hmul
    _ = 16 * (x ^ (-(1 / 4) : ℝ)) ^ 2 := by ring
    _ = 16 * x ^ (-(1 / 2) : ℝ) := by rw [hsq]
private lemma integrableOn_rpow_half {ε : ℝ} (hε0 : 0 < ε) :
    IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioc (0 : ℝ) ε) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
private lemma integrableOn_sq_log_unit :
    IntegrableOn (fun x : ℝ => (Real.log x) ^ 2) (Ioc (0 : ℝ) 1) volume := by
  apply Integrable.mono' ((integrableOn_rpow_half one_pos).const_mul 16)
    ((Real.measurable_log.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_log_le_rpow hx.1 hx.2
private lemma integral_rpow_Ioc {ε : ℝ} (hε0 : 0 < ε) :
    ∫ x in Ioc (0 : ℝ) ε, x ^ (-(1 / 2) : ℝ) = 2 * Real.sqrt ε := by
  rw [← intervalIntegral.integral_of_le hε0.le]
  rw [integral_rpow (Or.inl (by norm_num))]
  have h1 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.sqrt_eq_rpow]
  ring
private lemma setIntegral_sq_log_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in Ioc (0 : ℝ) ε, (Real.log x) ^ 2 ≤ 32 * Real.sqrt ε := by
  have hint1 : IntegrableOn (fun x : ℝ => (Real.log x) ^ 2) (Ioc (0 : ℝ) ε) volume :=
    integrableOn_sq_log_unit.mono_set (Ioc_subset_Ioc_right hε1)
  have hint2 : IntegrableOn (fun x : ℝ => 16 * x ^ (-(1 / 2) : ℝ)) (Ioc (0 : ℝ) ε) volume :=
    (integrableOn_rpow_half hε0).const_mul 16
  calc ∫ x in Ioc (0 : ℝ) ε, (Real.log x) ^ 2
      ≤ ∫ x in Ioc (0 : ℝ) ε, 16 * x ^ (-(1 / 2) : ℝ) := by
        refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun x hx => ?_
        exact sq_log_le_rpow hx.1 (le_trans hx.2 hε1)
    _ = 16 * ∫ x in Ioc (0 : ℝ) ε, x ^ (-(1 / 2) : ℝ) := integral_const_mul 16 _
    _ = 16 * (2 * Real.sqrt ε) := by rw [integral_rpow_Ioc hε0]
    _ = 32 * Real.sqrt ε := by ring
private lemma gaussMeasure_le_smul :
    Erdos1002.gaussMeasure
      ≤ ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [Erdos1002.gaussMeasure_eq_volume_withDensity,
    show Erdos1002.gaussDensity
        = (Ioc (0 : ℝ) 1).indicator Erdos1002.gaussDensityCore from rfl,
    withDensity_indicator measurableSet_Ioc]
  calc (volume.restrict (Ioc (0 : ℝ) 1)).withDensity Erdos1002.gaussDensityCore
      ≤ (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
          (fun _ => ENNReal.ofReal (3 / 2)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        show Erdos1002.gaussDensityCore x ≤ ENNReal.ofReal (3 / 2)
        rw [show Erdos1002.gaussDensityCore x
            = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) from rfl]
        apply ENNReal.ofReal_le_ofReal
        have hl := Real.log_two_gt_d9
        have hd : (2 : ℝ) / 3 ≤ Real.log 2 * (1 + x) := by nlinarith [hx.1, hx.2]
        calc 1 / (Real.log 2 * (1 + x)) ≤ 1 / ((2 : ℝ) / 3) :=
              one_div_le_one_div_of_le (by norm_num) hd
          _ = 3 / 2 := by norm_num
    _ = ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1) :=
        withDensity_const _
private lemma integrable_gauss {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc (0 : ℝ) 1) volume) :
    Integrable f Erdos1002.gaussMeasure :=
  Integrable.of_measure_le_smul ENNReal.ofReal_ne_top gaussMeasure_le_smul hf
private lemma integral_gauss_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc (0 : ℝ) 1) volume)
    (h0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ f x) :
    ∫ x, f x ∂Erdos1002.gaussMeasure ≤ (3 / 2) * ∫ x in Ioc (0 : ℝ) 1, f x := by
  have h0' : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ h0)
  calc ∫ x, f x ∂Erdos1002.gaussMeasure
      ≤ ∫ x, f x ∂(ENNReal.ofReal (3 / 2) • volume.restrict (Ioc (0 : ℝ) 1)) :=
        integral_mono_measure gaussMeasure_le_smul (Measure.ae_smul_measure h0' _)
          (hf.smul_measure ENNReal.ofReal_ne_top)
    _ = (3 / 2) * ∫ x in Ioc (0 : ℝ) 1, f x := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
private lemma integral_gauss_sq_log_le : ∫ x, (Real.log x) ^ 2 ∂Erdos1002.gaussMeasure ≤ 48 := by
  calc ∫ x, (Real.log x) ^ 2 ∂Erdos1002.gaussMeasure
      ≤ (3 / 2) * ∫ x in Ioc (0 : ℝ) 1, (Real.log x) ^ 2 :=
        integral_gauss_le integrableOn_sq_log_unit (fun x _ => sq_nonneg _)
    _ ≤ (3 / 2) * (32 * Real.sqrt 1) :=
        mul_le_mul_of_nonneg_left (setIntegral_sq_log_le one_pos le_rfl) (by norm_num)
    _ = 48 := by rw [Real.sqrt_one]; norm_num
private lemma integral_gauss_indicator_sq_log_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x, (Ioc (0 : ℝ) ε).indicator (fun y => (Real.log y) ^ 2) x ∂Erdos1002.gaussMeasure
      ≤ 48 * Real.sqrt ε := by
  have hind : IntegrableOn ((Ioc (0 : ℝ) ε).indicator fun y => (Real.log y) ^ 2)
      (Ioc (0 : ℝ) 1) volume :=
    integrableOn_sq_log_unit.indicator measurableSet_Ioc
  have h0 : ∀ x ∈ Ioc (0 : ℝ) 1,
      0 ≤ (Ioc (0 : ℝ) ε).indicator (fun y => (Real.log y) ^ 2) x :=
    fun x _ => indicator_nonneg (fun y _ => sq_nonneg _) x
  calc ∫ x, (Ioc (0 : ℝ) ε).indicator (fun y => (Real.log y) ^ 2) x ∂Erdos1002.gaussMeasure
      ≤ (3 / 2) * ∫ x in Ioc (0 : ℝ) 1,
          (Ioc (0 : ℝ) ε).indicator (fun y => (Real.log y) ^ 2) x :=
        integral_gauss_le hind h0
    _ = (3 / 2) * ∫ x in Ioc (0 : ℝ) 1 ∩ Ioc (0 : ℝ) ε, (Real.log x) ^ 2 := by
        rw [setIntegral_indicator measurableSet_Ioc]
    _ = (3 / 2) * ∫ x in Ioc (0 : ℝ) ε, (Real.log x) ^ 2 := by
        rw [inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hε1)]
    _ ≤ (3 / 2) * (32 * Real.sqrt ε) :=
        mul_le_mul_of_nonneg_left (setIntegral_sq_log_le hε0 hε1) (by norm_num)
    _ = 48 * Real.sqrt ε := by ring
private lemma integrable_of_unit_bound {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ B) : Integrable f Erdos1002.gaussMeasure := by
  refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_gauss_unit_irrational] with x hx
  rw [Real.norm_eq_abs]
  exact hb x hx.1
private lemma integrable_comp_orbit {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ B) (q : ℕ) :
    Integrable (fun x => f (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure := by
  refine (integrable_const B).mono'
    ((hm.comp (Erdos1002.measurable_gaussOrbit q)).aestronglyMeasurable) ?_
  filter_upwards [ae_orbit_mem q] with x hx
  rw [Real.norm_eq_abs]
  exact hb _ hx
private lemma integrable_mul_orbit {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    {Bf Bg : ℝ} (hbf : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ Bf)
    (hbg : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ Bg) (q : ℕ) :
    Integrable (fun x => f x * g (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure := by
  have hBf : 0 ≤ Bf := le_trans (abs_nonneg _) (hbf (1 / 2) (by norm_num))
  refine (integrable_const (Bf * Bg)).mono'
    ((hfm.mul (hgm.comp (Erdos1002.measurable_gaussOrbit q))).aestronglyMeasurable) ?_
  filter_upwards [ae_gauss_unit_irrational, ae_orbit_mem q] with x hx hTx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbf x hx.1) (hbg _ hTx) (abs_nonneg _) hBf
private lemma integrable_orbit_mul_orbit {f : ℝ → ℝ} (hfm : Measurable f)
    {B : ℝ} (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ B) (a b : ℕ) :
    Integrable (fun x => f (Erdos1002.gaussOrbit a x) * f (Erdos1002.gaussOrbit b x)) Erdos1002.gaussMeasure := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb (1 / 2) (by norm_num))
  refine (integrable_const (B * B)).mono'
    (((hfm.comp (Erdos1002.measurable_gaussOrbit a)).mul
      (hfm.comp (Erdos1002.measurable_gaussOrbit b))).aestronglyMeasurable) ?_
  filter_upwards [ae_orbit_mem a, ae_orbit_mem b] with x ha hb'
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb _ ha) (hb _ hb') (abs_nonneg _) hB
private lemma integral_comp_orbit_eq (f : ℝ → ℝ) (hm : Measurable f) (q : ℕ) :
    ∫ x, f (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure = ∫ x, f x ∂Erdos1002.gaussMeasure :=
  integral_comp_gaussOrbit q f hm.aestronglyMeasurable
private lemma integral_sq_comp_orbit (g : ℝ → ℝ) (hgm : Measurable g) (q : ℕ) :
    ∫ x, g (Erdos1002.gaussOrbit q x) ^ 2 ∂Erdos1002.gaussMeasure = ∫ x, g x ^ 2 ∂Erdos1002.gaussMeasure :=
  integral_comp_gaussOrbit q (fun y => g y ^ 2) ((hgm.pow_const 2).aestronglyMeasurable)
private lemma amgm {t : ℝ} (ht : 0 < t) {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a * b ≤ (t * a ^ 2 + (1 / t) * b ^ 2) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h1 : 0 ≤ (1 / t) * (t * a - b) ^ 2 := by positivity
  have h2 : (1 / t) * (t * a - b) ^ 2 = t * a ^ 2 + (1 / t) * b ^ 2 - 2 * (a * b) := by
    field_simp
    ring
  linarith
private lemma abs_integral_le_amgm {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ}
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ B) {t : ℝ} (ht : 0 < t) :
    |∫ x, f x ∂Erdos1002.gaussMeasure| ≤ (t * ∫ x, f x ^ 2 ∂Erdos1002.gaussMeasure + 1 / t) / 2 := by
  have hint : Integrable f Erdos1002.gaussMeasure := integrable_of_unit_bound hm hb
  have hint2 : Integrable (fun x => f x ^ 2) Erdos1002.gaussMeasure := by
    refine integrable_of_unit_bound (hm.pow_const 2) (B := B ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (f x), hb x hx]
  calc |∫ x, f x ∂Erdos1002.gaussMeasure| ≤ ∫ x, |f x| ∂Erdos1002.gaussMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ x, (t * f x ^ 2 + 1 / t) / 2 ∂Erdos1002.gaussMeasure := by
        refine integral_mono hint.abs
          (((hint2.const_mul t).add (integrable_const _)).div_const 2) fun x => ?_
        have h := amgm ht (abs_nonneg (f x)) (zero_le_one)
        rw [mul_one, one_pow, mul_one, sq_abs] at h
        exact h
    _ = (t * ∫ x, f x ^ 2 ∂Erdos1002.gaussMeasure + 1 / t) / 2 := by
        rw [integral_div, integral_add (hint2.const_mul t) (integrable_const _),
          integral_const_mul, integral_const]
        simp
private lemma abs_integral_mul_orbit_le {f g : ℝ → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) {Bf Bg : ℝ} (hbf : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ Bf)
    (hbg : ∀ x ∈ Ioo (0 : ℝ) 1, |g x| ≤ Bg) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    |∫ x, f x * g (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure|
      ≤ (t * ∫ x, f x ^ 2 ∂Erdos1002.gaussMeasure + (1 / t) * ∫ x, g x ^ 2 ∂Erdos1002.gaussMeasure) / 2 := by
  have hIfg : Integrable (fun x => f x * g (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
    integrable_mul_orbit hfm hgm hbf hbg q
  have hIf2 : Integrable (fun x => f x ^ 2) Erdos1002.gaussMeasure := by
    refine integrable_of_unit_bound (hfm.pow_const 2) (B := Bf ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (f x), hbf x hx]
  have hbg2 : ∀ x ∈ Ioo (0 : ℝ) 1, |g x ^ 2| ≤ Bg ^ 2 := fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (g x), hbg x hx]
  have hIg2T : Integrable (fun x => g (Erdos1002.gaussOrbit q x) ^ 2) Erdos1002.gaussMeasure :=
    integrable_comp_orbit (hgm.pow_const 2) hbg2 q
  calc |∫ x, f x * g (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure|
      ≤ ∫ x, |f x * g (Erdos1002.gaussOrbit q x)| ∂Erdos1002.gaussMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ x, (t * f x ^ 2 + (1 / t) * g (Erdos1002.gaussOrbit q x) ^ 2) / 2 ∂Erdos1002.gaussMeasure := by
        refine integral_mono hIfg.abs
          (((hIf2.const_mul t).add (hIg2T.const_mul (1 / t))).div_const 2) fun x => ?_
        have h := amgm ht (abs_nonneg (f x)) (abs_nonneg (g (Erdos1002.gaussOrbit q x)))
        rw [sq_abs, sq_abs] at h
        calc |f x * g (Erdos1002.gaussOrbit q x)| = |f x| * |g (Erdos1002.gaussOrbit q x)| := abs_mul _ _
          _ ≤ _ := h
    _ = (t * ∫ x, f x ^ 2 ∂Erdos1002.gaussMeasure + (1 / t) * ∫ x, g (Erdos1002.gaussOrbit q x) ^ 2 ∂Erdos1002.gaussMeasure) / 2 := by
        rw [integral_div, integral_add (hIf2.const_mul t) (hIg2T.const_mul (1 / t)),
          integral_const_mul, integral_const_mul]
    _ = (t * ∫ x, f x ^ 2 ∂Erdos1002.gaussMeasure + (1 / t) * ∫ x, g x ^ 2 ∂Erdos1002.gaussMeasure) / 2 := by
        rw [integral_sq_comp_orbit g hgm q]
theorem integral_capLog_sq_le (u : ℝ) (hu : 0 ≤ u) :
    ∫ x, (capLog u x) ^ 2 ∂Erdos1002.gaussMeasure ≤ 128 := by
  have hlam2 : lyapunov < 2 := lyapunov_lt_two
  have hlam0 : 0 < lyapunov := lyapunov_pos'
  have hcap_int : Integrable (fun x => (capLog u x) ^ 2) Erdos1002.gaussMeasure := by
    refine integrable_of_unit_bound ((measurable_capLog u).pow_const 2)
      (B := (u + 2) ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h := le_trans (abs_capLog_le hu hx.2.le) (by linarith : u + lyapunov ≤ u + 2)
    nlinarith only [abs_nonneg (capLog u x), h, hu]
  have hlog_int : Integrable (fun x => (Real.log x) ^ 2) Erdos1002.gaussMeasure :=
    integrable_gauss integrableOn_sq_log_unit
  have hpt : ∀ᵐ x ∂Erdos1002.gaussMeasure, (capLog u x) ^ 2 ≤ 8 + 2 * (Real.log x) ^ 2 := by
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
    have h1 : -lyapunov ≤ capLog u x := neg_lyapunov_le_capLog hu hx.2
    have h2 : capLog u x ≤ flog x := capLog_le_flog hx.1
    have h3 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    unfold flog at h2
    have hf1 : 0 ≤ 2 - Real.log x - capLog u x := by linarith
    have hf2 : 0 ≤ 2 - Real.log x + capLog u x := by linarith
    nlinarith only [mul_nonneg hf1 hf2, sq_nonneg (2 + Real.log x), hf1, hf2]
  calc ∫ x, (capLog u x) ^ 2 ∂Erdos1002.gaussMeasure
      ≤ ∫ x, (8 + 2 * (Real.log x) ^ 2) ∂Erdos1002.gaussMeasure :=
        integral_mono_ae hcap_int ((integrable_const 8).add (hlog_int.const_mul 2)) hpt
    _ = 8 + 2 * ∫ x, (Real.log x) ^ 2 ∂Erdos1002.gaussMeasure := by
        rw [integral_add (integrable_const _) (hlog_int.const_mul 2),
          integral_const_mul, integral_const]
        simp
    _ ≤ 8 + 2 * 48 := by
        have h := integral_gauss_sq_log_le
        linarith
    _ ≤ 128 := by norm_num
private lemma abs_min_one_sub_min_one (x y : ℝ) : |min x 1 - min y 1| ≤ |x - y| := by
  rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_right hy]
    simp
private def capC (w x : ℝ) : ℝ := capLog w (min x 1)
private lemma measurable_capC (w : ℝ) : Measurable (capC w) :=
  (measurable_capLog w).comp (measurable_id.min measurable_const)
private lemma capC_eq {w x : ℝ} (hx : x ≤ 1) : capC w x = capLog w x := by
  unfold capC
  rw [min_eq_left hx]
private lemma abs_capC_le {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : |capC w x| ≤ w + lyapunov :=
  abs_capLog_le hw (min_le_right x 1)
private lemma neg_lyapunov_le_capC {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    -lyapunov ≤ capC w x :=
  neg_lyapunov_le_capLog hw (min_le_right x 1)
private lemma capC_le_cap (w x : ℝ) : capC w x ≤ w := capLog_le_cap w _
private lemma abs_capC_sub_capC_le (w x y : ℝ) :
    |capC w x - capC w y| ≤ Real.exp (w + lyapunov) * |x - y| :=
  le_trans (abs_capLog_sub_capLog_le w _ _)
    (mul_le_mul_of_nonneg_left (abs_min_one_sub_min_one x y) (Real.exp_pos _).le)
private def capF (w x : ℝ) : ℝ := capC w x + lyapunov
private lemma cov_capLog_le {w : ℝ} (hw : 0 ≤ w) (q : ℕ) :
    |(∫ x, capLog w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure) - (∫ x, capLog w x ∂Erdos1002.gaussMeasure) ^ 2|
      ≤ (527 / 540 : ℝ) ^ q * (Real.exp (w + lyapunov) * (w + 2)) := by
  have hlam2 : lyapunov < 2 := lyapunov_lt_two
  have hlam0 : 0 < lyapunov := lyapunov_pos'
  have hGb : ∀ x, |capC w x| ≤ w + 2 := fun x =>
    le_trans (abs_capC_le hw x) (by linarith)
  have hFm : Measurable (capF w) := (measurable_capC w).add measurable_const
  have hF0 : Erdos1002.GaussUnitNonnegative (capF w) := by
    intro x _
    unfold capF
    linarith [neg_lyapunov_le_capC hw x]
  have hFA : Erdos1002.GaussUnitUpperBound (w + 4) (capF w) := by
    intro x _
    unfold capF
    linarith [capC_le_cap w x]
  have hFL : Erdos1002.GaussUnitLipschitzBound (Real.exp (w + lyapunov)) (capF w) := by
    intro x _ y _
    have he : capF w x - capF w y = capC w x - capC w y := by unfold capF; ring
    rw [he]
    exact abs_capC_sub_capC_le w x y
  have hcorr := NatExtMixing.gauss_correlation_le (Real.exp_pos (w + lyapunov)).le
    hFm hF0 hFA hFL (measurable_capC w) hGb q
  have hbC : ∀ x ∈ Ioo (0 : ℝ) 1, |capC w x| ≤ w + 2 := fun x _ => hGb x
  have hintC : Integrable (capC w) Erdos1002.gaussMeasure := integrable_of_unit_bound (measurable_capC w) hbC
  have hintCT : Integrable (fun x => capC w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
    integrable_comp_orbit (measurable_capC w) hbC q
  have hintCC : Integrable (fun x => capC w x * capC w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
    integrable_mul_orbit (measurable_capC w) (measurable_capC w) hbC hbC q
  have hstat : ∫ x, capC w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure = ∫ x, capC w x ∂Erdos1002.gaussMeasure :=
    integral_comp_orbit_eq (capC w) (measurable_capC w) q
  have hFsplit : ∫ x, capF w x * capC w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure
      = (∫ x, capC w x * capC w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure) + lyapunov * ∫ x, capC w x ∂Erdos1002.gaussMeasure := by
    rw [show (fun x => capF w x * capC w (Erdos1002.gaussOrbit q x))
        = fun x => capC w x * capC w (Erdos1002.gaussOrbit q x) + lyapunov * capC w (Erdos1002.gaussOrbit q x) from
      funext fun x => by unfold capF; ring]
    rw [integral_add hintCC (hintCT.const_mul lyapunov), integral_const_mul, hstat]
  have hFint : ∫ x, capF w x ∂Erdos1002.gaussMeasure = (∫ x, capC w x ∂Erdos1002.gaussMeasure) + lyapunov := by
    rw [show (fun x => capF w x) = fun x => capC w x + lyapunov from
      funext fun x => rfl]
    rw [integral_add hintC (integrable_const _), integral_const]
    simp
  have hswap1 : ∫ x, capLog w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure
      = ∫ x, capC w x * capC w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [Erdos1002.gaussMeasure_unit_ae, ae_orbit_mem q] with x hx hTx
    rw [capC_eq hx.2, capC_eq hTx.2.le]
  have hswap2 : ∫ x, capLog w x ∂Erdos1002.gaussMeasure = ∫ x, capC w x ∂Erdos1002.gaussMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
    rw [capC_eq hx.2]
  calc |(∫ x, capLog w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure) - (∫ x, capLog w x ∂Erdos1002.gaussMeasure) ^ 2|
      = |(∫ x, capF w x * capC w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
          - (∫ x, capF w x ∂Erdos1002.gaussMeasure) * ∫ x, capC w x ∂Erdos1002.gaussMeasure| := by
        rw [hswap1, hswap2, hFsplit, hFint]
        congr 1
        ring
    _ ≤ (527 / 540 : ℝ) ^ q * Real.exp (w + lyapunov) * (w + 2) := hcorr
    _ = (527 / 540 : ℝ) ^ q * (Real.exp (w + lyapunov) * (w + 2)) := mul_assoc _ _ _
private def dcap (u w x : ℝ) : ℝ := capLog u x - capLog w x
private lemma measurable_dcap (u w : ℝ) : Measurable (dcap u w) :=
  (measurable_capLog u).sub (measurable_capLog w)
private lemma integral_sq_dcap_le {u w : ℝ} (hw : 0 ≤ w) (hwu : w ≤ u) :
    ∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure ≤ 48 * Real.exp (-(w / 2)) := by
  have hlam0 : 0 < lyapunov := lyapunov_pos'
  have hlam2 : lyapunov < 2 := lyapunov_lt_two
  set ε := Real.exp (-(w + lyapunov)) with hε_def
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := by
    rw [hε_def]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hpt : ∀ᵐ x ∂Erdos1002.gaussMeasure, dcap u w x ^ 2
      ≤ (Ioc (0 : ℝ) ε).indicator (fun y => (Real.log y) ^ 2) x := by
    filter_upwards [Erdos1002.gaussMeasure_unit_ae] with x hx
    by_cases hxε : x ≤ ε
    · have hmem : x ∈ Ioc (0 : ℝ) ε := ⟨hx.1, hxε⟩
      rw [Set.indicator_of_mem hmem]
      have h1 : capLog w x ≤ capLog u x := capLog_mono_cap hwu x
      have h2 : capLog u x ≤ flog x := capLog_le_flog hx.1
      have h3 : -lyapunov ≤ capLog w x := neg_lyapunov_le_capLog hw hx.2
      have h5 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
      unfold flog at h2
      have h4 : dcap u w x ≤ -Real.log x := by unfold dcap; linarith
      have h6 : 0 ≤ dcap u w x := by unfold dcap; linarith
      calc dcap u w x ^ 2 ≤ (-Real.log x) ^ 2 := by nlinarith only [h1, h4, h2, h3, h6]
        _ = (Real.log x) ^ 2 := by ring
    · push_neg at hxε
      rw [Set.indicator_of_notMem (fun h => (not_le.mpr hxε) h.2)]
      have hlogx : -(w + lyapunov) ≤ Real.log x := by
        have h := Real.log_le_log hε0 hxε.le
        rwa [hε_def, Real.log_exp] at h
      have hflog : flog x ≤ w := by unfold flog; linarith
      have hzero : dcap u w x = 0 := by
        unfold dcap
        rw [capLog_eq_min hx.1, capLog_eq_min hx.1,
          min_eq_left (le_trans hflog hwu), min_eq_left hflog, sub_self]
      rw [hzero]
      norm_num
  have hd_int : Integrable (fun x => dcap u w x ^ 2) Erdos1002.gaussMeasure := by
    refine integrable_of_unit_bound ((measurable_dcap u w).pow_const 2)
      (B := ((u + 2) + (w + 2)) ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |dcap u w x| ≤ (u + 2) + (w + 2) := by
      unfold dcap
      refine le_trans (abs_sub_le_abs_add_abs _ _) (add_le_add ?_ ?_)
      · exact le_trans (abs_capLog_le (le_trans hw hwu) hx.2.le) (by linarith)
      · exact le_trans (abs_capLog_le hw hx.2.le) (by linarith)
    nlinarith only [abs_nonneg (dcap u w x), habs, hw, hwu]
  have hind_int : Integrable ((Ioc (0 : ℝ) ε).indicator fun y => (Real.log y) ^ 2) Erdos1002.gaussMeasure :=
    integrable_gauss (integrableOn_sq_log_unit.indicator measurableSet_Ioc)
  calc ∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure
      ≤ ∫ x, (Ioc (0 : ℝ) ε).indicator (fun y => (Real.log y) ^ 2) x ∂Erdos1002.gaussMeasure :=
        integral_mono_ae hd_int hind_int hpt
    _ ≤ 48 * Real.sqrt ε := integral_gauss_indicator_sq_log_le hε0 hε1
    _ ≤ 48 * Real.exp (-(w / 2)) := by
        have hsq : Real.sqrt ε = Real.exp (-((w + lyapunov) / 2)) := by
          rw [hε_def, Real.sqrt_eq_rpow, ← Real.exp_mul]
          congr 1
          ring
        rw [hsq]
        have h := Real.exp_le_exp.mpr (show -((w + lyapunov) / 2) ≤ -(w / 2) by linarith)
        linarith
private lemma exp_decay_bound {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hva : v ≤ a / 2) :
    Real.exp (-a) * (Real.exp (v + lyapunov) * (v + 2))
      ≤ 15 * Real.exp (-(a / 8)) := by
  have hlam2 : lyapunov < 2 := lyapunov_lt_two
  have h1 : Real.exp (v + lyapunov) ≤ Real.exp (a / 2 + 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : v + 2 ≤ 2 * Real.exp (a / 4) := by
    have h := Real.add_one_le_exp (a / 4)
    linarith
  have h3 : Real.exp (-a) * (Real.exp (v + lyapunov) * (v + 2))
      ≤ Real.exp (-a) * (Real.exp (a / 2 + 2) * (2 * Real.exp (a / 4))) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
  have e1 : Real.exp (-a) * Real.exp (a / 2 + 2) * Real.exp (a / 4)
      = Real.exp (-a + (a / 2 + 2) + a / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
  have e2 : Real.exp 2 * Real.exp (-(a / 4)) = Real.exp (2 + -(a / 4)) := by
    rw [← Real.exp_add]
  have e3 : -a + (a / 2 + 2) + a / 4 = 2 + -(a / 4) := by ring
  have h4 : Real.exp (-a) * (Real.exp (a / 2 + 2) * (2 * Real.exp (a / 4)))
      = 2 * Real.exp 2 * Real.exp (-(a / 4)) := by
    calc Real.exp (-a) * (Real.exp (a / 2 + 2) * (2 * Real.exp (a / 4)))
        = 2 * (Real.exp (-a) * Real.exp (a / 2 + 2) * Real.exp (a / 4)) := by ring
      _ = 2 * Real.exp (2 + -(a / 4)) := by rw [e1, e3]
      _ = 2 * (Real.exp 2 * Real.exp (-(a / 4))) := by rw [e2]
      _ = 2 * Real.exp 2 * Real.exp (-(a / 4)) := by ring
  have hexp2 : Real.exp 2 ≤ 7.4 := by
    have h := Real.exp_one_lt_d9
    have hpos := Real.exp_pos 1
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he]
    nlinarith only [h, hpos]
  have h5 : Real.exp (-(a / 4)) ≤ Real.exp (-(a / 8)) :=
    Real.exp_le_exp.mpr (by linarith only [ha])
  calc Real.exp (-a) * (Real.exp (v + lyapunov) * (v + 2))
      ≤ Real.exp (-a) * (Real.exp (a / 2 + 2) * (2 * Real.exp (a / 4))) := h3
    _ = 2 * Real.exp 2 * Real.exp (-(a / 4)) := h4
    _ ≤ 15 * Real.exp (-(a / 8)) := by
        have h6 : 2 * Real.exp 2 ≤ 15 := by linarith only [hexp2]
        exact mul_le_mul h6 h5 (Real.exp_pos _).le (by norm_num)
theorem exists_capLog_cov_decay :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ u : ℝ, 0 ≤ u → ∀ q : ℕ,
      |(∫ x, capLog u x * capLog u (Erdos1002.gaussOrbit q x)
            ∂Erdos1002.gaussMeasure)
          - (∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2|
        ≤ C * Real.exp (-κ * q) := by
  have hc : 0 < Real.log (540 / 527) := Real.log_pos (by norm_num)
  refine ⟨4200, Real.log (540 / 527) / 8, by norm_num, div_pos hc (by norm_num), ?_⟩
  intro u hu q
  set c := Real.log (540 / 527) with hc_def
  have h527 : Real.exp (-c) = 527 / 540 := by
    rw [hc_def, ← Real.log_inv, Real.exp_log (by norm_num)]
    norm_num
  have hρ : ((527 : ℝ) / 540) ^ q = Real.exp (-(c * (q : ℝ))) := by
    rw [← h527, ← Real.exp_nat_mul]
    congr 1
    ring
  have hlam2 : lyapunov < 2 := lyapunov_lt_two
  rcases le_or_gt u (c * (q : ℝ) / 2) with hcase | hcase
  ·
    calc |(∫ x, capLog u x * capLog u (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure) - (∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2|
        ≤ (527 / 540 : ℝ) ^ q * (Real.exp (u + lyapunov) * (u + 2)) :=
          cov_capLog_le hu q
      _ = Real.exp (-(c * (q : ℝ))) * (Real.exp (u + lyapunov) * (u + 2)) := by
          rw [hρ]
      _ ≤ 15 * Real.exp (-(c * (q : ℝ) / 8)) :=
          exp_decay_bound (mul_nonneg hc.le (Nat.cast_nonneg q)) hu hcase
      _ ≤ 4200 * Real.exp (-(c / 8) * (q : ℝ)) := by
          have h1 : Real.exp (-(c * (q : ℝ) / 8)) = Real.exp (-(c / 8) * (q : ℝ)) := by
            congr 1
            ring
          rw [h1]
          have h2 := Real.exp_pos (-(c / 8) * (q : ℝ))
          linarith
  ·
    set w := c * (q : ℝ) / 2 with hw_def
    have hw0 : 0 ≤ w := by
      rw [hw_def]
      exact div_nonneg (mul_nonneg hc.le (Nat.cast_nonneg q)) (by norm_num)
    have hwu : w ≤ u := hcase.le
    set E := Real.exp (-(c / 8) * (q : ℝ)) with hE_def
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := by
      rw [hE_def]
      apply Real.exp_le_one_iff.mpr
      have h0 : 0 ≤ c * (q : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg q)
      linarith
    have hEsq : Real.exp (-(w / 2)) = E ^ 2 := by
      rw [hE_def, hw_def, pow_two, ← Real.exp_add]
      congr 1
      ring
    have hgwm : Measurable (capLog w) := measurable_capLog w
    have hdm : Measurable (dcap u w) := measurable_dcap u w
    have hbw : ∀ x ∈ Ioo (0 : ℝ) 1, |capLog w x| ≤ w + 2 := fun x hx =>
      le_trans (abs_capLog_le hw0 hx.2.le) (by linarith only [hlam2])
    have hbu' : ∀ x ∈ Ioo (0 : ℝ) 1, |capLog u x| ≤ u + 2 := fun x hx =>
      le_trans (abs_capLog_le hu hx.2.le) (by linarith)
    have hbd : ∀ x ∈ Ioo (0 : ℝ) 1, |dcap u w x| ≤ (u + 2) + (w + 2) := fun x hx => by
      unfold dcap
      exact le_trans (abs_sub_le_abs_add_abs _ _) (add_le_add (hbu' x hx) (hbw x hx))
    have hI1 : Integrable (fun x => capLog w x * capLog w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
      integrable_mul_orbit hgwm hgwm hbw hbw q
    have hI2 : Integrable (fun x => capLog w x * dcap u w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
      integrable_mul_orbit hgwm hdm hbw hbd q
    have hI3 : Integrable (fun x => dcap u w x * capLog w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
      integrable_mul_orbit hdm hgwm hbd hbw q
    have hI4 : Integrable (fun x => dcap u w x * dcap u w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure :=
      integrable_mul_orbit hdm hdm hbd hbd q
    have hPexp : ∫ x, capLog u x * capLog u (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure
        = (∫ x, capLog w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
          + ((∫ x, capLog w x * dcap u w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
            + ((∫ x, dcap u w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
              + ∫ x, dcap u w x * dcap u w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)) := by
      rw [show (fun x => capLog u x * capLog u (Erdos1002.gaussOrbit q x))
          = fun x => capLog w x * capLog w (Erdos1002.gaussOrbit q x)
            + (capLog w x * dcap u w (Erdos1002.gaussOrbit q x)
              + (dcap u w x * capLog w (Erdos1002.gaussOrbit q x)
                + dcap u w x * dcap u w (Erdos1002.gaussOrbit q x))) from
        funext fun x => by unfold dcap; ring]
      have hI34 : Integrable (fun x => dcap u w x * capLog w (Erdos1002.gaussOrbit q x)
          + dcap u w x * dcap u w (Erdos1002.gaussOrbit q x)) Erdos1002.gaussMeasure := hI3.add hI4
      have hI234 : Integrable (fun x => capLog w x * dcap u w (Erdos1002.gaussOrbit q x)
          + (dcap u w x * capLog w (Erdos1002.gaussOrbit q x) + dcap u w x * dcap u w (Erdos1002.gaussOrbit q x))) Erdos1002.gaussMeasure :=
        hI2.add hI34
      rw [integral_add hI1 hI234, integral_add hI2 hI34, integral_add hI3 hI4]
    have hIw' : Integrable (capLog w) Erdos1002.gaussMeasure := integrable_of_unit_bound hgwm hbw
    have hId' : Integrable (dcap u w) Erdos1002.gaussMeasure := integrable_of_unit_bound hdm hbd
    have hmexp : ∫ x, capLog u x ∂Erdos1002.gaussMeasure
        = (∫ x, capLog w x ∂Erdos1002.gaussMeasure) + ∫ x, dcap u w x ∂Erdos1002.gaussMeasure := by
      rw [show (fun x => capLog u x) = fun x => capLog w x + dcap u w x from
        funext fun x => by unfold dcap; ring]
      exact integral_add hIw' hId'
    have hIw128 : ∫ x, capLog w x ^ 2 ∂Erdos1002.gaussMeasure ≤ 128 := integral_capLog_sq_le w hw0
    have hIwnn : 0 ≤ ∫ x, capLog w x ^ 2 ∂Erdos1002.gaussMeasure := integral_nonneg fun x => sq_nonneg _
    have hId48 : ∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure ≤ 48 * E ^ 2 := by
      have h := integral_sq_dcap_le hw0 hwu
      rwa [hEsq] at h
    have hIdnn : 0 ≤ ∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure := integral_nonneg fun x => sq_nonneg _
    have hB2 := abs_integral_mul_orbit_le (t := E) hgwm hdm hbw hbd q hE0
    have hB3 := abs_integral_mul_orbit_le (t := 1 / E) hdm hgwm hbd hbw q (by positivity)
    have hB4 := abs_integral_mul_orbit_le (t := 1) hdm hdm hbd hbd q one_pos
    have hmw := abs_integral_le_amgm (t := 1) hgwm hbw one_pos
    have hmd := abs_integral_le_amgm (t := 1 / E) hdm hbd (by positivity)
    rw [one_div_one_div] at hB3 hmd
    have hfrac : (1 / E) * (∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure) ≤ 48 * E := by
      have h := mul_le_mul_of_nonneg_left hId48 (le_of_lt (by positivity : (0 : ℝ) < 1 / E))
      have he : (1 / E) * (48 * E ^ 2) = 48 * E := by
        field_simp
      rw [he] at h
      exact h
    have hEw : E * (∫ x, capLog w x ^ 2 ∂Erdos1002.gaussMeasure) ≤ 128 * E := by
      have h := mul_le_mul_of_nonneg_left hIw128 hE0.le
      linarith only [h]
    have hP2 : |∫ x, capLog w x * dcap u w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure| ≤ 88 * E := by
      refine le_trans hB2 ?_
      linarith only [hfrac, hEw]
    have hP3 : |∫ x, dcap u w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure| ≤ 88 * E := by
      refine le_trans hB3 ?_
      linarith only [hfrac, hEw]
    have hE2E : E ^ 2 ≤ E := by nlinarith only [hE0, hE1]
    have hP4 : |∫ x, dcap u w x * dcap u w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure| ≤ 48 * E := by
      refine le_trans hB4 ?_
      have h : (1 * (∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure) + (1 / 1) * ∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure) / 2
          = ∫ x, dcap u w x ^ 2 ∂Erdos1002.gaussMeasure := by ring
      rw [h]
      linarith only [hId48, hE2E]
    have hmw' : |∫ x, capLog w x ∂Erdos1002.gaussMeasure| ≤ 65 := by
      refine le_trans hmw ?_
      linarith only [hIw128]
    have hmd' : |∫ x, dcap u w x ∂Erdos1002.gaussMeasure| ≤ 25 * E := by
      refine le_trans hmd ?_
      linarith only [hE0, hfrac]
    have hprod : |(∫ x, capLog w x ∂Erdos1002.gaussMeasure) * ∫ x, dcap u w x ∂Erdos1002.gaussMeasure| ≤ 1625 * E := by
      rw [abs_mul]
      calc |∫ x, capLog w x ∂Erdos1002.gaussMeasure| * |∫ x, dcap u w x ∂Erdos1002.gaussMeasure| ≤ 65 * (25 * E) :=
            mul_le_mul hmw' hmd' (abs_nonneg _) (by norm_num)
        _ = 1625 * E := by ring
    have hmd2 : (∫ x, dcap u w x ∂Erdos1002.gaussMeasure) ^ 2 ≤ 625 * E := by
      nlinarith only [hmd', abs_nonneg (∫ x, dcap u w x ∂Erdos1002.gaussMeasure),
        sq_abs (∫ x, dcap u w x ∂Erdos1002.gaussMeasure), hE2E, hE0.le, hE0, hmd, hfrac]
    have hDw : |(∫ x, capLog w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
        - (∫ x, capLog w x ∂Erdos1002.gaussMeasure) ^ 2| ≤ 15 * E := by
      refine le_trans (cov_capLog_le hw0 q) ?_
      rw [hρ]
      have h15 := exp_decay_bound (a := c * (q : ℝ)) (v := w)
        (mul_nonneg hc.le (Nat.cast_nonneg q)) hw0 (le_of_eq hw_def)
      have hEeq : Real.exp (-(c * (q : ℝ) / 8)) = E := by
        rw [hE_def]
        congr 1
        ring
      rw [hEeq] at h15
      exact h15
    have hkey : (∫ x, capLog u x * capLog u (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
        - (∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2
        = ((∫ x, capLog w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure) - (∫ x, capLog w x ∂Erdos1002.gaussMeasure) ^ 2)
          + (((∫ x, capLog w x * dcap u w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
              - (∫ x, capLog w x ∂Erdos1002.gaussMeasure) * ∫ x, dcap u w x ∂Erdos1002.gaussMeasure)
            + (((∫ x, dcap u w x * capLog w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
                - (∫ x, capLog w x ∂Erdos1002.gaussMeasure) * ∫ x, dcap u w x ∂Erdos1002.gaussMeasure)
              + ((∫ x, dcap u w x * dcap u w (Erdos1002.gaussOrbit q x) ∂Erdos1002.gaussMeasure)
                - (∫ x, dcap u w x ∂Erdos1002.gaussMeasure) ^ 2))) := by
      rw [hPexp, hmexp]
      ring
    rw [hkey, abs_le]
    obtain ⟨h1l, h1u⟩ := abs_le.mp hDw
    obtain ⟨h2l, h2u⟩ := abs_le.mp hP2
    obtain ⟨h3l, h3u⟩ := abs_le.mp hP3
    obtain ⟨h4l, h4u⟩ := abs_le.mp hP4
    obtain ⟨h5l, h5u⟩ := abs_le.mp hprod
    have h6l : 0 ≤ (∫ x, dcap u w x ∂Erdos1002.gaussMeasure) ^ 2 := sq_nonneg _
    constructor
    · linarith
    · linarith
theorem exists_block_sq_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u : ℝ, 0 ≤ u → ∀ t ℓ : ℕ,
      ∫ x, (∑ i ∈ Finset.range ℓ,
            (capLog u (Erdos1002.gaussOrbit (t + i) x)
              - ∫ y, capLog u y ∂Erdos1002.gaussMeasure)) ^ 2
          ∂Erdos1002.gaussMeasure
        ≤ C₀ * ℓ := by
  obtain ⟨C, κ, hC, hκ, hcov⟩ := exists_capLog_cov_decay
  set r := Real.exp (-κ) with hr_def
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr_def, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1r : 0 < 1 - r := by linarith
  have hC₀ : 0 < C * (2 / (1 - r)) + 1 := by
    have h := mul_pos hC (div_pos (by norm_num : (0 : ℝ) < 2) h1r)
    linarith
  refine ⟨C * (2 / (1 - r)) + 1, hC₀, ?_⟩
  intro u hu t ℓ
  have hlam2 : lyapunov < 2 := lyapunov_lt_two
  set m := ∫ y, capLog u y ∂Erdos1002.gaussMeasure with hm_def
  have hbu : ∀ x ∈ Ioo (0 : ℝ) 1, |capLog u x| ≤ u + 2 := fun x hx =>
    le_trans (abs_capLog_le hu hx.2.le) (by linarith)
  have hbm : ∀ x ∈ Ioo (0 : ℝ) 1, |capLog u x - m| ≤ (u + 2) + |m| := fun x hx =>
    le_trans (abs_sub_le_abs_add_abs _ _) (add_le_add (hbu x hx) le_rfl)
  have hgm : Measurable (fun y => capLog u y - m) :=
    (measurable_capLog u).sub measurable_const
  have hgeom : ∀ n : ℕ, (∑ d ∈ Finset.range n, r ^ d) ≤ 1 / (1 - r) := by
    intro n
    rw [le_div_iff₀ h1r]
    have h := geom_sum_mul r n
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
    nlinarith only [h, hrn]
  have hinner : ∀ i ∈ Finset.range ℓ,
      (∑ j ∈ Finset.range ℓ, r ^ Nat.dist i j) ≤ 2 / (1 - r) := by
    intro i _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ℓ) (fun j => j ≤ i)]
    have hs1 : (∑ j ∈ (Finset.range ℓ).filter (fun j => j ≤ i), r ^ Nat.dist i j)
        ≤ 1 / (1 - r) := by
      rw [Finset.sum_congr rfl (fun j hj => by
        rw [Nat.dist_eq_sub_of_le_right (Finset.mem_filter.mp hj).2])]
      have hinj : Set.InjOn (fun j => i - j)
          ((Finset.range ℓ).filter (fun j => j ≤ i)) := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        simp only at hxy
        omega
      have himg : ∑ d ∈ ((Finset.range ℓ).filter (fun j => j ≤ i)).image
            (fun j => i - j), r ^ d
          = ∑ j ∈ (Finset.range ℓ).filter (fun j => j ≤ i), r ^ (i - j) :=
        Finset.sum_image hinj
      rw [← himg]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun d _ _ => pow_nonneg hr0.le d)) (hgeom (i + 1))
      intro d hd
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨j, ⟨_, _⟩, rfl⟩ := hd
      exact Finset.mem_range.mpr (by omega)
    have hs2 : (∑ j ∈ (Finset.range ℓ).filter (fun j => ¬j ≤ i), r ^ Nat.dist i j)
        ≤ 1 / (1 - r) := by
      rw [Finset.sum_congr rfl (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        rw [Nat.dist_eq_sub_of_le (by omega : i ≤ j)])]
      have hinj : Set.InjOn (fun j => j - i)
          ((Finset.range ℓ).filter (fun j => ¬j ≤ i)) := by
        intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        simp only at hxy
        omega
      have himg : ∑ d ∈ ((Finset.range ℓ).filter (fun j => ¬j ≤ i)).image
            (fun j => j - i), r ^ d
          = ∑ j ∈ (Finset.range ℓ).filter (fun j => ¬j ≤ i), r ^ (j - i) :=
        Finset.sum_image hinj
      rw [← himg]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun d _ _ => pow_nonneg hr0.le d)) (hgeom ℓ)
      intro d hd
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hd
      exact Finset.mem_range.mpr (by omega)
    calc (∑ j ∈ (Finset.range ℓ).filter (fun j => j ≤ i), r ^ Nat.dist i j)
          + ∑ j ∈ (Finset.range ℓ).filter (fun j => ¬j ≤ i), r ^ Nat.dist i j
        ≤ 1 / (1 - r) + 1 / (1 - r) := add_le_add hs1 hs2
      _ = 2 / (1 - r) := by ring
  have hpair : ∀ s d : ℕ,
      ∫ x, (capLog u (Erdos1002.gaussOrbit s x) - m) * (capLog u (Erdos1002.gaussOrbit (s + d) x) - m) ∂Erdos1002.gaussMeasure
        = (∫ x, capLog u x * capLog u (Erdos1002.gaussOrbit d x) ∂Erdos1002.gaussMeasure) - m ^ 2 := by
    intro s d
    have hφm : Measurable (fun y => (capLog u y - m) * (capLog u (Erdos1002.gaussOrbit d y) - m)) :=
      ((measurable_capLog u).sub measurable_const).mul
        (((measurable_capLog u).comp (Erdos1002.measurable_gaussOrbit d)).sub
          measurable_const)
    have horb : ∀ x, Erdos1002.gaussOrbit (s + d) x = Erdos1002.gaussOrbit d (Erdos1002.gaussOrbit s x) := fun x => by
      rw [add_comm s d]
      exact gaussOrbit_add d s x
    have h1 : ∫ x, (capLog u (Erdos1002.gaussOrbit s x) - m) * (capLog u (Erdos1002.gaussOrbit (s + d) x) - m) ∂Erdos1002.gaussMeasure
        = ∫ x, (fun y => (capLog u y - m) * (capLog u (Erdos1002.gaussOrbit d y) - m)) (Erdos1002.gaussOrbit s x) ∂Erdos1002.gaussMeasure := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show (capLog u (Erdos1002.gaussOrbit s x) - m) * (capLog u (Erdos1002.gaussOrbit (s + d) x) - m)
          = (capLog u (Erdos1002.gaussOrbit s x) - m) * (capLog u (Erdos1002.gaussOrbit d (Erdos1002.gaussOrbit s x)) - m)
      rw [horb x]
    rw [h1, integral_comp_gaussOrbit s _ hφm.aestronglyMeasurable]
    have hint1 : Integrable (fun y => capLog u y * capLog u (Erdos1002.gaussOrbit d y)) Erdos1002.gaussMeasure :=
      integrable_mul_orbit (measurable_capLog u) (measurable_capLog u) hbu hbu d
    have hint2 : Integrable (fun y => capLog u (Erdos1002.gaussOrbit d y)) Erdos1002.gaussMeasure :=
      integrable_comp_orbit (measurable_capLog u) hbu d
    have hint3 : Integrable (capLog u) Erdos1002.gaussMeasure := integrable_of_unit_bound (measurable_capLog u) hbu
    have hexp : (fun y => (capLog u y - m) * (capLog u (Erdos1002.gaussOrbit d y) - m))
        = fun y => (capLog u y * capLog u (Erdos1002.gaussOrbit d y) + m ^ 2)
            - (m * capLog u (Erdos1002.gaussOrbit d y) + m * capLog u y) := funext fun y => by ring
    have hconst : ∫ (_x : ℝ), m ^ 2 ∂Erdos1002.gaussMeasure = m ^ 2 := by simp
    have hintA : Integrable (fun y => capLog u y * capLog u (Erdos1002.gaussOrbit d y) + m ^ 2) Erdos1002.gaussMeasure :=
      hint1.add (integrable_const _)
    have hintB : Integrable (fun y => m * capLog u (Erdos1002.gaussOrbit d y) + m * capLog u y) Erdos1002.gaussMeasure :=
      (hint2.const_mul m).add (hint3.const_mul m)
    rw [hexp, integral_sub hintA hintB,
      integral_add hint1 (integrable_const _),
      integral_add (hint2.const_mul m) (hint3.const_mul m),
      integral_const_mul, integral_const_mul, hconst,
      integral_comp_orbit_eq (capLog u) (measurable_capLog u) d]
    rw [← hm_def]
    ring
  have hpairbound : ∀ i j : ℕ,
      |∫ x, (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m) ∂Erdos1002.gaussMeasure|
        ≤ C * r ^ Nat.dist i j := by
    have haux : ∀ i j : ℕ, i ≤ j →
        |∫ x, (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m) ∂Erdos1002.gaussMeasure|
          ≤ C * r ^ (j - i) := by
      intro i j hij
      have hj : t + j = (t + i) + (j - i) := by omega
      rw [hj, hpair (t + i) (j - i)]
      have hcov' := hcov u hu (j - i)
      rw [← hm_def] at hcov'
      refine le_trans hcov' (le_of_eq ?_)
      have hre : Real.exp (-κ * ((j - i : ℕ) : ℝ)) = r ^ (j - i) := by
        rw [hr_def, ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hre]
    intro i j
    rcases le_total i j with hij | hij
    · rw [Nat.dist_eq_sub_of_le hij]
      exact haux i j hij
    · rw [Nat.dist_eq_sub_of_le_right hij]
      rw [show (fun x => (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m))
          = fun x => (capLog u (Erdos1002.gaussOrbit (t + j) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) from
        funext fun x => mul_comm _ _]
      exact haux j i hij
  have hIij : ∀ i j : ℕ, Integrable
      (fun x => (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m)) Erdos1002.gaussMeasure :=
    fun i j => integrable_orbit_mul_orbit hgm hbm (t + i) (t + j)
  have hsq : ∀ x : ℝ, (∑ i ∈ Finset.range ℓ, (capLog u (Erdos1002.gaussOrbit (t + i) x) - m)) ^ 2
      = ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
          (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m) := fun x => by
    rw [pow_two, Finset.sum_mul_sum]
  calc ∫ x, (∑ i ∈ Finset.range ℓ, (capLog u (Erdos1002.gaussOrbit (t + i) x) - m)) ^ 2 ∂Erdos1002.gaussMeasure
      = ∫ x, (∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ,
          (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m)) ∂Erdos1002.gaussMeasure :=
        integral_congr_ae (ae_of_all _ hsq)
    _ = ∑ i ∈ Finset.range ℓ, ∫ x, (∑ j ∈ Finset.range ℓ,
          (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m)) ∂Erdos1002.gaussMeasure :=
        integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hIij i j
    _ = ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ, ∫ x,
          (capLog u (Erdos1002.gaussOrbit (t + i) x) - m) * (capLog u (Erdos1002.gaussOrbit (t + j) x) - m) ∂Erdos1002.gaussMeasure :=
        Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => hIij i j
    _ ≤ ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range ℓ, C * r ^ Nat.dist i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          le_trans (le_abs_self _) (hpairbound i j)
    _ = ∑ i ∈ Finset.range ℓ, C * ∑ j ∈ Finset.range ℓ, r ^ Nat.dist i j :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i ∈ Finset.range ℓ, C * (2 / (1 - r)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hinner i hi) hC.le
    _ = C * (2 / (1 - r)) * ℓ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ (C * (2 / (1 - r)) + 1) * ℓ := by
        have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        nlinarith only []
def clampUnit (x : ℝ) : ℝ := max 0 (min x 1)
def windowWord (W : ℕ) (y : ℝ) : List ℕ := List.ofFn (fun t : Fin W => digit y t)
def approxIter (W : ℕ) (y : ℝ) : ℝ :=
  clampUnit (Erdos1002.gaussInverseWord (windowWord W y) 0)
def hatSite (u : ℝ) (W : ℕ) (y : ℝ) : ℝ := capLog u (approxIter W y)
def hatSum (u : ℝ) (W r : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, hatSite u W (Erdos1002.gaussOrbit i α)
private lemma clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)
private lemma clampUnit_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    clampUnit x = x := by
  unfold clampUnit
  rw [min_eq_left hx.2, max_eq_right hx.1]
private lemma abs_clampUnit_sub_le (x y : ℝ) :
    |clampUnit x - clampUnit y| ≤ |x - y| := by
  unfold clampUnit
  calc |max 0 (min x 1) - max 0 (min y 1)|
      = |max (min x 1) 0 - max (min y 1) 0| := by rw [max_comm 0, max_comm 0]
    _ ≤ |min x 1 - min y 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x - y| |1 - 1| := abs_min_sub_min_le_max x 1 y 1
    _ = |x - y| := by simp
private lemma measurable_digit_nat (t : ℕ) :
    Measurable (fun y : ℝ => digit y t) := by
  have h1 : Measurable (fun y : ℝ => gaussIter y t) :=
    Erdos1002.measurable_gaussMap.iterate t
  have h2 : Measurable (fun y : ℝ => ⌊(gaussIter y t)⁻¹⌋) := h1.inv.floor
  exact (measurable_of_countable Int.toNat).comp h2
private lemma measurable_approxIter (W : ℕ) : Measurable (approxIter W) := by
  have hD : Measurable (fun y : ℝ => (fun t : Fin W => digit y (t : ℕ))) :=
    measurable_pi_lambda _ (fun t => measurable_digit_nat (t : ℕ))
  have hg : Measurable (fun v : Fin W → ℕ =>
      clampUnit (Erdos1002.gaussInverseWord (List.ofFn v) 0)) :=
    measurable_of_countable _
  exact hg.comp hD
theorem measurable_hatSite (u : ℝ) (W : ℕ) : Measurable (hatSite u W) :=
  (measurable_capLog u).comp (measurable_approxIter W)
theorem measurable_hatSum (u : ℝ) (W r : ℕ) : Measurable (hatSum u W r) := by
  unfold hatSum
  exact Finset.measurable_sum _
    (fun i _ => (measurable_hatSite u W).comp (Erdos1002.measurable_gaussOrbit i))
theorem hatSite_le_cap (u : ℝ) (W : ℕ) (y : ℝ) : hatSite u W y ≤ u :=
  capLog_le_cap u _
theorem neg_lyapunov_le_hatSite {u : ℝ} (hu : 0 ≤ u) (W : ℕ) (y : ℝ) :
    -lyapunov ≤ hatSite u W y :=
  neg_lyapunov_le_capLog hu (clampUnit_le_one _)
private lemma windowWord_zero (y : ℝ) : windowWord 0 y = [] := by
  simp [windowWord]
private lemma windowWord_succ (W : ℕ) (y : ℝ) :
    windowWord (W + 1) y = digit y 0 :: windowWord W (Erdos1002.gaussMap y) := by
  unfold windowWord
  rw [List.ofFn_succ]
  congr 1
private lemma gaussInverseWord_windowWord (W : ℕ) :
    ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → Irrational y →
      Erdos1002.gaussInverseWord (windowWord W y) (gaussIter y W) = y := by
  induction W with
  | zero =>
      intro y _ _
      rw [windowWord_zero]
      rfl
  | succ W ih =>
      intro y hy hirr
      have hg : Erdos1002.gaussMap y ∈ Ioo (0 : ℝ) 1 := gaussMap_mem_Ioo hirr
      have hgi : Irrational (Erdos1002.gaussMap y) := gaussMap_irrational hirr
      have hiter : gaussIter y (W + 1) = gaussIter (Erdos1002.gaussMap y) W :=
        gaussIter_succ' y W
      rw [windowWord_succ, hiter]
      show Erdos1002.gaussInverseBranch (digit y 0)
          (Erdos1002.gaussInverseWord (windowWord W (Erdos1002.gaussMap y))
            (gaussIter (Erdos1002.gaussMap y) W)) = y
      rw [ih hg hgi]
      have hinv := inv_gaussIter_eq hy hirr 0
      rw [gaussIter_zero] at hinv
      have h1 : gaussIter y 1 = Erdos1002.gaussMap y := by
        rw [gaussIter_succ, gaussIter_zero]; rfl
      rw [h1] at hinv
      unfold Erdos1002.gaussInverseBranch
      rw [← hinv, one_div, inv_inv]
private lemma quarter_pow_le (W : ℕ) :
    (1 / 4 : ℝ) ^ (W / 2) ≤ 2 * (1 / 2 : ℝ) ^ W := by
  have h1 : (1 / 4 : ℝ) ^ (W / 2) = (1 / 2 : ℝ) ^ (2 * (W / 2)) := by
    rw [pow_mul]; norm_num
  have h2 : W ≤ 2 * (W / 2) + 1 := by omega
  have h4 : (1 / 2 : ℝ) ^ (2 * (W / 2)) = 2 * (1 / 2 : ℝ) ^ (2 * (W / 2) + 1) := by
    rw [pow_succ]; ring
  have h5 : (1 / 2 : ℝ) ^ (2 * (W / 2) + 1) ≤ (1 / 2 : ℝ) ^ W :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
  rw [h1, h4]
  linarith only [h5]
private lemma abs_approxIter_sub_le {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational y) (W : ℕ) :
    |approxIter W y - y| ≤ 2 * (1 / 2 : ℝ) ^ W := by
  have hrec := gaussInverseWord_windowWord W hy hirr
  have h1 : |approxIter W y - y|
      ≤ |Erdos1002.gaussInverseWord (windowWord W y) 0 - y| := by
    have h := abs_clampUnit_sub_le (Erdos1002.gaussInverseWord (windowWord W y) 0) y
    rwa [clampUnit_eq_self ⟨hy.1.le, hy.2.le⟩] at h
  have hIoo : gaussIter y W ∈ Ioo (0 : ℝ) 1 := gaussIter_mem_Ioo hy hirr W
  have h2 : |Erdos1002.gaussInverseWord (windowWord W y) 0 - y|
      ≤ (1 / 4 : ℝ) ^ (W / 2) := by
    have hpos : ∀ q ∈ windowWord W y, 0 < q := by
      intro q hq
      rw [windowWord, List.mem_ofFn] at hq
      obtain ⟨t, ht⟩ := hq
      have := one_le_digit hy hirr t
      omega
    have hd := Erdos1002.dist_gaussInverseWord_le_length hpos
      (⟨le_refl (0 : ℝ), zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
      (Ioo_subset_Icc_self hIoo)
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hlen : (windowWord W y).length = W := by simp [windowWord]
    rw [hlen] at hd
    calc |Erdos1002.gaussInverseWord (windowWord W y) 0 - y|
        = |Erdos1002.gaussInverseWord (windowWord W y) 0
            - Erdos1002.gaussInverseWord (windowWord W y) (gaussIter y W)| := by
          rw [hrec]
      _ ≤ (1 / 4 : ℝ) ^ (W / 2) * |0 - gaussIter y W| := hd
      _ ≤ (1 / 4 : ℝ) ^ (W / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [zero_sub, abs_neg, abs_of_nonneg hIoo.1.le]
          exact hIoo.2.le
      _ = (1 / 4 : ℝ) ^ (W / 2) := mul_one _
  have h3 := quarter_pow_le W
  linarith
theorem abs_hatSite_sub_capLog_le (u : ℝ) (W : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hirr : Irrational y) :
    |hatSite u W y - capLog u y|
      ≤ Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W) := by
  calc |hatSite u W y - capLog u y|
      ≤ Real.exp (u + lyapunov) * |approxIter W y - y| :=
        abs_capLog_sub_capLog_le u (approxIter W y) y
    _ ≤ Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W) :=
        mul_le_mul_of_nonneg_left (abs_approxIter_sub_le hy hirr W)
          (Real.exp_nonneg _)
theorem abs_hatSum_sub_capSum_le (u : ℝ) (W r : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) :
    |hatSum u W r α - ∑ i ∈ Finset.range r, capLog u (gaussIter α i)|
      ≤ (r : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) := by
  have key : ∀ i ∈ Finset.range r,
      |hatSite u W (Erdos1002.gaussOrbit i α) - capLog u (gaussIter α i)|
        ≤ Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W) := by
    intro i _
    exact abs_hatSite_sub_capLog_le u W (gaussIter_mem_Ioo hα hirr i)
      (gaussIter_irrational hirr i)
  unfold hatSum
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range r,
        (hatSite u W (Erdos1002.gaussOrbit i α) - capLog u (gaussIter α i))|
      ≤ ∑ i ∈ Finset.range r,
          |hatSite u W (Erdos1002.gaussOrbit i α) - capLog u (gaussIter α i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.range r).card •
          (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) :=
        Finset.sum_le_card_nsmul _ _ _ key
    _ = (r : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) := by
        rw [Finset.card_range, nsmul_eq_mul]
private lemma exp_taylor_le {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have h2 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : 0 < 1 - x + 2 * x ^ 2 - 2 * x ^ 3 := by
    nlinarith only [sq_nonneg x, sq_nonneg (1 - x), hx]
  nlinarith [Real.exp_pos x, sq_nonneg x]
private lemma abs_hatSite_le {u : ℝ} (hu : 0 ≤ u) (W : ℕ) (y : ℝ) :
    |hatSite u W y| ≤ u + lyapunov :=
  abs_capLog_le hu (clampUnit_le_one _)
private lemma gaussOrbit_gaussOrbit (a b : ℕ) (x : ℝ) :
    Erdos1002.gaussOrbit a (Erdos1002.gaussOrbit b x)
      = Erdos1002.gaussOrbit (b + a) x := by
  rw [← gaussOrbit_add a b x, Nat.add_comm a b]
private lemma gaussIter_gaussOrbit (j t : ℕ) (x : ℝ) :
    gaussIter (Erdos1002.gaussOrbit j x) t = gaussIter x (j + t) := by
  show gaussMap^[t] (gaussMap^[j] x) = gaussMap^[j + t] x
  rw [Nat.add_comm j t, Function.iterate_add_apply]
private lemma digit_gaussOrbit (j t : ℕ) (x : ℝ) :
    digit (Erdos1002.gaussOrbit j x) t = digit x (j + t) := by
  unfold digit
  rw [gaussIter_gaussOrbit]
private def blockObs (u : ℝ) (W : ℕ) (s : ℝ) (n : ℕ) : ℝ → ℝ :=
  fun y => Real.exp (s * ∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
private def blockSum (u : ℝ) (W ℓ r k : ℕ) (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (min ℓ (r - k * ℓ)),
    hatSite u W (Erdos1002.gaussOrbit (k * ℓ + j) α)
private lemma measurable_blockObs (u : ℝ) (W : ℕ) (s : ℝ) (n : ℕ) :
    Measurable (blockObs u W s n) := by
  apply Measurable.exp
  apply Measurable.const_mul
  exact Finset.measurable_sum _
    (fun j _ => (measurable_hatSite u W).comp (Erdos1002.measurable_gaussOrbit j))
private lemma blockObs_pos (u : ℝ) (W : ℕ) (s : ℝ) (n : ℕ) (y : ℝ) :
    0 < blockObs u W s n y := Real.exp_pos _
private lemma abs_hatBlock_le {u : ℝ} (hu : 0 ≤ u) (W n : ℕ) (y : ℝ) :
    |∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y)|
      ≤ (n : ℝ) * (u + lyapunov) := by
  calc |∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y)|
      ≤ ∑ j ∈ Finset.range n, |hatSite u W (Erdos1002.gaussOrbit j y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.range n).card • (u + lyapunov) :=
        Finset.sum_le_card_nsmul _ _ _ (fun j _ => abs_hatSite_le hu W _)
    _ = (n : ℝ) * (u + lyapunov) := by rw [Finset.card_range, nsmul_eq_mul]
private lemma blockObs_le {u : ℝ} (hu : 0 ≤ u) (W : ℕ) (s : ℝ) {n : ℕ}
    (hn : n ≤ 2 * W) (y : ℝ) :
    blockObs u W s n y ≤ Real.exp (|s| * (2 * (W : ℝ) * (u + 2))) := by
  unfold blockObs
  apply Real.exp_le_exp.mpr
  have hlam := lyapunov_lt_two
  have hlam0 := lyapunov_pos'
  have hn' : (n : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hn
  calc s * ∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y)
      ≤ |s * ∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y)| :=
        le_abs_self _
    _ = |s| * |∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y)| :=
        abs_mul _ _
    _ ≤ |s| * ((n : ℝ) * (u + lyapunov)) :=
        mul_le_mul_of_nonneg_left (abs_hatBlock_le hu W n y) (abs_nonneg s)
    _ ≤ |s| * (2 * (W : ℝ) * (u + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
        calc (n : ℝ) * (u + lyapunov) ≤ (n : ℝ) * (u + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
          _ ≤ 2 * (W : ℝ) * (u + 2) :=
              mul_le_mul_of_nonneg_right hn' (by linarith)
private lemma hatSite_window_eq (u : ℝ) (W : ℕ) {x y : ℝ} (j : ℕ)
    (hdig : ∀ i, i < j + W → digit x i = digit y i) :
    hatSite u W (Erdos1002.gaussOrbit j x) = hatSite u W (Erdos1002.gaussOrbit j y) := by
  have hww : windowWord W (Erdos1002.gaussOrbit j x)
      = windowWord W (Erdos1002.gaussOrbit j y) := by
    unfold windowWord
    congr 1
    funext t
    rw [digit_gaussOrbit, digit_gaussOrbit]
    exact hdig (j + t) (by have := t.isLt; omega)
  unfold hatSite approxIter
  rw [hww]
private lemma blockObs_digitDetermined (u : ℝ) (W : ℕ) (s : ℝ) {n : ℕ}
    (hn : n ≤ 2 * W) :
    DigitDetermined (3 * W) (blockObs u W s n) := by
  intro x y _ _ _ _ hdig
  unfold blockObs
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply hatSite_window_eq
  intro i hi
  apply hdig
  have := Finset.mem_range.mp hj
  omega
private lemma blockObs_orbit (u : ℝ) (W ℓ r : ℕ) (s : ℝ) (k : ℕ) (α : ℝ) :
    blockObs u W s (min ℓ (r - k * ℓ)) (Erdos1002.gaussOrbit (k * ℓ) α)
      = Real.exp (s * blockSum u W ℓ r k α) := by
  unfold blockObs blockSum
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [gaussOrbit_gaussOrbit]
private lemma abs_blockSum_le {u : ℝ} (hu : 0 ≤ u) (W ℓ r k : ℕ) (α : ℝ) :
    |blockSum u W ℓ r k α|
      ≤ ((min ℓ (r - k * ℓ) : ℕ) : ℝ) * (u + lyapunov) := by
  unfold blockSum
  calc |∑ j ∈ Finset.range (min ℓ (r - k * ℓ)),
        hatSite u W (Erdos1002.gaussOrbit (k * ℓ + j) α)|
      ≤ ∑ j ∈ Finset.range (min ℓ (r - k * ℓ)),
          |hatSite u W (Erdos1002.gaussOrbit (k * ℓ + j) α)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.range (min ℓ (r - k * ℓ))).card • (u + lyapunov) :=
        Finset.sum_le_card_nsmul _ _ _ (fun j _ => abs_hatSite_le hu W _)
    _ = ((min ℓ (r - k * ℓ) : ℕ) : ℝ) * (u + lyapunov) := by
        rw [Finset.card_range, nsmul_eq_mul]
private lemma list_range_map_prod (f : ℕ → ℝ) (c : ℕ) :
    ((List.range c).map f).prod = ∏ t ∈ Finset.range c, f t := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [List.range_succ, List.map_append, List.prod_append,
        Finset.prod_range_succ, ih]
      simp
private lemma sum_block_split {M : Type*} [AddCommMonoid M] (F : ℕ → M) (ℓ : ℕ) :
    ∀ B r : ℕ, r ≤ ℓ * B →
      ∑ i ∈ Finset.range r, F i
        = ∑ k ∈ Finset.range B,
            ∑ j ∈ Finset.range (min ℓ (r - k * ℓ)), F (k * ℓ + j) := by
  intro B
  induction B with
  | zero =>
      intro r hr
      rw [Nat.mul_zero] at hr
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      simp
  | succ B ih =>
      intro r hr
      rw [Finset.sum_range_succ]
      by_cases hcase : r ≤ ℓ * B
      · rw [← ih r hcase]
        have h1 : r - B * ℓ = 0 :=
          Nat.sub_eq_zero_of_le (by rw [Nat.mul_comm]; exact hcase)
        rw [h1]
        simp
      · push_neg at hcase
        have hup : r ≤ ℓ * B + ℓ := by rw [Nat.mul_succ] at hr; exact hr
        have hsplit : ℓ * B + (r - ℓ * B) = r := Nat.add_sub_cancel' hcase.le
        have hLHS : ∑ i ∈ Finset.range r, F i
            = (∑ i ∈ Finset.range (ℓ * B), F i)
              + ∑ j ∈ Finset.range (r - ℓ * B), F (ℓ * B + j) := by
          conv_lhs => rw [← hsplit]
          exact Finset.sum_range_add F (ℓ * B) (r - ℓ * B)
        rw [hLHS, ih (ℓ * B) le_rfl]
        congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have hmul : ℓ * k + ℓ ≤ ℓ * B := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left ℓ hk'
          have hcomm : k * ℓ = ℓ * k := Nat.mul_comm k ℓ
          have hmin1 : min ℓ (ℓ * B - k * ℓ) = ℓ := by rw [hcomm]; omega
          have hmin2 : min ℓ (r - k * ℓ) = ℓ := by rw [hcomm]; omega
          rw [hmin1, hmin2]
        · have hmin3 : min ℓ (r - B * ℓ) = r - ℓ * B := by
            rw [Nat.mul_comm B ℓ]; omega
          rw [hmin3, Nat.mul_comm B ℓ]
private lemma sum_range_parity_split {M : Type*} [AddCommMonoid M] (G : ℕ → M)
    (B : ℕ) :
    ∑ k ∈ Finset.range B, G k
      = (∑ t ∈ Finset.range ((B + 1) / 2), G (2 * t))
        + ∑ t ∈ Finset.range (B / 2), G (2 * t + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd B with hev | hodd
      · obtain ⟨m, hm⟩ := hev
        subst hm
        have h1 : (m + m + 1) / 2 = m := by omega
        have h2 : (m + m) / 2 = m := by omega
        have h3 : (m + m + 1 + 1) / 2 = m + 1 := by omega
        rw [h1, h2, h3, Finset.sum_range_succ]
        have h4 : 2 * m = m + m := two_mul m
        rw [h4]
        abel
      · obtain ⟨m, hm⟩ := hodd
        subst hm
        have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
        rw [h1, h2, h3, Finset.sum_range_succ (fun t => G (2 * t + 1)) m]
        abel
private lemma le_mul_blocks (r : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    r ≤ ℓ * ((r + ℓ - 1) / ℓ) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]
  · have h1 : r + ℓ - 1 = (r - 1) + ℓ := by omega
    rw [h1, Nat.add_div_right _ hℓ, Nat.mul_add, Nat.mul_one]
    have h2 := Nat.div_add_mod (r - 1) ℓ
    have h3 : (r - 1) % ℓ < ℓ := Nat.mod_lt _ hℓ
    generalize hA : ℓ * ((r - 1) / ℓ) = A at h2 ⊢
    generalize hM : (r - 1) % ℓ = M at h2 h3
    omega
private lemma blocks_le {r ℓ : ℕ} (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) :
    (r + ℓ - 1) / ℓ ≤ r := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have hL : (1 + a) + (1 + b) - 1 = 1 + a + b := by omega
  have hexp : (1 + a) * (1 + b) = (1 + a + b) + a * b := by ring
  have h : (1 + a) + (1 + b) - 1 ≤ (1 + a) * (1 + b) := by
    rw [hL, hexp]; exact Nat.le_add_right _ _
  calc ((1 + a) + (1 + b) - 1) / (1 + b)
      ≤ ((1 + a) * (1 + b)) / (1 + b) := Nat.div_le_div_right h
    _ = 1 + a := Nat.mul_div_cancel (1 + a) (by omega)
private lemma integrable_exp_of_bound {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ᵐ y ∂Erdos1002.gaussMeasure, |f y| ≤ K) :
    Integrable (fun y => Real.exp (f y)) Erdos1002.gaussMeasure := by
  refine Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp K) ?_
  filter_upwards [hK] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hy)
private lemma integral_blockObs_le
    {C₀ : ℝ}
    (hblk : ∀ u : ℝ, 0 ≤ u → ∀ t ℓ : ℕ,
      ∫ x, (∑ i ∈ Finset.range ℓ,
            (capLog u (Erdos1002.gaussOrbit (t + i) x)
              - ∫ y, capLog u y ∂Erdos1002.gaussMeasure)) ^ 2
          ∂Erdos1002.gaussMeasure ≤ C₀ * ℓ)
    {u : ℝ} (hu : 0 ≤ u) (W : ℕ) {s : ℝ} {n : ℕ}
    (hsmall : |s| * ((n : ℝ) * (u + 3)) ≤ 1 / 2) :
    ∫ y, blockObs u W s n y ∂Erdos1002.gaussMeasure
      ≤ Real.exp (s * ((n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
          + 2 * s ^ 2 * (C₀ * n)
          + |s| * ((n : ℝ)
              * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)))) := by
  have hm0 := integral_capLog_nonpos u hu
  have hm1 := neg_exp_le_integral_capLog u hu
  have hmabs : |∫ x, capLog u x ∂Erdos1002.gaussMeasure| ≤ 1 := by
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have hle1 : Real.exp (-u / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have haeorb : ∀ᵐ y ∂Erdos1002.gaussMeasure, ∀ j : ℕ,
      Erdos1002.gaussOrbit j y ∈ Ioo (0 : ℝ) 1
        ∧ Irrational (Erdos1002.gaussOrbit j y) := by
    filter_upwards [ae_gauss_unit_irrational] with y hy j
    exact ⟨gaussIter_mem_Ioo hy.1 hy.2 j, gaussIter_irrational hy.2 j⟩
  have hmeasCap : ∀ j : ℕ,
      Measurable (fun y => capLog u (Erdos1002.gaussOrbit j y)) :=
    fun j => (measurable_capLog u).comp (Erdos1002.measurable_gaussOrbit j)
  have hmeasCS : Measurable
      (fun y => ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)) :=
    Finset.measurable_sum _ (fun j _ => hmeasCap j)
  have hintCap : ∀ j : ℕ,
      Integrable (fun y => capLog u (Erdos1002.gaussOrbit j y))
        Erdos1002.gaussMeasure := by
    intro j
    refine Integrable.of_bound (hmeasCap j).aestronglyMeasurable
      (u + lyapunov) ?_
    filter_upwards [haeorb] with y hy
    rw [Real.norm_eq_abs]
    exact abs_capLog_le hu (hy j).1.2.le
  have hintCS : ∫ y, (∑ j ∈ Finset.range n,
        capLog u (Erdos1002.gaussOrbit j y)) ∂Erdos1002.gaussMeasure
      = (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure := by
    rw [integral_finset_sum _ (fun j _ => hintCap j)]
    have hterm : ∀ j ∈ Finset.range n,
        ∫ y, capLog u (Erdos1002.gaussOrbit j y) ∂Erdos1002.gaussMeasure
          = ∫ x, capLog u x ∂Erdos1002.gaussMeasure := fun j _ =>
      integral_comp_gaussOrbit j (capLog u)
        (measurable_capLog u).aestronglyMeasurable
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have haeCSbd : ∀ᵐ y ∂Erdos1002.gaussMeasure,
      |∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)|
        ≤ (n : ℝ) * (u + lyapunov) := by
    filter_upwards [haeorb] with y hy
    calc |∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)|
        ≤ ∑ j ∈ Finset.range n, |capLog u (Erdos1002.gaussOrbit j y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.range n).card • (u + lyapunov) :=
          Finset.sum_le_card_nsmul _ _ _
            (fun j _ => abs_capLog_le hu (hy j).1.2.le)
      _ = (n : ℝ) * (u + lyapunov) := by rw [Finset.card_range, nsmul_eq_mul]
  have haeGbd : ∀ᵐ y ∂Erdos1002.gaussMeasure,
      |(∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure|
        ≤ (n : ℝ) * (u + 3) := by
    filter_upwards [haeCSbd] with y hy
    have hlam := lyapunov_lt_two
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc |(∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure|
        ≤ |∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)|
            + |(n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure| :=
          abs_sub _ _
      _ ≤ (n : ℝ) * (u + lyapunov) + (n : ℝ) * 1 := by
          have habs2 : |(n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure|
              = (n : ℝ) * |∫ x, capLog u x ∂Erdos1002.gaussMeasure| := by
            rw [abs_mul, abs_of_nonneg hn0]
          rw [habs2]
          have := mul_le_mul_of_nonneg_left hmabs hn0
          linarith
      _ ≤ (n : ℝ) * (u + 3) := by nlinarith only [hlam]
  have hpt1 : ∀ᵐ y ∂Erdos1002.gaussMeasure,
      blockObs u W s n y
        ≤ Real.exp (|s| * ((n : ℝ)
              * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))))
            * Real.exp (s * ∑ j ∈ Finset.range n,
                capLog u (Erdos1002.gaussOrbit j y)) := by
    filter_upwards [haeorb] with y hy
    have herr : |(∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
        - ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)|
        ≤ (n : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range n, (hatSite u W (Erdos1002.gaussOrbit j y)
            - capLog u (Erdos1002.gaussOrbit j y))|
          ≤ ∑ j ∈ Finset.range n, |hatSite u W (Erdos1002.gaussOrbit j y)
              - capLog u (Erdos1002.gaussOrbit j y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Finset.range n).card
              • (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) :=
            Finset.sum_le_card_nsmul _ _ _
              (fun j _ => abs_hatSite_sub_capLog_le u W (hy j).1 (hy j).2)
        _ = (n : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) := by
            rw [Finset.card_range, nsmul_eq_mul]
    unfold blockObs
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hkey : s * (∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
        - s * ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)
        ≤ |s| * ((n : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))) := by
      calc s * (∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
            - s * ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)
          = s * ((∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
              - ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)) := by
            ring
        _ ≤ |s * ((∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
              - ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))| :=
            le_abs_self _
        _ = |s| * |(∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y))
              - ∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y)| :=
            abs_mul _ _
        _ ≤ |s| * ((n : ℝ)
              * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))) :=
            mul_le_mul_of_nonneg_left herr (abs_nonneg s)
    linarith
  have hintBlock : Integrable (blockObs u W s n) Erdos1002.gaussMeasure := by
    have hmeasIn : Measurable (fun y : ℝ =>
        s * ∑ j ∈ Finset.range n, hatSite u W (Erdos1002.gaussOrbit j y)) :=
      (Finset.measurable_sum _ (fun j _ =>
        (measurable_hatSite u W).comp (Erdos1002.measurable_gaussOrbit j))).const_mul s
    exact integrable_exp_of_bound hmeasIn (ae_of_all _ (fun y => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_hatBlock_le hu W n y) (abs_nonneg s)))
  have hintExpCS : Integrable
      (fun y => Real.exp (s * ∑ j ∈ Finset.range n,
        capLog u (Erdos1002.gaussOrbit j y))) Erdos1002.gaussMeasure := by
    refine integrable_exp_of_bound (hmeasCS.const_mul s)
      (K := |s| * ((n : ℝ) * (u + lyapunov))) ?_
    filter_upwards [haeCSbd] with y hy
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg s)
  have hintG : Integrable (fun y =>
      (∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
      Erdos1002.gaussMeasure :=
    (integrable_finset_sum _ (fun j _ => hintCap j)).sub (integrable_const _)
  have hmeasG : Measurable (fun y =>
      (∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) :=
    hmeasCS.sub measurable_const
  have hintG2 : Integrable (fun y =>
      ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2)
      Erdos1002.gaussMeasure := by
    refine Integrable.of_bound (hmeasG.pow_const 2).aestronglyMeasurable
      (((n : ℝ) * (u + 3)) ^ 2) ?_
    filter_upwards [haeGbd] with y hy
    rw [Real.norm_eq_abs, abs_pow]
    have h0 : (0 : ℝ) ≤ |(∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure| := abs_nonneg _
    exact pow_le_pow_left₀ h0 hy 2
  have hintExpG : Integrable (fun y =>
      Real.exp (s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)))
      Erdos1002.gaussMeasure := by
    refine integrable_exp_of_bound (hmeasG.const_mul s) (K := 1 / 2) ?_
    filter_upwards [haeGbd] with y hy
    rw [abs_mul]
    calc |s| * |(∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure|
        ≤ |s| * ((n : ℝ) * (u + 3)) :=
          mul_le_mul_of_nonneg_left hy (abs_nonneg s)
      _ ≤ 1 / 2 := hsmall
  have hEG : ∫ y, ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
      - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
      ∂Erdos1002.gaussMeasure = 0 := by
    rw [integral_sub (integrable_finset_sum _ (fun j _ => hintCap j))
      (integrable_const _), hintCS, integral_const]
    simp
  have hEG2 : ∫ y, ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
      - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2
      ∂Erdos1002.gaussMeasure ≤ C₀ * n := by
    have h := hblk u hu 0 n
    simp only [zero_add] at h
    have hcong : ∀ y : ℝ,
        (∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure
        = ∑ i ∈ Finset.range n, (capLog u (Erdos1002.gaussOrbit i y)
            - ∫ x, capLog u x ∂Erdos1002.gaussMeasure) := by
      intro y
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    calc ∫ y, ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2
          ∂Erdos1002.gaussMeasure
        = ∫ y, (∑ i ∈ Finset.range n, (capLog u (Erdos1002.gaussOrbit i y)
            - ∫ x, capLog u x ∂Erdos1002.gaussMeasure)) ^ 2
            ∂Erdos1002.gaussMeasure := by
          apply integral_congr_ae
          exact ae_of_all _ (fun y => congrArg (· ^ 2) (hcong y))
      _ ≤ C₀ * n := h
  have hptT : ∀ᵐ y ∂Erdos1002.gaussMeasure,
      Real.exp (s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
      ≤ 1 + s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
        + 2 * s ^ 2 * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2 := by
    filter_upwards [haeGbd] with y hy
    have hx : s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ≤ 1 / 2 := by
      calc s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
          ≤ |s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)| := le_abs_self _
        _ = |s| * |(∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure| := abs_mul _ _
        _ ≤ |s| * ((n : ℝ) * (u + 3)) :=
            mul_le_mul_of_nonneg_left hy (abs_nonneg s)
        _ ≤ 1 / 2 := hsmall
    calc Real.exp (s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
        ≤ 1 + s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
          + 2 * (s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)) ^ 2 :=
          exp_taylor_le hx
      _ = 1 + s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
          + 2 * s ^ 2 * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
            - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2 := by ring
  have hintRHS : Integrable (fun y =>
      1 + s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
      + 2 * s ^ 2 * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2)
      Erdos1002.gaussMeasure :=
    (((integrable_const 1).add (hintG.const_mul s)).add (hintG2.const_mul (2 * s ^ 2)))
  have hint_a : Integrable (fun y =>
      1 + s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
      Erdos1002.gaussMeasure :=
    (integrable_const 1).add (hintG.const_mul s)
  have hint_b : Integrable (fun y =>
      2 * s ^ 2 * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2)
      Erdos1002.gaussMeasure :=
    hintG2.const_mul (2 * s ^ 2)
  have hint_s : Integrable (fun y =>
      s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
      Erdos1002.gaussMeasure :=
    hintG.const_mul s
  have hTaylorInt : ∫ y,
      Real.exp (s * ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
        - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
      ∂Erdos1002.gaussMeasure ≤ Real.exp (2 * s ^ 2 * (C₀ * n)) := by
    have step := integral_mono_ae hintExpG hintRHS hptT
    rw [integral_add hint_a hint_b,
      integral_add (integrable_const 1) hint_s,
      integral_const_mul, integral_const_mul, hEG, integral_const] at step
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero] at step
    have h2 : 2 * s ^ 2 * ∫ y,
        ((∑ j ∈ Finset.range n, capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure) ^ 2
        ∂Erdos1002.gaussMeasure ≤ 2 * s ^ 2 * (C₀ * n) :=
      mul_le_mul_of_nonneg_left hEG2 (by positivity)
    have h3 := Real.add_one_le_exp (2 * s ^ 2 * (C₀ * n))
    linarith
  have step1 : ∫ y, blockObs u W s n y ∂Erdos1002.gaussMeasure
      ≤ Real.exp (|s| * ((n : ℝ)
            * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))))
          * ∫ y, Real.exp (s * ∑ j ∈ Finset.range n,
              capLog u (Erdos1002.gaussOrbit j y)) ∂Erdos1002.gaussMeasure := by
    have := integral_mono_ae hintBlock (hintExpCS.const_mul _) hpt1
    rwa [integral_const_mul] at this
  have hfactor : ∫ y, Real.exp (s * ∑ j ∈ Finset.range n,
        capLog u (Erdos1002.gaussOrbit j y)) ∂Erdos1002.gaussMeasure
      = Real.exp (s * ((n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
        * ∫ y, Real.exp (s * ((∑ j ∈ Finset.range n,
            capLog u (Erdos1002.gaussOrbit j y))
          - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
          ∂Erdos1002.gaussMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only []
    rw [← Real.exp_add]
    congr 1
    ring
  calc ∫ y, blockObs u W s n y ∂Erdos1002.gaussMeasure
      ≤ Real.exp (|s| * ((n : ℝ)
            * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))))
          * ∫ y, Real.exp (s * ∑ j ∈ Finset.range n,
              capLog u (Erdos1002.gaussOrbit j y)) ∂Erdos1002.gaussMeasure := step1
    _ = Real.exp (|s| * ((n : ℝ)
            * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))))
          * (Real.exp (s * ((n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
            * ∫ y, Real.exp (s * ((∑ j ∈ Finset.range n,
                capLog u (Erdos1002.gaussOrbit j y))
              - (n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
              ∂Erdos1002.gaussMeasure) := by rw [hfactor]
    _ ≤ Real.exp (|s| * ((n : ℝ)
            * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))))
          * (Real.exp (s * ((n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure))
            * Real.exp (2 * s ^ 2 * (C₀ * n))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left hTaylorInt (Real.exp_nonneg _)
    _ = Real.exp (s * ((n : ℝ) * ∫ x, capLog u x ∂Erdos1002.gaussMeasure)
          + 2 * s ^ 2 * (C₀ * n)
          + |s| * ((n : ℝ)
              * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
private lemma integral_exp_class_le
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hblk : ∀ u : ℝ, 0 ≤ u → ∀ t ℓ : ℕ,
      ∫ x, (∑ i ∈ Finset.range ℓ,
            (capLog u (Erdos1002.gaussOrbit (t + i) x)
              - ∫ y, capLog u y ∂Erdos1002.gaussMeasure)) ^ 2
          ∂Erdos1002.gaussMeasure ≤ C₀ * ℓ)
    {u : ℝ} (hu : 0 ≤ u) {r W : ℕ} (hW : 1 ≤ W)
    (hmix : (r : ℝ) * (24 * (527 / 540 : ℝ) ^ W) ≤ 1)
    (hwin : (r : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) ≤ 1)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσsmall : σ * (4 * W * (u + 3)) ≤ 1 / 2)
    {s : ℝ} (hs : |s| = 2 * σ)
    {Dr : ℝ}
    (hDr : ∀ L : ℝ, 0 ≤ L → L ≤ (r : ℝ) →
      s * ((∫ x, capLog u x ∂Erdos1002.gaussMeasure) * L) ≤ Dr)
    {c : ℕ} (hc : c ≤ r) {kf : ℕ → ℕ} (hkf : ∀ t, kf t + 2 ≤ kf (t + 1))
    (hL : (∑ t ∈ Finset.range c,
        ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ)) ≤ (r : ℝ)) :
    ∫ α, Real.exp (s * ∑ t ∈ Finset.range c,
          blockSum u W (2 * W) r (kf t) α) ∂Erdos1002.gaussMeasure
      ≤ Real.exp (2 + 8 * C₀ * σ ^ 2 * r + Dr) := by
  have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  set bl : List (ℕ × (ℝ → ℝ)) := (List.range c).map
    (fun t => (kf t * (2 * W),
      blockObs u W s (min (2 * W) (r - kf t * (2 * W))))) with hbl
  have hmemf : ∀ p ∈ bl, ∃ t, p = (kf t * (2 * W),
      blockObs u W s (min (2 * W) (r - kf t * (2 * W)))) := by
    intro p hp
    rw [hbl, List.mem_map] at hp
    obtain ⟨t, _, rfl⟩ := hp
    exact ⟨t, rfl⟩
  have hmeas : ∀ p ∈ bl, Measurable p.2 := by
    intro p hp
    obtain ⟨t, rfl⟩ := hmemf p hp
    exact measurable_blockObs _ _ _ _
  have h0 : ∀ p ∈ bl, ∀ x, 0 ≤ p.2 x := by
    intro p hp x
    obtain ⟨t, rfl⟩ := hmemf p hp
    exact (blockObs_pos _ _ _ _ _).le
  have hBd : (1 : ℝ) ≤ Real.exp (2 * σ * (2 * (W : ℝ) * (u + 2))) := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    have h1 : (0 : ℝ) ≤ 2 * (W : ℝ) * (u + 2) := by nlinarith only [hWR, hu]
    nlinarith only [hσ, h1]
  have hbd : ∀ p ∈ bl, ∀ x,
      p.2 x ≤ Real.exp (2 * σ * (2 * (W : ℝ) * (u + 2))) := by
    intro p hp x
    obtain ⟨t, rfl⟩ := hmemf p hp
    have h := blockObs_le hu W s
      (n := min (2 * W) (r - kf t * (2 * W))) (Nat.min_le_left _ _) x
    rwa [hs] at h
  have hdet : ∀ p ∈ bl, DigitDetermined (3 * W) p.2 := by
    intro p hp
    obtain ⟨t, rfl⟩ := hmemf p hp
    exact blockObs_digitDetermined u W s (Nat.min_le_left _ _)
  have hsep : List.IsChain
      (fun p q : ℕ × (ℝ → ℝ) => p.1 + 3 * W + W ≤ q.1) bl := by
    rw [hbl, List.isChain_map, List.isChain_range]
    intro t _
    show kf t * (2 * W) + 3 * W + W ≤ kf (t + 1) * (2 * W)
    have h2 := hkf t
    have h3 : (kf t + 2) * (2 * W) ≤ kf (t + 1) * (2 * W) :=
      Nat.mul_le_mul_right (2 * W) h2
    have h4 : (kf t + 2) * (2 * W) = kf t * (2 * W) + 4 * W := by ring
    omega
  have hdec := separated_product_decouple (3 * W) W bl hmeas h0 hBd hbd hdet hsep
  have hpoint : ∀ α : ℝ,
      (bl.map (fun p => p.2 (Erdos1002.gaussOrbit p.1 α))).prod
        = Real.exp (s * ∑ t ∈ Finset.range c,
            blockSum u W (2 * W) r (kf t) α) := by
    intro α
    rw [hbl, List.map_map, list_range_map_prod, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro t _
    exact blockObs_orbit u W (2 * W) r s (kf t) α
  have hlenbl : bl.length = c := by rw [hbl]; simp
  have hRHS : (bl.map (fun p => ∫ x, p.2 x ∂Erdos1002.gaussMeasure)).prod
      = ∏ t ∈ Finset.range c, ∫ x, blockObs u W s
          (min (2 * W) (r - kf t * (2 * W))) x ∂Erdos1002.gaussMeasure := by
    rw [hbl, List.map_map, list_range_map_prod]
    rfl
  have hfac : ∀ t ∈ Finset.range c,
      ∫ x, blockObs u W s (min (2 * W) (r - kf t * (2 * W))) x
          ∂Erdos1002.gaussMeasure
        ≤ Real.exp ((s * ∫ x, capLog u x ∂Erdos1002.gaussMeasure
            + 2 * s ^ 2 * C₀
            + |s| * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)))
          * ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ)) := by
    intro t _
    have hnle : ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ) ≤ 2 * (W : ℝ) := by
      have h := Nat.min_le_left (2 * W) (r - kf t * (2 * W))
      exact_mod_cast h
    have hsm : |s| * (((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ) * (u + 3))
        ≤ 1 / 2 := by
      rw [hs]
      calc 2 * σ * (((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ) * (u + 3))
          ≤ 2 * σ * (2 * (W : ℝ) * (u + 3)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith only [hσ])
            exact mul_le_mul_of_nonneg_right hnle (by linarith only [hu])
        _ = σ * (4 * (W : ℝ) * (u + 3)) := by ring
        _ ≤ 1 / 2 := hσsmall
    refine le_trans (integral_blockObs_le hblk hu W hsm) (le_of_eq ?_)
    congr 1
    ring
  have hprodle : (bl.map (fun p => ∫ x, p.2 x ∂Erdos1002.gaussMeasure)).prod
      ≤ Real.exp ((s * ∫ x, capLog u x ∂Erdos1002.gaussMeasure
          + 2 * s ^ 2 * C₀
          + |s| * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)))
        * ∑ t ∈ Finset.range c,
            ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ)) := by
    rw [hRHS, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro t _
      exact integral_nonneg (fun x => (blockObs_pos _ _ _ _ _).le)
    · exact hfac
  have hL0 : 0 ≤ ∑ t ∈ Finset.range c,
      ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ) :=
    Finset.sum_nonneg (fun t _ => Nat.cast_nonneg _)
  have hδ0 : (0 : ℝ) ≤ Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W) := by
    positivity
  have hexpo : (s * ∫ x, capLog u x ∂Erdos1002.gaussMeasure
      + 2 * s ^ 2 * C₀
      + |s| * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)))
      * (∑ t ∈ Finset.range c, ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ))
      ≤ Dr + 8 * C₀ * σ ^ 2 * r + 1 := by
    set L := ∑ t ∈ Finset.range c,
      ((min (2 * W) (r - kf t * (2 * W)) : ℕ) : ℝ) with hLdef
    have e1 : s * ((∫ x, capLog u x ∂Erdos1002.gaussMeasure) * L) ≤ Dr :=
      hDr L hL0 hL
    have hs2 : s ^ 2 = 4 * σ ^ 2 := by rw [← sq_abs, hs]; ring
    have e2 : 2 * s ^ 2 * C₀ * L ≤ 8 * C₀ * σ ^ 2 * r := by
      rw [hs2]
      have hco : (0 : ℝ) ≤ 8 * σ ^ 2 * C₀ :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg σ)) hC₀.le
      nlinarith only [mul_le_mul_of_nonneg_left hL hco, hL, hco]
    have e3 : |s| * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) * L ≤ 1 := by
      rw [hs]
      have h12 : (12 : ℝ) ≤ 4 * (W : ℝ) * (u + 3) := by nlinarith only [hWR, hu]
      have hσ12 : σ * 12 ≤ σ * (4 * (W : ℝ) * (u + 3)) :=
        mul_le_mul_of_nonneg_left h12 hσ
      have hσhalf : σ ≤ 1 / 2 := by
        have := hσsmall
        nlinarith only [hσsmall, hσ12]
      have h5 : (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) * L
          ≤ (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) * r :=
        mul_le_mul_of_nonneg_left hL hδ0
      nlinarith only [hwin, hσsmall, hσ12, hσ, h5]
    nlinarith only [e1, e2, e3]
  have hclen : ((1 : ℝ) + 24 * (527 / 540 : ℝ) ^ W) ^ bl.length ≤ Real.exp 1 := by
    rw [hlenbl]
    have hε0 : (0 : ℝ) ≤ 24 * (527 / 540 : ℝ) ^ W := by positivity
    have h1 : (1 + 24 * (527 / 540 : ℝ) ^ W)
        ≤ Real.exp (24 * (527 / 540 : ℝ) ^ W) := by
      have := Real.add_one_le_exp (24 * (527 / 540 : ℝ) ^ W); linarith only [this]
    have h2 : ((1 : ℝ) + 24 * (527 / 540 : ℝ) ^ W) ^ c
        ≤ Real.exp (24 * (527 / 540 : ℝ) ^ W) ^ c :=
      pow_le_pow_left₀ (by linarith only [hε0]) h1 c
    rw [← Real.exp_nat_mul] at h2
    have h3 : (c : ℝ) * (24 * (527 / 540 : ℝ) ^ W)
        ≤ (r : ℝ) * (24 * (527 / 540 : ℝ) ^ W) := by
      apply mul_le_mul_of_nonneg_right _ hε0
      exact_mod_cast hc
    exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hmix, h3]))
  calc ∫ α, Real.exp (s * ∑ t ∈ Finset.range c,
        blockSum u W (2 * W) r (kf t) α) ∂Erdos1002.gaussMeasure
      = ∫ α, (bl.map (fun p => p.2 (Erdos1002.gaussOrbit p.1 α))).prod
          ∂Erdos1002.gaussMeasure := by
        apply integral_congr_ae
        exact ae_of_all _ (fun α => (hpoint α).symm)
    _ ≤ (1 + 24 * (527 / 540 : ℝ) ^ W) ^ bl.length
          * (bl.map (fun p => ∫ x, p.2 x ∂Erdos1002.gaussMeasure)).prod := hdec
    _ ≤ Real.exp 1 * Real.exp (Dr + 8 * C₀ * σ ^ 2 * r + 1) := by
        apply mul_le_mul hclen (hprodle.trans (Real.exp_le_exp.mpr hexpo)) _
          (Real.exp_nonneg _)
        rw [hRHS]
        exact Finset.prod_nonneg
          (fun t _ => integral_nonneg (fun x => (blockObs_pos _ _ _ _ _).le))
    _ = Real.exp (2 + 8 * C₀ * σ ^ 2 * r + Dr) := by
        rw [← Real.exp_add]
        congr 1
        ring
set_option maxHeartbeats 1600000 in
theorem exists_hatSum_mgf :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ u : ℝ, 0 ≤ u → ∀ r W : ℕ, 1 ≤ r → 1 ≤ W →
      (r : ℝ) * (24 * (527 / 540 : ℝ) ^ W) ≤ 1 →
      (r : ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) ≤ 1 →
      ∀ σ : ℝ, 0 ≤ σ → σ * (4 * W * (u + 3)) ≤ 1 / 2 →
      (∫ α, Real.exp (σ * hatSum u W r α) ∂Erdos1002.gaussMeasure
          ≤ Real.exp (C₁ * (1 + σ ^ 2 * r)))
      ∧ (∫ α, Real.exp (-(σ * hatSum u W r α)) ∂Erdos1002.gaussMeasure
          ≤ Real.exp (C₁ * (1 + σ ^ 2 * r + σ * r * Real.exp (-u / 2)))) := by
  obtain ⟨C₀, hC₀pos, hblk⟩ := exists_block_sq_bound
  refine ⟨8 * C₀ + 2, by linarith, ?_⟩
  intro u hu r W hr hW hmix hwin σ hσ hσsmall
  have hm0 := integral_capLog_nonpos u hu
  have hm1 := neg_exp_le_integral_capLog u hu
  have hlam0 := lyapunov_pos'
  have hℓpos : 0 < 2 * W := by omega
  set B := (r + 2 * W - 1) / (2 * W) with hBdef
  have hrB : r ≤ 2 * W * B := le_mul_blocks r hℓpos
  have hBr : B ≤ r := blocks_le hr (by omega)
  have hsplit : ∀ α : ℝ, hatSum u W r α
      = ∑ k ∈ Finset.range B, blockSum u W (2 * W) r k α := by
    intro α
    unfold hatSum blockSum
    exact sum_block_split (fun i => hatSite u W (Erdos1002.gaussOrbit i α))
      (2 * W) B r hrB
  have hparity : ∀ α : ℝ,
      (∑ k ∈ Finset.range B, blockSum u W (2 * W) r k α)
        = (∑ t ∈ Finset.range ((B + 1) / 2), blockSum u W (2 * W) r (2 * t) α)
          + ∑ t ∈ Finset.range (B / 2), blockSum u W (2 * W) r (2 * t + 1) α :=
    fun α => sum_range_parity_split (fun k => blockSum u W (2 * W) r k α) B
  have hlensum : (∑ k ∈ Finset.range B, min (2 * W) (r - k * (2 * W))) = r := by
    have h := sum_block_split (fun _ => (1 : ℕ)) (2 * W) B r hrB
    simpa using h.symm
  have hpar2 : (∑ k ∈ Finset.range B, min (2 * W) (r - k * (2 * W)))
      = (∑ t ∈ Finset.range ((B + 1) / 2), min (2 * W) (r - 2 * t * (2 * W)))
        + ∑ t ∈ Finset.range (B / 2), min (2 * W) (r - (2 * t + 1) * (2 * W)) :=
    sum_range_parity_split (fun k => min (2 * W) (r - k * (2 * W))) B
  rw [hlensum] at hpar2
  have hS0 : (∑ t ∈ Finset.range ((B + 1) / 2),
      min (2 * W) (r - 2 * t * (2 * W))) ≤ r := by omega
  have hS1 : (∑ t ∈ Finset.range (B / 2),
      min (2 * W) (r - (2 * t + 1) * (2 * W))) ≤ r := by omega
  have hL0R : (∑ t ∈ Finset.range ((B + 1) / 2),
      ((min (2 * W) (r - 2 * t * (2 * W)) : ℕ) : ℝ)) ≤ (r : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hS0
  have hL1R : (∑ t ∈ Finset.range (B / 2),
      ((min (2 * W) (r - (2 * t + 1) * (2 * W)) : ℕ) : ℝ)) ≤ (r : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hS1
  have hc0 : (B + 1) / 2 ≤ r := by omega
  have hc1 : B / 2 ≤ r := by omega
  have habsHS : ∀ α : ℝ, |hatSum u W r α| ≤ (r : ℝ) * (u + lyapunov) := by
    intro α
    unfold hatSum
    calc |∑ i ∈ Finset.range r, hatSite u W (Erdos1002.gaussOrbit i α)|
        ≤ ∑ i ∈ Finset.range r, |hatSite u W (Erdos1002.gaussOrbit i α)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.range r).card • (u + lyapunov) :=
          Finset.sum_le_card_nsmul _ _ _ (fun i _ => abs_hatSite_le hu W _)
      _ = (r : ℝ) * (u + lyapunov) := by rw [Finset.card_range, nsmul_eq_mul]
  have habsE : ∀ α : ℝ,
      |∑ t ∈ Finset.range ((B + 1) / 2), blockSum u W (2 * W) r (2 * t) α|
        ≤ (r : ℝ) * (u + lyapunov) := by
    intro α
    calc |∑ t ∈ Finset.range ((B + 1) / 2), blockSum u W (2 * W) r (2 * t) α|
        ≤ ∑ t ∈ Finset.range ((B + 1) / 2), |blockSum u W (2 * W) r (2 * t) α| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range ((B + 1) / 2),
            ((min (2 * W) (r - 2 * t * (2 * W)) : ℕ) : ℝ) * (u + lyapunov) :=
          Finset.sum_le_sum (fun t _ => abs_blockSum_le hu W (2 * W) r (2 * t) α)
      _ = (∑ t ∈ Finset.range ((B + 1) / 2),
            ((min (2 * W) (r - 2 * t * (2 * W)) : ℕ) : ℝ)) * (u + lyapunov) := by
          rw [← Finset.sum_mul]
      _ ≤ (r : ℝ) * (u + lyapunov) :=
          mul_le_mul_of_nonneg_right hL0R (by linarith only [hu, hlam0])
  have habsO : ∀ α : ℝ,
      |∑ t ∈ Finset.range (B / 2), blockSum u W (2 * W) r (2 * t + 1) α|
        ≤ (r : ℝ) * (u + lyapunov) := by
    intro α
    calc |∑ t ∈ Finset.range (B / 2), blockSum u W (2 * W) r (2 * t + 1) α|
        ≤ ∑ t ∈ Finset.range (B / 2), |blockSum u W (2 * W) r (2 * t + 1) α| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range (B / 2),
            ((min (2 * W) (r - (2 * t + 1) * (2 * W)) : ℕ) : ℝ) * (u + lyapunov) :=
          Finset.sum_le_sum (fun t _ => abs_blockSum_le hu W (2 * W) r (2 * t + 1) α)
      _ = (∑ t ∈ Finset.range (B / 2),
            ((min (2 * W) (r - (2 * t + 1) * (2 * W)) : ℕ) : ℝ)) * (u + lyapunov) := by
          rw [← Finset.sum_mul]
      _ ≤ (r : ℝ) * (u + lyapunov) :=
          mul_le_mul_of_nonneg_right hL1R (by linarith only [hu, hlam0])
  have hmeasBS : ∀ k : ℕ, Measurable (fun α => blockSum u W (2 * W) r k α) := by
    intro k
    unfold blockSum
    exact Finset.measurable_sum _ (fun j _ =>
      (measurable_hatSite u W).comp (Erdos1002.measurable_gaussOrbit _))
  have hmeasE : Measurable (fun α : ℝ => ∑ t ∈ Finset.range ((B + 1) / 2),
      blockSum u W (2 * W) r (2 * t) α) :=
    Finset.measurable_sum _ (fun t _ => hmeasBS (2 * t))
  have hmeasO : Measurable (fun α : ℝ => ∑ t ∈ Finset.range (B / 2),
      blockSum u W (2 * W) r (2 * t + 1) α) :=
    Finset.measurable_sum _ (fun t _ => hmeasBS (2 * t + 1))
  have main : ∀ s' : ℝ, |s'| = σ → ∀ Dr : ℝ,
      (∀ L : ℝ, 0 ≤ L → L ≤ (r : ℝ) →
        (2 * s') * ((∫ x, capLog u x ∂Erdos1002.gaussMeasure) * L) ≤ Dr) →
      ∫ α, Real.exp (s' * hatSum u W r α) ∂Erdos1002.gaussMeasure
        ≤ Real.exp (2 + 8 * C₀ * σ ^ 2 * r + Dr) := by
    intro s' hs' Dr hDr
    have habs2 : |2 * s'| = 2 * σ := by
      rw [abs_mul, hs', abs_two]
    have hev := integral_exp_class_le (kf := fun t => 2 * t) hC₀pos hblk hu hW
      hmix hwin hσ hσsmall habs2 hDr hc0
      (fun t => by show 2 * t + 2 ≤ 2 * (t + 1); omega) hL0R
    have hod := integral_exp_class_le (kf := fun t => 2 * t + 1) hC₀pos hblk hu hW
      hmix hwin hσ hσsmall habs2 hDr hc1
      (fun t => by show 2 * t + 1 + 2 ≤ 2 * (t + 1) + 1; omega) hL1R
    beta_reduce at hev hod
    have hpt : ∀ α : ℝ, Real.exp (s' * hatSum u W r α)
        ≤ (Real.exp (2 * s' * ∑ t ∈ Finset.range ((B + 1) / 2),
              blockSum u W (2 * W) r (2 * t) α)
            + Real.exp (2 * s' * ∑ t ∈ Finset.range (B / 2),
              blockSum u W (2 * W) r (2 * t + 1) α)) / 2 := by
      intro α
      rw [hsplit α, hparity α]
      set a := ∑ t ∈ Finset.range ((B + 1) / 2), blockSum u W (2 * W) r (2 * t) α
      set b := ∑ t ∈ Finset.range (B / 2), blockSum u W (2 * W) r (2 * t + 1) α
      have h1 : Real.exp (s' * (a + b)) = Real.exp (s' * a) * Real.exp (s' * b) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (s' * a) * Real.exp (s' * b)
          ≤ (Real.exp (s' * a) ^ 2 + Real.exp (s' * b) ^ 2) / 2 := by
        nlinarith only [sq_nonneg (Real.exp (s' * a) - Real.exp (s' * b))]
      have h3 : Real.exp (s' * a) ^ 2 = Real.exp (2 * s' * a) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (s' * b) ^ 2 = Real.exp (2 * s' * b) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h1]
      rw [h3, h4] at h2
      exact h2
    have hintHS : Integrable (fun α => Real.exp (s' * hatSum u W r α))
        Erdos1002.gaussMeasure := by
      refine integrable_exp_of_bound ((measurable_hatSum u W r).const_mul s')
        (K := |s'| * ((r : ℝ) * (u + lyapunov))) (ae_of_all _ (fun α => ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (habsHS α) (abs_nonneg _)
    have hintE : Integrable (fun α => Real.exp (2 * s' *
        ∑ t ∈ Finset.range ((B + 1) / 2), blockSum u W (2 * W) r (2 * t) α))
        Erdos1002.gaussMeasure := by
      refine integrable_exp_of_bound (hmeasE.const_mul (2 * s'))
        (K := |2 * s'| * ((r : ℝ) * (u + lyapunov))) (ae_of_all _ (fun α => ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (habsE α) (abs_nonneg _)
    have hintO : Integrable (fun α => Real.exp (2 * s' *
        ∑ t ∈ Finset.range (B / 2), blockSum u W (2 * W) r (2 * t + 1) α))
        Erdos1002.gaussMeasure := by
      refine integrable_exp_of_bound (hmeasO.const_mul (2 * s'))
        (K := |2 * s'| * ((r : ℝ) * (u + lyapunov))) (ae_of_all _ (fun α => ?_))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (habsO α) (abs_nonneg _)
    have hintEO : Integrable (fun α =>
        (Real.exp (2 * s' * ∑ t ∈ Finset.range ((B + 1) / 2),
            blockSum u W (2 * W) r (2 * t) α)
          + Real.exp (2 * s' * ∑ t ∈ Finset.range (B / 2),
            blockSum u W (2 * W) r (2 * t + 1) α)) / 2)
        Erdos1002.gaussMeasure := (hintE.add hintO).div_const 2
    have step := integral_mono_ae hintHS hintEO (ae_of_all _ hpt)
    rw [integral_div, integral_add hintE hintO] at step
    linarith only [hev, hod, step]
  refine ⟨?_, ?_⟩
  ·
    have hDr0 : ∀ L : ℝ, 0 ≤ L → L ≤ (r : ℝ) →
        (2 * σ) * ((∫ x, capLog u x ∂Erdos1002.gaussMeasure) * L) ≤ 0 := by
      intro L hL0 hLr
      have h1 : 0 ≤ (-(∫ x, capLog u x ∂Erdos1002.gaussMeasure)) * L :=
        mul_nonneg (by linarith only [hm0]) hL0
      nlinarith only [hσ, h1]
    have h := main σ (abs_of_nonneg hσ) 0 hDr0
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith only [mul_nonneg (sq_nonneg σ) hr0, hC₀pos.le,
      mul_nonneg (mul_nonneg hC₀pos.le (sq_nonneg σ)) hr0, hC₀pos, hr0]
  ·
    have hDrneg : ∀ L : ℝ, 0 ≤ L → L ≤ (r : ℝ) →
        (2 * (-σ)) * ((∫ x, capLog u x ∂Erdos1002.gaussMeasure) * L)
          ≤ 2 * σ * ((r : ℝ) * Real.exp (-u / 2)) := by
      intro L hL0 hLr
      have h1 : -(∫ x, capLog u x ∂Erdos1002.gaussMeasure) ≤ Real.exp (-u / 2) := by
        linarith only [hm1]
      have h2 : (-(∫ x, capLog u x ∂Erdos1002.gaussMeasure)) * L
          ≤ Real.exp (-u / 2) * L := mul_le_mul_of_nonneg_right h1 hL0
      have h3 : Real.exp (-u / 2) * L ≤ Real.exp (-u / 2) * r :=
        mul_le_mul_of_nonneg_left hLr (Real.exp_nonneg _)
      nlinarith only [hσ, h2, h3]
    have habsneg : |(-σ)| = σ := by rw [abs_neg, abs_of_nonneg hσ]
    have h := main (-σ) habsneg _ hDrneg
    have hgoalrw : (fun α => Real.exp (-(σ * hatSum u W r α)))
        = fun α => Real.exp ((-σ) * hatSum u W r α) := by
      funext α; congr 1; ring
    rw [hgoalrw]
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith only [mul_nonneg (sq_nonneg σ) hr0, hC₀pos.le,
      mul_nonneg (mul_nonneg hC₀pos.le (sq_nonneg σ)) hr0,
      mul_nonneg (mul_nonneg hσ hr0) (Real.exp_nonneg (-u / 2)),
      mul_nonneg (mul_nonneg hC₀pos.le (mul_nonneg hσ hr0)) (Real.exp_nonneg (-u / 2)), hC₀pos, hr0, hσ]
end LargeDeviation
end
section
open Set
namespace LargeDeviation
lemma numer_denom_det (α : ℝ) (k : ℕ) :
    (numer α (k + 1) : ℤ) * (denom α k : ℤ)
      - (numer α k : ℤ) * (denom α (k + 1) : ℤ) = (-1) ^ k := by
  induction k with
  | zero =>
    show (numer α 1 : ℤ) * (denom α 0 : ℤ)
        - (numer α 0 : ℤ) * (denom α 1 : ℤ) = (-1) ^ 0
    have h1 : numer α 1 = 1 := rfl
    have h0 : numer α 0 = 0 := rfl
    have hd0 : denom α 0 = 1 := rfl
    rw [h1, h0, hd0]
    norm_num
  | succ k ih =>
    show (numer α (k + 2) : ℤ) * (denom α (k + 1) : ℤ)
        - (numer α (k + 1) : ℤ) * (denom α (k + 2) : ℤ) = (-1) ^ (k + 1)
    have hn : numer α (k + 2) = digit α (k + 1) * numer α (k + 1) + numer α k := rfl
    have hd : denom α (k + 2) = digit α (k + 1) * denom α (k + 1) + denom α k := rfl
    rw [hn, hd]
    push_cast
    linear_combination (-1 : ℤ) * ih
lemma one_le_denom {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (j : ℕ) : 1 ≤ denom α j := by
  have key : ∀ j : ℕ, 1 ≤ denom α j ∧ 1 ≤ denom α (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨(rfl : denom α 0 = 1).ge, ?_⟩
      have h1 : denom α 1 = digit α 0 := rfl
      rw [h1]
      exact one_le_digit hα hirr 0
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      show 1 ≤ denom α (j + 2)
      have h : denom α (j + 2) = digit α (j + 1) * denom α (j + 1) + denom α j := rfl
      rw [h]
      exact le_trans ih.1 (Nat.le_add_left _ _)
  exact (key j).1
lemma denom_le_denom_succ {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (j : ℕ) : denom α j ≤ denom α (j + 1) := by
  cases j with
  | zero =>
    show denom α 0 ≤ denom α 1
    have h0 : denom α 0 = 1 := rfl
    have h1 : denom α 1 = digit α 0 := rfl
    rw [h0, h1]
    exact one_le_digit hα hirr 0
  | succ j =>
    show denom α (j + 1) ≤ denom α (j + 2)
    have h : denom α (j + 2) = digit α (j + 1) * denom α (j + 1) + denom α j := rfl
    rw [h]
    have ha := one_le_digit hα hirr (j + 1)
    exact le_trans (le_mul_of_one_le_left (Nat.zero_le _) ha) (Nat.le_add_right _ _)
lemma betaProd_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α)
    (k : ℕ) : 0 < betaProd α k := by
  have h : betaProd α k = ∏ i ∈ Finset.range (k + 1), gaussIter α i := rfl
  rw [h]
  exact Finset.prod_pos fun i _ => (gaussIter_mem_Ioo hα hirr i).1
lemma denom_mul_betaProd_identity {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (k : ℕ) :
    (denom α (k + 1) : ℝ) * betaProd α k
      + (denom α k : ℝ) * betaProd α (k + 1) = 1 := by
  have hb1 := betaProd_eq_convergent hα hirr k
  have hb2 := betaProd_eq_convergent hα hirr (k + 1)
  have hdetR : (numer α (k + 1) : ℝ) * (denom α k : ℝ)
      - (numer α k : ℝ) * (denom α (k + 1) : ℝ) = (-1) ^ k := by
    exact_mod_cast numer_denom_det α k
  have hpow : ((-1 : ℝ)) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hb1, hb2]
  linear_combination ((-1 : ℝ)) ^ k * hdetR + hpow
lemma betaProd_le_inv_denom {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (k : ℕ) :
    betaProd α k ≤ 1 / (denom α (k + 1) : ℝ) := by
  have hid := denom_mul_betaProd_identity hα hirr k
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hnn : 0 ≤ (denom α k : ℝ) * betaProd α (k + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (betaProd_pos hα hirr (k + 1)).le
  rw [le_div_iff₀ hqpos]
  nlinarith [hid, hnn]
lemma inv_denom_le_betaProd {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (k : ℕ) :
    1 / (2 * (denom α (k + 1) : ℝ)) ≤ betaProd α k := by
  have hid := denom_mul_betaProd_identity hα hirr k
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hqle : (denom α k : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast denom_le_denom_succ hα hirr k
  have hbpos := betaProd_pos hα hirr k
  have hx := gaussIter_mem_Ioo hα hirr (k + 1)
  have hble : betaProd α (k + 1) ≤ betaProd α k := by
    rw [betaProd_succ α k]
    nlinarith [hx.2, hbpos]
  have h2 : 1 ≤ 2 * (denom α (k + 1) : ℝ) * betaProd α k := by
    nlinarith [hid, mul_nonneg (sub_nonneg.mpr hqle) hbpos.le,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (denom α k : ℝ)) (sub_nonneg.mpr hble)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h2]
theorem log_denom_birkhoff_sandwich {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (r : ℕ) (hr : 1 ≤ r) :
    Real.log (denom α r : ℝ)
        ≤ ∑ i ∈ Finset.range r, (-Real.log (gaussIter α i))
      ∧ ∑ i ∈ Finset.range r, (-Real.log (gaussIter α i))
        ≤ Real.log (denom α r : ℝ) + Real.log 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hne : ∀ i ∈ Finset.range (k + 1), gaussIter α i ≠ 0 := fun i _ =>
    (gaussIter_mem_Ioo hα hirr i).1.ne'
  have hlogprod : Real.log (betaProd α k)
      = ∑ i ∈ Finset.range (k + 1), Real.log (gaussIter α i) := by
    have hprod : betaProd α k = ∏ i ∈ Finset.range (k + 1), gaussIter α i := rfl
    rw [hprod, Real.log_prod hne]
  have hsum : ∑ i ∈ Finset.range (k + 1), (-Real.log (gaussIter α i))
      = -Real.log (betaProd α k) := by
    rw [Finset.sum_neg_distrib, hlogprod]
  have hq1 : (1 : ℝ) ≤ (denom α (k + 1) : ℝ) := by
    exact_mod_cast one_le_denom hα hirr (k + 1)
  have hqpos : (0 : ℝ) < (denom α (k + 1) : ℝ) := lt_of_lt_of_le one_pos hq1
  have hbpos := betaProd_pos hα hirr k
  have h1 : Real.log (betaProd α k) ≤ Real.log (1 / (denom α (k + 1) : ℝ)) :=
    Real.log_le_log hbpos (betaProd_le_inv_denom hα hirr k)
  have h2 : Real.log (1 / (2 * (denom α (k + 1) : ℝ))) ≤ Real.log (betaProd α k) :=
    Real.log_le_log (by positivity) (inv_denom_le_betaProd hα hirr k)
  have e1 : Real.log (1 / (denom α (k + 1) : ℝ)) = -Real.log (denom α (k + 1) : ℝ) := by
    rw [one_div, Real.log_inv]
  have e2 : Real.log (1 / (2 * (denom α (k + 1) : ℝ)))
      = -(Real.log 2 + Real.log (denom α (k + 1) : ℝ)) := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (ne_of_gt hqpos)]
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨by rw [hsum]; linarith, by rw [hsum]; linarith⟩
theorem abs_log_denom_sub_lyapunov_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (r : ℕ) :
    |Real.log (denom α r : ℝ) - lyapunov * r|
      ≤ |∑ i ∈ Finset.range r, flog (gaussIter α i)| + Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    have hd : denom α 0 = 1 := rfl
    simp [hd]
    exact hlog2
  · obtain ⟨hs1, hs2⟩ := log_denom_birkhoff_sandwich hα hirr r hrpos
    have hF : ∑ i ∈ Finset.range r, flog (gaussIter α i)
        = (∑ i ∈ Finset.range r, (-Real.log (gaussIter α i))) - lyapunov * (r : ℝ) := by
      simp only [flog]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hF]
    have h1 := le_abs_self
      ((∑ i ∈ Finset.range r, (-Real.log (gaussIter α i))) - lyapunov * (r : ℝ))
    have h2 := neg_le_abs
      ((∑ i ∈ Finset.range r, (-Real.log (gaussIter α i))) - lyapunov * (r : ℝ))
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith
    · linarith
end LargeDeviation
end
section
open Set MeasureTheory Filter
namespace LargeDeviation
private lemma flog_split (u : ℝ) {x : ℝ} (hx : 0 < x) :
    flog x = capLog u x + max (flog x - u) 0 := by
  rw [capLog_eq_min hx]
  rcases le_total (flog x) u with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : flog x - u ≤ 0)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ flog x - u)]
    ring
private lemma min_mul_min_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min a b * min x y ≤ min (a * x) (b * y) := by
  refine le_min ?_ ?_
  · exact mul_le_mul (min_le_left a b) (min_le_left x y) (le_min hx hy) ha
  · exact mul_le_mul (min_le_right a b) (min_le_right x y) (le_min hx hy) hb
private lemma div_le_div'' {a b c d : ℝ} (hc : 0 ≤ c) (hac : a ≤ c)
    (hd : 0 < d) (hdb : d ≤ b) : a / b ≤ c / d := by
  have hb : 0 < b := lt_of_lt_of_le hd hdb
  rw [div_le_div_iff₀ hb hd]
  calc a * d ≤ c * d := mul_le_mul_of_nonneg_right hac hd.le
    _ ≤ c * b := mul_le_mul_of_nonneg_left hdb hc
private lemma abs_hatSum_le {u : ℝ} (hu : 0 ≤ u) (W r : ℕ) (α : ℝ) :
    |hatSum u W r α| ≤ (r : ℝ) * (u + 2) := by
  have hsite : ∀ y : ℝ, |hatSite u W y| ≤ u + 2 := by
    intro y
    rw [abs_le]
    constructor
    · have h1 := neg_lyapunov_le_hatSite hu W y
      have h2 := lyapunov_lt_two
      linarith
    · have h1 := hatSite_le_cap u W y
      linarith
  calc |hatSum u W r α|
      = |∑ i ∈ Finset.range r, hatSite u W (Erdos1002.gaussOrbit i α)| := rfl
    _ ≤ ∑ i ∈ Finset.range r, |hatSite u W (Erdos1002.gaussOrbit i α)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range r, (u + 2) :=
        Finset.sum_le_sum fun i _ => hsite _
    _ = (r : ℝ) * (u + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private lemma chernoff {X : ℝ → ℝ} (hX : Measurable X) {b : ℝ}
    (hb : ∀ α, |X α| ≤ b) {σ : ℝ} (hσ : 0 ≤ σ) (z : ℝ) :
    (Erdos1002.gaussMeasure {α : ℝ | z < X α}).toReal
      ≤ Real.exp (-(σ * z)) * ∫ α, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure := by
  have hE : MeasurableSet {α : ℝ | z < X α} := measurableSet_lt measurable_const hX
  have hmeas : Measurable fun α => Real.exp (σ * X α) :=
    Real.measurable_exp.comp (hX.const_mul σ)
  have hint : Integrable (fun α => Real.exp (σ * X α)) Erdos1002.gaussMeasure := by
    refine Integrable.mono' (integrable_const (Real.exp (σ * b)))
      hmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun α => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb α)) hσ)
  have h1 : Real.exp (σ * z) * (Erdos1002.gaussMeasure {α : ℝ | z < X α}).toReal
      ≤ ∫ α, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure := by
    have h2 : Real.exp (σ * z) * Erdos1002.gaussMeasure.real {α : ℝ | z < X α}
        ≤ ∫ α in {α : ℝ | z < X α}, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure := by
      refine setIntegral_ge_of_const_le_real hE (measure_ne_top _ _)
        (fun α hα => ?_) hint.integrableOn
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hα) hσ)
    have h3 : ∫ α in {α : ℝ | z < X α}, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure
        ≤ ∫ α, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure :=
      setIntegral_le_integral hint (Eventually.of_forall fun α => (Real.exp_pos _).le)
    rw [measureReal_def] at h2
    linarith
  have hpos : (0:ℝ) < Real.exp (σ * z) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
  calc (Erdos1002.gaussMeasure {α : ℝ | z < X α}).toReal
      = (Real.exp (σ * z))⁻¹
          * (Real.exp (σ * z) * (Erdos1002.gaussMeasure {α : ℝ | z < X α}).toReal) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (Real.exp (σ * z))⁻¹ * ∫ α, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure := h4
    _ = Real.exp (-(σ * z)) * ∫ α, Real.exp (σ * X α) ∂Erdos1002.gaussMeasure := by
        rw [Real.exp_neg]
private lemma tail_upper {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {u : ℝ} (hu : 0 ≤ u)
    {r W : ℕ} (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hmgf : ∀ σ : ℝ, 0 ≤ σ → σ * (4 * W * (u + 3)) ≤ 1 / 2 →
      ∫ α, Real.exp (σ * hatSum u W r α) ∂Erdos1002.gaussMeasure
        ≤ Real.exp (C₁ * (1 + σ ^ 2 * r)))
    {z : ℝ} (hz : 0 < z) :
    (Erdos1002.gaussMeasure {α : ℝ | z < hatSum u W r α}).toReal
      ≤ Real.exp C₁ *
        Real.exp (-(3 / 4) * min (z ^ 2 / (4 * C₁ * r)) (z / (8 * W * (u + 3)))) := by
  have hC₁0 : (0:ℝ) < C₁ := lt_of_lt_of_le one_pos hC₁
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hW1' : (1:ℝ) ≤ (W:ℝ) := by exact_mod_cast hW
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith
  have hW0 : (0:ℝ) < (W:ℝ) := by linarith
  have hu3 : (0:ℝ) < u + 3 := by linarith
  have h4Cr : (0:ℝ) < 4 * C₁ * r := by positivity
  have h8W : (0:ℝ) < 8 * (W:ℝ) * (u + 3) := mul_pos (mul_pos (by norm_num) hW0) hu3
  set σ : ℝ := min (z / (4 * C₁ * r)) (1 / (8 * W * (u + 3))) with hσdef
  have hσ0 : 0 < σ := lt_min (div_pos hz h4Cr) (div_pos one_pos h8W)
  have hσcap : σ * (4 * W * (u + 3)) ≤ 1 / 2 := by
    have h1 : σ ≤ 1 / (8 * W * (u + 3)) := min_le_right _ _
    have h4W : (0:ℝ) < 4 * (W:ℝ) * (u + 3) := mul_pos (mul_pos (by norm_num) hW0) hu3
    have h2 : σ * (4 * W * (u + 3)) ≤ 1 / (8 * W * (u + 3)) * (4 * W * (u + 3)) :=
      mul_le_mul_of_nonneg_right h1 h4W.le
    have h3 : 1 / (8 * (W:ℝ) * (u + 3)) * (4 * W * (u + 3)) = 1 / 2 := by
      field_simp
      ring
    linarith
  have hmoment := hmgf σ hσ0.le hσcap
  have habs : ∀ α : ℝ, |hatSum u W r α| ≤ (r:ℝ) * (u + 2) :=
    fun α => abs_hatSum_le hu W r α
  have hcher := chernoff (measurable_hatSum u W r) habs hσ0.le z
  have hquad : C₁ * σ ^ 2 * r ≤ σ * z / 4 := by
    have h1 : σ ≤ z / (4 * C₁ * r) := min_le_left _ _
    have h2 : σ * (4 * C₁ * r) ≤ z / (4 * C₁ * r) * (4 * C₁ * r) :=
      mul_le_mul_of_nonneg_right h1 h4Cr.le
    have h4 : σ * (4 * C₁ * r) ≤ z := by
      calc σ * (4 * C₁ * r) ≤ z / (4 * C₁ * r) * (4 * C₁ * r) := h2
        _ = z := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h4 hσ0.le, h4, hσ0]
  have hσz : min (z ^ 2 / (4 * C₁ * r)) (z / (8 * W * (u + 3))) ≤ σ * z := by
    rcases le_total (z / (4 * C₁ * (r:ℝ))) (1 / (8 * (W:ℝ) * (u + 3))) with h | h
    · have hσeq : σ = z / (4 * C₁ * r) := by rw [hσdef]; exact min_eq_left h
      rw [hσeq]
      have he : z / (4 * C₁ * (r:ℝ)) * z = z ^ 2 / (4 * C₁ * r) := by ring
      rw [he]
      exact min_le_left _ _
    · have hσeq : σ = 1 / (8 * W * (u + 3)) := by rw [hσdef]; exact min_eq_right h
      rw [hσeq]
      have he : 1 / (8 * (W:ℝ) * (u + 3)) * z = z / (8 * W * (u + 3)) := by ring
      rw [he]
      exact min_le_right _ _
  calc (Erdos1002.gaussMeasure {α : ℝ | z < hatSum u W r α}).toReal
      ≤ Real.exp (-(σ * z))
          * ∫ α, Real.exp (σ * hatSum u W r α) ∂Erdos1002.gaussMeasure := hcher
    _ ≤ Real.exp (-(σ * z)) * Real.exp (C₁ * (1 + σ ^ 2 * r)) :=
        mul_le_mul_of_nonneg_left hmoment (Real.exp_pos _).le
    _ = Real.exp (C₁ + (C₁ * σ ^ 2 * r - σ * z)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (C₁ + -(3 / 4) * (σ * z)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = Real.exp C₁ * Real.exp (-(3 / 4) * (σ * z)) := by rw [← Real.exp_add]
    _ ≤ Real.exp C₁ *
          Real.exp (-(3 / 4) * min (z ^ 2 / (4 * C₁ * r)) (z / (8 * W * (u + 3)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        linarith
private lemma tail_lower {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {u : ℝ} (hu : 0 ≤ u)
    {r W : ℕ} (hr : 1 ≤ r) (hW : 1 ≤ W)
    (hre : (r:ℝ) * Real.exp (-u / 2) ≤ 1)
    (hmgf : ∀ σ : ℝ, 0 ≤ σ → σ * (4 * W * (u + 3)) ≤ 1 / 2 →
      ∫ α, Real.exp (-(σ * hatSum u W r α)) ∂Erdos1002.gaussMeasure
        ≤ Real.exp (C₁ * (1 + σ ^ 2 * r + σ * r * Real.exp (-u / 2))))
    {z : ℝ} (hz : 0 < z) :
    (Erdos1002.gaussMeasure {α : ℝ | z < -(hatSum u W r α)}).toReal
      ≤ Real.exp (2 * C₁) *
        Real.exp (-(3 / 4) * min (z ^ 2 / (4 * C₁ * r)) (z / (8 * W * (u + 3)))) := by
  have hC₁0 : (0:ℝ) < C₁ := lt_of_lt_of_le one_pos hC₁
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hW1' : (1:ℝ) ≤ (W:ℝ) := by exact_mod_cast hW
  have hr0 : (0:ℝ) < (r:ℝ) := by linarith
  have hW0 : (0:ℝ) < (W:ℝ) := by linarith
  have hu3 : (0:ℝ) < u + 3 := by linarith
  have h4Cr : (0:ℝ) < 4 * C₁ * r := by positivity
  have h8W : (0:ℝ) < 8 * (W:ℝ) * (u + 3) := mul_pos (mul_pos (by norm_num) hW0) hu3
  set σ : ℝ := min (z / (4 * C₁ * r)) (1 / (8 * W * (u + 3))) with hσdef
  have hσ0 : 0 < σ := lt_min (div_pos hz h4Cr) (div_pos one_pos h8W)
  have hσcap : σ * (4 * W * (u + 3)) ≤ 1 / 2 := by
    have h1 : σ ≤ 1 / (8 * W * (u + 3)) := min_le_right _ _
    have h4W : (0:ℝ) < 4 * (W:ℝ) * (u + 3) := mul_pos (mul_pos (by norm_num) hW0) hu3
    have h2 : σ * (4 * W * (u + 3)) ≤ 1 / (8 * W * (u + 3)) * (4 * W * (u + 3)) :=
      mul_le_mul_of_nonneg_right h1 h4W.le
    have h3 : 1 / (8 * (W:ℝ) * (u + 3)) * (4 * W * (u + 3)) = 1 / 2 := by
      field_simp
      ring
    linarith
  have hσ1 : σ ≤ 1 := by
    have h1 : σ ≤ 1 / (8 * W * (u + 3)) := min_le_right _ _
    have h2 : (24:ℝ) ≤ 8 * W * (u + 3) := by
      nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ (W:ℝ)) hu, hW1', hu]
    have h3 : 1 / (8 * (W:ℝ) * (u + 3)) ≤ 1 / 24 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  have hprod : σ * ((r:ℝ) * Real.exp (-u / 2)) ≤ 1 := by
    have h1 : (0:ℝ) ≤ (r:ℝ) * Real.exp (-u / 2) :=
      mul_nonneg hr0.le (Real.exp_pos _).le
    have h2 := mul_le_mul hσ1 hre h1 (by norm_num : (0:ℝ) ≤ 1)
    linarith
  have hexp_bound : C₁ * (1 + σ ^ 2 * r + σ * r * Real.exp (-u / 2))
      ≤ 2 * C₁ + C₁ * σ ^ 2 * r := by
    have h1 : C₁ * (σ * ((r:ℝ) * Real.exp (-u / 2))) ≤ C₁ * 1 :=
      mul_le_mul_of_nonneg_left hprod hC₁0.le
    nlinarith only [h1]
  have hmoment := hmgf σ hσ0.le hσcap
  have habs : ∀ α : ℝ, |-(hatSum u W r α)| ≤ (r:ℝ) * (u + 2) := fun α => by
    rw [abs_neg]; exact abs_hatSum_le hu W r α
  have hcher := chernoff ((measurable_hatSum u W r).neg) habs hσ0.le z
  simp only [Pi.neg_apply, mul_neg] at hcher
  have hquad : C₁ * σ ^ 2 * r ≤ σ * z / 4 := by
    have h1 : σ ≤ z / (4 * C₁ * r) := min_le_left _ _
    have h2 : σ * (4 * C₁ * r) ≤ z / (4 * C₁ * r) * (4 * C₁ * r) :=
      mul_le_mul_of_nonneg_right h1 h4Cr.le
    have h4 : σ * (4 * C₁ * r) ≤ z := by
      calc σ * (4 * C₁ * r) ≤ z / (4 * C₁ * r) * (4 * C₁ * r) := h2
        _ = z := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h4 hσ0.le, h4, hσ0]
  have hσz : min (z ^ 2 / (4 * C₁ * r)) (z / (8 * W * (u + 3))) ≤ σ * z := by
    rcases le_total (z / (4 * C₁ * (r:ℝ))) (1 / (8 * (W:ℝ) * (u + 3))) with h | h
    · have hσeq : σ = z / (4 * C₁ * r) := by rw [hσdef]; exact min_eq_left h
      rw [hσeq]
      have he : z / (4 * C₁ * (r:ℝ)) * z = z ^ 2 / (4 * C₁ * r) := by ring
      rw [he]
      exact min_le_left _ _
    · have hσeq : σ = 1 / (8 * W * (u + 3)) := by rw [hσdef]; exact min_eq_right h
      rw [hσeq]
      have he : 1 / (8 * (W:ℝ) * (u + 3)) * z = z / (8 * W * (u + 3)) := by ring
      rw [he]
      exact min_le_right _ _
  calc (Erdos1002.gaussMeasure {α : ℝ | z < -(hatSum u W r α)}).toReal
      ≤ Real.exp (-(σ * z))
          * ∫ α, Real.exp (-(σ * hatSum u W r α)) ∂Erdos1002.gaussMeasure := hcher
    _ ≤ Real.exp (-(σ * z))
          * Real.exp (C₁ * (1 + σ ^ 2 * r + σ * r * Real.exp (-u / 2))) :=
        mul_le_mul_of_nonneg_left hmoment (Real.exp_pos _).le
    _ ≤ Real.exp (-(σ * z)) * Real.exp (2 * C₁ + C₁ * σ ^ 2 * r) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (Real.exp_pos _).le
    _ = Real.exp (2 * C₁ + (C₁ * σ ^ 2 * r - σ * z)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * C₁ + -(3 / 4) * (σ * z)) := by
        apply Real.exp_le_exp.mpr
        linarith only [hquad]
    _ = Real.exp (2 * C₁) * Real.exp (-(3 / 4) * (σ * z)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (2 * C₁) *
          Real.exp (-(3 / 4) * min (z ^ 2 / (4 * C₁ * r)) (z / (8 * W * (u + 3)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        linarith
private lemma pointwise_split {v u : ℝ} {r W : ℕ}
    (hwin : (r:ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) ≤ 1)
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) (hirr : Irrational α)
    (hbad : v < |Real.log (denom α r : ℝ) - lyapunov * r|) :
    (v - 3) / 2 < hatSum u W r α
      ∨ (v - 1) / 2 < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0
      ∨ v - 2 < -(hatSum u W r α) := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hspine := abs_log_denom_sub_lyapunov_le hα hirr r
  have hS : v - 1 < |∑ i ∈ Finset.range r, flog (gaussIter α i)| := by linarith
  have hposIter : ∀ i : ℕ, 0 < gaussIter α i :=
    fun i => (gaussIter_mem_Ioo hα hirr i).1
  have hsplit : ∑ i ∈ Finset.range r, flog (gaussIter α i)
      = (∑ i ∈ Finset.range r, capLog u (gaussIter α i))
        + ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => flog_split u (hposIter i)
  have hhat : |hatSum u W r α - ∑ i ∈ Finset.range r, capLog u (gaussIter α i)| ≤ 1 :=
    le_trans (abs_hatSum_sub_capSum_le u W r hα hirr) hwin
  rw [abs_le] at hhat
  rcases abs_cases (∑ i ∈ Finset.range r, flog (gaussIter α i)) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq] at hS
    rcases le_or_gt (∑ i ∈ Finset.range r, capLog u (gaussIter α i)) ((v - 1) / 2)
      with hT | hT
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith [hhat.1])
  · rw [heq] at hS
    have hTS : (∑ i ∈ Finset.range r, capLog u (gaussIter α i))
        ≤ ∑ i ∈ Finset.range r, flog (gaussIter α i) :=
      Finset.sum_le_sum fun i _ => capLog_le_flog (hposIter i)
    exact Or.inr (Or.inr (by linarith [hhat.2]))
theorem continuant_large_deviation :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
      (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
          v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal
        ≤ C * Real.exp (-c * min (v ^ 2 / r) (v / (1 + Real.log (r + 1)) ^ 2)) := by
  obtain ⟨CE, hCE1, hexc⟩ := excess_tail
  obtain ⟨C₁, hC₁1, hmgf⟩ := exists_hatSum_mgf
  have hC₁0 : (0:ℝ) < C₁ := lt_of_lt_of_le one_pos hC₁1
  have hlCE0 : (0:ℝ) ≤ Real.log CE := Real.log_nonneg hCE1
  set lCE : ℝ := Real.log CE with hlCEdef
  set K : ℝ := 200 * (1 + lCE) with hKdef
  have hK200 : (200:ℝ) ≤ K := by rw [hKdef]; linarith
  set K₂ : ℝ := 8 * (K + 1) * (lCE + 7) with hK₂def
  have hK₂pos : (0:ℝ) < K₂ := by rw [hK₂def]; nlinarith
  set c₀ : ℝ := min (1 / (64 * C₁)) (1 / (4 * K₂)) with hc₀def
  have hc₀pos : (0:ℝ) < c₀ :=
    lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))
  set c : ℝ := min ((3 / 4) * c₀) (1 / 64) with hcdef
  set C : ℝ := 4 * Real.exp (2 * C₁) + 3 + Real.exp 64 with hCdef
  have hcpos : 0 < c := lt_min (mul_pos (by norm_num) hc₀pos) (by norm_num)
  have hCpos : 0 < C := by rw [hCdef]; positivity
  have hc64 : c ≤ 1 / 64 := min_le_right _ _
  refine ⟨C, c, hCpos, hcpos, ?_⟩
  intro r hr v hv
  have hrR : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  set L : ℝ := Real.log ((r:ℝ) + 1) with hLdef
  have hL0 : (0:ℝ) ≤ L := by rw [hLdef]; exact Real.log_nonneg (by linarith)
  set m : ℝ := min (v ^ 2 / (r:ℝ)) (v / (1 + L) ^ 2) with hmdef
  have hm0 : 0 ≤ m := by
    rw [hmdef]
    exact le_min (by positivity) (div_nonneg hv.le (by positivity))
  rcases le_or_gt v 8 with hv8 | hv8
  ·
    have hsub : {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|} ⊆ Set.Ioo (0:ℝ) 1 :=
      fun α hα => hα.1
    have hvol : (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal ≤ 1 := by
      have h1 : volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
          v < |Real.log (denom α r : ℝ) - lyapunov * r|}
          ≤ volume (Set.Ioo (0:ℝ) 1) := measure_mono hsub
      rw [Real.volume_Ioo] at h1
      have h2 := ENNReal.toReal_mono (by simp) h1
      simpa using h2
    have hm64 : m ≤ 64 := by
      rw [hmdef]
      refine (min_le_left _ _).trans ?_
      have h1 : v ^ 2 / (r:ℝ) ≤ v ^ 2 := div_le_self (sq_nonneg v) hrR
      nlinarith only [hv8, h1, hcpos, hc64, hv]
    have hcm : c * m ≤ 1 := by
      nlinarith only [mul_le_mul hc64 hm64 hm0 (by norm_num : (0:ℝ) ≤ 1 / 64), hc64, hm64, hm0]
    have h3 : Real.exp 64 * Real.exp (-1 : ℝ) ≤ C * Real.exp (-c * m) := by
      have hC64 : Real.exp 64 ≤ C := by
        rw [hCdef]
        have h := Real.exp_pos (2 * C₁)
        linarith
      have hee : Real.exp (-1 : ℝ) ≤ Real.exp (-c * m) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul hC64 hee (Real.exp_pos _).le hCpos.le
    have h4 : (1:ℝ) ≤ Real.exp 64 * Real.exp (-1 : ℝ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by norm_num)
    linarith
  ·
    set u : ℝ := lCE + 4 * L with hudef
    have hu0 : (0:ℝ) ≤ u := by rw [hudef]; linarith
    have hKL1 : (0:ℝ) < K * (L + 1) := by nlinarith only [hlCE0, hcpos, hc64, hL0]
    set W : ℕ := ⌈K * (L + 1)⌉₊ with hWdef
    have hW1 : 1 ≤ W := by rw [hWdef]; exact Nat.one_le_ceil_iff.mpr hKL1
    have hWlo : K * (L + 1) ≤ (W:ℝ) := by rw [hWdef]; exact Nat.le_ceil _
    have hWhi : (W:ℝ) ≤ K * (L + 1) + 1 := by
      rw [hWdef]; exact (Nat.ceil_lt_add_one hKL1.le).le
    have hWR1 : (1:ℝ) ≤ (W:ℝ) := by exact_mod_cast hW1
    have hlogr : Real.log (r:ℝ) ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by linarith) (by linarith)
    have hlog5427 : (1:ℝ) / 50 ≤ Real.log (540 / 527) := by
      have h1 : Real.log ((527:ℝ) / 540) ≤ 527 / 540 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log ((540:ℝ) / 527) = -Real.log ((527:ℝ) / 540) := by
        rw [← Real.log_inv]
        norm_num
      rw [h2]
      linarith
    have hlog24 : Real.log 24 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : (7:ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [hc64, hcpos, he]
      have h4 : (24:ℝ) ≤ Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
        nlinarith only [hcpos, hc64, h2]
      have hexp4 : Real.exp (4:ℝ)
          = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
      rw [hexp4]
      exact h4
    have hm1 : (r:ℝ) * (24 * (527 / 540 : ℝ) ^ W) ≤ 1 := by
      have hWover : 4 * (L + 1) ≤ (W:ℝ) / 50 := by
        have h1 : 200 * (L + 1) ≤ K * (L + 1) :=
          mul_le_mul_of_nonneg_right hK200 (by linarith)
        linarith
      have h24r : (24:ℝ) * r ≤ Real.exp ((W:ℝ) / 50) := by
        have hpos : (0:ℝ) < 24 * (r:ℝ) := by linarith
        rw [← Real.exp_log hpos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_mul (by norm_num) (ne_of_gt hrpos)]
        linarith
      have hpow : (527 / 540 : ℝ) ^ W ≤ Real.exp (-((W:ℝ) / 50)) := by
        have h1 : (527 / 540 : ℝ) ^ W = Real.exp ((W:ℝ) * Real.log (527 / 540)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 527 / 540)]
        rw [h1]
        apply Real.exp_le_exp.mpr
        have h2 : Real.log ((527:ℝ) / 540) = -Real.log ((540:ℝ) / 527) := by
          rw [← Real.log_inv]
          norm_num
        rw [h2, mul_neg]
        have h3 : (W:ℝ) / 50 ≤ (W:ℝ) * Real.log (540 / 527) := by
          have h4 := mul_le_mul_of_nonneg_left hlog5427
            (by positivity : (0:ℝ) ≤ (W:ℝ))
          calc (W:ℝ) / 50 = (W:ℝ) * (1 / 50) := by ring
            _ ≤ (W:ℝ) * Real.log (540 / 527) := h4
        linarith only [h3]
      calc (r:ℝ) * (24 * (527 / 540 : ℝ) ^ W)
          = 24 * (r:ℝ) * (527 / 540 : ℝ) ^ W := by ring
        _ ≤ Real.exp ((W:ℝ) / 50) * Real.exp (-((W:ℝ) / 50)) :=
            mul_le_mul h24r hpow (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlog2lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlog2gt : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hm2 : (r:ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W)) ≤ 1 := by
      have hhalf : (1 / 2 : ℝ) ^ W = Real.exp (-((W:ℝ) * Real.log 2)) := by
        have h0 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
          norm_num
        rw [h0, ← Real.exp_nat_mul, mul_neg]
      have hlyap2 : lyapunov < 2 := lyapunov_lt_two
      have hlyap0 : 0 < lyapunov := lyapunov_pos'
      have hkey : Real.log 2 + Real.log (r:ℝ) + u + lyapunov ≤ (W:ℝ) * Real.log 2 := by
        have hW2 : K * (L + 1) * Real.log 2 ≤ (W:ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hWlo (by linarith)
        have hKgeq : 200 + 200 * lCE ≤ K := by rw [hKdef]; linarith
        have hKL : 200 * L ≤ K * L := mul_le_mul_of_nonneg_right hK200 hL0
        have h069 : K * (L + 1) * 0.69 ≤ K * (L + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_left (by linarith) hKL1.le
        have hlow : 138 * (L + 1) + 138 * lCE ≤ K * (L + 1) * Real.log 2 := by
          nlinarith only [h069, hKL, hKgeq]
        linarith only [hlCE0, hcpos, hc64, hL0, hlogr, hlog2lt, hlyap2, hW2, hKL, h069]
      have hpos2r : (0:ℝ) < 2 * (r:ℝ) * Real.exp (u + lyapunov) := by positivity
      calc (r:ℝ) * (Real.exp (u + lyapunov) * (2 * (1 / 2 : ℝ) ^ W))
          = 2 * (r:ℝ) * Real.exp (u + lyapunov) * (1 / 2 : ℝ) ^ W := by ring
        _ = 2 * (r:ℝ) * Real.exp (u + lyapunov)
              * Real.exp (-((W:ℝ) * Real.log 2)) := by rw [hhalf]
        _ = Real.exp (Real.log (2 * (r:ℝ) * Real.exp (u + lyapunov)))
              * Real.exp (-((W:ℝ) * Real.log 2)) := by
            rw [Real.exp_log hpos2r]
        _ ≤ 1 := by
            rw [← Real.exp_add]
            have hlog2r : Real.log (2 * (r:ℝ) * Real.exp (u + lyapunov))
                = Real.log 2 + Real.log (r:ℝ) + (u + lyapunov) := by
              rw [Real.log_mul (by linarith only [hcpos, hc64, hrR] : (2:ℝ) * (r:ℝ) ≠ 0) (Real.exp_pos _).ne',
                Real.log_mul (by norm_num) (ne_of_gt hrpos), Real.log_exp]
            calc Real.exp (Real.log (2 * (r:ℝ) * Real.exp (u + lyapunov))
                    + -((W:ℝ) * Real.log 2))
                ≤ Real.exp 0 := by
                  apply Real.exp_le_exp.mpr
                  rw [hlog2r]
                  linarith
              _ = 1 := Real.exp_zero
    have hre : (r:ℝ) * Real.exp (-u / 2) ≤ 1 := by
      have h1 : Real.exp (-u / 2) ≤ Real.exp (-(2 * L)) := by
        apply Real.exp_le_exp.mpr
        rw [hudef]
        linarith only [hlCE0]
      have h2 : Real.exp (-(2 * L)) = (((r:ℝ) + 1) ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        congr 1
        rw [two_mul, Real.exp_add, hLdef,
          Real.exp_log (by linarith only [hcpos, hc64, hrR] : (0:ℝ) < (r:ℝ) + 1)]
        ring
      have h3 : (r:ℝ) * (((r:ℝ) + 1) ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        nlinarith only [hcpos, hc64, hrR]
      calc (r:ℝ) * Real.exp (-u / 2)
          ≤ (r:ℝ) * Real.exp (-(2 * L)) :=
            mul_le_mul_of_nonneg_left h1 hrpos.le
        _ = (r:ℝ) * (((r:ℝ) + 1) ^ 2)⁻¹ := by rw [h2]
        _ ≤ 1 := h3
    have hthresh : Real.log (CE * ((r + 1 : ℕ) : ℝ)) ≤ u := by
      have hcast : ((r + 1 : ℕ) : ℝ) = (r:ℝ) + 1 := by push_cast; ring
      rw [hcast, Real.log_mul (by linarith : CE ≠ 0)
        (by linarith : (r:ℝ) + 1 ≠ 0)]
      rw [hudef, hlCEdef, hLdef]
      have : (0:ℝ) ≤ Real.log ((r:ℝ) + 1) := Real.log_nonneg (by linarith only [hcpos, hc64, hrR])
      linarith
    have hmgfrW := hmgf u hu0 r W hr hW1 hm1 hm2
    have hz₁pos : (0:ℝ) < (v - 3) / 2 := by linarith
    have hz₃pos : (0:ℝ) < v - 2 := by linarith
    have htail₁ := tail_upper hC₁1 hu0 hr hW1
      (fun σ hσ hσc => (hmgfrW σ hσ hσc).1) hz₁pos
    have htail₃ := tail_lower hC₁1 hu0 hr hW1 hre
      (fun σ hσ hσc => (hmgfrW σ hσ hσc).2) hz₃pos
    have hB₂bound := hexc r hr u ((v - 1) / 2) hthresh (by linarith)
    have hirrMeas : MeasurableSet {α : ℝ | Irrational α} := by
      have h : {α : ℝ | Irrational α} = (Set.range ((↑) : ℚ → ℝ))ᶜ := by
        ext x
        simp [Irrational]
      rw [h]
      exact (Set.countable_range _).measurableSet.compl
    have hmeasHat₁ : MeasurableSet {α : ℝ | (v - 3) / 2 < hatSum u W r α} :=
      measurableSet_lt measurable_const (measurable_hatSum u W r)
    have hmeasHat₃ : MeasurableSet {α : ℝ | v - 2 < -(hatSum u W r α)} :=
      measurableSet_lt measurable_const (measurable_hatSum u W r).neg
    have hB₁meas : MeasurableSet {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        (v - 3) / 2 < hatSum u W r α} := by
      have h : {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧ (v - 3) / 2 < hatSum u W r α}
          = Ioo (0:ℝ) 1 ∩ ({α : ℝ | Irrational α}
            ∩ {α : ℝ | (v - 3) / 2 < hatSum u W r α}) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ioo]
      rw [h]
      exact measurableSet_Ioo.inter (hirrMeas.inter hmeasHat₁)
    have hB₃meas : MeasurableSet {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        v - 2 < -(hatSum u W r α)} := by
      have h : {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧ v - 2 < -(hatSum u W r α)}
          = Ioo (0:ℝ) 1 ∩ ({α : ℝ | Irrational α}
            ∩ {α : ℝ | v - 2 < -(hatSum u W r α)}) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ioo]
      rw [h]
      exact measurableSet_Ioo.inter (hirrMeas.inter hmeasHat₃)
    have hnull : volume {α : ℝ | ¬ Irrational α} = 0 := by
      have h := ae_irrational_volume
      rw [ae_iff] at h
      exact h
    have hsubset : {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|}
        ⊆ (({α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧ (v - 3) / 2 < hatSum u W r α}
            ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                (v - 1) / 2 < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0})
          ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧ v - 2 < -(hatSum u W r α)})
          ∪ {α : ℝ | ¬ Irrational α} := by
      intro α hα
      by_cases hirr : Irrational α
      · simp only [Set.mem_union, Set.mem_setOf_eq]
        rcases pointwise_split hm2 hα.1 hirr hα.2 with h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hα.1, hirr, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hα.1, hirr, h⟩))
        · exact Or.inl (Or.inr ⟨hα.1, hirr, h⟩)
      · simp only [Set.mem_union, Set.mem_setOf_eq]
        exact Or.inr hirr
    have hfin : ∀ E : Set ℝ, E ⊆ Ioo (0:ℝ) 1 → volume E ≠ ⊤ := by
      intro E hE
      have h1 : volume E ≤ volume (Ioo (0:ℝ) 1) := measure_mono hE
      rw [Real.volume_Ioo] at h1
      exact (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne
    have hB₁sub : {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        (v - 3) / 2 < hatSum u W r α} ⊆ Ioo (0:ℝ) 1 := fun α hα => hα.1
    have hB₂sub : {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        (v - 1) / 2 < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}
        ⊆ Ioo (0:ℝ) 1 := fun α hα => hα.1
    have hB₃sub : {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        v - 2 < -(hatSum u W r α)} ⊆ Ioo (0:ℝ) 1 := fun α hα => hα.1
    have htoReal : (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal
        ≤ (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              (v - 3) / 2 < hatSum u W r α}).toReal
          + (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              (v - 1) / 2 < ∑ i ∈ Finset.range r,
                max (flog (gaussIter α i) - u) 0}).toReal
          + (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              v - 2 < -(hatSum u W r α)}).toReal := by
      have hne₁ := hfin _ hB₁sub
      have hne₂ := hfin _ hB₂sub
      have hne₃ := hfin _ hB₃sub
      have h1 : volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
          v < |Real.log (denom α r : ℝ) - lyapunov * r|}
          ≤ volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              (v - 3) / 2 < hatSum u W r α}
            + volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              (v - 1) / 2 < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}
            + volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              v - 2 < -(hatSum u W r α)} := by
        calc volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
            v < |Real.log (denom α r : ℝ) - lyapunov * r|}
            ≤ volume ((({α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  (v - 3) / 2 < hatSum u W r α}
                ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                    (v - 1) / 2 < ∑ i ∈ Finset.range r,
                      max (flog (gaussIter α i) - u) 0})
              ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  v - 2 < -(hatSum u W r α)})
              ∪ {α : ℝ | ¬ Irrational α}) := measure_mono hsubset
          _ ≤ volume ((({α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  (v - 3) / 2 < hatSum u W r α}
                ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                    (v - 1) / 2 < ∑ i ∈ Finset.range r,
                      max (flog (gaussIter α i) - u) 0})
              ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  v - 2 < -(hatSum u W r α)}))
              + volume {α : ℝ | ¬ Irrational α} := measure_union_le _ _
          _ = volume ((({α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  (v - 3) / 2 < hatSum u W r α}
                ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                    (v - 1) / 2 < ∑ i ∈ Finset.range r,
                      max (flog (gaussIter α i) - u) 0})
              ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  v - 2 < -(hatSum u W r α)})) := by
              rw [hnull, add_zero]
          _ ≤ volume ({α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  (v - 3) / 2 < hatSum u W r α}
                ∪ {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                    (v - 1) / 2 < ∑ i ∈ Finset.range r,
                      max (flog (gaussIter α i) - u) 0})
              + volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  v - 2 < -(hatSum u W r α)} := measure_union_le _ _
          _ ≤ volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  (v - 3) / 2 < hatSum u W r α}
              + volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  (v - 1) / 2 < ∑ i ∈ Finset.range r,
                    max (flog (gaussIter α i) - u) 0}
              + volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
                  v - 2 < -(hatSum u W r α)} :=
              add_le_add (measure_union_le _ _) le_rfl
      have h2 := ENNReal.toReal_mono
        (by
          exact ENNReal.add_ne_top.mpr
            ⟨ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩, hne₃⟩) h1
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩) hne₃,
        ENNReal.toReal_add hne₁ hne₂] at h2
    have hB₁γ : (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        (v - 3) / 2 < hatSum u W r α}).toReal
        ≤ 2 * (Erdos1002.gaussMeasure
            {α : ℝ | (v - 3) / 2 < hatSum u W r α}).toReal := by
      have h1 := volume_le_two_gaussMeasure hB₁meas hB₁sub
      have h2 : (2 : ENNReal) * Erdos1002.gaussMeasure {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧
          Irrational α ∧ (v - 3) / 2 < hatSum u W r α}
          ≤ 2 * Erdos1002.gaussMeasure {α : ℝ | (v - 3) / 2 < hatSum u W r α} :=
        mul_le_mul_right (measure_mono fun α hα => hα.2.2) _
      have h3 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (le_trans h1 h2)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
    have hB₃γ : (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        v - 2 < -(hatSum u W r α)}).toReal
        ≤ 2 * (Erdos1002.gaussMeasure
            {α : ℝ | v - 2 < -(hatSum u W r α)}).toReal := by
      have h1 := volume_le_two_gaussMeasure hB₃meas hB₃sub
      have h2 : (2 : ENNReal) * Erdos1002.gaussMeasure {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧
          Irrational α ∧ v - 2 < -(hatSum u W r α)}
          ≤ 2 * Erdos1002.gaussMeasure {α : ℝ | v - 2 < -(hatSum u W r α)} :=
        mul_le_mul_right (measure_mono fun α hα => hα.2.2) _
      have h3 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (le_trans h1 h2)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h3
    have hC₁ne : C₁ ≠ 0 := ne_of_gt hC₁0
    have hrne : (r:ℝ) ≠ 0 := ne_of_gt hrpos
    have hWpos : (0:ℝ) < (W:ℝ) := by linarith only [hcpos, hc64, hWR1]
    have hu3 : (0:ℝ) < u + 3 := by linarith only [hlCE0, hcpos, hc64, hL0]
    have h8W : (0:ℝ) < 8 * (W:ℝ) * (u + 3) :=
      mul_pos (mul_pos (by norm_num) hWpos) hu3
    have hexp_gen : ∀ z : ℝ, 0 < z → v / 4 ≤ z →
        c * m ≤ (3 / 4) * min (z ^ 2 / (4 * C₁ * (r:ℝ)))
          (z / (8 * (W:ℝ) * (u + 3))) := by
      intro z hz hz4
      have hA : (1 / (64 * C₁)) * (v ^ 2 / (r:ℝ)) ≤ z ^ 2 / (4 * C₁ * (r:ℝ)) := by
        have hsq : (v / 4) ^ 2 ≤ z ^ 2 := by nlinarith only [hv, hz4, hz]
        have h1 : (v / 4) ^ 2 / (4 * C₁ * (r:ℝ)) ≤ z ^ 2 / (4 * C₁ * (r:ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have h2 : (1 / (64 * C₁)) * (v ^ 2 / (r:ℝ))
            = (v / 4) ^ 2 / (4 * C₁ * (r:ℝ)) := by
          field_simp
          ring
        rw [h2]
        exact h1
      have hB : (1 / (4 * K₂)) * (v / (1 + L) ^ 2)
          ≤ z / (8 * (W:ℝ) * (u + 3)) := by
        have hup : 8 * (W:ℝ) * (u + 3) ≤ K₂ * (1 + L) ^ 2 := by
          have hW' : (W:ℝ) ≤ (K + 1) * (L + 1) := by nlinarith only [hL0, hWhi]
          have hu' : u + 3 ≤ (lCE + 7) * (L + 1) := by
            rw [hudef]
            nlinarith only [mul_nonneg hlCE0 hL0, hcpos, hc64, hL0, hlCE0]
          have hKLpos : (0:ℝ) ≤ 8 * ((K + 1) * (L + 1)) := by nlinarith only [hcpos, hc64, hL0, hKL1]
          have h8 : 8 * (W:ℝ) * (u + 3)
              ≤ 8 * ((K + 1) * (L + 1)) * ((lCE + 7) * (L + 1)) := by
            have h1 : 8 * (W:ℝ) ≤ 8 * ((K + 1) * (L + 1)) := by linarith only [hL0, hWhi]
            exact mul_le_mul h1 hu' hu3.le hKLpos
          calc 8 * (W:ℝ) * (u + 3)
              ≤ 8 * ((K + 1) * (L + 1)) * ((lCE + 7) * (L + 1)) := h8
            _ = K₂ * (1 + L) ^ 2 := by rw [hK₂def]; ring
        have heq : (1 / (4 * K₂)) * (v / (1 + L) ^ 2)
            = (v / 4) / (K₂ * (1 + L) ^ 2) := by
          field_simp
        rw [heq]
        exact div_le_div'' hz.le hz4 h8W hup
      have hminmin : c₀ * m ≤ min (z ^ 2 / (4 * C₁ * (r:ℝ)))
          (z / (8 * (W:ℝ) * (u + 3))) := by
        have h1 := min_mul_min_le
          (le_of_lt (div_pos one_pos (by linarith only [hC₁1, hcpos, hc64] : (0:ℝ) < 64 * C₁)))
          (le_of_lt (div_pos one_pos (by linarith only [hK₂pos] : (0:ℝ) < 4 * K₂)))
          (by positivity : (0:ℝ) ≤ v ^ 2 / (r:ℝ))
          (div_nonneg hv.le (by positivity : (0:ℝ) ≤ (1 + L) ^ 2))
        rw [hc₀def, hmdef]
        exact le_trans h1 (min_le_min hA hB)
      have hc34 : c ≤ (3 / 4) * c₀ := min_le_left _ _
      calc c * m ≤ ((3 / 4) * c₀) * m := mul_le_mul_of_nonneg_right hc34 hm0
        _ = (3 / 4) * (c₀ * m) := by ring
        _ ≤ (3 / 4) * min (z ^ 2 / (4 * C₁ * (r:ℝ)))
            (z / (8 * (W:ℝ) * (u + 3))) := by linarith only [hminmin]
    have hexp₁ : -(3 / 4) * min (((v - 3) / 2) ^ 2 / (4 * C₁ * (r:ℝ)))
        (((v - 3) / 2) / (8 * (W:ℝ) * (u + 3))) ≤ -c * m := by
      have h := hexp_gen ((v - 3) / 2) hz₁pos (by linarith only [hcpos, hc64, hv8])
      linarith only [h]
    have hexp₃ : -(3 / 4) * min ((v - 2) ^ 2 / (4 * C₁ * (r:ℝ)))
        ((v - 2) / (8 * (W:ℝ) * (u + 3))) ≤ -c * m := by
      have h := hexp_gen (v - 2) hz₃pos (by linarith only [hcpos, hc64, hv8])
      linarith only [h]
    have hcastlog : Real.log (((r + 1 : ℕ)) : ℝ) = L := by
      have hcast : ((r + 1 : ℕ) : ℝ) = (r:ℝ) + 1 := by push_cast; ring
      rw [hcast, hLdef]
    have hexp₂ : -((v - 1) / 2) / (8 * (Real.log ((r + 1 : ℕ)) + 2)) ≤ -c * m := by
      rw [hcastlog]
      have hden : 8 * (L + 2) ≤ 16 * (1 + L) ^ 2 := by nlinarith only [sq_nonneg L, hL0]
      have hdenpos : (0:ℝ) < 8 * (L + 2) := by nlinarith only [hcpos, hc64, hL0]
      have h1 : (1 / 64 : ℝ) * (v / (1 + L) ^ 2) ≤ ((v - 1) / 2) / (8 * (L + 2)) := by
        have heq : (1 / 64 : ℝ) * (v / (1 + L) ^ 2)
            = (v / 4) / (16 * (1 + L) ^ 2) := by
          field_simp
          ring
        rw [heq]
        exact div_le_div'' (by linarith only [hcpos, hc64, hv8]) (by linarith only [hcpos, hc64, hv8]) hdenpos hden
      have h2 : c * m ≤ (1 / 64 : ℝ) * (v / (1 + L) ^ 2) := by
        have h3 : m ≤ v / (1 + L) ^ 2 := by rw [hmdef]; exact min_le_right _ _
        have h4 : c * m ≤ (1 / 64 : ℝ) * m := mul_le_mul_of_nonneg_right hc64 hm0
        linarith only [h3, h4]
      have h6 : c * m ≤ ((v - 1) / 2) / (8 * (L + 2)) := le_trans h2 h1
      have heqneg : -((v - 1) / 2) / (8 * (L + 2))
          = -(((v - 1) / 2) / (8 * (L + 2))) := by ring
      rw [heqneg]
      linarith only [h1, h2]
    have hB₁final : (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        (v - 3) / 2 < hatSum u W r α}).toReal
        ≤ 2 * Real.exp C₁ * Real.exp (-c * m) := by
      calc (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
          (v - 3) / 2 < hatSum u W r α}).toReal
          ≤ 2 * (Erdos1002.gaussMeasure
              {α : ℝ | (v - 3) / 2 < hatSum u W r α}).toReal := hB₁γ
        _ ≤ 2 * (Real.exp C₁ *
              Real.exp (-(3 / 4) * min (((v - 3) / 2) ^ 2 / (4 * C₁ * (r:ℝ)))
                (((v - 3) / 2) / (8 * (W:ℝ) * (u + 3))))) :=
            mul_le_mul_of_nonneg_left htail₁ (by norm_num)
        _ ≤ 2 * (Real.exp C₁ * Real.exp (-c * m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp₁)
                (Real.exp_pos C₁).le)
              (by norm_num)
        _ = 2 * Real.exp C₁ * Real.exp (-c * m) := by ring
    have hB₃final : (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        v - 2 < -(hatSum u W r α)}).toReal
        ≤ 2 * Real.exp (2 * C₁) * Real.exp (-c * m) := by
      calc (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
          v - 2 < -(hatSum u W r α)}).toReal
          ≤ 2 * (Erdos1002.gaussMeasure
              {α : ℝ | v - 2 < -(hatSum u W r α)}).toReal := hB₃γ
        _ ≤ 2 * (Real.exp (2 * C₁) *
              Real.exp (-(3 / 4) * min ((v - 2) ^ 2 / (4 * C₁ * (r:ℝ)))
                ((v - 2) / (8 * (W:ℝ) * (u + 3))))) :=
            mul_le_mul_of_nonneg_left htail₃ (by norm_num)
        _ ≤ 2 * (Real.exp (2 * C₁) * Real.exp (-c * m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp₃)
                (Real.exp_pos (2 * C₁)).le)
              (by norm_num)
        _ = 2 * Real.exp (2 * C₁) * Real.exp (-c * m) := by ring
    have hB₂final : (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
        (v - 1) / 2 < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}).toReal
        ≤ 3 * Real.exp (-c * m) := by
      calc (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
          (v - 1) / 2 < ∑ i ∈ Finset.range r, max (flog (gaussIter α i) - u) 0}).toReal
          ≤ 3 * Real.exp (-((v - 1) / 2) / (8 * (Real.log ((r + 1 : ℕ)) + 2))) :=
            hB₂bound
        _ ≤ 3 * Real.exp (-c * m) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp₂) (by norm_num)
    calc (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal
        ≤ (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              (v - 3) / 2 < hatSum u W r α}).toReal
          + (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              (v - 1) / 2 < ∑ i ∈ Finset.range r,
                max (flog (gaussIter α i) - u) 0}).toReal
          + (volume {α : ℝ | α ∈ Ioo (0:ℝ) 1 ∧ Irrational α ∧
              v - 2 < -(hatSum u W r α)}).toReal := htoReal
      _ ≤ 2 * Real.exp C₁ * Real.exp (-c * m) + 3 * Real.exp (-c * m)
          + 2 * Real.exp (2 * C₁) * Real.exp (-c * m) := by
          linarith only [hB₁final, hB₂final, hB₃final]
      _ = (2 * Real.exp C₁ + 3 + 2 * Real.exp (2 * C₁)) * Real.exp (-c * m) := by
          ring
      _ ≤ C * Real.exp (-c * m) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have h1 : Real.exp C₁ ≤ Real.exp (2 * C₁) :=
            Real.exp_le_exp.mpr (by linarith only [hC₁1, hcpos, hc64])
          have h2 : (0:ℝ) < Real.exp 64 := Real.exp_pos _
          rw [hCdef]
          linarith only [h1, h2]
end LargeDeviation
end
section
open Filter MeasureTheory Set
open scoped Topology
lemma zdenom (x : ℝ) (j : ℕ) : (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, digit x 0)
    (fun i p ↦ (p.2, digit x (i + 1) * p.2 + p.1)) j : ℕ × ℕ) = (denom x j, denom x (j + 1)) := by
  induction j with
  | zero => rfl
  | succ i ih => simp only [ih]; rfl
def LDS : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧
        v < |Real.log (denom α r : ℝ) - lyapunov * r|}).toReal
      ≤ C * Real.exp (-c * min (v ^ 2 / r) (v / (1 + Real.log (r + 1)) ^ 2))
def ZLD : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |Real.log ((Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, digit x 0)
      (fun i p ↦ (p.2, digit x (i + 1) * p.2 + p.1)) r : ℕ × ℕ).1 : ℝ) -
        Real.pi ^ 2 / (12 * Real.log 2) * r|}).toReal ≤
      C * Real.exp (-c * min (v ^ 2 / r) (v / (1 + Real.log (r + 1)) ^ 2))
lemma zLD : ZLD ↔ LDS := by
  unfold ZLD LDS lyapunov
  simp only [zdenom]
end
section
open Filter Finset MeasureTheory Real Set
open scoped Topology
theorem zS1 :
  let G : ℝ → ℕ → ℝ := fun x j ↦ (fun y : ℝ ↦ Int.fract y⁻¹)^[j] x
  let d : ℝ → ℕ → ℕ := fun x j ↦ ⌊(G x j)⁻¹⌋.toNat
  let q : ℝ → ℕ → ℕ × ℕ := fun x j ↦ Nat.rec (1, d x 0) (fun i p ↦ (p.2, d x (i + 1) * p.2 + p.1)) j
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ v : ℝ, 0 < v →
    (volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ v < |log (q x r).1 - π ^ 2 / (12 * log 2) * r|}).toReal ≤
      C * exp (-c * min (v ^ 2 / r) (v / (1 + log (r + 1)) ^ 2)) :=
  zLD.2 LargeDeviation.continuant_large_deviation
end
end Kwon1002
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R3.H1 := Kwon1002.zS1
