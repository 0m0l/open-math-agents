import OMAReductions.R_mo_257665_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_257665
open scoped unitInterval Topology

namespace OMA.P_mo_257665_R1_H2

abbrev QUnit : Type := Metric.sphere (0 : Quaternion ℝ) 1
abbrev Cube3 : Type := I^(Fin 3)

lemma toQ_mem (x : Sphere 3) :
    Quaternion.linearIsometryEquivTuple.symm x.val ∈ Metric.sphere (0 : Quaternion ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.mp x.property

noncomputable def toQ : C(Sphere 3, QUnit) where
  toFun x := ⟨Quaternion.linearIsometryEquivTuple.symm x.val, toQ_mem x⟩
  continuous_toFun :=
    (Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val).subtype_mk
      toQ_mem

lemma ofQ_mem (q : QUnit) :
    Quaternion.linearIsometryEquivTuple q.val ∈ Sphere 3 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.mp q.property

noncomputable def ofQ : C(QUnit, Sphere 3) where
  toFun q := ⟨Quaternion.linearIsometryEquivTuple q.val, ofQ_mem q⟩
  continuous_toFun :=
    (Quaternion.linearIsometryEquivTuple.continuous.comp continuous_subtype_val).subtype_mk
      ofQ_mem

lemma ofQ_toQ (x : Sphere 3) : ofQ (toQ x) = x := by
  apply Subtype.ext
  change Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm x.val) =
    x.val
  exact Quaternion.linearIsometryEquivTuple.apply_symm_apply x.val

lemma toQ_ofQ (q : QUnit) : toQ (ofQ q) = q := by
  apply Subtype.ext
  change Quaternion.linearIsometryEquivTuple.symm (Quaternion.linearIsometryEquivTuple q.val) =
    q.val
  exact Quaternion.linearIsometryEquivTuple.symm_apply_apply q.val

def yCoord (t : Cube3) (i : Fin 3) : ℝ :=
  2 * (t i : ℝ) - 1

lemma abs_yCoord_le_one (t : Cube3) (i : Fin 3) : |yCoord t i| ≤ 1 := by
  rw [abs_le]
  have h0 : (0 : ℝ) ≤ (t i : ℝ) := (t i).2.1
  have h1 : (t i : ℝ) ≤ 1 := (t i).2.2
  dsimp [yCoord]
  constructor <;> linarith

lemma abs_yCoord_eq_one_iff (t : Cube3) (i : Fin 3) :
    |yCoord t i| = 1 ↔ (t i = 0 ∨ t i = 1) := by
  have h0 : (0 : ℝ) ≤ (t i : ℝ) := (t i).2.1
  have h1 : (t i : ℝ) ≤ 1 := (t i).2.2
  constructor
  · intro habs
    rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
    · right
      apply Subtype.ext
      dsimp [yCoord] at hp
      change (t i : ℝ) = 1
      linarith
    · left
      apply Subtype.ext
      dsimp [yCoord] at hn
      change (t i : ℝ) = 0
      linarith
  · rintro (h | h)
    · dsimp [yCoord]; rw [h]; norm_num
    · dsimp [yCoord]; rw [h]; norm_num

def mNorm (t : Cube3) : ℝ :=
  max |yCoord t 0| (max |yCoord t 1| |yCoord t 2|)

lemma mNorm_nonneg (t : Cube3) : 0 ≤ mNorm t :=
  le_trans (abs_nonneg _) (le_max_left _ _)

lemma mNorm_le_one (t : Cube3) : mNorm t ≤ 1 := by
  dsimp [mNorm]
  exact max_le (abs_yCoord_le_one t 0) (max_le (abs_yCoord_le_one t 1) (abs_yCoord_le_one t 2))

lemma mem_boundary_iff_mNorm_eq_one (t : Cube3) :
    t ∈ Cube.boundary (Fin 3) ↔ mNorm t = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    have hle : mNorm t ≤ 1 := mNorm_le_one t
    have hi1 : |yCoord t i| = 1 := (abs_yCoord_eq_one_iff t i).mpr hi
    fin_cases i
    · have : 1 ≤ mNorm t := by rw [← hi1]; exact le_max_left _ _
      linarith
    · have : 1 ≤ mNorm t := by
        rw [← hi1]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    · have : 1 ≤ mNorm t := by
        rw [← hi1]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
  · intro hm
    dsimp [mNorm] at hm
    rcases max_choice |yCoord t 0| (max |yCoord t 1| |yCoord t 2|) with h0 | h12
    · rw [h0] at hm
      exact ⟨0, (abs_yCoord_eq_one_iff t 0).mp hm⟩
    · rw [h12] at hm
      rcases max_choice |yCoord t 1| |yCoord t 2| with h1 | h2
      · rw [h1] at hm
        exact ⟨1, (abs_yCoord_eq_one_iff t 1).mp hm⟩
      · rw [h2] at hm
        exact ⟨2, (abs_yCoord_eq_one_iff t 2).mp hm⟩

def dDist (t : Cube3) : ℝ := 1 - mNorm t
def rSq (t : Cube3) : ℝ := yCoord t 0 ^ 2 + yCoord t 1 ^ 2 + yCoord t 2 ^ 2
def denVal (t : Cube3) : ℝ := rSq t + dDist t ^ 2

lemma mNorm_sq_le_rSq (t : Cube3) : mNorm t ^ 2 ≤ rSq t := by
  have hs0 : yCoord t 0 ^ 2 ≤ rSq t := by
    dsimp [rSq]; nlinarith [sq_nonneg (yCoord t 1), sq_nonneg (yCoord t 2)]
  have hs1 : yCoord t 1 ^ 2 ≤ rSq t := by
    dsimp [rSq]; nlinarith [sq_nonneg (yCoord t 0), sq_nonneg (yCoord t 2)]
  have hs2 : yCoord t 2 ^ 2 ≤ rSq t := by
    dsimp [rSq]; nlinarith [sq_nonneg (yCoord t 0), sq_nonneg (yCoord t 1)]
  dsimp [mNorm]
  rcases max_choice |yCoord t 0| (max |yCoord t 1| |yCoord t 2|) with h0 | h12
  · rw [h0, sq_abs]; exact hs0
  · rw [h12]
    rcases max_choice |yCoord t 1| |yCoord t 2| with h1 | h2
    · rw [h1, sq_abs]; exact hs1
    · rw [h2, sq_abs]; exact hs2

lemma denVal_pos (t : Cube3) : 0 < denVal t := by
  have h1 : mNorm t ^ 2 ≤ rSq t := mNorm_sq_le_rSq t
  dsimp [denVal, dDist]
  nlinarith [sq_nonneg (mNorm t - 1 / 2)]

noncomputable def qRaw (t : Cube3) : Quaternion ℝ :=
  ⟨(rSq t - dDist t ^ 2) / denVal t,
   2 * dDist t * yCoord t 0 / denVal t,
   2 * dDist t * yCoord t 1 / denVal t,
   2 * dDist t * yCoord t 2 / denVal t⟩

lemma qRaw_re (t : Cube3) : (qRaw t).re = (rSq t - dDist t ^ 2) / denVal t := rfl
lemma qRaw_imI (t : Cube3) : (qRaw t).imI = 2 * dDist t * yCoord t 0 / denVal t := rfl
lemma qRaw_imJ (t : Cube3) : (qRaw t).imJ = 2 * dDist t * yCoord t 1 / denVal t := rfl
lemma qRaw_imK (t : Cube3) : (qRaw t).imK = 2 * dDist t * yCoord t 2 / denVal t := rfl

lemma continuous_yCoord (i : Fin 3) : Continuous fun t : Cube3 => yCoord t i :=
  (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

lemma continuous_mNorm : Continuous mNorm :=
  ((continuous_yCoord 0).abs).max (((continuous_yCoord 1).abs).max ((continuous_yCoord 2).abs))

lemma continuous_dDist : Continuous dDist :=
  continuous_const.sub continuous_mNorm

lemma continuous_rSq : Continuous rSq :=
  (((continuous_yCoord 0).pow 2).add ((continuous_yCoord 1).pow 2)).add
    ((continuous_yCoord 2).pow 2)

lemma continuous_denVal : Continuous denVal :=
  continuous_rSq.add (continuous_dDist.pow 2)

lemma continuous_qRaw : Continuous qRaw := by
  have hden : ∀ t, denVal t ≠ 0 := fun t => (denVal_pos t).ne'
  have c0 : Continuous fun t => (rSq t - dDist t ^ 2) / denVal t :=
    (continuous_rSq.sub (continuous_dDist.pow 2)).div continuous_denVal hden
  have c1 : Continuous fun t => 2 * dDist t * yCoord t 0 / denVal t :=
    ((continuous_const.mul continuous_dDist).mul (continuous_yCoord 0)).div continuous_denVal hden
  have c2 : Continuous fun t => 2 * dDist t * yCoord t 1 / denVal t :=
    ((continuous_const.mul continuous_dDist).mul (continuous_yCoord 1)).div continuous_denVal hden
  have c3 : Continuous fun t => 2 * dDist t * yCoord t 2 / denVal t :=
    ((continuous_const.mul continuous_dDist).mul (continuous_yCoord 2)).div continuous_denVal hden
  let tup : Cube3 → Fin 4 → ℝ := fun t i =>
    match i with
    | 0 => (rSq t - dDist t ^ 2) / denVal t
    | 1 => 2 * dDist t * yCoord t 0 / denVal t
    | 2 => 2 * dDist t * yCoord t 1 / denVal t
    | 3 => 2 * dDist t * yCoord t 2 / denVal t
  have ctup : Continuous tup := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have clp : Continuous fun t => WithLp.toLp 2 (tup t) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ctup
  have heq : qRaw = fun t => Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 (tup t)) := by
    funext t
    rfl
  rw [heq]
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp clp

lemma norm_qRaw (t : Cube3) : ‖qRaw t‖ = 1 := by
  have hden : denVal t ≠ 0 := (denVal_pos t).ne'
  have hnsq : Quaternion.normSq (qRaw t) = 1 := by
    rw [Quaternion.normSq_def', qRaw_re, qRaw_imI, qRaw_imJ, qRaw_imK]
    field_simp [hden]
    dsimp [denVal, rSq]
    ring
  rw [Quaternion.normSq_eq_norm_mul_self] at hnsq
  have hn : 0 ≤ ‖qRaw t‖ := norm_nonneg _
  nlinarith

noncomputable def qMap : C(Cube3, QUnit) where
  toFun t := ⟨qRaw t, mem_sphere_zero_iff_norm.mpr (norm_qRaw t)⟩
  continuous_toFun :=
    continuous_qRaw.subtype_mk (fun t => mem_sphere_zero_iff_norm.mpr (norm_qRaw t))

lemma qMap_boundary {t : Cube3} (ht : t ∈ Cube.boundary (Fin 3)) : qMap t = 1 := by
  have hm : mNorm t = 1 := (mem_boundary_iff_mNorm_eq_one t).mp ht
  have hd : dDist t = 0 := by dsimp [dDist]; linarith
  have hden : denVal t ≠ 0 := (denVal_pos t).ne'
  have hr : rSq t ≠ 0 := by
    dsimp [denVal] at hden
    rw [hd] at hden
    simpa using hden
  apply Subtype.ext
  change qRaw t = 1
  ext
  · rw [qRaw_re]; dsimp [denVal]; rw [hd]; change (rSq t - 0 ^ 2) / (rSq t + 0 ^ 2) = 1; field_simp [hr]; ring
  · rw [qRaw_imI, hd]; change 2 * 0 * yCoord t 0 / denVal t = 0; simp
  · rw [qRaw_imJ, hd]; change 2 * 0 * yCoord t 1 / denVal t = 0; simp
  · rw [qRaw_imK, hd]; change 2 * 0 * yCoord t 2 / denVal t = 0; simp

lemma qMap_eq_one_imp_boundary {t : Cube3} (hq : qMap t = 1) : t ∈ Cube.boundary (Fin 3) := by
  have hre : (qRaw t).re = 1 := congrArg (fun q : QUnit => q.val.re) hq
  rw [qRaw_re] at hre
  have hden : denVal t ≠ 0 := (denVal_pos t).ne'
  have h1 : rSq t - dDist t ^ 2 = 1 * denVal t := (div_eq_iff hden).mp hre
  dsimp [denVal] at h1
  have hd0 : dDist t = 0 := by nlinarith [sq_nonneg (dDist t)]
  rw [mem_boundary_iff_mNorm_eq_one]
  dsimp [dDist] at hd0
  linarith

lemma max_mul_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max (a * c) (b * c) = max a b * c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hc)]

lemma qMap_injective_off_boundary {t₁ t₂ : Cube3}
    (ht₁ : t₁ ∉ Cube.boundary (Fin 3)) (heq : qMap t₁ = qMap t₂) : t₁ = t₂ := by
  have ht₂ : t₂ ∉ Cube.boundary (Fin 3) := by
    intro h2
    apply ht₁
    apply qMap_eq_one_imp_boundary
    rw [heq, qMap_boundary h2]
  have raw_eq : qRaw t₁ = qRaw t₂ := congrArg Subtype.val heq
  have recover : ∀ (t : Cube3), t ∉ Cube.boundary (Fin 3) →
      let w := qRaw t
      let x0 := w.imI / (1 - w.re)
      let x1 := w.imJ / (1 - w.re)
      let x2 := w.imK / (1 - w.re)
      let L := max |x0| (max |x1| |x2|)
      yCoord t 0 = x0 / (1 + L) ∧ yCoord t 1 = x1 / (1 + L) ∧ yCoord t 2 = x2 / (1 + L) := by
    intro t ht
    have hm_ne : mNorm t ≠ 1 := mt (mem_boundary_iff_mNorm_eq_one t).mpr ht
    have hm_lt : mNorm t < 1 := lt_of_le_of_ne (mNorm_le_one t) hm_ne
    have hd_pos : 0 < dDist t := by dsimp [dDist]; linarith
    have hd_ne : dDist t ≠ 0 := hd_pos.ne'
    have hden_ne : denVal t ≠ 0 := (denVal_pos t).ne'
    dsimp only
    have h1m : 1 - (qRaw t).re = 2 * dDist t ^ 2 / denVal t := by
      rw [qRaw_re]
      field_simp [hden_ne]
      dsimp [denVal]
      ring
    have hx0 : (qRaw t).imI / (1 - (qRaw t).re) = yCoord t 0 / dDist t := by
      rw [qRaw_imI, h1m]; field_simp [hden_ne, hd_ne]
    have hx1 : (qRaw t).imJ / (1 - (qRaw t).re) = yCoord t 1 / dDist t := by
      rw [qRaw_imJ, h1m]; field_simp [hden_ne, hd_ne]
    have hx2 : (qRaw t).imK / (1 - (qRaw t).re) = yCoord t 2 / dDist t := by
      rw [qRaw_imK, h1m]; field_simp [hden_ne, hd_ne]
    have hdin : 0 ≤ (dDist t)⁻¹ := inv_nonneg.mpr hd_pos.le
    have hL :
        max |(qRaw t).imI / (1 - (qRaw t).re)|
          (max |(qRaw t).imJ / (1 - (qRaw t).re)| |(qRaw t).imK / (1 - (qRaw t).re)|) =
        mNorm t / dDist t := by
      rw [hx0, hx1, hx2, abs_div, abs_div, abs_div, abs_of_pos hd_pos]
      simp only [div_eq_mul_inv]
      rw [max_mul_of_nonneg hdin, max_mul_of_nonneg hdin]
      rfl
    have h1L : 1 + mNorm t / dDist t = 1 / dDist t := by
      dsimp [dDist]; field_simp [hd_ne]; ring
    rw [hL, hx0, hx1, hx2, h1L]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hd_ne])
  have rec1 := recover t₁ ht₁
  have rec2 := recover t₂ ht₂
  dsimp only at rec1 rec2
  rw [raw_eq] at rec1
  have hy0 : yCoord t₁ 0 = yCoord t₂ 0 := rec1.1.trans rec2.1.symm
  have hy1 : yCoord t₁ 1 = yCoord t₂ 1 := rec1.2.1.trans rec2.2.1.symm
  have hy2 : yCoord t₁ 2 = yCoord t₂ 2 := rec1.2.2.trans rec2.2.2.symm
  funext i
  apply Subtype.ext
  fin_cases i
  · change (t₁ 0 : ℝ) = (t₂ 0 : ℝ); dsimp [yCoord] at hy0; linarith
  · change (t₁ 1 : ℝ) = (t₂ 1 : ℝ); dsimp [yCoord] at hy1; linarith
  · change (t₁ 2 : ℝ) = (t₂ 2 : ℝ); dsimp [yCoord] at hy2; linarith

lemma qMap_surjective : Function.Surjective qMap := by
  intro w
  have hw_norm : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hw_sq : w.val.re ^ 2 + w.val.imI ^ 2 +
      w.val.imJ ^ 2 + w.val.imK ^ 2 = 1 := by
    have h1 : Quaternion.normSq w.val = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hw_norm, mul_one]
    rwa [Quaternion.normSq_def'] at h1
  by_cases hre : w.val.re = 1
  · refine ⟨fun _ => 0, ?_⟩
    have hb : (fun _ : Fin 3 => (0 : I)) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
    rw [qMap_boundary hb]
    apply Subtype.ext
    ext
    · exact hre.symm
    · change (0 : ℝ) = w.val.imI; nlinarith
    · change (0 : ℝ) = w.val.imJ; nlinarith
    · change (0 : ℝ) = w.val.imK; nlinarith
  · have hre_le : w.val.re ≤ 1 := by nlinarith
    have hre_lt : w.val.re < 1 := lt_of_le_of_ne hre_le hre
    have h1w_pos : 0 < 1 - w.val.re := by linarith
    have h1w_ne : 1 - w.val.re ≠ 0 := h1w_pos.ne'
    let x : Fin 3 → ℝ := ![w.val.imI / (1 - w.val.re),
      w.val.imJ / (1 - w.val.re), w.val.imK / (1 - w.val.re)]
    let L : ℝ := max |x 0| (max |x 1| |x 2|)
    have hL_nonneg : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
    have h1L_pos : 0 < 1 + L := by linarith
    have h1L_ne : 1 + L ≠ 0 := h1L_pos.ne'
    have hxi_le_L : ∀ i : Fin 3, |x i| ≤ L := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    let t : Cube3 := fun i =>
      ⟨(x i / (1 + L) + 1) / 2, by
        have habs : |x i| ≤ L := hxi_le_L i
        rw [abs_le] at habs
        have hdiv1 : -1 ≤ x i / (1 + L) := by
          rw [le_div_iff₀ h1L_pos]; linarith
        have hdiv2 : x i / (1 + L) ≤ 1 := by
          rw [div_le_iff₀ h1L_pos]; linarith
        constructor <;> linarith⟩
    refine ⟨t, ?_⟩
    have hy : ∀ i : Fin 3, yCoord t i = x i / (1 + L) := by
      intro i; dsimp [yCoord, t]; ring
    have hinv_nonneg : 0 ≤ (1 + L)⁻¹ := inv_nonneg.mpr h1L_pos.le
    have hm : mNorm t = L / (1 + L) := by
      dsimp [mNorm]
      rw [hy 0, hy 1, hy 2, abs_div, abs_div, abs_div, abs_of_pos h1L_pos]
      simp only [div_eq_mul_inv]
      rw [max_mul_of_nonneg hinv_nonneg, max_mul_of_nonneg hinv_nonneg]
    have hd : dDist t = 1 / (1 + L) := by
      dsimp [dDist]; rw [hm]; field_simp [h1L_ne]; ring
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (1 + w.val.re) / (1 - w.val.re) := by
      dsimp [x]
      field_simp [h1w_ne]
      nlinarith
    have hrSq : rSq t = ((1 + w.val.re) / (1 - w.val.re)) / (1 + L) ^ 2 := by
      dsimp [rSq]
      rw [hy 0, hy 1, hy 2]
      have : (x 0 / (1 + L)) ^ 2 + (x 1 / (1 + L)) ^ 2 + (x 2 / (1 + L)) ^ 2 =
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (1 + L) ^ 2 := by
        field_simp [h1L_ne]
      rw [this, hx_sq]
    have hden : denVal t = (2 / (1 - w.val.re)) / (1 + L) ^ 2 := by
      dsimp [denVal]
      rw [hrSq, hd]
      field_simp [h1w_ne, h1L_ne]
      ring
    apply Subtype.ext
    change qRaw t = w.val
    ext
    · rw [qRaw_re, hrSq, hd, hden]
      field_simp [h1w_ne, h1L_ne]
      ring
    · rw [qRaw_imI, hd, hy 0, hden]
      dsimp [x]
      field_simp [h1w_ne, h1L_ne]
    · rw [qRaw_imJ, hd, hy 1, hden]
      dsimp [x]
      field_simp [h1w_ne, h1L_ne]
    · rw [qRaw_imK, hd, hy 2, hden]
      dsimp [x]
      field_simp [h1w_ne, h1L_ne]

noncomputable def cubeToSphere (x₀ : Sphere 3) : C(Cube3, Sphere 3) where
  toFun t := ofQ (toQ x₀ * qMap t)
  continuous_toFun :=
    ofQ.continuous.comp (continuous_const.mul qMap.continuous)

lemma cubeToSphere_boundary (x₀ : Sphere 3) {t : Cube3} (ht : t ∈ Cube.boundary (Fin 3)) :
    cubeToSphere x₀ t = x₀ := by
  dsimp [cubeToSphere]
  rw [qMap_boundary ht, mul_one, ofQ_toQ]

lemma cubeToSphere_surjective (x₀ : Sphere 3) : Function.Surjective (cubeToSphere x₀) := by
  intro x
  obtain ⟨t, ht⟩ := qMap_surjective ((toQ x₀)⁻¹ * toQ x)
  refine ⟨t, ?_⟩
  dsimp [cubeToSphere]
  rw [ht, mul_inv_cancel_left, ofQ_toQ]

lemma cubeToSphere_fibers (x₀ : Sphere 3) {t₁ t₂ : Cube3}
    (heq : cubeToSphere x₀ t₁ = cubeToSphere x₀ t₂) :
    t₁ = t₂ ∨ (t₁ ∈ Cube.boundary (Fin 3) ∧ t₂ ∈ Cube.boundary (Fin 3)) := by
  have hq : qMap t₁ = qMap t₂ := by
    have h1 : toQ (ofQ (toQ x₀ * qMap t₁)) = toQ (ofQ (toQ x₀ * qMap t₂)) :=
      congrArg toQ heq
    rw [toQ_ofQ, toQ_ofQ] at h1
    exact mul_left_cancel h1
  by_cases hb1 : t₁ ∈ Cube.boundary (Fin 3)
  · right
    refine ⟨hb1, ?_⟩
    apply qMap_eq_one_imp_boundary
    rw [← hq, qMap_boundary hb1]
  · left
    exact qMap_injective_off_boundary hb1 hq

end OMA.P_mo_257665_R1_H2

open OMA.P_mo_257665_R1_H2

theorem OMA.solution : OMA.R_mo_257665_R1.H2 := by
  intro Y _ x₀ g hsub p
  let Q : C(Cube3, Sphere 3) := cubeToSphere x₀
  let qLoop : GenLoop (Fin 3) Y (g x₀) :=
    ⟨g.comp Q, fun t ht => by
      change g (Q t) = g x₀
      rw [cubeToSphere_boundary x₀ ht]⟩
  have hq_eq :
      (Quotient.mk (GenLoop.Homotopic.setoid (Fin 3) (g x₀)) qLoop :
        HomotopyGroup.Pi 3 Y (g x₀)) =
      (Quotient.mk (GenLoop.Homotopic.setoid (Fin 3) (g x₀)) GenLoop.const :
        HomotopyGroup.Pi 3 Y (g x₀)) :=
    @Subsingleton.elim (HomotopyGroup.Pi 3 Y (g x₀)) hsub _ _
  obtain ⟨H⟩ := Quotient.exact hq_eq
  have hQ_surj : Function.Surjective Q := cubeToSphere_surjective x₀
  let P : I × Cube3 → I × Sphere 3 := fun st => (st.1, Q st.2)
  have hP_cont : Continuous P := continuous_fst.prodMk (Q.continuous.comp continuous_snd)
  have hP_surj : Function.Surjective P := fun sx =>
    let ⟨t, ht⟩ := hQ_surj sx.2
    ⟨(sx.1, t), Prod.ext rfl ht⟩
  have hP_quot : Topology.IsQuotientMap P :=
    hP_cont.isClosedMap.isQuotientMap hP_cont hP_surj
  let sec : Sphere 3 → Cube3 := Function.surjInv hQ_surj
  have hsec : ∀ x : Sphere 3, Q (sec x) = x := Function.surjInv_eq hQ_surj
  let Hfun : I × Sphere 3 → Y := fun sx => H (sx.1, sec sx.2)
  have hH_comp : Hfun ∘ P = ⇑H := by
    funext ⟨s, t⟩
    change H (s, sec (Q t)) = H (s, t)
    rcases cubeToSphere_fibers x₀ (hsec (Q t)) with h_eq | ⟨hb1, hb2⟩
    · rw [h_eq]
    · have h1 : H (s, sec (Q t)) = qLoop.val (sec (Q t)) := H.eq_fst s hb1
      have h2 : H (s, t) = qLoop.val t := H.eq_fst s hb2
      rw [h1, h2]
      change g (Q (sec (Q t))) = g (Q t)
      rw [cubeToSphere_boundary x₀ hb1, cubeToSphere_boundary x₀ hb2]
  have hHfun_cont : Continuous Hfun := by
    rw [hP_quot.continuous_iff, hH_comp]
    exact H.continuous
  have hsec_x₀ : sec x₀ ∈ Cube.boundary (Fin 3) := by
    have h0 : (fun _ : Fin 3 => (0 : I)) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
    have heq : Q (sec x₀) = Q (fun _ => 0) := by
      rw [hsec x₀, cubeToSphere_boundary x₀ h0]
    rcases cubeToSphere_fibers x₀ heq with h_eq | ⟨hb1, _⟩
    · rwa [h_eq]
    · exact hb1
  refine ⟨{
    toContinuousMap := {
      toFun := fun su => Hfun (su.1, p.val su.2)
      continuous_toFun := hHfun_cont.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
    }
    map_zero_left := fun u => by
      change H (0, sec (p.val u)) = g (p.val u)
      rw [H.apply_zero]
      change g (Q (sec (p.val u))) = g (p.val u)
      rw [hsec]
    map_one_left := fun u => by
      change H (1, sec (p.val u)) = g x₀
      exact H.apply_one (sec (p.val u))
    prop' := fun s u hu => by
      change H (s, sec (p.val u)) = g (p.val u)
      have hp : p.val u = x₀ := p.property u hu
      rw [hp]
      rw [H.eq_fst s hsec_x₀]
      change g (Q (sec x₀)) = g x₀
      rw [hsec]
  }⟩
