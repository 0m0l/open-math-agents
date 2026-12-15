import OMAStatements.S_mo_101969

open Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology BigOperators Convolution

noncomputable section

namespace MO101969Proof

/-! ## Section 1: The Wiener Banach algebra `ℂ ⊕ L¹(ℝ, ℂ)` and Wiener's Lemma -/

abbrev L1C := Lp ℂ 1 (volume : Measure ℝ)

private def mulL : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private lemma mulL_apply (a b : ℂ) : mulL a b = a * b := rfl

private lemma memLp_one_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) :
    MemLp f 1 volume := (memLp_one_iff_integrable).2 hf

private lemma integrable_of_L1C (f : L1C) : Integrable (f : ℝ → ℂ) volume :=
  (memLp_one_iff_integrable).1 (Lp.memLp f)

private lemma norm_L1C_eq_integral (f : L1C) : ‖f‖ = ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ :=
  L1.norm_eq_integral_norm f

/-- Convolution in `L¹(ℝ, ℂ)`. -/
def convL1 (f g : L1C) : L1C :=
  (memLp_one_of_integrable
    (Integrable.integrable_convolution (L := mulL) (integrable_of_L1C f)
      (integrable_of_L1C g))).toLp _

private lemma convL1_ae_eq (f g : L1C) :
    (convL1 f g : ℝ → ℂ) =ᵐ[volume] (fun x => ∫ u : ℝ, (f : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u)) := by
  have h := MemLp.coeFn_toLp (memLp_one_of_integrable
    (Integrable.integrable_convolution (L := mulL) (integrable_of_L1C f) (integrable_of_L1C g)))
  filter_upwards [h] with x hx
  simpa [convL1, MeasureTheory.convolution_def, mulL_apply] using hx

private lemma norm_convL1_le (f g : L1C) : ‖convL1 f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_L1C_eq_integral, norm_L1C_eq_integral, norm_L1C_eq_integral]
  have hconv_ae := convL1_ae_eq f g
  have hf := integrable_of_L1C f
  have hg := integrable_of_L1C g
  have hnorm_conv : Integrable (fun x => ((fun u => ‖(f : ℝ → ℂ) u‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (fun u => ‖(g : ℝ → ℂ) u‖)) x) volume :=
    hf.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.norm
  have hle : ∀ᵐ x ∂volume, ‖(convL1 f g : ℝ → ℂ) x‖ ≤
      ((fun u => ‖(f : ℝ → ℂ) u‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun u => ‖(g : ℝ → ℂ) u‖)) x := by
    filter_upwards [hconv_ae] with x hx
    rw [hx, MeasureTheory.convolution_def]
    calc ‖∫ u : ℝ, (f : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u)‖
        ≤ ∫ u : ℝ, ‖(f : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u)‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, ContinuousLinearMap.mul ℝ ℝ ‖(f : ℝ → ℂ) u‖ ‖(g : ℝ → ℂ) (x - u)‖ := by
            simp_rw [norm_mul, ContinuousLinearMap.mul_apply']
  calc ∫ x : ℝ, ‖(convL1 f g : ℝ → ℂ) x‖
      ≤ ∫ x : ℝ, ((fun u => ‖(f : ℝ → ℂ) u‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (fun u => ‖(g : ℝ → ℂ) u‖)) x :=
        integral_mono_ae (integrable_of_L1C (convL1 f g)).norm hnorm_conv hle
    _ = (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖) * (∫ x : ℝ, ‖(g : ℝ → ℂ) x‖) := by
        simpa [ContinuousLinearMap.mul_apply'] using
          integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.norm hg.norm

private lemma convL1_comm (f g : L1C) : convL1 f g = convL1 g f := by
  apply Lp.ext
  have hflip : (g : ℝ → ℂ) ⋆[mulL.flip, volume] (f : ℝ → ℂ) =
      (f : ℝ → ℂ) ⋆[mulL, volume] (g : ℝ → ℂ) := convolution_flip mulL
  have hmul : mulL.flip = mulL := by
    ext a b; simp [mulL_apply, mul_comm]
  rw [hmul] at hflip
  have h1 := MemLp.coeFn_toLp (memLp_one_of_integrable
    (Integrable.integrable_convolution (L := mulL) (integrable_of_L1C f) (integrable_of_L1C g)))
  have h2 := MemLp.coeFn_toLp (memLp_one_of_integrable
    (Integrable.integrable_convolution (L := mulL) (integrable_of_L1C g) (integrable_of_L1C f)))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [convL1, hx1, convL1, hx2, hflip]

private lemma convL1_assoc (f g k : L1C) : convL1 (convL1 f g) k = convL1 f (convL1 g k) := by
  apply Lp.ext
  have hf := integrable_of_L1C f
  have hg := integrable_of_L1C g
  have hk := integrable_of_L1C k
  have hfg_int : Integrable ((f : ℝ → ℂ) ⋆[mulL, volume] (g : ℝ → ℂ)) volume :=
    hf.integrable_convolution mulL hg
  have hgk_int : Integrable ((g : ℝ → ℂ) ⋆[mulL, volume] (k : ℝ → ℂ)) volume :=
    hg.integrable_convolution mulL hk
  have hfg_ae : (convL1 f g : ℝ → ℂ) =ᵐ[volume] ((f : ℝ → ℂ) ⋆[mulL, volume] (g : ℝ → ℂ)) :=
    MemLp.coeFn_toLp (memLp_one_of_integrable hfg_int)
  have hgk_ae : (convL1 g k : ℝ → ℂ) =ᵐ[volume] ((g : ℝ → ℂ) ⋆[mulL, volume] (k : ℝ → ℂ)) :=
    MemLp.coeFn_toLp (memLp_one_of_integrable hgk_int)
  have hL : ∀ (a b c : ℂ), mulL (mulL a b) c = mulL a (mulL b c) := fun a b c => by
    simp [mulL_apply, mul_assoc]
  have h1 : ∀ᵐ x ∂volume, (convL1 (convL1 f g) k : ℝ → ℂ) x =
      (((f : ℝ → ℂ) ⋆[mulL, volume] (g : ℝ → ℂ)) ⋆[mulL, volume] (k : ℝ → ℂ)) x := by
    have hae := MemLp.coeFn_toLp (memLp_one_of_integrable
      ((integrable_of_L1C (convL1 f g)).integrable_convolution mulL hk))
    filter_upwards [hae] with x hx
    rw [convL1, hx]
    exact integral_congr_ae (hfg_ae.mono fun u hu => by simp [hu])
  have h2 : ∀ᵐ x ∂volume, (convL1 f (convL1 g k) : ℝ → ℂ) x =
      ((f : ℝ → ℂ) ⋆[mulL, volume] ((g : ℝ → ℂ) ⋆[mulL, volume] (k : ℝ → ℂ))) x := by
    have hae := MemLp.coeFn_toLp (memLp_one_of_integrable
      (hf.integrable_convolution mulL (integrable_of_L1C (convL1 g k))))
    filter_upwards [hae] with x hx
    rw [convL1, hx]
    have hshift : (fun u => (convL1 g k : ℝ → ℂ) (x - u)) =ᵐ[volume]
        (fun u => ((g : ℝ → ℂ) ⋆[mulL, volume] (k : ℝ → ℂ)) (x - u)) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hgk_ae
    exact integral_congr_ae (hshift.mono fun u hu => by simp [hu])
  have hfg_ex : ∀ᵐ y ∂volume, ConvolutionExistsAt (f : ℝ → ℂ) (g : ℝ → ℂ) y mulL volume :=
    hf.ae_convolution_exists mulL hg
  have hgk_norm_ex : ∀ᵐ x ∂volume,
      ConvolutionExistsAt (fun t => ‖(g : ℝ → ℂ) t‖) (fun t => ‖(k : ℝ → ℂ) t‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hg.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hk.norm
  have hfgk_ex : ∀ᵐ x ∂volume,
      ConvolutionExistsAt (fun t => ‖(f : ℝ → ℂ) t‖)
        ((fun t => ‖(g : ℝ → ℂ) t‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t => ‖(k : ℝ → ℂ) t‖))
        x (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hf.norm.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
      (hg.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk.norm)
  filter_upwards [h1, h2, hfgk_ex] with x hx1 hx2 h3
  rw [hx1, hx2]
  exact convolution_assoc mulL mulL mulL mulL hL
    hf.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable
    hfg_ex hgk_norm_ex h3

private lemma convL1_add_left (f₁ f₂ g : L1C) : convL1 (f₁ + f₂) g = convL1 f₁ g + convL1 f₂ g := by
  apply Lp.ext
  have h1 := convL1_ae_eq (f₁ + f₂) g
  have h2 := convL1_ae_eq f₁ g
  have h3 := convL1_ae_eq f₂ g
  have hadd := Lp.coeFn_add f₁ f₂
  have hadd2 := Lp.coeFn_add (convL1 f₁ g) (convL1 f₂ g)
  have hex1 := (integrable_of_L1C f₁).ae_convolution_exists mulL (integrable_of_L1C g)
  have hex2 := (integrable_of_L1C f₂).ae_convolution_exists mulL (integrable_of_L1C g)
  filter_upwards [h1, h2, h3, hadd2, hex1, hex2] with x hx1 hx2 hx3 hxadd hxe1 hxe2
  rw [hxadd, Pi.add_apply, hx1, hx2, hx3]
  have hcongr : (fun u => ((f₁ + f₂ : L1C) : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u)) =ᵐ[volume]
      (fun u => (f₁ : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u) + (f₂ : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u)) := by
    filter_upwards [hadd] with u hu
    rw [hu, Pi.add_apply, add_mul]
  rw [integral_congr_ae hcongr, integral_add]
  · simpa [ConvolutionExistsAt, mulL_apply] using hxe1
  · simpa [ConvolutionExistsAt, mulL_apply] using hxe2

private lemma convL1_add_right (f g₁ g₂ : L1C) : convL1 f (g₁ + g₂) = convL1 f g₁ + convL1 f g₂ := by
  rw [convL1_comm, convL1_add_left, convL1_comm g₁ f, convL1_comm g₂ f]

private lemma convL1_smul_left (c : ℂ) (f g : L1C) : convL1 (c • f) g = c • convL1 f g := by
  apply Lp.ext
  have h1 := convL1_ae_eq (c • f) g
  have h2 := convL1_ae_eq f g
  have hsm1 := Lp.coeFn_smul c f
  have hsm2 := Lp.coeFn_smul c (convL1 f g)
  filter_upwards [h1, h2, hsm2] with x hx1 hx2 hxsm
  rw [hxsm, Pi.smul_apply, smul_eq_mul, hx1, hx2]
  have hcongr : (fun u => ((c • f : L1C) : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u)) =ᵐ[volume]
      (fun u => c * ((f : ℝ → ℂ) u * (g : ℝ → ℂ) (x - u))) := by
    filter_upwards [hsm1] with u hu
    rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hcongr, integral_const_mul]

private lemma convL1_smul_right (c : ℂ) (f g : L1C) : convL1 f (c • g) = c • convL1 f g := by
  rw [convL1_comm, convL1_smul_left, convL1_comm]

private lemma convL1_zero_left (g : L1C) : convL1 0 g = 0 := by
  have h := convL1_smul_left (0 : ℂ) 0 g
  simpa using h

private lemma convL1_zero_right (f : L1C) : convL1 f 0 = 0 := by
  rw [convL1_comm, convL1_zero_left]

/-- The unital commutative Banach algebra `ℂ · δ₀ ⊕ L¹(ℝ, ℂ)` with norm `|c| + ‖f‖₁`. -/
structure WienerAlg where
  scalar : ℂ
  func : L1C

namespace WienerAlg

lemma ext_iff {a b : WienerAlg} : a = b ↔ a.scalar = b.scalar ∧ a.func = b.func := by
  cases a; cases b; simp

lemma ext {a b : WienerAlg} (hs : a.scalar = b.scalar) (hf : a.func = b.func) : a = b :=
  ext_iff.2 ⟨hs, hf⟩

private def addW (a b : WienerAlg) : WienerAlg := ⟨a.scalar + b.scalar, a.func + b.func⟩
private def negW (a : WienerAlg) : WienerAlg := ⟨-a.scalar, -a.func⟩
private def subW (a b : WienerAlg) : WienerAlg := ⟨a.scalar - b.scalar, a.func - b.func⟩
private def mulW (a b : WienerAlg) : WienerAlg :=
  ⟨a.scalar * b.scalar, a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func⟩
private def smulW (c : ℂ) (a : WienerAlg) : WienerAlg := ⟨c * a.scalar, c • a.func⟩
private def normW (a : WienerAlg) : ℝ := ‖a.scalar‖ + ‖a.func‖

instance : NormedCommRing WienerAlg where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := addW
  neg := negW
  sub := subW
  mul := mulW
  norm := normW
  dist a b := normW (subW a b)
  add_assoc a b c := WienerAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := WienerAlg.ext (zero_add _) (zero_add _)
  add_zero a := WienerAlg.ext (add_zero _) (add_zero _)
  nsmul n a := ⟨(n : ℂ) * a.scalar, n • a.func⟩
  nsmul_zero a := WienerAlg.ext (by change ((0 : ℕ) : ℂ) * a.scalar = 0; simp)
    (by change (0 : ℕ) • a.func = 0; simp)
  nsmul_succ n a := WienerAlg.ext (by change ((n + 1 : ℕ) : ℂ) * a.scalar = (n : ℂ) * a.scalar + a.scalar; push_cast; ring)
    (by change (n + 1 : ℕ) • a.func = n • a.func + a.func; rw [succ_nsmul])
  sub_eq_add_neg a b := WienerAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul n a := ⟨(n : ℂ) * a.scalar, n • a.func⟩
  zsmul_zero' a := WienerAlg.ext (by change ((0 : ℤ) : ℂ) * a.scalar = 0; simp)
    (by change (0 : ℤ) • a.func = 0; simp)
  zsmul_succ' n a := WienerAlg.ext (by change (((n + 1 : ℕ) : ℤ) : ℂ) * a.scalar = ((n : ℤ) : ℂ) * a.scalar + a.scalar; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℤ) • a.func = (n : ℤ) • a.func + a.func; rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := WienerAlg.ext (by change ((Int.negSucc n : ℤ) : ℂ) * a.scalar = -((((n + 1 : ℕ) : ℤ) : ℂ) * a.scalar); push_cast; ring)
    (by change Int.negSucc n • a.func = -(((n + 1 : ℕ) : ℤ) • a.func); rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := WienerAlg.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := WienerAlg.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := WienerAlg.ext (mul_add _ _ _) (by
    change a.scalar • (b.func + c.func) + (b.scalar + c.scalar) • a.func + convL1 a.func (b.func + c.func) =
      (a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func) +
      (a.scalar • c.func + c.scalar • a.func + convL1 a.func c.func)
    rw [smul_add, add_smul, convL1_add_right]
    abel)
  right_distrib a b c := WienerAlg.ext (add_mul _ _ _) (by
    change (a.scalar + b.scalar) • c.func + c.scalar • (a.func + b.func) + convL1 (a.func + b.func) c.func =
      (a.scalar • c.func + c.scalar • a.func + convL1 a.func c.func) +
      (b.scalar • c.func + c.scalar • b.func + convL1 b.func c.func)
    rw [add_smul, smul_add, convL1_add_left]
    abel)
  zero_mul a := WienerAlg.ext (zero_mul _) (by
    change (0 : ℂ) • a.func + a.scalar • (0 : L1C) + convL1 0 a.func = 0
    simp [convL1_zero_left])
  mul_zero a := WienerAlg.ext (mul_zero _) (by
    change a.scalar • (0 : L1C) + (0 : ℂ) • a.func + convL1 a.func 0 = 0
    simp [convL1_zero_right])
  mul_assoc a b c := WienerAlg.ext (mul_assoc _ _ _) (by
    change (a.scalar * b.scalar) • c.func + c.scalar • (a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func) +
        convL1 (a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func) c.func =
      a.scalar • (b.scalar • c.func + c.scalar • b.func + convL1 b.func c.func) + (b.scalar * c.scalar) • a.func +
        convL1 a.func (b.scalar • c.func + c.scalar • b.func + convL1 b.func c.func)
    simp only [smul_add, smul_smul, convL1_add_left, convL1_add_right, convL1_smul_left, convL1_smul_right, convL1_assoc]
    have hca : c.scalar * a.scalar = a.scalar * c.scalar := mul_comm _ _
    have hcb : c.scalar * b.scalar = b.scalar * c.scalar := mul_comm _ _
    rw [hca, hcb]
    abel)
  one_mul a := WienerAlg.ext (one_mul _) (by
    change (1 : ℂ) • a.func + a.scalar • (0 : L1C) + convL1 0 a.func = a.func
    simp [convL1_zero_left])
  mul_one a := WienerAlg.ext (mul_one _) (by
    change a.scalar • (0 : L1C) + (1 : ℂ) • a.func + convL1 a.func 0 = a.func
    simp [convL1_zero_right])
  mul_comm a b := WienerAlg.ext (mul_comm _ _) (by
    change a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func =
      b.scalar • a.func + a.scalar • b.func + convL1 b.func a.func
    rw [convL1_comm a.func b.func]
    abel)
  dist_self a := by simp [normW, subW]
  dist_comm a b := by simp [normW, subW, norm_sub_rev]
  dist_triangle a b c := by
    simp only [normW, subW]
    have h1 := norm_sub_le_norm_sub_add_norm_sub a.scalar b.scalar c.scalar
    have h2 := norm_sub_le_norm_sub_add_norm_sub a.func b.func c.func
    linarith
  eq_of_dist_eq_zero {a b} h := by
    simp only [normW, subW] at h
    have h1 : ‖a.scalar - b.scalar‖ = 0 := by
      have := norm_nonneg (a.scalar - b.scalar)
      have := norm_nonneg (a.func - b.func)
      linarith
    have h2 : ‖a.func - b.func‖ = 0 := by
      have := norm_nonneg (a.scalar - b.scalar)
      have := norm_nonneg (a.func - b.func)
      linarith
    exact WienerAlg.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (sub_eq_zero.mp (norm_eq_zero.mp h2))
  dist_eq a b := by
    change normW (subW a b) = normW (addW (negW a) b)
    simp only [normW, subW, addW, negW]
    have h1 : ‖a.scalar - b.scalar‖ = ‖-a.scalar + b.scalar‖ := by
      rw [← norm_neg]; congr 1; ring
    have h2 : ‖a.func - b.func‖ = ‖-a.func + b.func‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [h1, h2]
  norm_mul_le a b := by
    change ‖a.scalar * b.scalar‖ + ‖a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func‖ ≤
      (‖a.scalar‖ + ‖a.func‖) * (‖b.scalar‖ + ‖b.func‖)
    rw [norm_mul]
    calc ‖a.scalar‖ * ‖b.scalar‖ + ‖a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func‖
        ≤ ‖a.scalar‖ * ‖b.scalar‖ + (‖a.scalar • b.func‖ + ‖b.scalar • a.func‖ + ‖convL1 a.func b.func‖) := by
          gcongr
          calc ‖a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func‖
              ≤ ‖a.scalar • b.func + b.scalar • a.func‖ + ‖convL1 a.func b.func‖ := norm_add_le _ _
            _ ≤ ‖a.scalar • b.func‖ + ‖b.scalar • a.func‖ + ‖convL1 a.func b.func‖ := by
                gcongr; exact norm_add_le _ _
      _ ≤ ‖a.scalar‖ * ‖b.scalar‖ + (‖a.scalar‖ * ‖b.func‖ + ‖b.scalar‖ * ‖a.func‖ + ‖a.func‖ * ‖b.func‖) := by
          simp only [norm_smul]
          gcongr
          exact norm_convL1_le a.func b.func
      _ = (‖a.scalar‖ + ‖a.func‖) * (‖b.scalar‖ + ‖b.func‖) := by ring

private lemma zero_scalar : (0 : WienerAlg).scalar = 0 := rfl
private lemma zero_func : (0 : WienerAlg).func = 0 := rfl
private lemma one_scalar : (1 : WienerAlg).scalar = 1 := rfl
private lemma one_func : (1 : WienerAlg).func = 0 := rfl
private lemma add_scalar (a b : WienerAlg) : (a + b).scalar = a.scalar + b.scalar := rfl
private lemma add_func (a b : WienerAlg) : (a + b).func = a.func + b.func := rfl
private lemma sub_scalar (a b : WienerAlg) : (a - b).scalar = a.scalar - b.scalar := rfl
private lemma sub_func (a b : WienerAlg) : (a - b).func = a.func - b.func := rfl
private lemma mul_scalar (a b : WienerAlg) : (a * b).scalar = a.scalar * b.scalar := rfl
private lemma mul_func (a b : WienerAlg) :
    (a * b).func = a.scalar • b.func + b.scalar • a.func + convL1 a.func b.func := rfl
private lemma norm_def (a : WienerAlg) : ‖a‖ = ‖a.scalar‖ + ‖a.func‖ := rfl

instance : NormOneClass WienerAlg where
  norm_one := by simp [norm_def, one_scalar, one_func]

instance : NormedAlgebra ℂ WienerAlg where
  smul := smulW
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => WienerAlg.ext rfl (by simp [mul_func, convL1_zero_left])
      map_zero' := rfl
      map_add' := fun a b => WienerAlg.ext rfl (by simp [add_func]) }
  commutes' _ _ := mul_comm _ _
  smul_def' c a := WienerAlg.ext rfl (by
    change c • a.func = c • a.func + a.scalar • (0 : L1C) + convL1 0 a.func
    simp [convL1_zero_left])
  norm_smul_le c a := by
    change ‖c * a.scalar‖ + ‖c • a.func‖ ≤ ‖c‖ * (‖a.scalar‖ + ‖a.func‖)
    rw [norm_mul, norm_smul]
    linarith

private lemma smul_scalar (c : ℂ) (a : WienerAlg) : (c • a).scalar = c * a.scalar := rfl
private lemma smul_func (c : ℂ) (a : WienerAlg) : (c • a).func = c • a.func := rfl
private lemma algebraMap_eq (c : ℂ) : algebraMap ℂ WienerAlg c = ⟨c, 0⟩ := rfl

instance : CompleteSpace WienerAlg := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hdist : ∀ a b : WienerAlg, dist a b = ‖a.scalar - b.scalar‖ + ‖a.func - b.func‖ :=
    fun _ _ => rfl
  have h1 : CauchySeq (fun n => (u n).scalar) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [hdist] at hmn
    have : 0 ≤ ‖(u m).func - (u n).func‖ := norm_nonneg _
    rw [dist_eq_norm]; linarith
  have h2 : CauchySeq (fun n => (u n).func) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn := hN m hm n hn
    rw [hdist] at hmn
    have : 0 ≤ ‖(u m).scalar - (u n).scalar‖ := norm_nonneg _
    rw [dist_eq_norm]; linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete h1
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨⟨c, f⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hc hf ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hc (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1' : ‖(u n).scalar - c‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn)
  have h2' : ‖(u n).func - f‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_trans (le_max_right _ _) hn)
  rw [hdist]; linarith

/-- Evaluation at infinity `c δ₀ + f ↦ c`. -/
def fourierInf : WienerAlg →ₐ[ℂ] ℂ where
  toFun a := a.scalar
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma integral_phase_zero (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((0 : L1C) : ℝ → ℂ) x = 0 := by
  have h0 : ((0 : L1C) : ℝ → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 1 volume
  have hcongr : (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((0 : L1C) : ℝ → ℂ) x) =ᵐ[volume]
      fun _ => (0 : ℂ) := by
    filter_upwards [h0] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae hcongr, integral_zero]

/-- Evaluation at frequency `t ∈ ℝ`: `c δ₀ + f ↦ c + ∫ exp(i t x) f(x) dx`. -/
def fourierAt (t : ℝ) : WienerAlg →ₐ[ℂ] ℂ where
  toFun a := a.scalar + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x
  map_one' := by
    change (1 : WienerAlg).scalar + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((1 : WienerAlg).func : ℝ → ℂ) x = 1
    rw [one_scalar, one_func, integral_phase_zero, add_zero]
  map_zero' := by
    change (0 : WienerAlg).scalar + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((0 : WienerAlg).func : ℝ → ℂ) x = 0
    rw [zero_scalar, zero_func, integral_phase_zero, add_zero]
  map_add' a b := by
    have ha := integrable_of_L1C a.func
    have hb := integrable_of_L1C b.func
    have hphase : ∀ x : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := fun x => by
      have : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, this, Real.exp_zero]
    have hmeas : Continuous (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by
      fun_prop
    have hia : Integrable (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x) volume :=
      ha.norm.mono' (hmeas.aestronglyMeasurable.mul ha.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, hphase, one_mul])
    have hib : Integrable (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (b.func : ℝ → ℂ) x) volume :=
      hb.norm.mono' (hmeas.aestronglyMeasurable.mul hb.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, hphase, one_mul])
    have hadd := Lp.coeFn_add a.func b.func
    have hcongr : (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((a.func + b.func : L1C) : ℝ → ℂ) x) =ᵐ[volume]
        (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x +
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (b.func : ℝ → ℂ) x) := by
      filter_upwards [hadd] with x hx
      rw [hx, Pi.add_apply, mul_add]
    simp only [add_scalar, add_func]
    rw [integral_congr_ae hcongr, integral_add hia hib]
    ring
  map_mul' a b := by
    have hphase : ∀ x : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := fun x => by
      have : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, this, Real.exp_zero]
    have hmeas : Continuous (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by
      fun_prop
    have hint : ∀ (f : L1C), Integrable (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f : ℝ → ℂ) x) volume :=
      fun f => (integrable_of_L1C f).norm.mono'
        (hmeas.aestronglyMeasurable.mul (integrable_of_L1C f).aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, hphase, one_mul])
    have hconv_int : ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (convL1 a.func b.func : ℝ → ℂ) x =
        (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x) *
        (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (b.func : ℝ → ℂ) x) := by
      let fa : ℝ → ℂ := fun u => Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (a.func : ℝ → ℂ) u
      let fb : ℝ → ℂ := fun u => Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (b.func : ℝ → ℂ) u
      have hcongr : (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (convL1 a.func b.func : ℝ → ℂ) x) =ᵐ[volume]
          (fa ⋆[mulL, volume] fb) := by
        filter_upwards [convL1_ae_eq a.func b.func] with x hx
        rw [hx, MeasureTheory.convolution_def, ← integral_const_mul]
        congr 1; ext u
        simp only [fa, fb, mulL_apply]
        have hexp : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * ((x - u : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [integral_congr_ae hcongr]
      simpa [mulL_apply, fa, fb] using integral_convolution mulL (hint a.func) (hint b.func)
    have hsm1 := Lp.coeFn_smul a.scalar b.func
    have hsm2 := Lp.coeFn_smul b.scalar a.func
    have hadd1 := Lp.coeFn_add (a.scalar • b.func) (b.scalar • a.func)
    have hadd2 := Lp.coeFn_add (a.scalar • b.func + b.scalar • a.func) (convL1 a.func b.func)
    have hsum_congr :
        (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((a * b).func : ℝ → ℂ) x) =ᵐ[volume]
        (fun x : ℝ => (a.scalar * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (b.func : ℝ → ℂ) x) +
          b.scalar * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x)) +
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (convL1 a.func b.func : ℝ → ℂ) x) := by
      filter_upwards [hsm1, hsm2, hadd1, hadd2] with x hs1 hs2 ha1 ha2
      simp only [mul_func, ha2, ha1, hs1, hs2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hint_ab : Integrable (fun x : ℝ =>
        a.scalar * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (b.func : ℝ → ℂ) x) +
        b.scalar * (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x)) volume :=
      ((hint b.func).const_mul a.scalar).add ((hint a.func).const_mul b.scalar)
    rw [integral_congr_ae hsum_congr,
      integral_add hint_ab (hint (convL1 a.func b.func)),
      integral_add ((hint b.func).const_mul a.scalar) ((hint a.func).const_mul b.scalar),
      integral_const_mul, integral_const_mul, hconv_int]
    simp only [mul_scalar]
    ring
  commutes' c := by
    change (algebraMap ℂ WienerAlg c).scalar +
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((algebraMap ℂ WienerAlg c).func : ℝ → ℂ) x = c
    rw [algebraMap_eq]
    dsimp only
    rw [integral_phase_zero, add_zero]

/-- Translation in `L¹(ℝ, ℂ)`: `(translateL1 y g)(x) = g(x - y)`. -/
def translateL1 (y : ℝ) (g : L1C) : L1C :=
  (memLp_one_of_integrable ((integrable_of_L1C g).comp_sub_right y)).toLp _

private lemma translateL1_ae_eq (y : ℝ) (g : L1C) :
    (translateL1 y g : ℝ → ℂ) =ᵐ[volume] (fun x => (g : ℝ → ℂ) (x - y)) :=
  MemLp.coeFn_toLp (memLp_one_of_integrable ((integrable_of_L1C g).comp_sub_right y))

private lemma translateL1_zero (g : L1C) : translateL1 0 g = g := by
  apply Lp.ext
  filter_upwards [translateL1_ae_eq 0 g] with x hx
  simp [hx]

private lemma translateL1_add (y z : ℝ) (g : L1C) :
    translateL1 (y + z) g = translateL1 y (translateL1 z g) := by
  apply Lp.ext
  have h1 := translateL1_ae_eq (y + z) g
  have h2 := translateL1_ae_eq y (translateL1 z g)
  have h3 : (fun x => (translateL1 z g : ℝ → ℂ) (x - y)) =ᵐ[volume] (fun x => (g : ℝ → ℂ) (x - y - z)) :=
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp (translateL1_ae_eq z g)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, sub_add_eq_sub_sub]

private lemma norm_translateL1 (y : ℝ) (g : L1C) : ‖translateL1 y g‖ = ‖g‖ := by
  rw [norm_L1C_eq_integral, norm_L1C_eq_integral]
  rw [integral_congr_ae ((translateL1_ae_eq y g).mono fun x hx => by rw [hx])]
  exact integral_sub_right_eq_self (fun x => ‖(g : ℝ → ℂ) x‖) y

private lemma translateL1_sub (y : ℝ) (g₁ g₂ : L1C) :
    translateL1 y (g₁ - g₂) = translateL1 y g₁ - translateL1 y g₂ := by
  apply Lp.ext
  have h1 := translateL1_ae_eq y (g₁ - g₂)
  have h2 := Lp.coeFn_sub (translateL1 y g₁) (translateL1 y g₂)
  have h3 := translateL1_ae_eq y g₁
  have h4 := translateL1_ae_eq y g₂
  have h5 : (fun x => ((g₁ - g₂ : L1C) : ℝ → ℂ) (x - y)) =ᵐ[volume]
      (fun x => (g₁ : ℝ → ℂ) (x - y) - (g₂ : ℝ → ℂ) (x - y)) :=
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub g₁ g₂)
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx5, hx2, Pi.sub_apply, hx3, hx4]

private lemma convL1_translateL1_right (y : ℝ) (f g : L1C) :
    convL1 f (translateL1 y g) = translateL1 y (convL1 f g) := by
  apply Lp.ext
  have h1 := convL1_ae_eq f (translateL1 y g)
  have h2 := translateL1_ae_eq y (convL1 f g)
  have h3 : (fun x => (convL1 f g : ℝ → ℂ) (x - y)) =ᵐ[volume]
      (fun x => ∫ u : ℝ, (f : ℝ → ℂ) u * (g : ℝ → ℂ) (x - y - u)) :=
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp (convL1_ae_eq f g)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  have hshift : (fun u => (translateL1 y g : ℝ → ℂ) (x - u)) =ᵐ[volume] (fun u => (g : ℝ → ℂ) (x - u - y)) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp (translateL1_ae_eq y g)
  refine integral_congr_ae (hshift.mono fun u hu => ?_)
  dsimp only at hu ⊢
  rw [hu, sub_right_comm]

private lemma convL1_translateL1_left (y : ℝ) (f g : L1C) :
    convL1 (translateL1 y f) g = translateL1 y (convL1 f g) := by
  rw [convL1_comm, convL1_translateL1_right, convL1_comm]

/-- Translation in `L¹(ℝ, ℂ)` is continuous in the shift parameter. -/
private lemma continuous_translateL1 (g : L1C) : Continuous (fun y : ℝ => translateL1 y g) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, hφ_int⟩ :=
    (integrable_of_L1C g).exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < ε / 4 by linarith)
  let φL : L1C := (memLp_one_of_integrable hφ_int).toLp φ
  have hφ_norm : ‖g - φL‖ ≤ ε / 4 := by
    rw [norm_L1C_eq_integral]
    have hsub : ((g - φL : L1C) : ℝ → ℂ) =ᵐ[volume] (fun x => (g : ℝ → ℂ) x - φ x) := by
      filter_upwards [Lp.coeFn_sub g φL, MemLp.coeFn_toLp (memLp_one_of_integrable hφ_int)] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [integral_congr_ae (hsub.mono fun x hx => by rw [hx])]
    simpa [norm_sub_rev] using hφ_dist
  have hK : IsCompact (tsupport φ) := hφ_supp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max R 0 + 1
  have hB_pos : 0 < B := by positivity
  have hunif : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  rw [Metric.uniformContinuous_iff] at hunif
  let M : ℝ := B + |y₀| + 1
  have hM_pos : 0 < M := by positivity
  have hη_pos : 0 < ε / (4 * (2 * M)) := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif (ε / (4 * (2 * M))) hη_pos
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun y hy => ?_⟩
  have hy_lt : |y - y₀| < δ₀ := lt_of_lt_of_le (by simpa [Real.dist_eq] using hy) (min_le_left _ _)
  have hy_one : |y - y₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hy) (min_le_right _ _)
  have hφ_tr : ‖translateL1 y φL - translateL1 y₀ φL‖ ≤ ε / 4 := by
    rw [norm_L1C_eq_integral]
    have hsub_ae : ((translateL1 y φL - translateL1 y₀ φL : L1C) : ℝ → ℂ) =ᵐ[volume]
        (fun x => φ (x - y) - φ (x - y₀)) := by
      have h1 := Lp.coeFn_sub (translateL1 y φL) (translateL1 y₀ φL)
      have h2 := translateL1_ae_eq y φL
      have h3 := translateL1_ae_eq y₀ φL
      have h4 : (fun x => (φL : ℝ → ℂ) (x - y)) =ᵐ[volume] (fun x => φ (x - y)) :=
        (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
          (MemLp.coeFn_toLp (memLp_one_of_integrable hφ_int))
      have h5 : (fun x => (φL : ℝ → ℂ) (x - y₀)) =ᵐ[volume] (fun x => φ (x - y₀)) :=
        (measurePreserving_sub_right volume y₀).quasiMeasurePreserving.ae_eq_comp
          (MemLp.coeFn_toLp (memLp_one_of_integrable hφ_int))
      filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
      rw [hx1, Pi.sub_apply, hx2, hx3, hx4, hx5]
    rw [integral_congr_ae (hsub_ae.mono fun x hx => by rw [hx])]
    let S : Set ℝ := Set.Icc (-M) M
    have hvanish : ∀ x ∉ S, ‖φ (x - y) - φ (x - y₀)‖ = 0 := by
      intro x hx
      have hxm : M < |x| := by
        by_contra hle; push Not at hle
        exact hx ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      have h1 : x - y ∉ tsupport φ := by
        intro hmem
        have hle := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
        have : |x| ≤ |x - y| + |y - y₀| + |y₀| := by
          calc |x| = |(x - y) + (y - y₀) + y₀| := by ring_nf
            _ ≤ |(x - y) + (y - y₀)| + |y₀| := abs_add_le _ _
            _ ≤ |x - y| + |y - y₀| + |y₀| := by gcongr; exact abs_add_le _ _
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      have h2 : x - y₀ ∉ tsupport φ := by
        intro hmem
        have hle := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
        have : |x| ≤ |x - y₀| + |y₀| := by
          calc |x| = |(x - y₀) + y₀| := by ring_nf
            _ ≤ |x - y₀| + |y₀| := abs_add_le _ _
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_self, norm_zero]
    have hpt : ∀ x, ‖φ (x - y) - φ (x - y₀)‖ ≤
        S.indicator (fun _ => ε / (4 * (2 * M))) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hd : dist (x - y) (x - y₀) < δ₀ := by
          rw [Real.dist_eq]; simpa [sub_sub_sub_cancel_left, abs_sub_comm] using hy_lt
        exact le_of_lt (by simpa [dist_eq_norm] using hδ₀ hd)
      · rw [Set.indicator_of_notMem hx, hvanish x hx]
    have hS_meas : MeasurableSet S := measurableSet_Icc
    have hS_vol : (volume S).toReal = 2 * M := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hint_ind : Integrable (S.indicator (fun _ : ℝ => ε / (4 * (2 * M)))) volume := by
      have hfin : volume S < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hfin.ne)).integrable_indicator hS_meas
    have hcont_sub : Integrable (fun x : ℝ => ‖φ (x - y) - φ (x - y₀)‖) volume :=
      ((hφ_int.comp_sub_right y).sub (hφ_int.comp_sub_right y₀)).norm
    calc ∫ x : ℝ, ‖φ (x - y) - φ (x - y₀)‖
        ≤ ∫ x : ℝ, S.indicator (fun _ => ε / (4 * (2 * M))) x :=
          integral_mono hcont_sub hint_ind hpt
      _ = (volume S).toReal * (ε / (4 * (2 * M))) := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul, measureReal_def]
      _ = (2 * M) * (ε / (4 * (2 * M))) := by rw [hS_vol]
      _ = ε / 4 := by
          have hM2 : 2 * M ≠ 0 := by positivity
          field_simp [hM2]
  rw [dist_eq_norm]
  calc ‖translateL1 y g - translateL1 y₀ g‖
      = ‖(translateL1 y (g - φL)) + (translateL1 y φL - translateL1 y₀ φL) - (translateL1 y₀ (g - φL))‖ := by
        rw [translateL1_sub, translateL1_sub]; abel_nf
    _ ≤ ‖translateL1 y (g - φL)‖ + ‖translateL1 y φL - translateL1 y₀ φL‖ + ‖translateL1 y₀ (g - φL)‖ := by
        calc ‖(translateL1 y (g - φL)) + (translateL1 y φL - translateL1 y₀ φL) - (translateL1 y₀ (g - φL))‖
            ≤ ‖(translateL1 y (g - φL)) + (translateL1 y φL - translateL1 y₀ φL)‖ + ‖translateL1 y₀ (g - φL)‖ :=
              norm_sub_le _ _
          _ ≤ ‖translateL1 y (g - φL)‖ + ‖translateL1 y φL - translateL1 y₀ φL‖ + ‖translateL1 y₀ (g - φL)‖ := by
              gcongr; exact norm_add_le _ _
    _ = ‖g - φL‖ + ‖translateL1 y φL - translateL1 y₀ φL‖ + ‖g - φL‖ := by
        rw [norm_translateL1, norm_translateL1]
    _ < ε := by linarith

/-- Every bounded continuous additive-to-multiplicative map `ℝ → ℂ` with `φ 0 = 1`
is of the form `y ↦ exp(i t y)` for some `t : ℝ`. -/
private lemma continuous_bounded_char_eq_exp {φ : ℝ → ℂ}
    (hcont : Continuous φ) (hzero : φ 0 = 1) (hadd : ∀ x y, φ (x + y) = φ x * φ y)
    (hbdd : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M) :
    ∃ t : ℝ, ∀ x : ℝ, φ x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hnorm_one : ∀ x : ℝ, ‖φ x‖ = 1 := by
    intro x
    have hpow : ∀ (z : ℝ) (n : ℕ), ‖φ ((n : ℝ) * z)‖ = ‖φ z‖ ^ n := by
      intro z n
      induction n with
      | zero => simp [hzero]
      | succ n ih =>
        have : ((n + 1 : ℕ) : ℝ) * z = (n : ℝ) * z + z := by push_cast; ring
        rw [this, hadd, norm_mul, ih, pow_succ]
    have hle1 : ∀ z : ℝ, ‖φ z‖ ≤ 1 := by
      intro z
      by_contra hgt; push Not at hgt
      have htend := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop (max M 1)
      obtain ⟨n, hn⟩ := htend.exists
      have h1 := hM ((n : ℝ) * z)
      rw [hpow z n] at h1
      linarith [le_max_left M 1]
    have h1 := hle1 x
    have h2 := hle1 (-x)
    have hinv : φ x * φ (-x) = 1 := by rw [← hadd, add_neg_cancel, hzero]
    have hprod : ‖φ x‖ * ‖φ (-x)‖ = 1 := by
      rw [← norm_mul, hinv, norm_one]
    nlinarith [norm_nonneg (φ x), norm_nonneg (φ (-x))]
  have hre0 : (φ 0).re = 1 := by rw [hzero]; simp
  have hcont_re : Continuous (fun s : ℝ => (φ s).re) := Complex.continuous_re.comp hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (hcont_re.continuousAt (x := 0)) (1 / 2) (by norm_num)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hI_re_pos : 0 < (∫ s in (0 : ℝ)..δ', φ s).re := by
    have hre_int : (∫ s in (0 : ℝ)..δ', φ s).re = ∫ s in (0 : ℝ)..δ', (φ s).re := by
      have hi : IntervalIntegrable φ volume 0 δ' := hcont.intervalIntegrable 0 δ'
      exact (Complex.reCLM.intervalIntegral_comp_comm hi).symm
    rw [hre_int]
    have hge : ∀ s ∈ Set.Icc (0 : ℝ) δ', (1 / 2 : ℝ) ≤ (φ s).re := by
      intro s hs
      have hd : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have : s ≤ δ / 2 := hs.2
        linarith
      have h1 := hδ hd
      rw [Real.dist_eq, hre0] at h1
      linarith [(abs_lt.1 h1).1]
    have hmono := intervalIntegral.integral_mono_on (le_of_lt hδ'_pos)
      (intervalIntegrable_const (μ := volume)) (hcont_re.intervalIntegrable 0 δ') hge
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  let I : ℂ := ∫ s in (0 : ℝ)..δ', φ s
  have hI_ne : I ≠ 0 := by
    intro h0
    have : I.re = 0 := by rw [h0]; simp
    linarith
  have hshift : ∀ y : ℝ, φ y * I = ∫ u in y..(y + δ'), φ u := by
    intro y
    calc φ y * I = ∫ s in (0 : ℝ)..δ', φ y * φ s := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ s in (0 : ℝ)..δ', φ (s + y) := by
          congr 1; ext s; rw [add_comm, hadd]
      _ = ∫ u in (0 + y)..(δ' + y), φ u := intervalIntegral.integral_comp_add_right φ y
      _ = ∫ u in y..(y + δ'), φ u := by rw [zero_add, add_comm]
  let c : ℂ := (φ δ' - 1) * I⁻¹
  have hderiv : ∀ y : ℝ, HasDerivAt φ (c * φ y) y := by
    intro y
    have hF1 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, φ u) (φ y) y :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hF2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..(x + δ'), φ u) (φ (y + δ')) y := by
      have hbase : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, φ s) (φ (y + δ')) (y + δ') :=
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (y + δ'))
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      have hlin : HasDerivAt (fun x : ℝ => x + δ') 1 y := by
        simpa using (hasDerivAt_id y).add_const δ'
      have hs := hbase.scomp y hlin
      simp only [Function.comp_def, one_smul] at hs
      exact hs
    have hdiff : HasDerivAt (fun x => (∫ u in (0 : ℝ)..(x + δ'), φ u) - (∫ u in (0 : ℝ)..x, φ u))
        (φ (y + δ') - φ y) y := hF2.sub hF1
    have hfun_eq : (fun x => (∫ u in (0 : ℝ)..(x + δ'), φ u) - (∫ u in (0 : ℝ)..x, φ u)) =
        (fun x => φ x * I) := by
      ext x
      rw [hshift x]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable (μ := volume) x (x + δ'))
      rw [← h1, add_sub_cancel_left]
    rw [hfun_eq] at hdiff
    have hmul := hdiff.mul_const I⁻¹
    have hfun_eq2 : (fun x => φ x * I * I⁻¹) = φ := by
      ext x; rw [mul_assoc, mul_inv_cancel₀ hI_ne, mul_one]
    rw [hfun_eq2] at hmul
    refine hmul.congr_deriv ?_
    rw [hadd y δ']
    simp only [c]
    ring
  have hconst : ∀ x : ℝ, Complex.exp (-c * (x : ℂ)) * φ x = 1 := by
    let ψ : ℝ → ℂ := fun x => Complex.exp (-c * (x : ℂ)) * φ x
    have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ 0 x := by
      intro x
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-c * (s : ℂ)))
          (Complex.exp (-c * (x : ℂ)) * (-c)) x := by
        have h1 : HasDerivAt (fun s : ℝ => -c * (s : ℂ)) (-c) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
        exact h1.cexp
      refine (hexp.mul (hderiv x)).congr_deriv ?_
      ring
    intro x
    have heq := is_const_of_deriv_eq_zero (fun s => (hψ_deriv s).differentiableAt)
      (fun s => (hψ_deriv s).deriv) x 0
    simpa [ψ, hzero] using heq
  have hexp_eq : ∀ x : ℝ, φ x = Complex.exp (c * (x : ℂ)) := by
    intro x
    have h1 := congrArg (Complex.exp (c * (x : ℂ)) * ·) (hconst x)
    simp only [mul_one, ← mul_assoc, ← Complex.exp_add] at h1
    have h0 : c * (x : ℂ) + -c * (x : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul] at h1
    exact h1
  have hre_zero : c.re = 0 := by
    have h1 := hnorm_one 1
    rw [hexp_eq 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (by simpa using h1)
  refine ⟨c.im, fun x => ?_⟩
  rw [hexp_eq x]
  congr 1
  have hc : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [hre_zero]
  conv_lhs => rw [hc]

/-- The continuous linear map `L¹(ℝ, ℂ) → WienerAlg` sending `f` to `⟨0, f⟩`. -/
def embL1 : L1C →L[ℂ] WienerAlg :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨0, f⟩
      map_add' := fun f g => WienerAlg.ext (by simp [add_scalar]) rfl
      map_smul' := fun c f => WienerAlg.ext (by simp [smul_scalar]) rfl }
    1
    (fun f => by simp [norm_def])

/-- Integration over a measurable set is a continuous linear functional on `L1C`. -/
def setIntegralCLM (E : Set ℝ) : L1C →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in E, (f : ℝ → ℂ) x
      map_add' := fun f g => by
        have hadd := Lp.coeFn_add f g
        have hc : (fun x => ((f + g : L1C) : ℝ → ℂ) x) =ᵐ[volume.restrict E]
            (fun x => (f : ℝ → ℂ) x + (g : ℝ → ℂ) x) := by
          filter_upwards [ae_restrict_of_ae hadd] with x hx
          simpa [Pi.add_apply] using hx
        rw [integral_congr_ae hc,
          integral_add (integrable_of_L1C f).integrableOn (integrable_of_L1C g).integrableOn]
      map_smul' := fun c f => by
        have hsm := Lp.coeFn_smul c f
        have hc : (fun x => ((c • f : L1C) : ℝ → ℂ) x) =ᵐ[volume.restrict E]
            (fun x => c * (f : ℝ → ℂ) x) := by
          filter_upwards [ae_restrict_of_ae hsm] with x hx
          simpa [Pi.smul_apply, smul_eq_mul] using hx
        rw [integral_congr_ae hc, integral_const_mul]
        rfl }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [norm_L1C_eq_integral]
      calc ‖∫ x in E, (f : ℝ → ℂ) x‖
          ≤ ∫ x in E, ‖(f : ℝ → ℂ) x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ :=
            setIntegral_le_integral (integrable_of_L1C f).norm (Eventually.of_forall fun _ => norm_nonneg _))

/-- Bochner integral representation of convolution in `L¹(ℝ, ℂ)`:
`convL1 f g = ∫ y, f y • translateL1 y g`. -/
private lemma convL1_eq_integral_translateL1 (f g : L1C) :
    convL1 f g = ∫ y : ℝ, (f : ℝ → ℂ) y • translateL1 y g := by
  have hint : Integrable (fun y : ℝ => (f : ℝ → ℂ) y • translateL1 y g) volume := by
    refine Integrable.mono' ((integrable_of_L1C f).norm.mul_const ‖g‖) ?_ ?_
    · exact (integrable_of_L1C f).aestronglyMeasurable.smul
        (continuous_translateL1 g).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [norm_smul, norm_translateL1]
  apply Lp.ext
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun E _ _ => (integrable_of_L1C _).integrableOn)
    (fun E _ _ => (integrable_of_L1C _).integrableOn) ?_
  intro E hE _
  have hclm := (setIntegralCLM E).integral_comp_comm hint
  change setIntegralCLM E (convL1 f g) = setIntegralCLM E (∫ y : ℝ, (f : ℝ → ℂ) y • translateL1 y g)
  rw [← hclm]
  simp only [setIntegralCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∫ x in E, (convL1 f g : ℝ → ℂ) x =
      ∫ x in E, ∫ y : ℝ, (f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y) :=
    setIntegral_congr_ae hE ((convL1_ae_eq f g).mono fun x hx _ => hx)
  rw [h1]
  have hprod : Integrable (fun p : ℝ × ℝ => (f : ℝ → ℂ) p.2 * (g : ℝ → ℂ) (p.1 - p.2))
      ((volume.restrict E).prod volume) := by
    have hfull := (integrable_of_L1C f).convolution_integrand mulL (integrable_of_L1C g)
    have hfull' : Integrable (fun p : ℝ × ℝ => (f : ℝ → ℂ) p.2 * (g : ℝ → ℂ) (p.1 - p.2))
        (volume.prod volume) := by
      simpa [mulL_apply] using hfull
    exact hfull'.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have htr : ∫ x in E, (((f : ℝ → ℂ) y • translateL1 y g : L1C) : ℝ → ℂ) x =
      (f : ℝ → ℂ) y * ∫ x in E, (g : ℝ → ℂ) (x - y) := by
    have hsm := Lp.coeFn_smul ((f : ℝ → ℂ) y) (translateL1 y g)
    have htae := translateL1_ae_eq y g
    have hc : (fun x => (((f : ℝ → ℂ) y • translateL1 y g : L1C) : ℝ → ℂ) x) =ᵐ[volume.restrict E]
        (fun x => (f : ℝ → ℂ) y * (g : ℝ → ℂ) (x - y)) := by
      filter_upwards [ae_restrict_of_ae hsm, ae_restrict_of_ae htae] with x hx1 hx2
      simpa [Pi.smul_apply, smul_eq_mul, hx2] using hx1
    rw [integral_congr_ae hc, integral_const_mul]
  rw [htr, integral_const_mul]

/-- Characterization of characters of `WienerAlg`: every character is `fourierInf`
or `fourierAt t` for some `t : ℝ`. -/
lemma character_eq_fourier (χ : WeakDual.characterSpace ℂ WienerAlg) :
    (∀ a : WienerAlg, χ a = fourierInf a) ∨
    ∃ t : ℝ, ∀ a : WienerAlg, χ a = fourierAt t a := by
  let χA : WienerAlg →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom χ
  let χL : WienerAlg →L[ℂ] ℂ := WeakDual.CharacterSpace.toCLM χ
  have hχA : ∀ a, χ a = χA a := fun _ => rfl
  have hχL : ∀ a, χ a = χL a := fun _ => rfl
  by_cases hzero : ∀ f : L1C, χA ⟨0, f⟩ = 0
  · left
    intro a
    rw [hχA]
    have ha : a = algebraMap ℂ WienerAlg a.scalar + ⟨0, a.func⟩ :=
      WienerAlg.ext (by simp [add_scalar, algebraMap_eq]) (by simp [add_func, algebraMap_eq])
    conv_lhs => rw [ha]
    rw [map_add, χA.commutes, hzero a.func, add_zero]
    rfl
  · right
    push Not at hzero
    obtain ⟨g₀, hg₀⟩ := hzero
    let g : L1C := (χA ⟨0, g₀⟩)⁻¹ • g₀
    have hg : χA ⟨0, g⟩ = 1 := by
      have hsm : (⟨0, g⟩ : WienerAlg) = (χA ⟨0, g₀⟩)⁻¹ • ⟨0, g₀⟩ :=
        WienerAlg.ext (by simp [smul_scalar]) rfl
      rw [hsm, map_smul, smul_eq_mul, inv_mul_cancel₀ hg₀]
    let φ : ℝ → ℂ := fun y => χA ⟨0, translateL1 y g⟩
    have hcont : Continuous φ :=
      χL.continuous.comp (embL1.continuous.comp (continuous_translateL1 g))
    have hφ0 : φ 0 = 1 := by simp [φ, translateL1_zero, hg]
    have hχ_tr : ∀ (y : ℝ) (f : L1C), χA ⟨0, translateL1 y f⟩ = χA ⟨0, f⟩ * φ y := by
      intro y f
      have hmul1 : (⟨0, translateL1 y f⟩ : WienerAlg) * ⟨0, g⟩ = ⟨0, convL1 (translateL1 y f) g⟩ :=
        WienerAlg.ext (by simp [mul_scalar]) (by simp [mul_func])
      have hmul2 : (⟨0, f⟩ : WienerAlg) * ⟨0, translateL1 y g⟩ = ⟨0, convL1 f (translateL1 y g)⟩ :=
        WienerAlg.ext (by simp [mul_scalar]) (by simp [mul_func])
      have heq : (⟨0, translateL1 y f⟩ : WienerAlg) * ⟨0, g⟩ = ⟨0, f⟩ * ⟨0, translateL1 y g⟩ := by
        rw [hmul1, hmul2, convL1_translateL1_left, convL1_translateL1_right]
      have hmap := congrArg χA heq
      rw [map_mul, map_mul, hg, mul_one] at hmap
      exact hmap
    have hφ_add : ∀ y z : ℝ, φ (y + z) = φ y * φ z := by
      intro y z
      simp only [φ]
      rw [translateL1_add, hχ_tr y (translateL1 z g), mul_comm]
    have hφ_bdd : ∃ M : ℝ, ∀ y : ℝ, ‖φ y‖ ≤ M := by
      refine ⟨‖χL‖ * ‖g‖, fun y => ?_⟩
      calc ‖χL ⟨0, translateL1 y g⟩‖
          ≤ ‖χL‖ * ‖(⟨0, translateL1 y g⟩ : WienerAlg)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖χL‖ * ‖g‖ := by simp [norm_def, norm_translateL1]
    obtain ⟨t, ht⟩ := continuous_bounded_char_eq_exp hcont hφ0 hφ_add hφ_bdd
    refine ⟨t, fun a => ?_⟩
    rw [hχA]
    have ha : a = algebraMap ℂ WienerAlg a.scalar + ⟨0, a.func⟩ :=
      WienerAlg.ext (by simp [add_scalar, algebraMap_eq]) (by simp [add_func, algebraMap_eq])
    have hlhs_split : χA a = a.scalar + χA ⟨0, a.func⟩ := by
      conv_lhs => rw [ha]
      rw [map_add, χA.commutes]
      rfl
    rw [hlhs_split]
    change a.scalar + χA ⟨0, a.func⟩ =
      a.scalar + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x
    congr 1
    have hmul : (⟨0, a.func⟩ : WienerAlg) * ⟨0, g⟩ = embL1 (convL1 a.func g) :=
      WienerAlg.ext (by simp [mul_scalar, embL1]) (by simp [mul_func, embL1])
    have hint : Integrable (fun y : ℝ => (a.func : ℝ → ℂ) y • translateL1 y g) volume := by
      refine Integrable.mono' ((integrable_of_L1C a.func).norm.mul_const ‖g‖) ?_ ?_
      · exact (integrable_of_L1C a.func).aestronglyMeasurable.smul
          (continuous_translateL1 g).aestronglyMeasurable
      · exact Eventually.of_forall fun y => by rw [norm_smul, norm_translateL1]
    have hcomp : (χL.comp embL1) (convL1 a.func g) =
        ∫ y : ℝ, (χL.comp embL1) ((a.func : ℝ → ℂ) y • translateL1 y g) := by
      rw [convL1_eq_integral_translateL1 a.func g, ContinuousLinearMap.integral_comp_comm _ hint]
    have hlhs : χA ⟨0, a.func⟩ = (χL.comp embL1) (convL1 a.func g) := by
      have := congrArg χA hmul
      rw [map_mul, hg, mul_one] at this
      exact this
    rw [hlhs, hcomp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, embL1,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change (a.func : ℝ → ℂ) y * φ y = Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (a.func : ℝ → ℂ) y
    rw [ht y, mul_comm]

/-- **Wiener's Lemma** for `ℂ · δ₀ ⊕ L¹(ℝ, ℂ)`: an element whose Fourier transform
never vanishes on `ℝ ∪ {∞}` is a unit in `WienerAlg`. -/
lemma wiener_isUnit {a : WienerAlg} (hinf : fourierInf a ≠ 0)
    (hfin : ∀ t : ℝ, fourierAt t a ≠ 0) : IsUnit a := by
  by_contra hnu
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
  rcases character_eq_fourier χ with h1 | ⟨t, ht⟩
  · exact hinf (by rw [← h1 a]; exact hχ)
  · exact hfin t (by rw [← ht a]; exact hχ)

lemma norm_fourierInf_le (a : WienerAlg) : ‖fourierInf a‖ ≤ ‖a‖ := by
  change ‖a.scalar‖ ≤ ‖a.scalar‖ + ‖a.func‖
  linarith [norm_nonneg a.func]

lemma norm_fourierAt_le (t : ℝ) (a : WienerAlg) : ‖fourierAt t a‖ ≤ ‖a‖ := by
  change ‖a.scalar + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x‖ ≤
    ‖a.scalar‖ + ‖a.func‖
  calc ‖a.scalar + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x‖
      ≤ ‖a.scalar‖ + ‖∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x‖ :=
        norm_add_le _ _
    _ ≤ ‖a.scalar‖ + ∫ x : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (a.func : ℝ → ℂ) x‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ = ‖a.scalar‖ + ‖a.func‖ := by
        congr 1
        rw [norm_L1C_eq_integral]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]

lemma continuous_fourierInf : Continuous (fourierInf : WienerAlg → ℂ) :=
  (LinearMap.mkContinuous (fourierInf.toLinearMap) 1 (fun a => by
    simpa using norm_fourierInf_le a)).continuous

lemma continuous_fourierAt (t : ℝ) : Continuous (fourierAt t : WienerAlg → ℂ) :=
  (LinearMap.mkContinuous ((fourierAt t).toLinearMap) 1 (fun a => by
    simpa using norm_fourierAt_le t a)).continuous

end WienerAlg

/-! ## Section 2: Matrix Banach Algebra `L1Mat R n` and Exponential Decay -/

/-- `n × n` matrices over a complex Banach algebra `R` equipped with the submultiplicative
entrywise `ℓ¹` norm `‖M‖ = ∑ i, ∑ j, ‖M i j‖`. -/
structure L1Mat (R : Type*) (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) R

namespace L1Mat

lemma ext {R : Type*} {n : ℕ} {A B : L1Mat R n} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; congr

section RingOnly

variable {R : Type*} [NormedRing R] {n : ℕ}

private def normM (A : L1Mat R n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖A.mat i j‖

private lemma normM_sub_comm (A B : L1Mat R n) :
    normM ⟨A.mat - B.mat⟩ = normM ⟨B.mat - A.mat⟩ := by
  simp only [normM, Matrix.sub_apply, norm_sub_rev]

private lemma normM_add_le (A B : L1Mat R n) :
    normM ⟨A.mat + B.mat⟩ ≤ normM A + normM B := by
  simp only [normM, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _

private lemma normM_mul_le (A B : L1Mat R n) :
    normM ⟨A.mat * B.mat⟩ ≤ normM A * normM B := by
  simp only [normM, Matrix.mul_apply]
  calc ∑ i : Fin n, ∑ k : Fin n, ‖∑ j : Fin n, A.mat i j * B.mat j k‖
      ≤ ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ‖A.mat i j‖ * ‖B.mat j k‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        calc ‖∑ j : Fin n, A.mat i j * B.mat j k‖
            ≤ ∑ j : Fin n, ‖A.mat i j * B.mat j k‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin n, ‖A.mat i j‖ * ‖B.mat j k‖ :=
              Finset.sum_le_sum fun j _ => norm_mul_le _ _
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖A.mat i j‖ * ‖B.mat j k‖ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin n, ‖A.mat i j‖) * (∑ k : Fin n, ‖B.mat j k‖) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : Fin n, (∑ i : Fin n, ‖A.mat i j‖) * (∑ j' : Fin n, ∑ k : Fin n, ‖B.mat j' k‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        exact Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖A.mat i j‖) * (∑ j' : Fin n, ∑ k : Fin n, ‖B.mat j' k‖) := by
        rw [← Finset.sum_mul, Finset.sum_comm]

instance : NormedRing (L1Mat R n) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add A B := ⟨A.mat + B.mat⟩
  neg A := ⟨-A.mat⟩
  sub A B := ⟨A.mat - B.mat⟩
  mul A B := ⟨A.mat * B.mat⟩
  norm := normM
  dist A B := normM ⟨A.mat - B.mat⟩
  add_assoc A B C := L1Mat.ext (add_assoc _ _ _)
  zero_add A := L1Mat.ext (zero_add _)
  add_zero A := L1Mat.ext (add_zero _)
  nsmul k A := ⟨k • A.mat⟩
  nsmul_zero A := L1Mat.ext (by change (0 : ℕ) • A.mat = 0; simp)
  nsmul_succ k A := L1Mat.ext (by change (k + 1) • A.mat = k • A.mat + A.mat; rw [succ_nsmul])
  sub_eq_add_neg A B := L1Mat.ext (sub_eq_add_neg _ _)
  zsmul k A := ⟨k • A.mat⟩
  zsmul_zero' A := L1Mat.ext (by change (0 : ℤ) • A.mat = 0; simp)
  zsmul_succ' k A := L1Mat.ext (by
    change ((k + 1 : ℕ) : ℤ) • A.mat = (k : ℤ) • A.mat + A.mat
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' k A := L1Mat.ext (by
    change Int.negSucc k • A.mat = -(((k + 1 : ℕ) : ℤ) • A.mat)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel A := L1Mat.ext (neg_add_cancel _)
  add_comm A B := L1Mat.ext (add_comm _ _)
  left_distrib A B C := L1Mat.ext (Matrix.mul_add _ _ _)
  right_distrib A B C := L1Mat.ext (Matrix.add_mul _ _ _)
  zero_mul A := L1Mat.ext (Matrix.zero_mul _)
  mul_zero A := L1Mat.ext (Matrix.mul_zero _)
  mul_assoc A B C := L1Mat.ext (Matrix.mul_assoc _ _ _)
  one_mul A := L1Mat.ext (Matrix.one_mul _)
  mul_one A := L1Mat.ext (Matrix.mul_one _)
  dist_self A := by
    change ∑ i : Fin n, ∑ j : Fin n, ‖A.mat i j - A.mat i j‖ = 0
    simp only [sub_self, norm_zero, Finset.sum_const_zero]
  dist_comm A B := normM_sub_comm A B
  dist_triangle A B C := by
    have h : A.mat - C.mat = (A.mat - B.mat) + (B.mat - C.mat) := by abel
    change normM ⟨A.mat - C.mat⟩ ≤ normM ⟨A.mat - B.mat⟩ + normM ⟨B.mat - C.mat⟩
    rw [h]
    exact normM_add_le ⟨A.mat - B.mat⟩ ⟨B.mat - C.mat⟩
  eq_of_dist_eq_zero {A B} h := by
    apply L1Mat.ext
    ext i j
    have h0 : ‖(A.mat - B.mat) i j‖ = 0 := by
      have hle : ‖(A.mat - B.mat) i j‖ ≤ normM ⟨A.mat - B.mat⟩ := by
        calc ‖(A.mat - B.mat) i j‖
            ≤ ∑ j' : Fin n, ‖(A.mat - B.mat) i j'‖ :=
              Finset.single_le_sum (f := fun j' => ‖(A.mat - B.mat) i j'‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖(A.mat - B.mat) i' j'‖ :=
              Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, ‖(A.mat - B.mat) i' j'‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      exact le_antisymm (h ▸ hle) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  dist_eq A B := by
    change normM ⟨A.mat - B.mat⟩ = normM ⟨-A.mat + B.mat⟩
    simp only [normM, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← norm_neg]; congr 1; abel
  norm_mul_le A B := normM_mul_le A B

lemma norm_eq (A : L1Mat R n) : ‖A‖ = ∑ i : Fin n, ∑ j : Fin n, ‖A.mat i j‖ := rfl
lemma zero_mat : (0 : L1Mat R n).mat = 0 := rfl
lemma one_mat : (1 : L1Mat R n).mat = 1 := rfl
lemma add_mat (A B : L1Mat R n) : (A + B).mat = A.mat + B.mat := rfl
lemma sub_mat (A B : L1Mat R n) : (A - B).mat = A.mat - B.mat := rfl
lemma mul_mat (A B : L1Mat R n) : (A * B).mat = A.mat * B.mat := rfl

lemma pow_mat (A : L1Mat R n) (k : ℕ) : (A ^ k).mat = A.mat ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_mat, ih]

lemma norm_entry_le (A : L1Mat R n) (i j : Fin n) : ‖A.mat i j‖ ≤ ‖A‖ := by
  calc ‖A.mat i j‖
      ≤ ∑ j' : Fin n, ‖A.mat i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖A.mat i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖A.mat i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, ‖A.mat i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

instance [CompleteSpace R] : CompleteSpace (L1Mat R n) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hentry : ∀ i j : Fin n, CauchySeq (fun k => (u k).mat i j) := by
    intro i j
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun k hk l hl => ?_⟩
    have hkl : ‖u k - u l‖ < ε := by simpa [dist_eq_norm] using hN k hk l hl
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_entry_le (u k - u l) i j) hkl
  choose lim hlim using fun i j => cauchySeq_tendsto_of_complete (hentry i j)
  refine ⟨⟨Matrix.of lim⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hn : n = 0
  · refine ⟨0, fun k _ => ?_⟩
    subst hn
    have h0 : dist (u k) ⟨Matrix.of lim⟩ = 0 := by
      change ∑ i : Fin 0, ∑ j : Fin 0, ‖(u k).mat i j - lim i j‖ = 0; simp
    linarith
  · have hn_pos : (0 : ℝ) < (n * n : ℕ) := by positivity
    have hδ : ∀ i j : Fin n, ∃ N, ∀ k ≥ N, ‖(u k).mat i j - lim i j‖ < ε / (n * n : ℕ) := by
      intro i j
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim i j) (ε / (n * n : ℕ)) (div_pos hε hn_pos)
      exact ⟨N, fun k hk => by simpa [dist_eq_norm] using hN k hk⟩
    choose N hN using hδ
    let Nmax := Finset.univ.sup fun p : Fin n × Fin n => N p.1 p.2
    refine ⟨Nmax, fun k hk => ?_⟩
    change ∑ i : Fin n, ∑ j : Fin n, ‖(u k).mat i j - lim i j‖ < ε
    calc ∑ i : Fin n, ∑ j : Fin n, ‖(u k).mat i j - lim i j‖
        < ∑ _i : Fin n, ∑ _j : Fin n, (ε / (n * n : ℕ)) := by
          have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
            exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
          refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
          refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
          have hle : N i j ≤ Nmax :=
            Finset.le_sup (f := fun p : Fin n × Fin n => N p.1 p.2) (Finset.mem_univ (i, j))
          exact hN i j k (le_trans hle hk)
      _ = (n * n : ℕ) * (ε / (n * n : ℕ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hn_pos)

lemma isUnit_iff_isUnit_mat (A : L1Mat R n) : IsUnit A ↔ IsUnit A.mat := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u.val.mat, u.inv.mat, congrArg L1Mat.mat u.val_inv, congrArg L1Mat.mat u.inv_val⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨⟨u.val⟩, ⟨u.inv⟩, L1Mat.ext u.val_inv, L1Mat.ext u.inv_val⟩, ?_⟩
    exact L1Mat.ext hu

end RingOnly

section AlgInst

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {n : ℕ}

instance : NormedAlgebra ℂ (L1Mat R n) where
  smul c A := ⟨c • A.mat⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap ℂ (Matrix (Fin n) (Fin n) R) c⟩
      map_one' := L1Mat.ext (map_one _)
      map_mul' := fun a b => L1Mat.ext (map_mul _ a b)
      map_zero' := L1Mat.ext (map_zero _)
      map_add' := fun a b => L1Mat.ext (map_add _ a b) }
  commutes' c A := L1Mat.ext (Algebra.commutes c A.mat)
  smul_def' c A := L1Mat.ext (Algebra.smul_def c A.mat)
  norm_smul_le c A := by
    change ∑ i : Fin n, ∑ j : Fin n, ‖c • A.mat i j‖ ≤ ‖c‖ * ∑ i : Fin n, ∑ j : Fin n, ‖A.mat i j‖
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => norm_smul_le c (A.mat i j)

instance : NormedAlgebra ℚ (L1Mat R n) := NormedAlgebra.restrictScalars ℚ ℂ (L1Mat R n)
instance : NormedAlgebra ℝ (L1Mat R n) := NormedAlgebra.restrictScalars ℝ ℂ (L1Mat R n)

lemma smul_mat (c : ℂ) (A : L1Mat R n) : (c • A).mat = c • A.mat := rfl

lemma spectrum_eq_mat (A : L1Mat R n) : spectrum ℂ A = spectrum ℂ A.mat := by
  ext z
  change ¬ IsUnit (algebraMap ℂ (L1Mat R n) z - A) ↔ ¬ IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) R) z - A.mat)
  rw [isUnit_iff_isUnit_mat]
  rfl

/-- Applying an algebra homomorphism entrywise on `L1Mat`. -/
def mapAlg {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] (φ : R →ₐ[ℂ] S) :
    L1Mat R n →ₐ[ℂ] L1Mat S n where
  toFun A := ⟨A.mat.map φ⟩
  map_one' := L1Mat.ext (Matrix.map_one φ (map_zero φ) (map_one φ))
  map_mul' A B := L1Mat.ext (by
    ext i j
    simp [mul_mat, Matrix.mul_apply, map_sum, map_mul])
  map_zero' := L1Mat.ext (Matrix.map_zero φ (map_zero φ))
  map_add' A B := L1Mat.ext (by ext i j; simp [add_mat, map_add])
  commutes' c := L1Mat.ext (by
    ext i j
    change φ ((algebraMap ℂ (Matrix (Fin n) (Fin n) R) c) i j) =
      (algebraMap ℂ (Matrix (Fin n) (Fin n) S) c) i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [map_smul, map_one, map_zero])

lemma continuous_mapAlg {S : Type*} [NormedRing S] [NormedAlgebra ℂ S]
    (φ : R →ₐ[ℂ] S) (C : ℝ) (hC : ∀ r : R, ‖φ r‖ ≤ C * ‖r‖) :
    Continuous (mapAlg (n := n) φ) :=
  (LinearMap.mkContinuous (mapAlg (n := n) φ).toLinearMap (max C 0) fun A => by
    rw [norm_eq, norm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ =>
      le_trans (hC (A.mat i j)) (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))).continuous

private lemma expSeries_hasSum_complex {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {n : ℕ} (A : L1Mat R n) :
    HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (A ^ k)) (NormedSpace.exp A) :=
  NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A

lemma mapAlg_exp {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace R] [CompleteSpace S]
    (φ : R →ₐ[ℂ] S) (hcont : Continuous (mapAlg (n := n) φ)) (A : L1Mat R n) :
    mapAlg φ (NormedSpace.exp A) = NormedSpace.exp (mapAlg φ A) := by
  have h1 := expSeries_hasSum_complex A
  have h2 := expSeries_hasSum_complex (mapAlg φ A)
  have h1' : HasSum (fun k : ℕ => mapAlg φ ((k.factorial : ℂ)⁻¹ • (A ^ k)))
      (mapAlg φ (NormedSpace.exp A)) :=
    h1.map (mapAlg φ).toAddMonoidHom hcont
  have h1'' : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((mapAlg φ A) ^ k))
      (mapAlg φ (NormedSpace.exp A)) := by
    simpa [map_smul, map_pow] using h1'
  exact h1''.unique h2

private lemma norm_exp_le_const_mul_real_exp [CompleteSpace R] (A : L1Mat R n) :
    ‖NormedSpace.exp A‖ ≤ max ‖(1 : L1Mat R n)‖ 1 * Real.exp ‖A‖ := by
  let K : ℝ := max ‖(1 : L1Mat R n)‖ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have h1 := expSeries_hasSum_complex A
  have h2 : HasSum (fun k : ℕ => K * (‖A‖ ^ k / (k.factorial : ℝ))) (K * Real.exp ‖A‖) := by
    rw [Real.exp_eq_exp_ℝ]
    have hr := NormedSpace.expSeries_div_hasSum_exp ‖A‖
    refine (hr.mul_left K).congr_fun fun k => ?_
    simp [div_eq_inv_mul, mul_comm]
  have hle : ∀ k : ℕ, ‖(k.factorial : ℂ)⁻¹ • (A ^ k)‖ ≤ K * (‖A‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    calc ‖(k.factorial : ℂ)⁻¹ • (A ^ k)‖
        ≤ ‖(k.factorial : ℂ)⁻¹‖ * ‖A ^ k‖ := norm_smul_le _ _
      _ = (k.factorial : ℝ)⁻¹ * ‖A ^ k‖ := by rw [norm_inv, Complex.norm_natCast]
      _ ≤ (k.factorial : ℝ)⁻¹ * (K * ‖A‖ ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (le_of_lt hfac))
          by_cases hk : k = 0
          · subst hk; simp [K]
          · calc ‖A ^ k‖ ≤ ‖A‖ ^ k := norm_pow_le' A (Nat.pos_of_ne_zero hk)
              _ = 1 * ‖A‖ ^ k := (one_mul _).symm
              _ ≤ K * ‖A‖ ^ k := mul_le_mul_of_nonneg_right hK1 (pow_nonneg (norm_nonneg _) _)
      _ = K * (‖A‖ ^ k / (k.factorial : ℝ)) := by ring
  exact le_of_tendsto_of_tendsto h1.norm h2 (Eventually.of_forall fun s =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hle k))

end AlgInst

/-- Spectral mapping bound for finite complex matrices: if every eigenvalue of `B` has
real part `≤ -ε`, then every eigenvalue of `exp B` has norm `≤ exp (-ε)`. -/
lemma norm_le_exp_of_mem_spectrum_exp {n : ℕ} {B : L1Mat ℂ n} {ε : ℝ}
    (hspec : ∀ z ∈ spectrum ℂ B.mat, z.re ≤ -ε)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (NormedSpace.exp B)) :
    ‖μ‖ ≤ Real.exp (-ε) := by
  by_cases hμ0 : μ = 0
  · rw [hμ0, norm_zero]; exact le_of_lt (Real.exp_pos _)
  rw [spectrum_eq_mat] at hμ
  have hdet0 : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (NormedSpace.exp B).mat).det = 0 := by
    by_contra hne
    exact hμ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  let Lexp : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (NormedSpace.exp B).mat
  let LB : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' B.mat
  let V : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Lexp - μ • LinearMap.id)
  have hwV : w ∈ V := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    have hsub : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (NormedSpace.exp B).mat).mulVec w =
        μ • w - (NormedSpace.exp B).mat.mulVec w := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsub, sub_eq_zero] at hw
    exact hw.symm
  have hV_nontriv : Nontrivial V := ⟨⟨⟨w, hwV⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  have hcomm : B * NormedSpace.exp B = NormedSpace.exp B * B :=
    (Commute.refl B).exp_right
  have hLB_mem : ∀ v ∈ V, LB v ∈ V := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv ⊢
    change (NormedSpace.exp B).mat.mulVec v = μ • v at hv
    change (NormedSpace.exp B).mat.mulVec (B.mat.mulVec v) = μ • (B.mat.mulVec v)
    rw [Matrix.mulVec_mulVec, ← mul_mat, ← hcomm, mul_mat, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  let fB : Module.End ℂ V := LB.restrict hLB_mem
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue fB
  obtain ⟨v, hv_eig⟩ := hz.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv_eig.right
  have hv_val_ne : (v : Fin n → ℂ) ≠ 0 := fun h => hv_ne (Subtype.ext h)
  have hBv : B.mat.mulVec (v : Fin n → ℂ) = z • (v : Fin n → ℂ) :=
    congrArg Subtype.val hv_eig.apply_eq_smul
  have hz_mem : z ∈ spectrum ℂ B.mat := by
    intro hu
    have hdet_ne : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - B.mat).det ≠ 0 :=
      (isUnit_iff_ne_zero).1 ((Matrix.isUnit_iff_isUnit_det _).1 hu)
    have hzero : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - B.mat).mulVec (v : Fin n → ℂ) = 0 := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        hBv, sub_self]
    exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v.1, hv_val_ne, hzero⟩)
  have hpow : ∀ k : ℕ, (B ^ k).mat.mulVec (v : Fin n → ℂ) = (z ^ k) • (v : Fin n → ℂ) := by
    intro k
    induction k with
    | zero => simp [one_mat]
    | succ k ih =>
      rw [pow_succ, mul_mat, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, ih, smul_smul, mul_comm, pow_succ]
  have hExp_v : (NormedSpace.exp B).mat.mulVec (v : Fin n → ℂ) = (Complex.exp z) • (v : Fin n → ℂ) := by
    let evCLM : L1Mat ℂ n →L[ℂ] (Fin n → ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun M => M.mat.mulVec (v : Fin n → ℂ)
          map_add' := fun M₁ M₂ => Matrix.add_mulVec _ _ _
          map_smul' := fun c M => Matrix.smul_mulVec c M.mat _ }
        ‖(v : Fin n → ℂ)‖
        (fun M => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          intro i
          simp only [Matrix.mulVec, dotProduct]
          calc ‖∑ j : Fin n, M.mat i j * (v : Fin n → ℂ) j‖
              ≤ ∑ j : Fin n, ‖M.mat i j * (v : Fin n → ℂ) j‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖M.mat i j‖ * ‖(v : Fin n → ℂ) j‖ := by simp_rw [norm_mul]
            _ ≤ ∑ j : Fin n, ‖M.mat i j‖ * ‖(v : Fin n → ℂ)‖ :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (norm_le_pi_norm (v : Fin n → ℂ) j) (norm_nonneg _)
            _ = (∑ j : Fin n, ‖M.mat i j‖) * ‖(v : Fin n → ℂ)‖ := (Finset.sum_mul _ _ _).symm
            _ ≤ ‖M‖ * ‖(v : Fin n → ℂ)‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact Finset.single_le_sum (f := fun i' => ∑ j : Fin n, ‖M.mat i' j‖)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
            _ = ‖(v : Fin n → ℂ)‖ * ‖M‖ := mul_comm _ _)
    have hsum1 := expSeries_hasSum_complex B
    have hsum2 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • (v : Fin n → ℂ))
        ((NormedSpace.exp B).mat.mulVec (v : Fin n → ℂ)) := by
      have hm := hsum1.map evCLM.toAddMonoidHom evCLM.continuous
      refine hm.congr_fun fun k => ?_
      change ((k.factorial : ℂ)⁻¹ * z ^ k) • (v : Fin n → ℂ) = evCLM ((k.factorial : ℂ)⁻¹ • (B ^ k))
      rw [map_smul]
      change ((k.factorial : ℂ)⁻¹ * z ^ k) • (v : Fin n → ℂ) =
        (k.factorial : ℂ)⁻¹ • ((B ^ k).mat.mulVec (v : Fin n → ℂ))
      rw [hpow k, smul_smul]
    have hsum3 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * z ^ k) • (v : Fin n → ℂ))
        ((Complex.exp z) • (v : Fin n → ℂ)) := by
      have hz_sum : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * z ^ k) (Complex.exp z) := by
        rw [Complex.exp_eq_exp_ℂ]
        have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
        simpa [smul_eq_mul] using h
      exact hz_sum.smul_const (v : Fin n → ℂ)
    exact hsum2.unique hsum3
  have hμv : (NormedSpace.exp B).mat.mulVec (v : Fin n → ℂ) = μ • (v : Fin n → ℂ) := by
    have hv_ker := v.property
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv_ker
    exact hv_ker
  have hμ_eq : μ = Complex.exp z := by
    have hsm : (μ - Complex.exp z) • (v : Fin n → ℂ) = 0 := by
      rw [sub_smul, ← hμv, ← hExp_v, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hv_val_ne)
  rw [hμ_eq, Complex.norm_exp]
  exact Real.exp_le_exp.2 (hspec z hz_mem)

/-- Exponential decay of `‖exp (τ • T)‖` in `L1Mat WienerAlg n` whenever the spectra of
`fourierInf(T)` and `fourierAt t (T)` all have real part `≤ -ε < 0`. -/
lemma tendsto_norm_exp_zero {n : ℕ} (T : L1Mat WienerAlg n) {ε : ℝ} (hε : 0 < ε)
    (hinf : ∀ z ∈ spectrum ℂ (mapAlg WienerAlg.fourierInf T).mat, z.re ≤ -ε)
    (hfin : ∀ t : ℝ, ∀ z ∈ spectrum ℂ (mapAlg (WienerAlg.fourierAt t) T).mat, z.re ≤ -ε) :
    Tendsto (fun τ : ℝ => ‖NormedSpace.exp ((τ : ℂ) • T)‖) atTop (𝓝 0) := by
  let E : L1Mat WienerAlg n := NormedSpace.exp T
  have hspecE : ∀ μ ∈ spectrum ℂ E, ‖μ‖ ≤ Real.exp (-ε) := by
    intro μ hμ
    have hnu : ¬ IsUnit (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat := by
      rwa [← isUnit_iff_isUnit_mat]
    have hdet_nu : ¬ IsUnit (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.det := by
      rwa [← Matrix.isUnit_iff_isUnit_det]
    by_cases h1 : WienerAlg.fourierInf (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.det = 0
    · have hμ_inf : μ ∈ spectrum ℂ (NormedSpace.exp (mapAlg WienerAlg.fourierInf T)) := by
        have hmap : mapAlg WienerAlg.fourierInf E = NormedSpace.exp (mapAlg WienerAlg.fourierInf T) :=
          mapAlg_exp WienerAlg.fourierInf
            (continuous_mapAlg _ 1 (fun a => by simpa using WienerAlg.norm_fourierInf_le a)) T
        rw [← hmap, spectrum_eq_mat]
        intro hu
        have hdet_u := (Matrix.isUnit_iff_isUnit_det _).1 hu
        have hdet_eq : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (mapAlg WienerAlg.fourierInf E).mat).det =
            WienerAlg.fourierInf (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.det := by
          have hm : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (mapAlg WienerAlg.fourierInf E).mat) =
              (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.map WienerAlg.fourierInf.toRingHom := by
            have hsub := congrArg L1Mat.mat (map_sub (mapAlg (n := n) WienerAlg.fourierInf) (algebraMap ℂ _ μ) E)
            rw [AlgHom.commutes] at hsub
            exact hsub.symm
          rw [hm]
          exact (RingHom.map_det WienerAlg.fourierInf.toRingHom _).symm
        rw [hdet_eq, h1] at hdet_u
        exact not_isUnit_zero hdet_u
      exact norm_le_exp_of_mem_spectrum_exp hinf hμ_inf
    · have hex : ∃ t : ℝ, WienerAlg.fourierAt t (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.det = 0 := by
        by_contra hall; push Not at hall
        exact hdet_nu (WienerAlg.wiener_isUnit h1 hall)
      obtain ⟨t, ht⟩ := hex
      have hμ_fin : μ ∈ spectrum ℂ (NormedSpace.exp (mapAlg (WienerAlg.fourierAt t) T)) := by
        have hmap : mapAlg (WienerAlg.fourierAt t) E = NormedSpace.exp (mapAlg (WienerAlg.fourierAt t) T) :=
          mapAlg_exp (WienerAlg.fourierAt t)
            (continuous_mapAlg _ 1 (fun a => by simpa using WienerAlg.norm_fourierAt_le t a)) T
        rw [← hmap, spectrum_eq_mat]
        intro hu
        have hdet_u := (Matrix.isUnit_iff_isUnit_det _).1 hu
        have hdet_eq : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (mapAlg (WienerAlg.fourierAt t) E).mat).det =
            WienerAlg.fourierAt t (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.det := by
          have hm : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (mapAlg (WienerAlg.fourierAt t) E).mat) =
              (algebraMap ℂ (L1Mat WienerAlg n) μ - E).mat.map (WienerAlg.fourierAt t).toRingHom := by
            have hsub := congrArg L1Mat.mat (map_sub (mapAlg (n := n) (WienerAlg.fourierAt t)) (algebraMap ℂ _ μ) E)
            rw [AlgHom.commutes] at hsub
            exact hsub.symm
          rw [hm]
          exact (RingHom.map_det (WienerAlg.fourierAt t).toRingHom _).symm
        rw [hdet_eq, ht] at hdet_u
        exact not_isUnit_zero hdet_u
      exact norm_le_exp_of_mem_spectrum_exp (hfin t) hμ_fin
  have hsr : spectralRadius ℂ E ≤ ENNReal.ofReal (Real.exp (-ε)) := by
    unfold spectralRadius
    refine iSup₂_le fun μ hμ => ?_
    have hcoe : (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [hcoe]
    exact ENNReal.ofReal_le_ofReal (hspecE μ hμ)
  let r : ℝ := Real.exp (-ε / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hexp_lt : ENNReal.ofReal (Real.exp (-ε)) < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (Real.exp_lt_exp.2 (by linarith))
  have hlimsup : Filter.limsup (fun k : ℕ => (‖E ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ))) atTop <
      ENNReal.ofReal r :=
    lt_of_le_of_lt ((spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius E).trans hsr) hexp_lt
  have hev : ∀ᶠ k : ℕ in atTop, (‖E ^ k‖₊ : ENNReal) ^ (1 / (k : ℝ)) < ENNReal.ofReal r :=
    eventually_lt_of_limsup_lt hlimsup
  have hpow_le : ∀ᶠ k : ℕ in atTop, ‖E ^ k‖ ≤ r ^ k := by
    filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk0
    have hlt : ‖E ^ k‖ ^ (1 / (k : ℝ)) < r := by
      have h1 : ENNReal.ofReal (‖E ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
        have hcoe : ENNReal.ofReal ‖E ^ k‖ = (‖E ^ k‖₊ : ENNReal) := by
          rw [← ENNReal.ofReal_coe_nnreal]; rfl
        rw [hcoe]
        exact hk
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).1 h1
    have hle : (‖E ^ k‖ ^ (1 / (k : ℝ))) ^ (k : ℝ) ≤ r ^ (k : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (le_of_lt hlt) (le_of_lt hk_pos)
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one,
      Real.rpow_natCast] at hle
    exact hle
  have hEk_zero : Tendsto (fun k : ℕ => ‖E ^ k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hpow_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt_one)
  let K : ℝ := max ‖(1 : L1Mat WienerAlg n)‖ 1
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one (le_max_right _ _)
  have hbound : ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp ((τ : ℂ) • T)‖ ≤
      ‖E ^ ⌊τ⌋₊‖ * (K * Real.exp ‖T‖) := by
    intro τ hτ
    let k : ℕ := ⌊τ⌋₊
    let s : ℝ := τ - (k : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.2 (Nat.floor_le hτ)
    have hs1 : s ≤ 1 := le_of_lt (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one τ))
    have hsplit : (τ : ℂ) • T = (k : ℂ) • T + (s : ℂ) • T := by
      rw [← add_smul]; congr 1; simp only [s]; push_cast; ring
    have hcomm : Commute ((k : ℂ) • T) ((s : ℂ) • T) :=
      (Commute.refl T).smul_left (k : ℂ) |>.smul_right (s : ℂ)
    have hexp_split : NormedSpace.exp ((τ : ℂ) • T) =
        E ^ k * NormedSpace.exp ((s : ℂ) • T) := by
      rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
      congr 1
      have hnk : (k : ℂ) • T = k • T := by
        rw [← Nat.cast_smul_eq_nsmul ℂ k T]
      rw [hnk, NormedSpace.exp_nsmul]
    rw [hexp_split]
    calc ‖E ^ k * NormedSpace.exp ((s : ℂ) • T)‖
        ≤ ‖E ^ k‖ * ‖NormedSpace.exp ((s : ℂ) • T)‖ := norm_mul_le _ _
      _ ≤ ‖E ^ k‖ * (K * Real.exp ‖(s : ℂ) • T‖) := by
          gcongr; exact norm_exp_le_const_mul_real_exp _
      _ ≤ ‖E ^ k‖ * (K * Real.exp ‖T‖) := by
          gcongr
          calc ‖(s : ℂ) • T‖ ≤ ‖(s : ℂ)‖ * ‖T‖ := norm_smul_le _ _
            _ = s * ‖T‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
            _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
            _ = ‖T‖ := one_mul _
  have htend_floor : Tendsto (fun τ : ℝ => ⌊τ⌋₊) atTop atTop :=
    tendsto_atTop_atTop.2 fun N => ⟨(N : ℝ), fun x hx => Nat.le_floor hx⟩
  have hfloor : Tendsto (fun τ : ℝ => ‖E ^ ⌊τ⌋₊‖ * (K * Real.exp ‖T‖)) atTop (𝓝 0) := by
    have hc := (hEk_zero.comp htend_floor).mul_const (K * Real.exp ‖T‖)
    simpa using hc
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun τ hτ => hbound τ hτ) hfloor

end L1Mat

/-! ## Section 3: Action on `Fin n → L1C`, Baire–Grönwall Boundedness, and Uniqueness -/

abbrev L1Vec (n : ℕ) := Fin n → L1C

/-- Action of a single `WienerAlg` element on `L1C`: `(c δ₀ + f) · g = c • g + f ⋆ g`. -/
def actScalar (a : WienerAlg) (g : L1C) : L1C :=
  a.scalar • g + convL1 a.func g

private lemma actScalar_one (g : L1C) : actScalar 1 g = g := by
  simp [actScalar, WienerAlg.one_scalar, WienerAlg.one_func, convL1_zero_left]

private lemma actScalar_zero (g : L1C) : actScalar 0 g = 0 := by
  simp [actScalar, WienerAlg.zero_scalar, WienerAlg.zero_func, convL1_zero_left]

private lemma actScalar_add_left (a b : WienerAlg) (g : L1C) :
    actScalar (a + b) g = actScalar a g + actScalar b g := by
  simp only [actScalar, WienerAlg.add_scalar, WienerAlg.add_func, add_smul, convL1_add_left]
  abel

private lemma actScalar_add_right (a : WienerAlg) (g₁ g₂ : L1C) :
    actScalar a (g₁ + g₂) = actScalar a g₁ + actScalar a g₂ := by
  simp only [actScalar, smul_add, convL1_add_right]
  abel

private lemma actScalar_smul_left (c : ℂ) (a : WienerAlg) (g : L1C) :
    actScalar (c • a) g = c • actScalar a g := by
  simp only [actScalar, WienerAlg.smul_scalar, WienerAlg.smul_func, smul_add, smul_smul, convL1_smul_left]

private lemma actScalar_smul_right (c : ℂ) (a : WienerAlg) (g : L1C) :
    actScalar a (c • g) = c • actScalar a g := by
  simp only [actScalar, smul_add, smul_smul, convL1_smul_right, mul_comm]

private lemma actScalar_mul (a b : WienerAlg) (g : L1C) :
    actScalar (a * b) g = actScalar a (actScalar b g) := by
  simp only [actScalar, WienerAlg.mul_scalar, WienerAlg.mul_func, smul_add, smul_smul,
    convL1_add_left, convL1_add_right, convL1_smul_left, convL1_smul_right, convL1_assoc]
  abel

private lemma norm_actScalar_le (a : WienerAlg) (g : L1C) : ‖actScalar a g‖ ≤ ‖a‖ * ‖g‖ := by
  calc ‖actScalar a g‖ = ‖a.scalar • g + convL1 a.func g‖ := rfl
    _ ≤ ‖a.scalar • g‖ + ‖convL1 a.func g‖ := norm_add_le _ _
    _ ≤ ‖a.scalar‖ * ‖g‖ + ‖a.func‖ * ‖g‖ := by
        rw [norm_smul]; gcongr; exact norm_convL1_le a.func g
    _ = ‖a‖ * ‖g‖ := by rw [← add_mul]; rfl

/-- Action of `L1Mat WienerAlg n` on `L1Vec n`. -/
def actL1 {n : ℕ} (M : L1Mat WienerAlg n) (v : L1Vec n) : L1Vec n :=
  fun i => ∑ j : Fin n, actScalar (M.mat i j) (v j)

private lemma actL1_one {n : ℕ} (v : L1Vec n) : actL1 1 v = v := by
  funext i
  simp only [actL1, L1Mat.one_mat, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp [actScalar_one]
  · intro j _ hj; simp [hj.symm, actScalar_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma actL1_add_left {n : ℕ} (M N : L1Mat WienerAlg n) (v : L1Vec n) :
    actL1 (M + N) v = actL1 M v + actL1 N v := by
  funext i
  simp only [actL1, L1Mat.add_mat, Matrix.add_apply, Pi.add_apply, actScalar_add_left,
    Finset.sum_add_distrib]

private lemma actL1_add_right {n : ℕ} (M : L1Mat WienerAlg n) (v w : L1Vec n) :
    actL1 M (v + w) = actL1 M v + actL1 M w := by
  funext i
  simp only [actL1, Pi.add_apply, actScalar_add_right, Finset.sum_add_distrib]

private lemma actL1_smul_left {n : ℕ} (c : ℂ) (M : L1Mat WienerAlg n) (v : L1Vec n) :
    actL1 (c • M) v = c • actL1 M v := by
  funext i
  simp only [actL1, L1Mat.smul_mat, Matrix.smul_apply, Pi.smul_apply, actScalar_smul_left,
    Finset.smul_sum]

private lemma actL1_smul_right {n : ℕ} (c : ℂ) (M : L1Mat WienerAlg n) (v : L1Vec n) :
    actL1 M (c • v) = c • actL1 M v := by
  funext i
  simp only [actL1, Pi.smul_apply, actScalar_smul_right, Finset.smul_sum]

private lemma actL1_mul {n : ℕ} (M N : L1Mat WienerAlg n) (v : L1Vec n) :
    actL1 (M * N) v = actL1 M (actL1 N v) := by
  funext i
  simp only [actL1, L1Mat.mul_mat, Matrix.mul_apply]
  have h1 : ∀ k : Fin n, actScalar (∑ j : Fin n, M.mat i j * N.mat j k) (v k) =
      ∑ j : Fin n, actScalar (M.mat i j) (actScalar (N.mat j k) (v k)) := by
    intro k
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [actScalar_zero]
    | cons a s ha ih =>
      rw [Finset.sum_cons, actScalar_add_left, Finset.sum_cons, actScalar_mul, ih]
  have h2 : ∀ j : Fin n, actScalar (M.mat i j) (∑ k : Fin n, actScalar (N.mat j k) (v k)) =
      ∑ k : Fin n, actScalar (M.mat i j) (actScalar (N.mat j k) (v k)) := by
    intro j
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [actScalar, convL1_zero_right]
    | cons a s ha ih =>
      rw [Finset.sum_cons, actScalar_add_right, Finset.sum_cons, ih]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma norm_actL1_le {n : ℕ} (M : L1Mat WienerAlg n) (v : L1Vec n) :
    ‖actL1 M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  simp only [actL1]
  calc ‖∑ j : Fin n, actScalar (M.mat i j) (v j)‖
      ≤ ∑ j : Fin n, ‖actScalar (M.mat i j) (v j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ‖M.mat i j‖ * ‖v j‖ :=
        Finset.sum_le_sum fun j _ => norm_actScalar_le _ _
    _ ≤ ∑ j : Fin n, ‖M.mat i j‖ * ‖v‖ :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j : Fin n, ‖M.mat i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖M‖ * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i' => ∑ j : Fin n, ‖M.mat i' j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- `actL1` packaged as an `ℝ`-bilinear continuous linear map `L1Mat WienerAlg n →L[ℝ] L1Vec n →L[ℝ] L1Vec n`. -/
def actL1Op {n : ℕ} (M : L1Mat WienerAlg n) : L1Vec n →L[ℝ] L1Vec n :=
  LinearMap.mkContinuous
    { toFun := actL1 M
      map_add' := actL1_add_right M
      map_smul' := fun r v => by
        change actL1 M ((r : ℂ) • v) = (r : ℂ) • actL1 M v
        exact actL1_smul_right (r : ℂ) M v }
    ‖M‖
    (norm_actL1_le M)

def actL1Bilin {n : ℕ} : L1Mat WienerAlg n →L[ℝ] (L1Vec n →L[ℝ] L1Vec n) :=
  LinearMap.mkContinuous
    { toFun := actL1Op
      map_add' := fun M N => ContinuousLinearMap.ext fun v => actL1_add_left M N v
      map_smul' := fun r M => ContinuousLinearMap.ext fun v => by
        change actL1 ((r : ℂ) • M) v = (r : ℂ) • actL1 M v
        exact actL1_smul_left (r : ℂ) M v }
    1
    (fun M => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (norm_actL1_le M))

/-! ### Elementary Picard–Grönwall inequalities (forwards and backwards) -/

/-- Forward Grönwall inequality for a bounded non-negative function satisfying an integral inequality. -/
private lemma gronwall_forward {a b C B : ℝ} (_hab : a ≤ b) (hC : 0 ≤ C) (_hB : 0 ≤ B)
    {I : ℝ → ℝ} (_hI_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ I t)
    (hI_bdd : ∀ t ∈ Set.Icc a b, I t ≤ B)
    (hI_int : IntervalIntegrable I volume a b)
    (hineq : ∀ t ∈ Set.Icc a b, I t ≤ I a + C * ∫ s in a..t, I s) :
    ∀ t ∈ Set.Icc a b, I t ≤ I a * Real.exp (C * (t - a)) := by
  have hiter : ∀ (k : ℕ), ∀ t ∈ Set.Icc a b,
      I t ≤ I a * (∑ j ∈ Finset.range k, (C * (t - a)) ^ j / (j.factorial : ℝ)) +
        B * (C * (t - a)) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp [hI_bdd t ht]
    | succ k ih =>
      intro t ht
      have hat : a ≤ t := ht.1
      have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
      have hpoly_int : ∀ m : ℕ, ∫ s in a..t, (C * (s - a)) ^ m =
          C ^ m * ((t - a) ^ (m + 1) / (m + 1 : ℝ)) := by
        intro m
        have h1 : (fun s : ℝ => (C * (s - a)) ^ m) = fun s => C ^ m * (s - a) ^ m := by
          ext s; rw [mul_pow]
        rw [h1, intervalIntegral.integral_const_mul]
        congr 1
        have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ m) a (a := a) (b := t)
        simpa [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m)] using hcomp
      have hrhs_int : IntervalIntegrable (fun s : ℝ =>
          I a * (∑ j ∈ Finset.range k, (C * (s - a)) ^ j / (j.factorial : ℝ)) +
            B * (C * (s - a)) ^ k / (k.factorial : ℝ)) volume a t := by
        have hcont : Continuous (fun s : ℝ =>
            I a * (∑ j ∈ Finset.range k, (C * (s - a)) ^ j / (j.factorial : ℝ)) +
              B * (C * (s - a)) ^ k / (k.factorial : ℝ)) := by
          fun_prop
        exact hcont.intervalIntegrable a t
      have hmono := intervalIntegral.integral_mono_on hat
        (hI_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ht))))
        hrhs_int (fun s hs => ih s (hsub hs))
      have hint_eval : C * ∫ s in a..t,
          (I a * (∑ j ∈ Finset.range k, (C * (s - a)) ^ j / (j.factorial : ℝ)) +
            B * (C * (s - a)) ^ k / (k.factorial : ℝ)) =
          I a * (∑ j ∈ Finset.range k, (C * (t - a)) ^ (j + 1) / ((j + 1).factorial : ℝ)) +
            B * (C * (t - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hcont1 : Continuous (fun s : ℝ => I a * ∑ j ∈ Finset.range k, (C * (s - a)) ^ j / (j.factorial : ℝ)) := by
          fun_prop
        have hcont2 : Continuous (fun s : ℝ => B * (C * (s - a)) ^ k / (k.factorial : ℝ)) := by
          fun_prop
        rw [intervalIntegral.integral_add (hcont1.intervalIntegrable a t) (hcont2.intervalIntegrable a t),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop : Continuous _).intervalIntegrable a t)]
        have hterm : ∀ j : ℕ, C * ∫ s in a..t, (C * (s - a)) ^ j / (j.factorial : ℝ) =
            (C * (t - a)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          intro j
          rw [intervalIntegral.integral_div, hpoly_int j]
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
          field_simp
          push_cast
          ring
        have hlast : C * ∫ s in a..t, B * (C * (s - a)) ^ k / (k.factorial : ℝ) =
            B * (C * (t - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          have : (fun s : ℝ => B * (C * (s - a)) ^ k / (k.factorial : ℝ)) =
              fun s => B * ((C * (s - a)) ^ k / (k.factorial : ℝ)) := by ext s; ring
          rw [this, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm C B, mul_assoc, hterm k]
          ring
        rw [mul_add, hlast]
        congr 1
        rw [← mul_assoc, mul_comm C (I a), mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => hterm j
      have hsum_shift : 1 + ∑ j ∈ Finset.range k, (C * (t - a)) ^ (j + 1) / ((j + 1).factorial : ℝ) =
          ∑ j ∈ Finset.range (k + 1), (C * (t - a)) ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      calc I t ≤ I a + C * ∫ s in a..t, I s := hineq t ht
        _ ≤ I a + C * ∫ s in a..t,
              (I a * (∑ j ∈ Finset.range k, (C * (s - a)) ^ j / (j.factorial : ℝ)) +
                B * (C * (s - a)) ^ k / (k.factorial : ℝ)) := by
            gcongr
        _ = I a * (1 + ∑ j ∈ Finset.range k, (C * (t - a)) ^ (j + 1) / ((j + 1).factorial : ℝ)) +
              B * (C * (t - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [hint_eval]; ring
        _ = I a * (∑ j ∈ Finset.range (k + 1), (C * (t - a)) ^ j / (j.factorial : ℝ)) +
              B * (C * (t - a)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [hsum_shift]
  intro t ht
  have hsum_exp : HasSum (fun j : ℕ => (C * (t - a)) ^ j / (j.factorial : ℝ)) (Real.exp (C * (t - a))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (C * (t - a))
  have hrem_zero : Tendsto (fun k : ℕ => B * (C * (t - a)) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (C * (t - a)) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      have h0 := hsum_exp.summable.tendsto_cofinite_zero
      rwa [Nat.cofinite_eq_atTop] at h0
    have h2 := h1.const_mul B
    simpa [mul_div_assoc] using h2
  have htend_rhs : Tendsto (fun k : ℕ =>
      I a * (∑ j ∈ Finset.range k, (C * (t - a)) ^ j / (j.factorial : ℝ)) +
        B * (C * (t - a)) ^ k / (k.factorial : ℝ)) atTop (𝓝 (I a * Real.exp (C * (t - a)))) := by
    have h1 := (hsum_exp.tendsto_sum_nat.const_mul (I a)).add hrem_zero
    simpa [add_zero] using h1
  exact ge_of_tendsto htend_rhs (Eventually.of_forall fun k => hiter k t ht)

/-- Backward Grönwall inequality obtained from `gronwall_forward` by reversing the interval. -/
private lemma gronwall_backward {a b C B : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {I : ℝ → ℝ} (hI_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ I t)
    (hI_bdd : ∀ t ∈ Set.Icc a b, I t ≤ B)
    (hI_int : IntervalIntegrable I volume a b)
    (hineq : ∀ t ∈ Set.Icc a b, I t ≤ I b + C * ∫ s in t..b, I s) :
    ∀ t ∈ Set.Icc a b, I t ≤ I b * Real.exp (C * (b - t)) := by
  let J : ℝ → ℝ := fun u => I (b - u)
  have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
  have hJ_int : IntervalIntegrable J volume 0 (b - a) := by
    have hcomp := hI_int.symm.comp_sub_left b
    simpa [J, sub_self, sub_sub_cancel] using hcomp
  have hJ_ineq : ∀ u ∈ Set.Icc (0 : ℝ) (b - a), J u ≤ J 0 + C * ∫ r in (0 : ℝ)..u, J r := by
    intro u hu
    have hbu : b - u ∈ Set.Icc a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := hineq (b - u) hbu
    have hint_eq : ∫ r in (0 : ℝ)..u, I (b - r) = ∫ s in (b - u)..b, I s := by
      have h := intervalIntegral.integral_comp_sub_left I b (a := (0 : ℝ)) (b := u)
      simp only [sub_zero] at h
      exact h
    simpa [J, sub_zero, hint_eq] using h1
  have hres := gronwall_forward hba hC hB
    (fun u hu => hI_nonneg (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun u hu => hI_bdd (b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    hJ_int hJ_ineq
  intro t ht
  have hbt : b - t ∈ Set.Icc (0 : ℝ) (b - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [J, sub_zero, sub_sub_cancel] using hres (b - t) hbt

/-! ### Joint measurability, pointwise FTC, and Baire–Grönwall boundedness for ODE solutions -/

private lemma aestronglyMeasurable_fin_pi {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {f : α → Fin n → ℝ} (hf : ∀ i : Fin n, AEStronglyMeasurable (fun x => f x i) μ) :
    AEStronglyMeasurable f μ :=
  (aemeasurable_pi_iff.2 fun i => (hf i).aemeasurable).aestronglyMeasurable

/-- A function `q : ℝ → ℝ → Fin n → ℝ` continuous in the first variable on `[a, b]` and
measurable in the second variable for every fixed time in `[a, b]` is jointly
`AEStronglyMeasurable` on `(volume.restrict (Icc a b)).prod volume`. -/
private lemma caratheodory_aestronglyMeasurable {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (q : ℝ → ℝ → Fin n → ℝ)
    (hcont : ∀ x : ℝ, ContinuousOn (fun s => q s x) (Set.Icc a b))
    (hmeas : ∀ s ∈ Set.Icc a b, AEStronglyMeasurable (q s) volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => q p.1 p.2) ((volume.restrict (Set.Icc a b)).prod volume) := by
  by_cases heq : a = b
  · subst heq
    have hvol0 : volume (Set.Icc a a) = 0 := by simp
    have hprod0 : (volume.restrict (Set.Icc a a)).prod (volume : Measure ℝ) = 0 := by
      rw [Measure.restrict_eq_zero.2 hvol0, Measure.zero_prod]
    rw [hprod0]
    exact aestronglyMeasurable_zero_measure _
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hba_pos : 0 < b - a := sub_pos.2 hlt
    let N : ℕ → ℕ := fun m => 2 ^ m
    let grid : (m : ℕ) → ℕ → ℝ := fun m k => a + ((k : ℝ) / (N m : ℝ)) * (b - a)
    let step : (m : ℕ) → ℝ × ℝ → Fin n → ℝ := fun m p =>
      ∑ k ∈ Finset.range (N m),
        (if p.1 ∈ Set.Ico (grid m k) (grid m (k + 1)) then q (grid m k) p.2 else 0)
    have hgrid_mem : ∀ m k, k ≤ N m → grid m k ∈ Set.Icc a b := by
      intro m k hk
      have hNm_pos : (0 : ℝ) < (N m : ℝ) := by positivity
      have hk_le : (k : ℝ) / (N m : ℝ) ≤ 1 := (div_le_one hNm_pos).2 (Nat.cast_le.2 hk)
      have hk_nn : 0 ≤ (k : ℝ) / (N m : ℝ) := by positivity
      exact ⟨by nlinarith, by nlinarith⟩
    have hstep_meas : ∀ m : ℕ,
        AEStronglyMeasurable (step m) ((volume.restrict (Set.Icc a b)).prod volume) := by
      intro m
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range (N m)) fun k hk => ?_
      have hk_lt : k < N m := Finset.mem_range.1 hk
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ico (grid m k) (grid m (k + 1))} :=
        measurableSet_Ico.preimage measurable_fst
      have hq_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => q (grid m k) p.2)
          ((volume.restrict (Set.Icc a b)).prod volume) :=
        (hmeas (grid m k) (hgrid_mem m k (le_of_lt hk_lt))).comp_snd
      have heq_ind : (fun p : ℝ × ℝ => if p.1 ∈ Set.Ico (grid m k) (grid m (k + 1)) then q (grid m k) p.2 else 0) =
          {p : ℝ × ℝ | p.1 ∈ Set.Ico (grid m k) (grid m (k + 1))}.indicator (fun p => q (grid m k) p.2) := by
        funext p; simp [Set.indicator]
      rw [heq_ind]
      exact hq_prod.indicator hset
    -- Step functions converge a.e. on `(volume.restrict (Icc a b)).prod volume` (everywhere on `Ico a b × ℝ`)
    have hae_Ico : ∀ᵐ p ∂((volume.restrict (Set.Icc a b)).prod (volume : Measure ℝ)), p.1 ∈ Set.Ico a b := by
      have h1 : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), s ∈ Set.Ico a b := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ b := by
          rw [ae_iff]; simp
        filter_upwards [hne] with s hs hmem
        exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    refine aestronglyMeasurable_of_tendsto_ae atTop hstep_meas ?_
    filter_upwards [hae_Ico] with p hp
    have ht_lt : p.1 ∈ Set.Ico a b := hp
    have hval : ∀ m : ℕ, ∃ k < N m,
        step m p = q (grid m k) p.2 ∧ |grid m k - p.1| ≤ (b - a) / (N m : ℝ) := by
      intro m
      have hNm_pos : (0 : ℝ) < (N m : ℝ) := by positivity
      let u : ℝ := (p.1 - a) / (b - a) * (N m : ℝ)
      have hu_nn : 0 ≤ u := by
        have : 0 ≤ p.1 - a := sub_nonneg.2 ht_lt.1
        positivity
      have hu_lt : u < (N m : ℝ) := by
        have h1 : (p.1 - a) / (b - a) < 1 := (div_lt_one hba_pos).2 (by linarith [ht_lt.2])
        calc u = (p.1 - a) / (b - a) * (N m : ℝ) := rfl
          _ < 1 * (N m : ℝ) := mul_lt_mul_of_pos_right h1 hNm_pos
          _ = (N m : ℝ) := one_mul _
      let k : ℕ := ⌊u⌋₊
      have hk_lt : k < N m := (Nat.floor_lt hu_nn).2 hu_lt
      have hk_mem : p.1 ∈ Set.Ico (grid m k) (grid m (k + 1)) := by
        constructor
        · have hfl : (k : ℝ) ≤ u := Nat.floor_le hu_nn
          have h1 : (k : ℝ) / (N m : ℝ) ≤ (p.1 - a) / (b - a) := by
            rw [div_le_iff₀ hNm_pos]
            simpa [u] using hfl
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hba_pos)
          rw [div_mul_cancel₀ _ (ne_of_gt hba_pos)] at h2
          simp only [grid]; linarith
        · have hfl : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
          have h1 : (p.1 - a) / (b - a) < ((k + 1 : ℕ) : ℝ) / (N m : ℝ) := by
            rw [lt_div_iff₀ hNm_pos]
            simpa [u] using hfl
          have h2 := mul_lt_mul_of_pos_right h1 hba_pos
          rw [div_mul_cancel₀ _ (ne_of_gt hba_pos)] at h2
          simp only [grid]; linarith
      have hstep_eq : step m p = q (grid m k) p.2 := by
        simp only [step]
        rw [Finset.sum_eq_single k]
        · rw [if_pos hk_mem]
        · intro j _ hjk
          rw [if_neg]
          intro hj_mem
          have hmono : ∀ i₁ i₂ : ℕ, i₁ < i₂ → grid m i₁ < grid m i₂ := by
            intro i₁ i₂ hi
            simp only [grid]
            have : (i₁ : ℝ) < (i₂ : ℝ) := Nat.cast_lt.2 hi
            have : (i₁ : ℝ) / (N m : ℝ) < (i₂ : ℝ) / (N m : ℝ) :=
              div_lt_div_of_pos_right this hNm_pos
            nlinarith
          rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
          · have : grid m (j + 1) ≤ grid m k := by
              rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt_jk) with he | hlt'
              · exact le_of_eq (congrArg (grid m) he)
              · exact le_of_lt (hmono _ _ hlt')
            linarith [hj_mem.2, hk_mem.1]
          · have : grid m (k + 1) ≤ grid m j := by
              rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt_jk) with he | hlt'
              · exact le_of_eq (congrArg (grid m) he)
              · exact le_of_lt (hmono _ _ hlt')
            linarith [hk_mem.2, hj_mem.1]
        · intro hk_not; exact absurd (Finset.mem_range.2 hk_lt) hk_not
      refine ⟨k, hk_lt, hstep_eq, ?_⟩
      have hgap : grid m (k + 1) - grid m k = (b - a) / (N m : ℝ) := by
        simp only [grid]; push_cast; ring
      have hdiv_nn : 0 ≤ (b - a) / (N m : ℝ) := div_nonneg (le_of_lt hba_pos) (le_of_lt hNm_pos)
      rw [abs_le]
      exact ⟨by linarith [hk_mem.2, hgap], by linarith [hk_mem.1, hdiv_nn]⟩
    choose k hk_lt hstep_eq hdist using hval
    have hgrid_tend : Tendsto (fun m => grid m (k m)) atTop (𝓝 p.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow : Tendsto (fun m : ℕ => (b - a) / ((2 : ℝ) ^ m)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := h1.const_mul (b - a)
        simpa [one_div, inv_pow, div_eq_mul_inv] using h2
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hpow) ε hε
      refine ⟨M, fun m hm => ?_⟩
      have h1 : (b - a) / (N m : ℝ) < ε := by
        have hm' := hM m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm'
        simpa [N] using hm'
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hdist m) h1
    have hcont_at : ContinuousWithinAt (fun s => q s p.2) (Set.Icc a b) p.1 :=
      hcont p.2 p.1 ⟨ht_lt.1, le_of_lt ht_lt.2⟩
    have hmem_tend : Tendsto (fun m => grid m (k m)) atTop (nhdsWithin p.1 (Set.Icc a b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgrid_tend
        (Eventually.of_forall fun m => hgrid_mem m (k m) (le_of_lt (hk_lt m)))
    have hq_tend := hcont_at.tendsto.comp hmem_tend
    refine hq_tend.congr fun m => (hstep_eq m).symm

/-- Context bundling the hypotheses of `OMA.S_mo_101969.main`. -/
structure ODESystem (n : ℕ) where
  q : ℝ → ℝ → Fin n → ℝ
  A : Matrix (Fin n) (Fin n) ℝ
  h : ℝ → Matrix (Fin n) (Fin n) ℝ
  hq_deriv : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
    HasDerivWithinAt (fun s => q s x) (A.mulVec (q τ x) + OMA.S_mo_101969.convolution h (q τ) x)
      (Set.Ici 0) τ
  hq_bdd_int : ∀ τ ∈ Set.Ici (0 : ℝ), Bornology.IsBounded (Set.range (q τ)) ∧ Integrable (q τ)
  hh_cont : Continuous h
  hh_bdd : Bornology.IsBounded (Set.range h)
  hh_int : ∀ i j : Fin n, Integrable (fun x => h x i j)

namespace ODESystem

variable {n : ℕ} (S : ODESystem n)

/-- Global `L¹` norm of `q τ`. -/
def mass (τ : ℝ) : ℝ := ∫ x : ℝ, ‖S.q τ x‖

/-- Constant bounding the `L¹ → L¹` operator norm of `f ↦ A f + h * f`. -/
def opBound : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, |S.A i j|) +
  (∑ i : Fin n, ∑ j : Fin n, ∫ x : ℝ, |S.h x i j|) + 1

lemma opBound_pos : 0 < S.opBound := by
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |S.A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∫ x : ℝ, |S.h x i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  simp only [opBound]; linarith

/-- Uniform bound on `|h(x)_{ij}|` over all `x, i, j`. -/
lemma exists_h_sup : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℝ) (i j : Fin n), |S.h x i j| ≤ M := by
  obtain ⟨R, hR⟩ := S.hh_bdd.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x i j => ?_⟩
  have hx : ‖S.h x‖ ≤ R := by
    have hmem := hR (Set.mem_range_self x)
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hij : ‖S.h x i j‖ ≤ ‖S.h x‖ :=
    le_trans (norm_le_pi_norm (S.h x i) j) (norm_le_pi_norm (S.h x) i)
  rw [Real.norm_eq_abs] at hij
  exact le_trans hij (le_trans hx (le_max_left _ _))

lemma continuous_h_entry (i j : Fin n) : Continuous (fun y : ℝ => S.h y i j) := by
  have hcont' : Continuous (fun y : ℝ => (S.h y : Fin n → Fin n → ℝ)) := S.hh_cont
  exact (continuous_apply j).comp ((continuous_apply i).comp hcont')

lemma norm_mulVec_le (v : Fin n → ℝ) :
    ‖S.A.mulVec v‖ ≤ (∑ i : Fin n, ∑ j : Fin n, |S.A i j|) * ‖v‖ := by
  have hA_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |S.A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hA_nn (norm_nonneg v))).2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j : Fin n, S.A i j * v j‖
      ≤ ∑ j : Fin n, ‖S.A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |S.A i j| * ‖v j‖ := by simp_rw [norm_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |S.A i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin n, |S.A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin n, ∑ j : Fin n, |S.A i' j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' => ∑ j : Fin n, |S.A i' j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)

lemma continuousOn_q_time {a b : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ContinuousOn (fun s => S.q s x) (Set.Icc a b) := by
  intro s hs
  have hs0 : s ∈ Set.Ici (0 : ℝ) := le_trans ha hs.1
  have hcont := (S.hq_deriv s hs0 x).continuousWithinAt
  exact hcont.mono (fun t ht => le_trans ha ht.1)

lemma hasDerivAt_q_time {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun τ => S.q τ x) (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) s :=
  (S.hq_deriv s (le_of_lt hs) x).hasDerivAt (Ici_mem_nhds hs)

/-- Sublevel sets `{τ ∈ [0, T] | mass τ ≤ M}` are closed by Fatou's lemma. -/
lemma isClosed_mass_le (T M : ℝ) : IsClosed {τ : ℝ | τ ∈ Set.Icc 0 T ∧ S.mass τ ≤ M} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u τ hu htend
  have hτ_mem : τ ∈ Set.Icc 0 T := isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall fun k => (hu k).1)
  refine ⟨hτ_mem, ?_⟩
  have hmeas : ∀ k : ℕ, AEMeasurable (fun x : ℝ => ENNReal.ofReal ‖S.q (u k) x‖) volume :=
    fun k => (S.hq_bdd_int (u k) (hu k).1.1).2.norm.aemeasurable.ennreal_ofReal
  have hfatou := MeasureTheory.lintegral_liminf_le' (u := atTop) hmeas
  have hpt : ∀ x : ℝ, Filter.liminf (fun k => ENNReal.ofReal ‖S.q (u k) x‖) atTop =
      ENNReal.ofReal ‖S.q τ x‖ := by
    intro x
    have hcont : ContinuousWithinAt (fun s => S.q s x) (Set.Ici 0) τ :=
      (S.hq_deriv τ hτ_mem.1 x).continuousWithinAt
    have htend_within : Tendsto u atTop (nhdsWithin τ (Set.Ici 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall fun k => (hu k).1.1)
    have hq_tend : Tendsto (fun k => S.q (u k) x) atTop (𝓝 (S.q τ x)) :=
      hcont.tendsto.comp htend_within
    exact ((ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hq_tend).liminf_eq
  simp_rw [hpt] at hfatou
  have hlim_le : Filter.liminf (fun k => ∫⁻ x : ℝ, ENNReal.ofReal ‖S.q (u k) x‖) atTop ≤
      ENNReal.ofReal M := by
    refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    have hint := (S.hq_bdd_int (u k) (hu k).1.1).2.norm
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hu k).2
  have hle_enn : ∫⁻ x : ℝ, ENNReal.ofReal ‖S.q τ x‖ ≤ ENNReal.ofReal M :=
    hfatou.trans hlim_le
  have hint_τ := (S.hq_bdd_int τ hτ_mem.1).2.norm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_τ (Eventually.of_forall fun _ => norm_nonneg _)] at hle_enn
  by_cases hM0 : 0 ≤ M
  · exact (ENNReal.ofReal_le_ofReal_iff hM0).1 hle_enn
  · exfalso
    have h0 : 0 ≤ S.mass (u 0) := integral_nonneg fun _ => norm_nonneg _
    linarith [(hu 0).2]

/-- On any interval `[a, b] ⊆ [0, ∞)` where `S.mass` is bounded by `B`, we obtain:
1. Pointwise FTC `q t x - q a x = ∫_a^t (A q s x + (h * q s) x) ds`,
2. Forward and backward Grönwall bounds `mass t ≤ mass a * exp(C (t - a))` and
   `mass t ≤ mass b * exp(C (b - t))`. -/
lemma ftc_and_gronwall_on_Icc {a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ s ∈ Set.Icc a b, S.mass s ≤ B) :
    (∀ t ∈ Set.Icc a b, ∀ x : ℝ, ∀ i : Fin n,
      S.q t x i - S.q a x i = ∫ s in a..t, (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) i) ∧
    (∀ t ∈ Set.Icc a b, S.mass t ≤ S.mass a * Real.exp (S.opBound * (t - a))) ∧
    (∀ t ∈ Set.Icc a b, S.mass t ≤ S.mass b * Real.exp (S.opBound * (b - t))) ∧
    (∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ∫ x : ℝ, ‖S.q v x - S.q u x‖ ≤ S.opBound * B * (v - u)) ∧
    Integrable
      (fun p : ℝ × ℝ => S.A.mulVec (S.q p.1 p.2) + OMA.S_mo_101969.convolution S.h (S.q p.1) p.2)
      ((volume.restrict (Set.Icc a b)).prod volume) := by
  have hB_nn : 0 ≤ B := le_trans (integral_nonneg fun _ => norm_nonneg _) (hbdd a ⟨le_rfl, hab⟩)
  let μI : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμI_fin : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  -- Step 1: Joint integrability of `q` on `Icc a b × ℝ`
  have hq_joint_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => S.q p.1 p.2) (μI.prod volume) :=
    caratheodory_aestronglyMeasurable hab S.q (fun x => S.continuousOn_q_time ha x)
      (fun s hs => (S.hq_bdd_int s (le_trans ha hs.1)).2.aestronglyMeasurable)
  have hmass_meas : AEStronglyMeasurable S.mass μI := by
    have hnorm := hq_joint_meas.norm
    exact hnorm.integral_prod_right'
  have hmass_int_μI : Integrable S.mass μI := by
    refine Integrable.mono' (integrable_const B) hmass_meas ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs => by
      have hm_nn : 0 ≤ S.mass s := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hm_nn]
      exact hbdd s hs
  have hmass_int_Icc : IntervalIntegrable S.mass volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hmass_int_μI
  have hq_joint_int : Integrable (fun p : ℝ × ℝ => S.q p.1 p.2) (μI.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hq_joint_meas]
    refine ⟨?_, hmass_int_μI⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs => (S.hq_bdd_int s (le_trans ha hs.1)).2
  -- Step 2: Pointwise integrability of RHS `s ↦ A q(s,x) + (h * q(s))(x)` on `a..b`
  obtain ⟨Mh, hMh_nn, hMh⟩ := S.exists_h_sup
  have hrhs_int_pt : ∀ x : ℝ, IntervalIntegrable
      (fun s => S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) volume a b := by
    intro x
    have hA_cont : ContinuousOn (fun s => S.A.mulVec (S.q s x)) (Set.Icc a b) := by
      have hlin : Continuous (fun v : Fin n → ℝ => S.A.mulVec v) :=
        (Matrix.toLin' S.A).continuous_of_finiteDimensional
      exact hlin.comp_continuousOn (S.continuousOn_q_time ha x)
    have hA_int : IntervalIntegrable (fun s => S.A.mulVec (S.q s x)) volume a b :=
      hA_cont.intervalIntegrable_of_Icc hab
    have hconv_prod : Integrable (fun p : ℝ × ℝ => (S.h (x - p.2)).mulVec (S.q p.1 p.2)) (μI.prod volume) := by
      have hmeas_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => (S.h (x - p.2)).mulVec (S.q p.1 p.2))
          (μI.prod volume) := by
        refine aestronglyMeasurable_fin_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
        have hh_m : Continuous (fun p : ℝ × ℝ => S.h (x - p.2) i j) :=
          (S.continuous_h_entry i j).comp (continuous_const.sub continuous_snd)
        have hq_m : AEStronglyMeasurable (fun p : ℝ × ℝ => S.q p.1 p.2 j) (μI.prod volume) :=
          (continuous_apply j).comp_aestronglyMeasurable hq_joint_meas
        exact hh_m.aestronglyMeasurable.mul hq_m
      refine Integrable.mono' (hq_joint_int.norm.const_mul ((n : ℝ) * Mh)) hmeas_prod ?_
      refine Eventually.of_forall fun p => ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hMh_nn) (norm_nonneg _))]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      calc ‖∑ j : Fin n, S.h (x - p.2) i j * S.q p.1 p.2 j‖
          ≤ ∑ j : Fin n, ‖S.h (x - p.2) i j * S.q p.1 p.2 j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, |S.h (x - p.2) i j| * ‖S.q p.1 p.2 j‖ := by simp_rw [norm_mul, Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin n, Mh * ‖S.q p.1 p.2‖ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul (hMh (x - p.2) i j) (norm_le_pi_norm (S.q p.1 p.2) j) (norm_nonneg _) hMh_nn
        _ = (n : ℝ) * Mh * ‖S.q p.1 p.2‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hconv_int : IntervalIntegrable (fun s => OMA.S_mo_101969.convolution S.h (S.q s) x) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hconv_prod.integral_prod_left
    exact hA_int.add hconv_int
  -- Step 3: Pointwise FTC
  have hftc : ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      S.q t x - S.q a x = ∫ s in a..t, (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) := by
    intro t ht x
    have hderiv : ∀ s ∈ Set.Ioo a t, HasDerivAt (fun τ => S.q τ x)
        (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) s :=
      fun s hs => S.hasDerivAt_q_time (lt_of_le_of_lt ha hs.1) x
    have hint_at := (hrhs_int_pt x).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ht)))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((S.continuousOn_q_time ha x).mono (Set.Icc_subset_Icc_right ht.2)) hderiv hint_at).symm
  -- Step 4: L¹ bound on the RHS integrated over `x` for any `s ∈ Icc a b`
  have hrhs_L1 : ∀ s ∈ Set.Icc a b,
      Integrable (fun x => S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) volume ∧
      ∫ x : ℝ, ‖S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x‖ ≤
        S.opBound * S.mass s := by
    intro s hs
    have hqs := (S.hq_bdd_int s (le_trans ha hs.1)).2
    have hA_int : Integrable (fun x => S.A.mulVec (S.q s x)) volume := by
      refine Integrable.mono' (hqs.norm.const_mul (∑ i : Fin n, ∑ j : Fin n, |S.A i j|)) ?_ ?_
      · exact (Matrix.toLin' S.A).continuous_of_finiteDimensional.comp_aestronglyMeasurable hqs.aestronglyMeasurable
      · exact Eventually.of_forall fun x => S.norm_mulVec_le (S.q s x)
    have hconv_coord : ∀ i : Fin n,
        Integrable (fun x => OMA.S_mo_101969.convolution S.h (S.q s) x i) volume ∧
        ∫ x : ℝ, |OMA.S_mo_101969.convolution S.h (S.q s) x i| ≤
          (∑ j : Fin n, ∫ y : ℝ, |S.h y i j|) * S.mass s := by
      intro i
      have hterm : ∀ j : Fin n, Integrable (fun x : ℝ => ∫ u : ℝ, S.h (x - u) i j * S.q s u j) volume ∧
          ∫ x : ℝ, |∫ u : ℝ, S.h (x - u) i j * S.q s u j| ≤ (∫ y : ℝ, |S.h y i j|) * S.mass s := by
        intro j
        have hqj : Integrable (fun u => S.q s u j) volume :=
          (continuous_apply j).comp_aestronglyMeasurable hqs.aestronglyMeasurable |> fun hm =>
            hqs.norm.mono' hm (Eventually.of_forall fun u => norm_le_pi_norm (S.q s u) j)
        have hconv_eq : (fun x : ℝ => ∫ u : ℝ, S.h (x - u) i j * S.q s u j) =
            ((fun u => S.q s u j) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun u => S.h u i j)) := by
          ext x; simp [MeasureTheory.convolution_def, mul_comm]
        have hint_j : Integrable (fun x : ℝ => ∫ u : ℝ, S.h (x - u) i j * S.q s u j) volume := by
          rw [hconv_eq]
          exact hqj.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (S.hh_int i j)
        refine ⟨hint_j, ?_⟩
        have hnorm_c : Integrable ((fun u => ‖S.q s u j‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
            (fun u => ‖S.h u i j‖)) volume :=
          hqj.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (S.hh_int i j).norm
        calc ∫ x : ℝ, |∫ u : ℝ, S.h (x - u) i j * S.q s u j|
            ≤ ∫ x : ℝ, ((fun u => ‖S.q s u j‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun u => ‖S.h u i j‖)) x := by
              refine integral_mono hint_j.norm hnorm_c fun x => ?_
              rw [MeasureTheory.convolution_def]
              calc |∫ u : ℝ, S.h (x - u) i j * S.q s u j|
                  = ‖∫ u : ℝ, S.h (x - u) i j * S.q s u j‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∫ u : ℝ, ‖S.h (x - u) i j * S.q s u j‖ := norm_integral_le_integral_norm _
                _ = ∫ u : ℝ, ContinuousLinearMap.mul ℝ ℝ ‖S.q s u j‖ ‖S.h (x - u) i j‖ := by
                    simp_rw [norm_mul, ContinuousLinearMap.mul_apply', mul_comm]
          _ = (∫ u : ℝ, ‖S.q s u j‖) * (∫ y : ℝ, ‖S.h y i j‖) := by
              simpa [ContinuousLinearMap.mul_apply'] using
                integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hqj.norm (S.hh_int i j).norm
          _ = (∫ y : ℝ, |S.h y i j|) * (∫ u : ℝ, ‖S.q s u j‖) := by
              simp_rw [Real.norm_eq_abs, mul_comm]
          _ ≤ (∫ y : ℝ, |S.h y i j|) * S.mass s := by
              refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => abs_nonneg _)
              exact integral_mono hqj.norm hqs.norm fun u => norm_le_pi_norm (S.q s u) j
      have hcoord_eq : ∀ x : ℝ, OMA.S_mo_101969.convolution S.h (S.q s) x i =
          ∑ j : Fin n, ∫ u : ℝ, S.h (x - u) i j * S.q s u j := by
        intro x
        have hint_u : Integrable (fun u : ℝ => (S.h (x - u)).mulVec (S.q s u)) volume := by
          refine Integrable.mono' (hqs.norm.const_mul ((n : ℝ) * Mh)) ?_ ?_
          · refine aestronglyMeasurable_fin_pi fun k => ?_
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
            have hc1 : Continuous (fun u : ℝ => S.h (x - u) k j) :=
              (S.continuous_h_entry k j).comp (continuous_const.sub continuous_id)
            exact hc1.aestronglyMeasurable.mul ((continuous_apply j).comp_aestronglyMeasurable hqs.aestronglyMeasurable)
          · refine Eventually.of_forall fun u => ?_
            rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hMh_nn) (norm_nonneg _))]
            intro k
            simp only [Matrix.mulVec, dotProduct]
            calc ‖∑ j : Fin n, S.h (x - u) k j * S.q s u j‖
                ≤ ∑ j : Fin n, ‖S.h (x - u) k j * S.q s u j‖ := norm_sum_le _ _
              _ = ∑ j : Fin n, |S.h (x - u) k j| * ‖S.q s u j‖ := by simp_rw [norm_mul, Real.norm_eq_abs]
              _ ≤ ∑ _j : Fin n, Mh * ‖S.q s u‖ :=
                  Finset.sum_le_sum fun j _ =>
                    mul_le_mul (hMh (x - u) k j) (norm_le_pi_norm (S.q s u) j) (norm_nonneg _) hMh_nn
              _ = (n : ℝ) * Mh * ‖S.q s u‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hint_u
        simp only [ContinuousLinearMap.proj_apply] at heval
        refine heval.symm.trans ?_
        simp only [Matrix.mulVec, dotProduct]
        refine integral_finsetSum _ fun j _ => ?_
        have hqj : Integrable (fun u => S.q s u j) volume :=
          hqs.norm.mono' ((continuous_apply j).comp_aestronglyMeasurable hqs.aestronglyMeasurable)
            (Eventually.of_forall fun u => norm_le_pi_norm (S.q s u) j)
        refine hqj.norm.const_mul Mh |>.mono' ?_ ?_
        · have hc1 : Continuous (fun u : ℝ => S.h (x - u) i j) :=
            (S.continuous_h_entry i j).comp (continuous_const.sub continuous_id)
          exact hc1.aestronglyMeasurable.mul hqj.aestronglyMeasurable
        · exact Eventually.of_forall fun u => by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hMh (x - u) i j) (norm_nonneg _)
      have hint_i : Integrable (fun x => OMA.S_mo_101969.convolution S.h (S.q s) x i) volume := by
        simp_rw [hcoord_eq]
        exact integrable_finsetSum _ fun j _ => (hterm j).1
      refine ⟨hint_i, ?_⟩
      calc ∫ x : ℝ, |OMA.S_mo_101969.convolution S.h (S.q s) x i|
          = ∫ x : ℝ, |∑ j : Fin n, ∫ u : ℝ, S.h (x - u) i j * S.q s u j| := by simp_rw [hcoord_eq]
        _ ≤ ∫ x : ℝ, ∑ j : Fin n, |∫ u : ℝ, S.h (x - u) i j * S.q s u j| := by
            refine integral_mono ?_ (integrable_finsetSum _ fun j _ => (hterm j).1.norm) fun x =>
              Finset.abs_sum_le_sum_abs _ _
            exact (integrable_finsetSum _ fun j _ => (hterm j).1).norm
        _ = ∑ j : Fin n, ∫ x : ℝ, |∫ u : ℝ, S.h (x - u) i j * S.q s u j| :=
            integral_finsetSum _ fun j _ => (hterm j).1.norm
        _ ≤ ∑ j : Fin n, (∫ y : ℝ, |S.h y i j|) * S.mass s :=
            Finset.sum_le_sum fun j _ => (hterm j).2
        _ = (∑ j : Fin n, ∫ y : ℝ, |S.h y i j|) * S.mass s := (Finset.sum_mul _ _ _).symm
    have hconv_int : Integrable (OMA.S_mo_101969.convolution S.h (S.q s)) volume :=
      integrable_pi_iff.2 fun i => (hconv_coord i).1
    refine ⟨hA_int.add hconv_int, ?_⟩
    have hA_bound : ∫ x : ℝ, ‖S.A.mulVec (S.q s x)‖ ≤
        (∑ i : Fin n, ∑ j : Fin n, |S.A i j|) * S.mass s := by
      calc ∫ x : ℝ, ‖S.A.mulVec (S.q s x)‖
          ≤ ∫ x : ℝ, (∑ i : Fin n, ∑ j : Fin n, |S.A i j|) * ‖S.q s x‖ :=
            integral_mono hA_int.norm (hqs.norm.const_mul _) fun x => S.norm_mulVec_le (S.q s x)
        _ = (∑ i : Fin n, ∑ j : Fin n, |S.A i j|) * S.mass s := integral_const_mul _ _
    have hconv_bound : ∫ x : ℝ, ‖OMA.S_mo_101969.convolution S.h (S.q s) x‖ ≤
        (∑ i : Fin n, ∑ j : Fin n, ∫ y : ℝ, |S.h y i j|) * S.mass s := by
      have hle_sum : ∀ x : ℝ, ‖OMA.S_mo_101969.convolution S.h (S.q s) x‖ ≤
          ∑ i : Fin n, |OMA.S_mo_101969.convolution S.h (S.q s) x i| := by
        intro x
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        intro i
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun k => |OMA.S_mo_101969.convolution S.h (S.q s) x k|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      calc ∫ x : ℝ, ‖OMA.S_mo_101969.convolution S.h (S.q s) x‖
          ≤ ∫ x : ℝ, ∑ i : Fin n, |OMA.S_mo_101969.convolution S.h (S.q s) x i| :=
            integral_mono hconv_int.norm (integrable_finsetSum _ fun i _ => (hconv_coord i).1.norm) hle_sum
        _ = ∑ i : Fin n, ∫ x : ℝ, |OMA.S_mo_101969.convolution S.h (S.q s) x i| :=
            integral_finsetSum _ fun i _ => (hconv_coord i).1.norm
        _ ≤ ∑ i : Fin n, (∑ j : Fin n, ∫ y : ℝ, |S.h y i j|) * S.mass s :=
            Finset.sum_le_sum fun i _ => (hconv_coord i).2
        _ = (∑ i : Fin n, ∑ j : Fin n, ∫ y : ℝ, |S.h y i j|) * S.mass s := (Finset.sum_mul _ _ _).symm
    calc ∫ x : ℝ, ‖S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x‖
        ≤ ∫ x : ℝ, (‖S.A.mulVec (S.q s x)‖ + ‖OMA.S_mo_101969.convolution S.h (S.q s) x‖) :=
          integral_mono (hA_int.add hconv_int).norm (hA_int.norm.add hconv_int.norm) fun x => norm_add_le _ _
      _ = (∫ x : ℝ, ‖S.A.mulVec (S.q s x)‖) + (∫ x : ℝ, ‖OMA.S_mo_101969.convolution S.h (S.q s) x‖) :=
          integral_add hA_int.norm hconv_int.norm
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, |S.A i j|) * S.mass s +
            (∑ i : Fin n, ∑ j : Fin n, ∫ y : ℝ, |S.h y i j|) * S.mass s := add_le_add hA_bound hconv_bound
      _ ≤ S.opBound * S.mass s := by
          have hm : 0 ≤ S.mass s := integral_nonneg fun _ => norm_nonneg _
          simp only [opBound]; nlinarith
  -- Step 5: Joint integrability of `p ↦ ‖A q(p.1, p.2) + (h * q(p.1))(p.2)‖` on `Icc a b × ℝ`
  have hrhs_joint_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => S.A.mulVec (S.q p.1 p.2) + OMA.S_mo_101969.convolution S.h (S.q p.1) p.2)
      (μI.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => S.A.mulVec (S.q p.1 p.2)) (μI.prod volume) :=
      (Matrix.toLin' S.A).continuous_of_finiteDimensional.comp_aestronglyMeasurable hq_joint_meas
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => OMA.S_mo_101969.convolution S.h (S.q p.1) p.2)
        (μI.prod volume) := by
      have h3 : AEStronglyMeasurable
          (fun w : (ℝ × ℝ) × ℝ => (S.h (w.1.2 - w.2)).mulVec (S.q w.1.1 w.2))
          ((μI.prod volume).prod volume) := by
        refine aestronglyMeasurable_fin_pi fun i => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
        have hh_m : Continuous (fun w : (ℝ × ℝ) × ℝ => S.h (w.1.2 - w.2) i j) :=
          (S.continuous_h_entry i j).comp ((continuous_snd.comp continuous_fst).sub continuous_snd)
        have hq_m : AEStronglyMeasurable (fun w : (ℝ × ℝ) × ℝ => S.q w.1.1 w.2 j)
            ((μI.prod volume).prod volume) := by
          have hq1 : AEStronglyMeasurable (fun p : ℝ × ℝ => S.q p.1 p.2 j) (μI.prod volume) :=
            (continuous_apply j).comp_aestronglyMeasurable hq_joint_meas
          have hqmp : Measure.QuasiMeasurePreserving (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2))
              ((μI.prod volume).prod volume) (μI.prod volume) := by
            have h1 := Measure.quasiMeasurePreserving_fst (μ := μI) (ν := (volume : Measure ℝ))
            have h2 := Measure.QuasiMeasurePreserving.id (volume : Measure ℝ)
            refine ⟨(measurable_fst.comp measurable_fst).prodMk measurable_snd, ?_⟩
            have heq : (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)) = Prod.map Prod.fst id := rfl
            rw [heq, ← Measure.map_prod_map _ _ measurable_fst measurable_id]
            exact h1.absolutelyContinuous.prod h2.absolutelyContinuous
          exact hq1.comp_quasiMeasurePreserving hqmp
        exact hh_m.aestronglyMeasurable.mul hq_m
      exact h3.integral_prod_right'
    exact h1.add h2
  have hrhs_joint_int : Integrable
      (fun p : ℝ × ℝ => S.A.mulVec (S.q p.1 p.2) + OMA.S_mo_101969.convolution S.h (S.q p.1) p.2)
      (μI.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hrhs_joint_meas]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => (hrhs_L1 s hs).1
    · refine Integrable.mono' (hmass_int_μI.const_mul S.opBound) hrhs_joint_meas.norm.integral_prod_right' ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact (hrhs_L1 s hs).2
  -- Step 6: Integral inequalities for `mass` (forwards and backwards)
  have hdiff_bound : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ∫ x : ℝ, ‖S.q v x - S.q u x‖ ≤ S.opBound * ∫ s in u..v, S.mass s := by
    intro u v hu hv huv
    let μuv : Measure ℝ := volume.restrict (Set.Icc u v)
    have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hμuv_le : μuv ≤ μI := Measure.restrict_mono hsub_uv le_rfl
    have hrhs_uv : Integrable
        (fun p : ℝ × ℝ => ‖S.A.mulVec (S.q p.1 p.2) + OMA.S_mo_101969.convolution S.h (S.q p.1) p.2‖)
        (μuv.prod volume) :=
      hrhs_joint_int.norm.mono_measure (Measure.prod_mono hμuv_le le_rfl)
    have hpt_uv : ∀ x : ℝ, ‖S.q v x - S.q u x‖ ≤
        ∫ s in Set.Icc u v, ‖S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x‖ := by
      intro x
      have hsub : S.q v x - S.q u x =
          ∫ s in u..v, (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) := by
        have h1 := hftc v hv x
        have h2 := hftc u hu x
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hrhs_int_pt x).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl hu))))
          ((hrhs_int_pt x).mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl hu)) (Set.mem_uIcc.2 (Or.inl hv))))
        have : S.q v x - S.q u x = (S.q v x - S.q a x) - (S.q u x - S.q a x) := by abel
        rw [this, h1, h2, ← hadj, add_sub_cancel_left]
      rw [hsub, intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
      exact norm_integral_le_integral_norm _
    have hint_diff : Integrable (fun x => ‖S.q v x - S.q u x‖) volume :=
      ((S.hq_bdd_int v (le_trans ha hv.1)).2.sub (S.hq_bdd_int u (le_trans ha hu.1)).2).norm
    calc ∫ x : ℝ, ‖S.q v x - S.q u x‖
        ≤ ∫ x : ℝ, ∫ s in Set.Icc u v,
            ‖S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x‖ :=
          integral_mono hint_diff hrhs_uv.integral_prod_right hpt_uv
      _ = ∫ s in Set.Icc u v, ∫ x : ℝ,
            ‖S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x‖ :=
          (integral_integral_swap hrhs_uv).symm
      _ ≤ ∫ s in Set.Icc u v, S.opBound * S.mass s := by
          refine setIntegral_mono_on hrhs_uv.integral_prod_left
            ((hmass_int_μI.mono_measure hμuv_le).const_mul S.opBound) measurableSet_Icc ?_
          intro s hs
          exact (hrhs_L1 s (hsub_uv hs)).2
      _ = S.opBound * ∫ s in u..v, S.mass s := by
          rw [integral_const_mul, intervalIntegral.integral_of_le huv, integral_Icc_eq_integral_Ioc]
  have hfwd_ineq : ∀ t ∈ Set.Icc a b, S.mass t ≤ S.mass a + S.opBound * ∫ s in a..t, S.mass s := by
    intro t ht
    have h1 := hdiff_bound a t ⟨le_rfl, hab⟩ ht ht.1
    have htri : S.mass t ≤ S.mass a + ∫ x : ℝ, ‖S.q t x - S.q a x‖ := by
      have ha_int := (S.hq_bdd_int a ha).2
      have ht_int := (S.hq_bdd_int t (le_trans ha ht.1)).2
      calc S.mass t = ∫ x : ℝ, ‖S.q a x + (S.q t x - S.q a x)‖ :=
            integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [add_sub_cancel])
        _ ≤ ∫ x : ℝ, (‖S.q a x‖ + ‖S.q t x - S.q a x‖) :=
            integral_mono (by simpa [add_sub_cancel] using ht_int.norm)
              (ha_int.norm.add (ht_int.sub ha_int).norm) fun x => norm_add_le _ _
        _ = S.mass a + ∫ x : ℝ, ‖S.q t x - S.q a x‖ := integral_add ha_int.norm (ht_int.sub ha_int).norm
    linarith
  have hbwd_ineq : ∀ t ∈ Set.Icc a b, S.mass t ≤ S.mass b + S.opBound * ∫ s in t..b, S.mass s := by
    intro t ht
    have h1 := hdiff_bound t b ht ⟨hab, le_rfl⟩ ht.2
    have htri : S.mass t ≤ S.mass b + ∫ x : ℝ, ‖S.q b x - S.q t x‖ := by
      have hb_int := (S.hq_bdd_int b (le_trans ha hab)).2
      have ht_int := (S.hq_bdd_int t (le_trans ha ht.1)).2
      calc S.mass t = ∫ x : ℝ, ‖S.q b x - (S.q b x - S.q t x)‖ :=
            integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [sub_sub_cancel])
        _ ≤ ∫ x : ℝ, (‖S.q b x‖ + ‖S.q b x - S.q t x‖) :=
            integral_mono (by simpa [sub_sub_cancel] using ht_int.norm)
              (hb_int.norm.add (hb_int.sub ht_int).norm) fun x => norm_sub_le _ _
        _ = S.mass b + ∫ x : ℝ, ‖S.q b x - S.q t x‖ := integral_add hb_int.norm (hb_int.sub ht_int).norm
    linarith
  have hftc_coord : ∀ t ∈ Set.Icc a b, ∀ x : ℝ, ∀ i : Fin n,
      S.q t x i - S.q a x i = ∫ s in a..t, (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) i := by
    intro t ht x i
    have h1 := congrFun (hftc t ht x) i
    have hint_at := (hrhs_int_pt x).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ht)))
    have hcomm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hint_at
    exact h1.trans hcomm.symm
  have hdiff_B : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ∫ x : ℝ, ‖S.q v x - S.q u x‖ ≤ S.opBound * B * (v - u) := by
    intro u v hu hv huv
    have h1 := hdiff_bound u v hu hv huv
    have h2 : ∫ s in u..v, S.mass s ≤ B * (v - u) := by
      calc ∫ s in u..v, S.mass s
          ≤ ∫ _s in u..v, B :=
            intervalIntegral.integral_mono_on huv
              (hmass_int_Icc.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl hu)) (Set.mem_uIcc.2 (Or.inl hv))))
              (intervalIntegrable_const (μ := volume))
              (fun s hs => hbdd s ⟨le_trans hu.1 hs.1, le_trans hs.2 hv.2⟩)
        _ = (v - u) * B := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = B * (v - u) := mul_comm _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt S.opBound_pos)
    linarith
  refine ⟨hftc_coord,
    gronwall_forward hab (le_of_lt S.opBound_pos) hB_nn
      (fun t _ => integral_nonneg fun _ => norm_nonneg _) hbdd hmass_int_Icc hfwd_ineq,
    gronwall_backward hab (le_of_lt S.opBound_pos) hB_nn
      (fun t _ => integral_nonneg fun _ => norm_nonneg _) hbdd hmass_int_Icc hbwd_ineq,
    hdiff_B,
    hrhs_joint_int⟩

/-- **Baire–Grönwall Theorem**: `S.mass` is bounded on `[0, T]` for every `T ≥ 0`. -/
lemma mass_bdd_on_Icc {T : ℝ} (hT : 0 ≤ T) :
    ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, S.mass t ≤ B := by
  -- Define the set of points in `[0, T]` where `S.mass` is not locally bounded
  let F : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) T |
    ∀ δ > 0, ∀ B : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) T, |s - τ| < δ ∧ B < S.mass s}
  have hF_sub : F ⊆ Set.Icc (0 : ℝ) T := fun _ h => h.1
  have hF_closed : IsClosed F := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro τ hτ
    by_cases hmem : τ ∈ Set.Icc (0 : ℝ) T
    · have hnot : ¬ ∀ δ > 0, ∀ B : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) T, |s - τ| < δ ∧ B < S.mass s :=
        fun h => hτ ⟨hmem, h⟩
      push Not at hnot
      obtain ⟨δ, hδ_pos, B, hB⟩ := hnot
      refine ⟨δ / 2, half_pos hδ_pos, fun y hy hyF => ?_⟩
      obtain ⟨s, hs_mem, hsy, hsB⟩ := hyF.2 (δ / 2) (half_pos hδ_pos) B
      have hsτ : |s - τ| < δ := by
        have hyτ : |y - τ| < δ / 2 := by simpa [Real.dist_eq] using hy
        calc |s - τ| = |(s - y) + (y - τ)| := by ring_nf
          _ ≤ |s - y| + |y - τ| := abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add hsy hyτ
          _ = δ := add_halves δ
      linarith [hB s hs_mem hsτ]
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 isClosed_Icc.isOpen_compl τ hmem
      exact ⟨δ, hδ_pos, fun y hy hyF => hball hy hyF.1⟩
  -- Helper: if `Icc u v ⊆ Icc 0 T` is disjoint from `F`, then `S.mass` is bounded on `Icc u v`
  have hbdd_of_disj : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) T → v ∈ Set.Icc (0 : ℝ) T →
      Disjoint (Set.Icc u v) F → ∃ B : ℝ, ∀ t ∈ Set.Icc u v, S.mass t ≤ B := by
    intro u v hu hv hdisj
    by_cases huv : u ≤ v
    · have hloc : ∀ x ∈ Set.Icc u v, ∃ δ > 0, ∃ B : ℝ,
          ∀ s ∈ Set.Icc (0 : ℝ) T, |s - x| < δ → S.mass s ≤ B := by
        intro x hx
        have hx_mem : x ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩
        have hx_notF : x ∉ F := Set.disjoint_left.1 hdisj hx
        have hnot : ¬ ∀ δ > 0, ∀ B : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) T, |s - x| < δ ∧ B < S.mass s :=
          fun h => hx_notF ⟨hx_mem, h⟩
        push Not at hnot
        exact hnot
      choose δ hδ_pos B hB using fun x : Set.Icc u v => hloc x.1 x.2
      have hcov : Set.Icc u v ⊆ ⋃ x : Set.Icc u v, Metric.ball x.1 (δ x) := by
        intro y hy
        exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos ⟨y, hy⟩)⟩
      obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun x : Set.Icc u v => Metric.ball x.1 (δ x))
        (fun _ => Metric.isOpen_ball) hcov
      have ht_ne : t.Nonempty := by
        obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (ht ⟨le_rfl, huv⟩)
        exact ⟨x, hx⟩
      refine ⟨t.sup' ht_ne B, fun y hy => ?_⟩
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
      have hy_mem : y ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hu.1 hy.1, le_trans hy.2 hv.2⟩
      have h1 := hB x y hy_mem (by simpa [Real.dist_eq] using hyx)
      exact le_trans h1 (Finset.le_sup' B hx)
    · exact ⟨0, fun t ht => absurd (le_trans ht.1 ht.2) huv⟩
  -- Prove `F = ∅` via Baire category theorem on the compact space `F`
  have hF_empty : F = ∅ := by
    by_contra hne
    have hne' : F.Nonempty := Set.nonempty_iff_ne_empty.2 hne
    have hF_comp : IsCompact F := isCompact_Icc.of_isClosed_subset hF_closed hF_sub
    have hF_cs : CompactSpace F := isCompact_iff_compactSpace.1 hF_comp
    have hF_baire : BaireSpace F := BaireSpace.of_t2Space_locallyCompactSpace
    have hF_nonempty : Nonempty F := hne'.to_subtype
    let Em : ℕ → Set F := fun m => {x : F | S.mass x.1 ≤ (m : ℝ)}
    have hEm_closed : ∀ m : ℕ, IsClosed (Em m) := by
      intro m
      have h1 : Em m = Subtype.val ⁻¹' {τ : ℝ | τ ∈ Set.Icc 0 T ∧ S.mass τ ≤ (m : ℝ)} := by
        ext x
        have hxI := hF_sub x.2
        simp [Em, hxI.1, hxI.2]
      rw [h1]
      exact (S.isClosed_mass_le T (m : ℝ)).preimage continuous_subtype_val
    have hEm_union : ⋃ m : ℕ, Em m = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Em, Set.mem_ofPred_eq]
      obtain ⟨m, hm⟩ := exists_nat_ge (S.mass x.1)
      exact ⟨m, hm⟩
    obtain ⟨m₀, ⟨x₀, hx₀_int⟩⟩ := nonempty_interior_of_iUnion_of_closed hEm_closed hEm_union
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀_int
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hx₀_int
    have hF_ball : ∀ y ∈ F, |y - x₀.1| < δ → S.mass y ≤ (m₀ : ℝ) := by
      intro y hy hdist
      have hmem : (⟨y, hy⟩ : F) ∈ Metric.ball x₀ δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hdist
      exact hδ_sub hmem
    let c : ℝ := max 0 (x₀.1 - δ / 2)
    let d : ℝ := min T (x₀.1 + δ / 2)
    have hx₀_Icc : x₀.1 ∈ Set.Icc (0 : ℝ) T := hF_sub x₀.2
    have hc_le_x₀ : c ≤ x₀.1 := max_le hx₀_Icc.1 (by linarith)
    have hx₀_le_d : x₀.1 ≤ d := le_min hx₀_Icc.2 (by linarith)
    have hc_le_d : c ≤ d := le_trans hc_le_x₀ hx₀_le_d
    have hc_mem : c ∈ Set.Icc (0 : ℝ) T := ⟨le_max_left _ _, le_trans hc_le_x₀ hx₀_Icc.2⟩
    have hd_mem : d ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hx₀_Icc.1 hx₀_le_d, min_le_left _ _⟩
    have hcd_F : ∀ y ∈ F, y ∈ Set.Icc c d → S.mass y ≤ (m₀ : ℝ) := by
      intro y hy hycd
      refine hF_ball y hy ?_
      rw [abs_lt]
      constructor
      · have : x₀.1 - δ / 2 ≤ c := le_max_right _ _
        linarith [hycd.1]
      · have : d ≤ x₀.1 + δ / 2 := min_le_right _ _
        linarith [hycd.2]
    let M₁ : ℝ := max (m₀ : ℝ) (S.mass c) * Real.exp (S.opBound * (d - c))
    have hM₁_bound : ∀ t ∈ Set.Icc c d, S.mass t ≤ M₁ := by
      intro t ht
      have hexp_ge_one : 1 ≤ Real.exp (S.opBound * (d - c)) :=
        Real.one_le_exp (mul_nonneg (le_of_lt S.opBound_pos) (sub_nonneg.2 hc_le_d))
      have hmax_nn : 0 ≤ max (m₀ : ℝ) (S.mass c) := le_trans (Nat.cast_nonneg m₀) (le_max_left _ _)
      by_cases htF : t ∈ F
      · calc S.mass t ≤ (m₀ : ℝ) := hcd_F t htF ht
          _ ≤ max (m₀ : ℝ) (S.mass c) := le_max_left _ _
          _ ≤ max (m₀ : ℝ) (S.mass c) * Real.exp (S.opBound * (d - c)) :=
              le_mul_of_one_le_right hmax_nn hexp_ge_one
      · by_cases htc : t = c
        · rw [htc]
          calc S.mass c ≤ max (m₀ : ℝ) (S.mass c) := le_max_right _ _
            _ ≤ max (m₀ : ℝ) (S.mass c) * Real.exp (S.opBound * (d - c)) :=
                le_mul_of_one_le_right hmax_nn hexp_ge_one
        · let K : Set ℝ := (F ∩ Set.Icc c t) ∪ {c}
          have hK_ne : K.Nonempty := ⟨c, Or.inr rfl⟩
          have hK_bdd : BddAbove K := ⟨t, fun y hy => by
            rcases hy with ⟨_, hy⟩ | rfl
            · exact hy.2
            · exact ht.1⟩
          have hK_closed : IsClosed K := (hF_closed.inter isClosed_Icc).union isClosed_singleton
          let p : ℝ := sSup K
          have hp_mem_K : p ∈ K := hK_closed.csSup_mem hK_ne hK_bdd
          have hc_le_p : c ≤ p := le_csSup hK_bdd (Or.inr rfl)
          have hp_le_t : p ≤ t := csSup_le hK_ne fun y hy => by
            rcases hy with ⟨_, hy⟩ | rfl
            · exact hy.2
            · exact ht.1
          have hp_lt_t : p < t := lt_of_le_of_ne hp_le_t fun hpeq => by
            rw [hpeq] at hp_mem_K
            rcases hp_mem_K with ⟨htF', _⟩ | htc'
            · exact htF htF'
            · exact htc htc'
          have hp_mass : S.mass p ≤ max (m₀ : ℝ) (S.mass c) := by
            rcases hp_mem_K with ⟨hpF, hpct⟩ | hpc
            · exact le_trans (hcd_F p hpF ⟨hpct.1, le_trans hpct.2 ht.2⟩) (le_max_left _ _)
            · rw [Set.mem_singleton_iff] at hpc
              rw [hpc]
              exact le_max_right _ _
          -- On every `[s, t]` with `p < s ≤ t`, `[s, t]` is disjoint from `F`, so backward Grönwall applies!
          have hIoo_disj : ∀ s ∈ Set.Ioo p t, Disjoint (Set.Icc s t) F := by
            intro s hs
            rw [Set.disjoint_left]
            intro y hy hyF
            have hy_mem_K : y ∈ K := Or.inl ⟨hyF, le_trans hc_le_p (le_trans (le_of_lt hs.1) hy.1), hy.2⟩
            have hy_le_p : y ≤ p := le_csSup hK_bdd hy_mem_K
            linarith [hs.1, hy.1]
          have hpt_bdd : ∀ s ∈ Set.Icc p t,
              S.mass s ≤ max (S.mass p) (S.mass t * Real.exp (S.opBound * (d - c))) := by
            intro s hs
            by_cases hsp : s = p
            · rw [hsp]; exact le_max_left _ _
            · by_cases hst : s = t
              · rw [hst]
                have hmt : 0 ≤ S.mass t := integral_nonneg fun _ => norm_nonneg _
                exact le_trans (le_mul_of_one_le_right hmt hexp_ge_one) (le_max_right _ _)
              · have hs_ioo : s ∈ Set.Ioo p t := ⟨lt_of_le_of_ne hs.1 (Ne.symm hsp), lt_of_le_of_ne hs.2 hst⟩
                have hs_mem : s ∈ Set.Icc (0 : ℝ) T :=
                  ⟨le_trans hc_mem.1 (le_trans hc_le_p hs.1), le_trans hs.2 (le_trans ht.2 hd_mem.2)⟩
                have ht_mem : t ∈ Set.Icc (0 : ℝ) T :=
                  ⟨le_trans hc_mem.1 ht.1, le_trans ht.2 hd_mem.2⟩
                obtain ⟨Bs, hBs⟩ := hbdd_of_disj s t hs_mem ht_mem (hIoo_disj s hs_ioo)
                have hbwd := (S.ftc_and_gronwall_on_Icc hs_mem.1 hs.2 hBs).2.2.1 s ⟨le_rfl, hs.2⟩
                have hmt : 0 ≤ S.mass t := integral_nonneg fun _ => norm_nonneg _
                have hexp_le : Real.exp (S.opBound * (t - s)) ≤ Real.exp (S.opBound * (d - c)) := by
                  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (le_of_lt S.opBound_pos))
                  linarith [ht.2, hc_le_p, hs.1]
                exact le_trans hbwd (le_trans (mul_le_mul_of_nonneg_left hexp_le hmt) (le_max_right _ _))
          -- Now `S.mass` is bounded on ALL of `[p, t]`, so forward Grönwall gives `S.mass t ≤ M₁`!
          have hp_nn : 0 ≤ p := le_trans hc_mem.1 hc_le_p
          have hfwd := (S.ftc_and_gronwall_on_Icc hp_nn hp_le_t hpt_bdd).2.1 t ⟨hp_le_t, le_rfl⟩
          have hexp_le : Real.exp (S.opBound * (t - p)) ≤ Real.exp (S.opBound * (d - c)) := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (le_of_lt S.opBound_pos))
            linarith [ht.2, hc_le_p]
          calc S.mass t ≤ S.mass p * Real.exp (S.opBound * (t - p)) := hfwd
            _ ≤ max (m₀ : ℝ) (S.mass c) * Real.exp (S.opBound * (d - c)) :=
                mul_le_mul hp_mass hexp_le (le_of_lt (Real.exp_pos _)) hmax_nn
    -- Contradict `x₀ ∈ F`!
    obtain ⟨s, hs_mem, hs_dist, hs_gt⟩ := x₀.2.2 (δ / 2) (half_pos hδ_pos) M₁
    have hs_cd : s ∈ Set.Icc c d := by
      have habs := abs_lt.1 hs_dist
      exact ⟨max_le hs_mem.1 (by linarith), le_min hs_mem.2 (by linarith)⟩
    linarith [hM₁_bound s hs_cd]
  exact hbdd_of_disj 0 T ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ (by rw [hF_empty]; exact Set.disjoint_empty _)

/-! ### Representation in `L1Vec n` and exponential uniqueness -/

/-- The `L¹` complexified vector at time `τ ≥ 0`. -/
def QVec (τ : ℝ) : L1Vec n :=
  fun i =>
    if hτ : 0 ≤ τ then
      (memLp_one_of_integrable
        (Complex.ofRealCLM.integrable_comp
          (((S.hq_bdd_int τ hτ).2).norm.mono'
            ((continuous_apply i).comp_aestronglyMeasurable (S.hq_bdd_int τ hτ).2.aestronglyMeasurable)
            (Eventually.of_forall fun x => norm_le_pi_norm (S.q τ x) i)))).toLp _
    else 0

lemma QVec_ae_eq {τ : ℝ} (hτ : 0 ≤ τ) (i : Fin n) :
    (S.QVec τ i : ℝ → ℂ) =ᵐ[volume] (fun x : ℝ => (S.q τ x i : ℂ)) := by
  simp only [QVec, dif_pos hτ]
  exact MemLp.coeFn_toLp _

/-- The `L1Mat WienerAlg n` operator `T = A δ₀ + h`. -/
def opMat : L1Mat WienerAlg n :=
  ⟨Matrix.of fun i j =>
    ⟨(S.A i j : ℂ),
     (memLp_one_of_integrable (Complex.ofRealCLM.integrable_comp (S.hh_int i j))).toLp _⟩⟩

lemma opMat_func_ae_eq (i j : Fin n) :
    ((S.opMat.mat i j).func : ℝ → ℂ) =ᵐ[volume] (fun x : ℝ => (S.h x i j : ℂ)) := by
  simp only [opMat, Matrix.of_apply]
  exact MemLp.coeFn_toLp _

lemma actL1_opMat_ae_eq {τ : ℝ} (hτ : 0 ≤ τ) (i : Fin n) :
    (actL1 S.opMat (S.QVec τ) i : ℝ → ℂ) =ᵐ[volume]
      (fun x : ℝ => ((S.A.mulVec (S.q τ x) + OMA.S_mo_101969.convolution S.h (S.q τ) x) i : ℂ)) := by
  have hqs := (S.hq_bdd_int τ hτ).2
  obtain ⟨Mh, hMh_nn, hMh⟩ := S.exists_h_sup
  -- Expand finite sum of `L1C` elements a.e.
  have hsum_ae : ∀ (s : Finset (Fin n)) (f : Fin n → L1C),
      ((∑ j ∈ s, f j : L1C) : ℝ → ℂ) =ᵐ[volume] (fun x => ∑ j ∈ s, (f j : ℝ → ℂ) x) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 1 volume] with x hx
      simp only [hx, Pi.zero_apply, Finset.sum_empty]
    | cons a t ha ih =>
      rw [Finset.sum_cons]
      filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ t, f j), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Finset.sum_cons]
  have hterm_ae : ∀ j : Fin n,
      (actScalar (S.opMat.mat i j) (S.QVec τ j) : ℝ → ℂ) =ᵐ[volume]
        (fun x : ℝ => (S.A i j : ℂ) * (S.q τ x j : ℂ) +
          ∫ u : ℝ, (S.h (x - u) i j : ℂ) * (S.q τ u j : ℂ)) := by
    intro j
    have hadd := Lp.coeFn_add ((S.opMat.mat i j).scalar • S.QVec τ j)
      (convL1 (S.opMat.mat i j).func (S.QVec τ j))
    have hsm := Lp.coeFn_smul (S.opMat.mat i j).scalar (S.QVec τ j)
    have hconv := convL1_ae_eq (S.opMat.mat i j).func (S.QVec τ j)
    have hQ := S.QVec_ae_eq hτ j
    have hh := S.opMat_func_ae_eq i j
    filter_upwards [hadd, hsm, hconv, hQ] with x hxadd hxsm hxconv hxQ
    rw [actScalar, hxadd, Pi.add_apply, hxsm, Pi.smul_apply, smul_eq_mul, hxQ, hxconv]
    change (S.A i j : ℂ) * (S.q τ x j : ℂ) +
      ∫ u : ℝ, ((S.opMat.mat i j).func : ℝ → ℂ) u * (S.QVec τ j : ℝ → ℂ) (x - u) = _
    congr 1
    -- Change variable `u ↦ x - u` and rewrite via `hh` and `hQ`
    have hsub_ae : (fun u => ((S.opMat.mat i j).func : ℝ → ℂ) u * (S.QVec τ j : ℝ → ℂ) (x - u)) =ᵐ[volume]
        (fun u => (S.h u i j : ℂ) * (S.q τ (x - u) j : ℂ)) := by
      have hQshift := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hQ
      filter_upwards [hh, hQshift] with u hu1 hu2
      rw [hu1]; exact congrArg ((S.h u i j : ℂ) * ·) hu2
    rw [integral_congr_ae hsub_ae]
    simpa [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self (fun u => (S.h u i j : ℂ) * (S.q τ (x - u) j : ℂ)) volume x).symm
  have hall_terms : ∀ᵐ x ∂volume, ∀ j : Fin n,
      (actScalar (S.opMat.mat i j) (S.QVec τ j) : ℝ → ℂ) x =
        (S.A i j : ℂ) * (S.q τ x j : ℂ) + ∫ u : ℝ, (S.h (x - u) i j : ℂ) * (S.q τ u j : ℂ) :=
    ae_all_iff.mpr hterm_ae
  filter_upwards [hsum_ae Finset.univ (fun j => actScalar (S.opMat.mat i j) (S.QVec τ j)), hall_terms] with x hx1 hx2
  rw [actL1, hx1]
  simp_rw [hx2, Finset.sum_add_distrib]
  simp only [Pi.add_apply, Complex.ofReal_add]
  congr 1
  · simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  · -- Coordinate `i` of complexified convolution
    have hint_u : Integrable (fun u : ℝ => (S.h (x - u)).mulVec (S.q τ u)) volume := by
      refine Integrable.mono' (hqs.norm.const_mul ((n : ℝ) * Mh)) ?_ ?_
      · refine aestronglyMeasurable_fin_pi fun k => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
        have hc1 : Continuous (fun u : ℝ => S.h (x - u) k j) :=
          (S.continuous_h_entry k j).comp (continuous_const.sub continuous_id)
        exact hc1.aestronglyMeasurable.mul ((continuous_apply j).comp_aestronglyMeasurable hqs.aestronglyMeasurable)
      · refine Eventually.of_forall fun u => ?_
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hMh_nn) (norm_nonneg _))]
        intro k
        simp only [Matrix.mulVec, dotProduct]
        calc ‖∑ j : Fin n, S.h (x - u) k j * S.q τ u j‖
            ≤ ∑ j : Fin n, ‖S.h (x - u) k j * S.q τ u j‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, |S.h (x - u) k j| * ‖S.q τ u j‖ := by simp_rw [norm_mul, Real.norm_eq_abs]
          _ ≤ ∑ _j : Fin n, Mh * ‖S.q τ u‖ :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul (hMh (x - u) k j) (norm_le_pi_norm (S.q τ u) j) (norm_nonneg _) hMh_nn
          _ = (n : ℝ) * Mh * ‖S.q τ u‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have heval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hint_u
    simp only [ContinuousLinearMap.proj_apply] at heval
    refine Eq.trans ?_ (congrArg Complex.ofReal heval)
    simp only [Matrix.mulVec, dotProduct]
    have hint_j : ∀ j : Fin n, Integrable (fun u : ℝ => S.h (x - u) i j * S.q τ u j) volume := by
      intro j
      have hqj : Integrable (fun u => S.q τ u j) volume :=
        hqs.norm.mono' ((continuous_apply j).comp_aestronglyMeasurable hqs.aestronglyMeasurable)
          (Eventually.of_forall fun u => norm_le_pi_norm (S.q τ u) j)
      refine hqj.norm.const_mul Mh |>.mono' ?_ ?_
      · have hc1 : Continuous (fun u : ℝ => S.h (x - u) i j) :=
          (S.continuous_h_entry i j).comp (continuous_const.sub continuous_id)
        exact hc1.aestronglyMeasurable.mul hqj.aestronglyMeasurable
      · exact Eventually.of_forall fun u => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMh (x - u) i j) (norm_nonneg _)
    rw [integral_finsetSum _ fun j _ => hint_j j, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp := Complex.ofRealCLM.integral_comp_comm (hint_j j)
    simpa [Complex.ofReal_mul] using hcomp

/-- **Uniqueness theorem**: for every `τ ≥ 0`, `QVec τ = actL1 (exp (τ • opMat)) (QVec 0)`. -/
lemma QVec_eq_exp_actL1 {τ_end : ℝ} (hτ : 0 ≤ τ_end) :
    S.QVec τ_end = actL1 (NormedSpace.exp ((τ_end : ℂ) • S.opMat)) (S.QVec 0) := by
  by_cases hτ0 : τ_end = 0
  · subst hτ0; simp [actL1_one]
  have hτ_pos : 0 < τ_end := lt_of_le_of_ne hτ (Ne.symm hτ0)
  obtain ⟨B, hB⟩ := S.mass_bdd_on_Icc hτ
  have hB_nn : 0 ≤ B := le_trans (integral_nonneg fun _ => norm_nonneg _) (hB 0 ⟨le_rfl, hτ⟩)
  obtain ⟨hftc_coord, _, _, hdiff_B, hrhs_joint_int⟩ := S.ftc_and_gronwall_on_Icc le_rfl hτ hB
  -- Step 1: `QVec` is Lipschitz (hence `ContinuousOn`) on `[0, τ_end]`
  have hQ_lip : ∀ u v : ℝ, u ∈ Set.Icc 0 τ_end → v ∈ Set.Icc 0 τ_end → u ≤ v →
      ‖S.QVec v - S.QVec u‖ ≤ S.opBound * B * (v - u) := by
    intro u v hu hv huv
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt S.opBound_pos) hB_nn) (sub_nonneg.2 huv))]
    intro i
    change ‖S.QVec v i - S.QVec u i‖ ≤ S.opBound * B * (v - u)
    rw [norm_L1C_eq_integral]
    have hsub_ae : ((S.QVec v i - S.QVec u i : L1C) : ℝ → ℂ) =ᵐ[volume]
        (fun x => ((S.q v x i - S.q u x i : ℝ) : ℂ)) := by
      filter_upwards [Lp.coeFn_sub (S.QVec v i) (S.QVec u i), S.QVec_ae_eq hv.1 i, S.QVec_ae_eq hu.1 i]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Complex.ofReal_sub]
    rw [integral_congr_ae (hsub_ae.mono fun x hx => by rw [hx, Complex.norm_real])]
    have hdiff_coord : ∫ x : ℝ, ‖S.q v x i - S.q u x i‖ ≤ ∫ x : ℝ, ‖S.q v x - S.q u x‖ := by
      refine integral_mono ?_ ((S.hq_bdd_int v hv.1).2.sub (S.hq_bdd_int u hu.1).2).norm fun x =>
        norm_le_pi_norm (S.q v x - S.q u x) i
      exact (((S.hq_bdd_int v hv.1).2.sub (S.hq_bdd_int u hu.1).2).norm).mono'
        (((continuous_apply i).comp_aestronglyMeasurable
          ((S.hq_bdd_int v hv.1).2.sub (S.hq_bdd_int u hu.1).2).aestronglyMeasurable).norm)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_le_pi_norm (S.q v x - S.q u x) i)
    exact le_trans hdiff_coord (hdiff_B u v hu hv huv)
  have hQ_cont : ContinuousOn S.QVec (Set.Icc 0 τ_end) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let L : ℝ := S.opBound * B + 1
    have hL_pos : 0 < L := by
      have : 0 ≤ S.opBound * B := mul_nonneg (le_of_lt S.opBound_pos) hB_nn
      linarith
    refine ⟨ε / L, div_pos hε hL_pos, fun y hy hxy => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖S.QVec y - S.QVec x‖ ≤ S.opBound * B * |y - x| := by
      rcases le_total x y with hle_xy | hle_yx
      · rw [abs_of_nonneg (sub_nonneg.2 hle_xy)]
        exact hQ_lip x y hx hy hle_xy
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.2 hle_yx), neg_sub]
        exact hQ_lip y x hy hx hle_yx
    have hdist_lt : |y - x| < ε / L := by simpa [Real.dist_eq] using hxy
    calc ‖S.QVec y - S.QVec x‖ ≤ S.opBound * B * |y - x| := hle
      _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by simp only [L]; linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist_lt hL_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hL_pos)
  have hact_cont : ContinuousOn (fun s => actL1 S.opMat (S.QVec s)) (Set.Icc 0 τ_end) :=
    (actL1Op S.opMat).continuous.comp_continuousOn hQ_cont
  -- Step 2: `L1Vec`-valued integral equation `QVec t - QVec 0 = ∫_0^t actL1 opMat (QVec s) ds`
  have hQ_int : ∀ t ∈ Set.Icc 0 τ_end,
      S.QVec t - S.QVec 0 = ∫ s in (0 : ℝ)..t, actL1 S.opMat (S.QVec s) := by
    intro t ht
    have hact_int : IntervalIntegrable (fun s => actL1 S.opMat (S.QVec s)) volume 0 t :=
      (hact_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    funext i
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => L1C) i).intervalIntegral_comp_comm hact_int
    simp only [ContinuousLinearMap.proj_apply] at hproj
    change S.QVec t i - S.QVec 0 i = (∫ s in (0 : ℝ)..t, actL1 S.opMat (S.QVec s)) i
    rw [← hproj]
    have hact_i_int : IntervalIntegrable (fun s => actL1 S.opMat (S.QVec s) i) volume 0 t :=
      (((continuous_apply i).comp_continuousOn hact_cont).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    apply Lp.ext
    refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun E _ _ => (integrable_of_L1C (S.QVec t i - S.QVec 0 i)).integrableOn)
      (fun E _ _ => (integrable_of_L1C (∫ s in (0 : ℝ)..t, actL1 S.opMat (S.QVec s) i)).integrableOn)
      (fun E _hE _ => ?_)
    -- LHS set integral
    have hlhs_ae : ((S.QVec t i - S.QVec 0 i : L1C) : ℝ → ℂ) =ᵐ[volume.restrict E]
        (fun x => ((S.q t x i - S.q 0 x i : ℝ) : ℂ)) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [Lp.coeFn_sub (S.QVec t i) (S.QVec 0 i), S.QVec_ae_eq ht.1 i, S.QVec_ae_eq le_rfl i]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Complex.ofReal_sub]
    have hrhs_tE : Integrable
        (fun p : ℝ × ℝ => (S.A.mulVec (S.q p.1 p.2) + OMA.S_mo_101969.convolution S.h (S.q p.1) p.2) i)
        ((volume.restrict (Set.Icc 0 t)).prod (volume.restrict E)) := by
      have hsub := hrhs_joint_int.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl)
          (Measure.restrict_le_self (s := E)))
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hsub
    have hlhs_eq : ∫ x in E, ((S.QVec t i - S.QVec 0 i : L1C) : ℝ → ℂ) x =
        ∫ s in Set.Icc 0 t, ∫ x in E, (actL1 S.opMat (S.QVec s) i : ℝ → ℂ) x := by
      rw [integral_congr_ae hlhs_ae]
      have hpt_eq : ∀ x : ℝ, ((S.q t x i - S.q 0 x i : ℝ) : ℂ) =
          Complex.ofRealCLM (∫ s in Set.Icc 0 t,
            (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) i) := by
        intro x
        rw [hftc_coord t ht x i, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
        rfl
      simp_rw [hpt_eq]
      rw [Complex.ofRealCLM.integral_comp_comm hrhs_tE.integral_prod_right]
      rw [← integral_integral_swap hrhs_tE]
      rw [← Complex.ofRealCLM.integral_comp_comm hrhs_tE.integral_prod_left]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      have hs_intC : Integrable
          (fun x : ℝ => ((S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) i : ℂ)) volume :=
        (integrable_of_L1C (actL1 S.opMat (S.QVec s) i)).congr (S.actL1_opMat_ae_eq hs.1 i)
      have hs_intR : Integrable
          (fun x : ℝ => (S.A.mulVec (S.q s x) + OMA.S_mo_101969.convolution S.h (S.q s) x) i) volume := by
        simpa using Complex.reCLM.integrable_comp hs_intC
      rw [← Complex.ofRealCLM.integral_comp_comm hs_intR.integrableOn]
      exact integral_congr_ae (ae_restrict_of_ae (S.actL1_opMat_ae_eq hs.1 i).symm)
    -- RHS set integral
    have hrhs_eq : ∫ x in E, ((∫ s in (0 : ℝ)..t, actL1 S.opMat (S.QVec s) i : L1C) : ℝ → ℂ) x =
        ∫ s in Set.Icc 0 t, ∫ x in E, (actL1 S.opMat (S.QVec s) i : ℝ → ℂ) x := by
      change WienerAlg.setIntegralCLM E (∫ s in (0 : ℝ)..t, actL1 S.opMat (S.QVec s) i) = _
      rw [← (WienerAlg.setIntegralCLM E).intervalIntegral_comp_comm hact_i_int]
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      rfl
    rw [hlhs_eq, hrhs_eq]
  -- Step 3: Differentiability of `QVec` on `(0, τ_end)`
  have hQ_deriv : ∀ s ∈ Set.Ioo 0 τ_end, HasDerivAt S.QVec (actL1 S.opMat (S.QVec s)) s := by
    intro s hs
    have hact_int_s : IntervalIntegrable (fun r => actL1 S.opMat (S.QVec r)) volume 0 s :=
      (hact_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hs.2))).intervalIntegrable_of_Icc (le_of_lt hs.1)
    have hmeas_s : StronglyMeasurableAtFilter (fun r => actL1 S.opMat (S.QVec r)) (𝓝 s) volume :=
      (hact_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hcont_s : ContinuousAt (fun r => actL1 S.opMat (S.QVec r)) s :=
      hact_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hint_deriv : HasDerivAt (fun t => S.QVec 0 + ∫ r in (0 : ℝ)..t, actL1 S.opMat (S.QVec r))
        (actL1 S.opMat (S.QVec s)) s :=
      (intervalIntegral.integral_hasDerivAt_right hact_int_s hmeas_s hcont_s).const_add (S.QVec 0)
    refine hint_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    have h1 := hQ_int t ht
    rw [← h1, add_sub_cancel]
  -- Step 4: Differentiate `W s = actL1 (exp ((τ_end - s) • opMat)) (QVec s)` on `(0, τ_end)`
  let W : ℝ → L1Vec n := fun s => actL1 (NormedSpace.exp ((τ_end - s) • S.opMat)) (S.QVec s)
  have hW_cont : ContinuousOn W (Set.Icc 0 τ_end) := by
    have hexp_cont : Continuous (fun s : ℝ => actL1Op (NormedSpace.exp ((τ_end - s) • S.opMat))) := by
      have h1 : Continuous (fun s : ℝ => (τ_end - s) • S.opMat) :=
        (continuous_const.sub continuous_id).smul continuous_const
      exact actL1Bilin.continuous.comp ((NormedSpace.exp_continuous (𝔸 := L1Mat WienerAlg n)).comp h1)
    exact hexp_cont.continuousOn.clm_apply hQ_cont
  have hW_deriv : ∀ s ∈ Set.Ioo 0 τ_end, HasDerivAt W 0 s := by
    intro s hs
    have hsub : HasDerivAt (fun u : ℝ => τ_end - u) (-1 : ℝ) s :=
      (hasDerivAt_id s).const_sub τ_end
    have hexp_d : HasDerivAt (fun u : ℝ => NormedSpace.exp ((τ_end - u) • S.opMat))
        (-(NormedSpace.exp ((τ_end - s) • S.opMat) * S.opMat)) s := by
      have hcomp := (hasDerivAt_exp_smul_const (𝕂 := ℝ) S.opMat (τ_end - s)).scomp s hsub
      simpa [Function.comp_def, neg_one_smul] using hcomp
    have hop_d : HasDerivAt (fun u : ℝ => actL1Op (NormedSpace.exp ((τ_end - u) • S.opMat)))
        (actL1Op (-(NormedSpace.exp ((τ_end - s) • S.opMat) * S.opMat))) s :=
      actL1Bilin.hasFDerivAt.comp_hasDerivAt s hexp_d
    have hprod := hop_d.clm_apply (hQ_deriv s hs)
    refine hprod.congr_deriv ?_
    change actL1 (-(NormedSpace.exp ((τ_end - s) • S.opMat) * S.opMat)) (S.QVec s) +
      actL1 (NormedSpace.exp ((τ_end - s) • S.opMat)) (actL1 S.opMat (S.QVec s)) = 0
    have hneg : actL1 (-(NormedSpace.exp ((τ_end - s) • S.opMat) * S.opMat)) (S.QVec s) =
        -(actL1 (NormedSpace.exp ((τ_end - s) • S.opMat) * S.opMat) (S.QVec s)) := by
      have hsm := actL1_smul_left (-1 : ℂ) (NormedSpace.exp ((τ_end - s) • S.opMat) * S.opMat) (S.QVec s)
      simpa [neg_one_smul] using hsm
    rw [hneg, ← actL1_mul, neg_add_cancel]
  have hW_eq : W τ_end - W 0 = 0 := by
    have hftc_W := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hW_cont hW_deriv
      (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_zero] at hftc_W
    exact hftc_W.symm
  have hW_end : W τ_end = S.QVec τ_end := by
    simp [W, sub_self, actL1_one]
  have hW_zero : W 0 = actL1 (NormedSpace.exp ((τ_end : ℂ) • S.opMat)) (S.QVec 0) := by
    simp only [W, sub_zero]
    have hsm : (τ_end : ℝ) • S.opMat = (τ_end : ℂ) • S.opMat :=
      (IsScalarTower.algebraMap_smul ℂ τ_end S.opMat).symm
    rw [hsm]
  rw [hW_end, hW_zero, sub_eq_zero] at hW_eq
  exact hW_eq

end ODESystem

/-! ## Section 4: Final Disproof of `OMA.S_mo_101969.main` -/

theorem disproof_main : ¬ (type_of% @OMA.S_mo_101969.main) := by
  intro hmain
  obtain ⟨n, q, A, h, hq_deriv, hq_bdd_int, hh_cont, hh_bdd, hh_int,
    ⟨ε, hε_pos, hspecA, hspecF⟩, hno_lim⟩ := hmain
  let S : ODESystem n := ⟨q, A, h, hq_deriv, hq_bdd_int, hh_cont, hh_bdd, hh_int⟩
  have hinf_mat : (L1Mat.mapAlg WienerAlg.fourierInf S.opMat).mat = A.map (algebraMap ℝ ℂ) := by
    ext i j
    rfl
  have hfin_mat : ∀ t : ℝ, (L1Mat.mapAlg (WienerAlg.fourierAt t) S.opMat).mat =
      A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h t := by
    intro t
    ext i j
    change (A i j : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        ((S.opMat.mat i j).func : ℝ → ℂ) x =
      (A i j : ℂ) + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (h x i j : ℂ)
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [S.opMat_func_ae_eq i j] with x hx
    rw [hx]
  have hexp_zero : Tendsto (fun τ : ℝ => ‖NormedSpace.exp ((τ : ℂ) • S.opMat)‖) atTop (𝓝 0) :=
    L1Mat.tendsto_norm_exp_zero S.opMat hε_pos
      (by rw [hinf_mat]; exact hspecA)
      (fun t => by rw [hfin_mat t]; exact hspecF t)
  apply hno_lim
  refine ⟨0, integrable_zero _ _ _, ?_⟩
  have hbound : ∀ τ : ℝ, 0 ≤ τ →
      ∫ x : ℝ, ‖q τ x - (0 : ℝ → Fin n → ℝ) x‖ ≤
        (n : ℝ) * (‖NormedSpace.exp ((τ : ℂ) • S.opMat)‖ * ‖S.QVec 0‖) := by
    intro τ hτ
    have hq_int := (hq_bdd_int τ hτ).2
    have hcoord_int : ∀ i : Fin n, Integrable (fun x : ℝ => ‖q τ x i‖) volume := by
      intro i
      exact hq_int.norm.mono'
        (((continuous_apply i).comp_aestronglyMeasurable hq_int.aestronglyMeasurable).norm)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_le_pi_norm (q τ x) i)
    have hle_sum : ∀ x : ℝ, ‖q τ x‖ ≤ ∑ i : Fin n, ‖q τ x i‖ := by
      intro x
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      intro i
      exact Finset.single_le_sum (f := fun k => ‖q τ x k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hcoord_norm : ∀ i : Fin n, ∫ x : ℝ, ‖q τ x i‖ = ‖S.QVec τ i‖ := by
      intro i
      rw [norm_L1C_eq_integral]
      exact (integral_congr_ae ((S.QVec_ae_eq hτ i).mono fun x hx => by rw [hx, Complex.norm_real])).symm
    calc ∫ x : ℝ, ‖q τ x - (0 : ℝ → Fin n → ℝ) x‖
        = ∫ x : ℝ, ‖q τ x‖ := by simp
      _ ≤ ∫ x : ℝ, ∑ i : Fin n, ‖q τ x i‖ :=
          integral_mono hq_int.norm (integrable_finsetSum _ fun i _ => hcoord_int i) hle_sum
      _ = ∑ i : Fin n, ∫ x : ℝ, ‖q τ x i‖ :=
          integral_finsetSum _ fun i _ => hcoord_int i
      _ = ∑ i : Fin n, ‖S.QVec τ i‖ := Finset.sum_congr rfl fun i _ => hcoord_norm i
      _ ≤ ∑ _i : Fin n, ‖S.QVec τ‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm (S.QVec τ) i
      _ = (n : ℝ) * ‖S.QVec τ‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * ‖actL1 (NormedSpace.exp ((τ : ℂ) • S.opMat)) (S.QVec 0)‖ := by
          rw [S.QVec_eq_exp_actL1 hτ]
      _ ≤ (n : ℝ) * (‖NormedSpace.exp ((τ : ℂ) • S.opMat)‖ * ‖S.QVec 0‖) :=
          mul_le_mul_of_nonneg_left (norm_actL1_le _ _) (Nat.cast_nonneg n)
  have htend_rhs : Tendsto (fun τ : ℝ =>
      (n : ℝ) * (‖NormedSpace.exp ((τ : ℂ) • S.opMat)‖ * ‖S.QVec 0‖)) atTop (𝓝 0) := by
    have h1 := (hexp_zero.mul_const ‖S.QVec 0‖).const_mul (n : ℝ)
    simpa using h1
  exact squeeze_zero'
    (Eventually.of_forall fun τ => integral_nonneg fun _ => norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun τ hτ => hbound τ hτ)
    htend_rhs

end MO101969Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101969.main) := MO101969Proof.disproof_main
