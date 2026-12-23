import OMAStatements.S_mo_492460
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Bornology.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basic

open Bundle Manifold Set Matrix
open scoped BigOperators ContDiff Manifold

open OMA.S_mo_492460

namespace OMA.Mo492460Disproof

universe u

noncomputable section

/-! Part 1: Basic coordDeriv and metric helper lemmas -/

lemma coordDeriv_eq_fderiv {n : ℕ} (i : Fin n) (f : E n → ℝ) (z : E n) :
    coordDeriv i f z = fderiv ℝ f z (EuclideanSpace.single i 1) := rfl

lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (z : E n) :
    HasFDerivAt (fun y : E n => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

lemma fderiv_apply_single_coord {n : ℕ} (i j : Fin n) (z : E n) :
    coordDeriv i (fun y : E n => y j) z = if i = j then 1 else 0 := by
  unfold coordDeriv
  rw [(hasFDerivAt_coord j z).fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = if i = j then 1 else 0
  simp [PiLp.single_apply, eq_comm]

lemma coordDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (z : E n) :
    coordDeriv i (fun _ : E n => c) z = 0 := by
  simp [coordDeriv]

lemma coordDeriv_add {n : ℕ} (i : Fin n) {f g : E n → ℝ} {z : E n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun y => f y + g y) z = coordDeriv i f z + coordDeriv i g z := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f z + fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma coordDeriv_sub {n : ℕ} (i : Fin n) {f g : E n → ℝ} {z : E n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun y => f y - g y) z = coordDeriv i f z - coordDeriv i g z := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f z - fderiv ℝ g z) z :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma coordDeriv_neg {n : ℕ} (i : Fin n) {f : E n → ℝ} {z : E n} :
    coordDeriv i (fun y => -f y) z = -coordDeriv i f z := by
  unfold coordDeriv
  rw [fderiv_fun_neg]
  rfl

lemma coordDeriv_mul {n : ℕ} (i : Fin n) {f g : E n → ℝ} {z : E n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun y => f y * g y) z =
      coordDeriv i f z * g z + f z * coordDeriv i g z := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y => f y * g y) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv]
  simp [mul_comm, add_comm]

lemma coordDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : E n → ℝ} {z : E n}
    (hf : DifferentiableAt ℝ f z) :
    coordDeriv i (fun y => c * f y) z = c * coordDeriv i f z := by
  rw [coordDeriv_mul i (differentiableAt_const c) hf, coordDeriv_const]
  ring

lemma coordDeriv_congr_nhds {n : ℕ} (i : Fin n) {f g : E n → ℝ} {z : E n}
    (h : f =ᶠ[nhds z] g) :
    coordDeriv i f z = coordDeriv i g z := by
  unfold coordDeriv
  rw [h.fderiv_eq]

lemma coordDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    (f : ι → E n → ℝ) (z : E n)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) :
    coordDeriv i (fun y => ∑ a ∈ s, f a y) z = ∑ a ∈ s, coordDeriv i (f a) z := by
  unfold coordDeriv
  have hfd : HasFDerivAt (fun y => ∑ a ∈ s, f a y)
      (∑ a ∈ s, fderiv ℝ (f a) z) z :=
    HasFDerivAt.fun_sum (fun a ha => (hf a ha).hasFDerivAt)
  rw [hfd.fderiv, _root_.sum_apply]

lemma e_eq_sum_single {n : ℕ} (v : E n) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

lemma fderiv_apply_eq_sum {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E n → F) (z v : E n) :
    fderiv ℝ f z v = ∑ i : Fin n, v i • fderiv ℝ f z (EuclideanSpace.single i 1) := by
  conv_lhs => rw [e_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

lemma coordDeriv_eq_of_fderiv_pi {n : ℕ} (i : Fin n) (f : E n → E n) (a : Fin n) (z : E n)
    (hf : DifferentiableAt ℝ f z) :
    coordDeriv i (fun y => f y a) z = (fderiv ℝ f z (EuclideanSpace.single i 1)) a := by
  unfold coordDeriv
  have h : HasFDerivAt (fun y => f y a)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ f z)) z :=
    (hasFDerivAt_coord a (f z)).comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma fderiv_pi_apply {n : ℕ} (f : E n → E n) (z v : E n) (a : Fin n)
    (hf : DifferentiableAt ℝ f z) :
    (fderiv ℝ f z v) a = fderiv ℝ (fun y => f y a) z v := by
  have h : HasFDerivAt (fun y => f y a)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ f z)) z :=
    (hasFDerivAt_coord a (f z)).comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

lemma differentiableAt_pi_of_coords {n : ℕ} {f : E n → E n} {z : E n}
    (hf : ∀ a : Fin n, DifferentiableAt ℝ (fun y => f y a) z) :
    DifferentiableAt ℝ f z := by
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_differentiableAt_iff]
  exact differentiableAt_pi.mpr hf

lemma contDiffAt_pi_of_coords {n : ℕ} {f : E n → E n} {z : E n}
    (hf : ∀ a : Fin n, ContDiffAt ℝ ∞ (fun y => f y a) z) :
    ContDiffAt ℝ ∞ f z := by
  have h : ContDiffAt ℝ ∞ (fun y => (EuclideanSpace.equiv (Fin n) ℝ) (f y)) z :=
    contDiffAt_pi.mpr hf
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp z h

lemma fderiv_apply_eq_sum_real {n : ℕ} (f : E n → ℝ) (z v : E n) :
    fderiv ℝ f z v = ∑ i : Fin n, v i * coordDeriv i f z := by
  rw [fderiv_apply_eq_sum]
  rfl

lemma coordDeriv_comm {n : ℕ} {f : E n → ℝ} {z : E n} (hf : ContDiffAt ℝ ∞ f z)
    (i j : Fin n) :
    coordDeriv i (coordDeriv j f) z = coordDeriv j (coordDeriv i f) z := by
  have h2 : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hsym := hf.isSymmSndFDerivAt h2
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hclm : ∀ a b : Fin n,
      coordDeriv a (coordDeriv b f) z =
        fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    unfold coordDeriv
    have h : HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single b (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt.comp
        z hdf.hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [hclm i j, hclm j i]
  exact hsym.eq _ _

lemma bilinear_add_left {n : ℕ} (G : Coefficients n) (z a b c : E n) :
    bilinear G z (a + b) c = bilinear G z a c + bilinear G z b c := by
  unfold bilinear
  simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinear_add_right {n : ℕ} (G : Coefficients n) (z a b c : E n) :
    bilinear G z a (b + c) = bilinear G z a b + bilinear G z a c := by
  unfold bilinear
  simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinear_sub_left {n : ℕ} (G : Coefficients n) (z a b c : E n) :
    bilinear G z (a - b) c = bilinear G z a c - bilinear G z b c := by
  unfold bilinear
  simp only [PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinear_neg_left {n : ℕ} (G : Coefficients n) (z a b : E n) :
    bilinear G z (-a) b = -bilinear G z a b := by
  unfold bilinear
  simp only [PiLp.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinear_smul_left {n : ℕ} (G : Coefficients n) (z : E n) (r : ℝ) (a b : E n) :
    bilinear G z (r • a) b = r * bilinear G z a b := by
  unfold bilinear
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinear_smul_right {n : ℕ} (G : Coefficients n) (z : E n) (r : ℝ) (a b : E n) :
    bilinear G z a (r • b) = r * bilinear G z a b := by
  unfold bilinear
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilinear_symm {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i) (a b : E n) :
    bilinear G z a b = bilinear G z b a := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym j i]
  ring

lemma bilinear_single_single {n : ℕ} (G : Coefficients n) (z : E n) (i j : Fin n) :
    bilinear G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = G z i j := by
  unfold bilinear
  simp [EuclideanSpace.single_apply]

lemma bilinear_single_right {n : ℕ} (G : Coefficients n) (z a : E n) (j : Fin n) :
    bilinear G z a (EuclideanSpace.single j 1) = ∑ i : Fin n, G z i j * a i := by
  unfold bilinear
  simp [EuclideanSpace.single_apply]

lemma bilinear_single_left {n : ℕ} (G : Coefficients n) (z b : E n) (i : Fin n) :
    bilinear G z (EuclideanSpace.single i 1) b = ∑ j : Fin n, G z i j * b j := by
  unfold bilinear
  simp [EuclideanSpace.single_apply]

lemma bilinear_eq_zero_of_all_single {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a)
    {v : E n} (h : ∀ j : Fin n, bilinear G z v (EuclideanSpace.single j 1) = 0) :
    v = 0 := by
  by_contra hv
  have h1 : 0 < bilinear G z v v := hpos v hv
  have h2 : bilinear G z v v = 0 := by
    conv_lhs => arg 4; rw [e_eq_sum_single v]
    unfold bilinear
    calc ∑ i : Fin n, ∑ j : Fin n, G z i j * v i * (∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ)) j
        = ∑ k : Fin n, v k * bilinear G z v (EuclideanSpace.single k 1) := by
            unfold bilinear
            simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
              mul_ite, mul_one, mul_zero, Finset.mul_sum]
            trans ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                v k * (G z i j * v i * if j = k then 1 else 0)
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have hval : (∑ x : Fin n, v x • EuclideanSpace.single x (1 : ℝ)) j =
                  ∑ k : Fin n, v k * if j = k then (1 : ℝ) else 0 := by
                change EuclideanSpace.proj (𝕜 := ℝ) j (∑ x : Fin n, v x • EuclideanSpace.single x (1 : ℝ)) = _
                rw [map_sum]
                refine Finset.sum_congr rfl fun k _ => by simp [PiLp.single_apply]
              rw [hval, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = 0 := by simp [h]
  linarith

lemma matrix_mul_inv_self_of_posDef {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a) :
    G z * (G z)⁻¹ = 1 := by
  have hunit : IsUnit (G z).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let vE : E n := (EuclideanSpace.equiv (Fin n) ℝ).symm v
    have hvE_ne : vE ≠ 0 := by
      intro h0
      exact hv_ne (by simpa [vE] using congrArg (EuclideanSpace.equiv (Fin n) ℝ) h0)
    have hbil : bilinear G z vE vE = 0 := by
      unfold bilinear
      have : ∀ i, ∑ j : Fin n, G z i j * v j = 0 := fun i => congrFun hv_zero i
      calc ∑ i : Fin n, ∑ j : Fin n, G z i j * vE i * vE j
          = ∑ i : Fin n, v i * (∑ j : Fin n, G z i j * v j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              change G z i j * v i * v j = v i * (G z i j * v j)
              ring
        _ = 0 := by simp [this]
    exact lt_irrefl 0 (hbil ▸ hpos vE hvE_ne)
  exact Matrix.mul_nonsing_inv (G z) hunit

lemma matrix_inv_mul_self_of_posDef {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a) :
    (G z)⁻¹ * G z = 1 := by
  have hdet : IsUnit (G z).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let vE : E n := (EuclideanSpace.equiv (Fin n) ℝ).symm v
    have hvE_ne : vE ≠ 0 := by
      intro h0
      exact hv_ne (by simpa [vE] using congrArg (EuclideanSpace.equiv (Fin n) ℝ) h0)
    have hbil : bilinear G z vE vE = 0 := by
      unfold bilinear
      have : ∀ i, ∑ j : Fin n, G z i j * v j = 0 := fun i => congrFun hv_zero i
      calc ∑ i : Fin n, ∑ j : Fin n, G z i j * vE i * vE j
          = ∑ i : Fin n, v i * (∑ j : Fin n, G z i j * v j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                change G z i j * v i * v j = v i * (G z i j * v j); ring
        _ = 0 := by simp [this]
    exact lt_irrefl 0 (hbil ▸ hpos vE hvE_ne)
  exact Matrix.nonsing_inv_mul (G z) hdet

/-! Part 2: Levi-Civita connection, Koszul uniqueness, curvature pullback -/

def Γvec {n : ℕ} (G : Coefficients n) (z u v : E n) : E n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun a =>
    ∑ i : Fin n, ∑ j : Fin n, christoffel G z a i j * u i * v j

def covDeriv {n : ℕ} (G : Coefficients n) (X Y : E n → E n) (z : E n) : E n :=
  fderiv ℝ Y z (X z) + Γvec G z (X z) (Y z)

def lieBracket {n : ℕ} (X Y : E n → E n) (z : E n) : E n :=
  fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

def Rvec {n : ℕ} (G : Coefficients n) (z u v w : E n) : E n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun a =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n,
      curvature G z a i j b * u i * v j * w b

lemma christoffel_symm {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ y i j, G y i j = G y j i) (a i j : Fin n) :
    christoffel G z a i j = christoffel G z a j i := by
  unfold christoffel
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
  have h : (fun y => G y i j) = (fun y => G y j i) := funext fun y => hsym y i j
  rw [h]
  ring

lemma Γvec_symm {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ y i j, G y i j = G y j i) (u v : E n) :
    Γvec G z u v = Γvec G z v u := by
  ext a
  change (∑ i, ∑ j, christoffel G z a i j * u i * v j) =
    ∑ i, ∑ j, christoffel G z a i j * v i * u j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [christoffel_symm G z hsym a j i]
  ring

lemma bilinear_Γvec_single {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a)
    (i j k : Fin n) :
    bilinear G z (Γvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (EuclideanSpace.single k 1) =
    (1 / 2 : ℝ) * (coordDeriv i (fun y => G y j k) z +
      coordDeriv j (fun y => G y i k) z -
      coordDeriv k (fun y => G y i j) z) := by
  rw [bilinear_single_right]
  have hΓ : ∀ a : Fin n,
      (Γvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) a =
        christoffel G z a i j := by
    intro a
    change (∑ p, ∑ q, christoffel G z a p q *
      EuclideanSpace.single i (1 : ℝ) p * EuclideanSpace.single j (1 : ℝ) q) = _
    simp [EuclideanSpace.single_apply]
  simp_rw [hΓ, hsym _ k, christoffel]
  have hinv := matrix_mul_inv_self_of_posDef G z hsym hpos
  calc ∑ a : Fin n, G z k a *
        ((1 / 2 : ℝ) * ∑ b : Fin n, (G z)⁻¹ a b *
          (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
            coordDeriv b (fun y => G y i j) z))
      = (1 / 2 : ℝ) * ∑ b : Fin n, (∑ a : Fin n, G z k a * (G z)⁻¹ a b) *
          (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
            coordDeriv b (fun y => G y i j) z) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          ring
    _ = (1 / 2 : ℝ) * ∑ b : Fin n, (if k = b then (1 : ℝ) else 0) *
          (coordDeriv i (fun y => G y j b) z + coordDeriv j (fun y => G y i b) z -
            coordDeriv b (fun y => G y i j) z) := by
          refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
          have hentry := congrFun (congrFun hinv k) b
          simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
          rw [hentry]
    _ = _ := by simp

lemma bilinear_Γvec_eq {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a)
    (u v w : E n) :
    bilinear G z (Γvec G z u v) w =
    (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      u i * v j * w k *
        (coordDeriv i (fun y => G y j k) z +
          coordDeriv j (fun y => G y i k) z -
          coordDeriv k (fun y => G y i j) z)) := by
  have h1 : ∀ a : Fin n, (Γvec G z u v) a =
      ∑ i, ∑ j, u i * v j * christoffel G z a i j := by
    intro a
    change (∑ i, ∑ j, christoffel G z a i j * u i * v j) = _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold bilinear
  simp_rw [h1]
  trans ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      u i * v j * w k *
        bilinear G z (Γvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (EuclideanSpace.single k 1)
  · simp_rw [bilinear_single_right]
    have hΓs : ∀ i j a : Fin n,
        (Γvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) a =
          christoffel G z a i j := by
      intro i j a
      change (∑ p, ∑ q, christoffel G z a p q *
        EuclideanSpace.single i (1 : ℝ) p * EuclideanSpace.single j (1 : ℝ) q) = _
      simp [EuclideanSpace.single_apply]
    simp_rw [hΓs]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
      arg 2; ext i; rw [Finset.sum_comm]
    trans ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n,
        G z k a * (u i * v j * christoffel G z a i j) * w k
    · -- LHS has order (a, i, k, j) after the conv_lhs above -> swap to (i, j, k, a)
      trans ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          G z a k * u i * v j * christoffel G z a i j * w k
      · refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      · calc ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              G z a k * u i * v j * christoffel G z a i j * w k
            = ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              G z a k * u i * v j * christoffel G z a i j * w k := Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ k : Fin n,
              G z a k * u i * v j * christoffel G z a i j * w k :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n,
              G z k a * (u i * v j * christoffel G z a i j) * w k := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by
                rw [hsym k a]; ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by
          rw [hsym k a]; ring
  · simp_rw [bilinear_Γvec_single G z hsym hpos]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring

/-- Koszul uniqueness: if `W` is symmetric in `u, v` and satisfies metric compatibility
with `G` at `z` against constant vector fields, then `W = Γvec G z`. -/
lemma koszul_unique {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ i j, G z i j = G z j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) z)
    (W : E n → E n → E n)
    (hWsym : ∀ u v, W u v = W v u)
    (hWmc : ∀ i j k : Fin n,
      coordDeriv i (fun y => G y j k) z =
        bilinear G z (W (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (EuclideanSpace.single k 1) +
        bilinear G z (EuclideanSpace.single j 1)
          (W (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)))
    (i j : Fin n) :
    W (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      Γvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let e : Fin n → E n := fun a => EuclideanSpace.single a 1
  have hsub : ∀ k : Fin n,
      bilinear G z (W (e i) (e j) - Γvec G z (e i) (e j)) (e k) = 0 := by
    intro k
    rw [bilinear_sub_left, bilinear_Γvec_single G z hsym hpos i j k]
    have h1 := hWmc i j k
    have h2 := hWmc j i k
    have h3 := hWmc k i j
    have s1 : bilinear G z (e j) (W (e i) (e k)) = bilinear G z (W (e i) (e k)) (e j) :=
      bilinear_symm G z hsym _ _
    have s2 : bilinear G z (e i) (W (e j) (e k)) = bilinear G z (W (e j) (e k)) (e i) :=
      bilinear_symm G z hsym _ _
    have s3 : bilinear G z (e i) (W (e k) (e j)) = bilinear G z (W (e k) (e j)) (e i) :=
      bilinear_symm G z hsym _ _
    rw [s1] at h1
    rw [s2, hWsym (e j) (e i)] at h2
    rw [s3, hWsym (e k) (e i), hWsym (e k) (e j)] at h3
    linarith
  have h0 := bilinear_eq_zero_of_all_single G z hsym hpos hsub
  exact sub_eq_zero.mp h0

lemma fderiv_bilinear {n : ℕ} (G : Coefficients n) (z : E n)
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) z)
    (Y Z : E n → E n) (hY : DifferentiableAt ℝ Y z) (hZ : DifferentiableAt ℝ Z z)
    (v : E n) :
    fderiv ℝ (fun y => bilinear G y (Y y) (Z y)) z v =
      (∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        v p * coordDeriv p (fun y => G y i j) z * Y z i * Z z j) +
      bilinear G z (fderiv ℝ Y z v) (Z z) +
      bilinear G z (Y z) (fderiv ℝ Z z v) := by
  have hYc : ∀ i, DifferentiableAt ℝ (fun y => Y y i) z :=
    fun i => (hasFDerivAt_coord i (Y z)).differentiableAt.comp z hY
  have hZc : ∀ j, DifferentiableAt ℝ (fun y => Z y j) z :=
    fun j => (hasFDerivAt_coord j (Z z)).differentiableAt.comp z hZ
  have hterm : ∀ i j,
      fderiv ℝ (fun y => G y i j * Y y i * Z y j) z v =
        (∑ p, v p * coordDeriv p (fun y => G y i j) z) * Y z i * Z z j +
        G z i j * (fderiv ℝ Y z v) i * Z z j +
        G z i j * Y z i * (fderiv ℝ Z z v) j := by
    intro i j
    have h1 : HasFDerivAt (fun y => G y i j * Y y i * Z y j)
        ((G z i j * Y z i) • fderiv ℝ (fun y => Z y j) z +
         Z z j • (G z i j • fderiv ℝ (fun y => Y y i) z +
                  Y z i • fderiv ℝ (fun y => G y i j) z)) z :=
      ((hG i j).hasFDerivAt.mul (hYc i).hasFDerivAt).mul (hZc j).hasFDerivAt
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_apply_eq_sum_real (fun y => G y i j) z v,
        ← fderiv_pi_apply Y z v i hY,
        ← fderiv_pi_apply Z z v j hZ]
    ring
  have hsum : HasFDerivAt (fun y => ∑ i : Fin n, ∑ j : Fin n, G y i j * Y y i * Z y j)
      (∑ i : Fin n, fderiv ℝ (fun y => ∑ j : Fin n, G y i j * Y y i * Z y j) z) z :=
    HasFDerivAt.fun_sum fun i _ =>
      (HasFDerivAt.fun_sum fun j _ =>
        (((hG i j).hasFDerivAt.mul (hYc i).hasFDerivAt).mul (hZc j).hasFDerivAt)).differentiableAt.hasFDerivAt
  unfold bilinear
  rw [hsum.fderiv, _root_.sum_apply]
  have hsum2 : ∀ i,
      fderiv ℝ (fun y => ∑ j : Fin n, G y i j * Y y i * Z y j) z v =
        ∑ j : Fin n, fderiv ℝ (fun y => G y i j * Y y i * Z y j) z v := by
    intro i
    have hs : HasFDerivAt (fun y => ∑ j : Fin n, G y i j * Y y i * Z y j)
        (∑ j : Fin n, fderiv ℝ (fun y => G y i j * Y y i * Z y j) z) z :=
      HasFDerivAt.fun_sum fun j _ =>
        (((hG i j).hasFDerivAt.mul (hYc i).hasFDerivAt).mul (hZc j).hasFDerivAt).differentiableAt.hasFDerivAt
    rw [hs.fderiv, _root_.sum_apply]
  calc ∑ i : Fin n, (fderiv ℝ (fun y => ∑ j : Fin n, G y i j * Y y i * Z y j) z) v
      = ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fun y => G y i j * Y y i * Z y j) z v :=
          Finset.sum_congr rfl fun i _ => hsum2 i
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ((∑ p, v p * coordDeriv p (fun y => G y i j) z) * Y z i * Z z j +
          G z i j * (fderiv ℝ Y z v) i * Z z j +
          G z i j * Y z i * (fderiv ℝ Z z v) j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; congr 1
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]

lemma metricCompat_Γvec {n : ℕ} (G : Coefficients n) (z : E n)
    (hsym : ∀ y i j, G y i j = G y j i)
    (hpos : ∀ a : E n, a ≠ 0 → 0 < bilinear G z a a)
    (u v w : E n) :
    (∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      u p * coordDeriv p (fun y => G y i j) z * v i * w j) =
    bilinear G z (Γvec G z u v) w + bilinear G z v (Γvec G z u w) := by
  rw [bilinear_symm G z (hsym z) v (Γvec G z u w),
      bilinear_Γvec_eq G z (hsym z) hpos u v w,
      bilinear_Γvec_eq G z (hsym z) hpos u w v]
  have hswap :
      (∑ i, ∑ j, ∑ k, u i * w j * v k *
        (coordDeriv i (fun y => G y j k) z +
         coordDeriv j (fun y => G y i k) z -
         coordDeriv k (fun y => G y i j) z)) =
      (∑ i, ∑ j, ∑ k, u i * v j * w k *
        (coordDeriv i (fun y => G y k j) z +
         coordDeriv k (fun y => G y i j) z -
         coordDeriv j (fun y => G y i k) z)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  have hsym_d : ∀ a b c : Fin n,
      coordDeriv a (fun y => G y c b) z = coordDeriv a (fun y => G y b c) z := by
    intro a b c
    congr 1; funext y; exact hsym y c b
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsym_d p j i]
  ring

/-- Helper: given a diffeomorphism `φ : E n → E n` pulling back `G₁` to `G₂` on an open set `U`,
the Christoffel symbols transform so that `Dφ (Γvec G₂ u v) = D²φ u v + Γvec G₁ (Dφ u) (Dφ v)`. -/
lemma christoffel_pullback {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {φ : E n → E n} (hφ : ContDiffOn ℝ ∞ φ U)
    {G₁ G₂ : Coefficients n}
    (hG₁_sym : ∀ y i j, G₁ y i j = G₁ y j i)
    (hG₂_sym : ∀ y ∈ U, ∀ i j, G₂ y i j = G₂ y j i)
    (hG₁_diff : ∀ y ∈ φ '' U, ∀ i j, DifferentiableAt ℝ (fun w => G₁ w i j) y)
    (hG₂_pos : ∀ y ∈ U, ∀ a : E n, a ≠ 0 → 0 < bilinear G₂ y a a)
    (hG₂_diff : ∀ y ∈ U, ∀ i j, DifferentiableAt ℝ (fun u => G₂ u i j) y)
    (hpb : ∀ y ∈ U, ∀ a b : E n,
      bilinear G₂ y a b = bilinear G₁ (φ y) (fderiv ℝ φ y a) (fderiv ℝ φ y b))
    (hinv : ∀ y ∈ U, Function.Bijective (fderiv ℝ φ y))
    {y : E n} (hy : y ∈ U) (u v : E n) :
    fderiv ℝ φ y (Γvec G₂ y u v) =
      fderiv ℝ (fun x => fderiv ℝ φ x v) y u +
        Γvec G₁ (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) := by
  let D := fderiv ℝ φ y
  let eL : E n ≃ₗ[ℝ] E n := LinearEquiv.ofBijective D.toLinearMap (hinv y hy)
  let W : E n → E n → E n := fun a b =>
    eL.symm (fderiv ℝ (fun x => fderiv ℝ φ x b) y a + Γvec G₁ (φ y) (D a) (D b))
  have hD_W : ∀ a b, D (W a b) =
      fderiv ℝ (fun x => fderiv ℝ φ x b) y a + Γvec G₁ (φ y) (D a) (D b) :=
    fun a b => eL.apply_symm_apply _
  have hφ_cd : ContDiffAt ℝ ∞ φ y := hφ.contDiffAt (hU.mem_nhds hy)
  have hDφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hDφ_apply_diff : ∀ b : E n, DifferentiableAt ℝ (fun x => fderiv ℝ φ x b) y := fun b =>
    ((ContinuousLinearMap.apply ℝ (E n) b).differentiableAt.comp y hDφ_diff)
  have hD2_eq : ∀ a b : E n,
      fderiv ℝ (fun x => fderiv ℝ φ x b) y a = fderiv ℝ (fderiv ℝ φ) y a b := by
    intro a b
    have h : HasFDerivAt (fun x => fderiv ℝ φ x b)
        ((ContinuousLinearMap.apply ℝ (E n) b).comp (fderiv ℝ (fderiv ℝ φ) y)) y :=
      (ContinuousLinearMap.apply ℝ (E n) b).hasFDerivAt.comp y hDφ_diff.hasFDerivAt
    rw [h.fderiv]
    rfl
  have hD2_sym : ∀ a b : E n,
      fderiv ℝ (fun x => fderiv ℝ φ x b) y a = fderiv ℝ (fun x => fderiv ℝ φ x a) y b := by
    intro a b
    rw [hD2_eq a b, hD2_eq b a]
    have h2 : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ ∞ := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    exact (hφ_cd.isSymmSndFDerivAt h2).eq a b
  have hW_sym : ∀ a b, W a b = W b a := by
    intro a b
    apply eL.injective
    change D (W a b) = D (W b a)
    rw [hD_W a b, hD_W b a, hD2_sym a b, Γvec_symm G₁ (φ y) hG₁_sym]
  have hG₁_pos : ∀ w : E n, w ≠ 0 → 0 < bilinear G₁ (φ y) w w := by
    intro w hw
    have ha_ne : eL.symm w ≠ 0 := by
      intro h0
      exact hw (by simpa using congrArg eL h0)
    have h := hG₂_pos y hy (eL.symm w) ha_ne
    rw [hpb y hy] at h
    have heq : D (eL.symm w) = w := eL.apply_symm_apply w
    rwa [heq] at h
  have hW_mc : ∀ i j k : Fin n,
      coordDeriv i (fun x => G₂ x j k) y =
        bilinear G₂ y (W (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (EuclideanSpace.single k 1) +
        bilinear G₂ y (EuclideanSpace.single j 1)
          (W (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)) := by
    intro i j k
    let ei : E n := EuclideanSpace.single i 1
    let ej : E n := EuclideanSpace.single j 1
    let ek : E n := EuclideanSpace.single k 1
    have hfun : (fun x => G₂ x j k) =ᶠ[nhds y]
        (fun x => bilinear G₁ (φ x) (fderiv ℝ φ x ej) (fderiv ℝ φ x ek)) := by
      filter_upwards [hU.mem_nhds hy] with x hx
      rw [← hpb x hx ej ek, bilinear_single_single]
    have hG₁_comp_diff : ∀ p q : Fin n, DifferentiableAt ℝ (fun x => G₁ (φ x) p q) y :=
      fun p q => (hG₁_diff (φ y) ⟨y, hy, rfl⟩ p q).comp y (hφ_cd.differentiableAt (by simp))
    have hderiv_comp : ∀ p q : Fin n,
        fderiv ℝ (fun x => G₁ (φ x) p q) y ei =
          ∑ r : Fin n, (D ei) r * coordDeriv r (fun w => G₁ w p q) (φ y) := by
      intro p q
      have hc : HasFDerivAt (fun x => G₁ (φ x) p q)
          ((fderiv ℝ (fun w => G₁ w p q) (φ y)).comp (fderiv ℝ φ y)) y :=
        (hG₁_diff (φ y) ⟨y, hy, rfl⟩ p q).hasFDerivAt.comp y
          (hφ_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hc.fderiv, ContinuousLinearMap.comp_apply]
      exact fderiv_apply_eq_sum_real (fun w => G₁ w p q) (φ y) (D ei)
    rw [coordDeriv_congr_nhds i hfun]
    change fderiv ℝ (fun x => bilinear (fun x => G₁ (φ x)) x (fderiv ℝ φ x ej) (fderiv ℝ φ x ek)) y ei = _
    rw [fderiv_bilinear (fun x => G₁ (φ x)) y hG₁_comp_diff
          (fun x => fderiv ℝ φ x ej) (fun x => fderiv ℝ φ x ek)
          (hDφ_apply_diff ej) (hDφ_apply_diff ek) ei]
    have hmid :
        (∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ei p * coordDeriv p (fun x => G₁ (φ x) a b) y * (D ej) a * (D ek) b) =
        bilinear G₁ (φ y) (Γvec G₁ (φ y) (D ei) (D ej)) (D ek) +
          bilinear G₁ (φ y) (D ej) (Γvec G₁ (φ y) (D ei) (D ek)) := by
      rw [← metricCompat_Γvec G₁ (φ y) hG₁_sym hG₁_pos (D ei) (D ej) (D ek)]
      trans ∑ a : Fin n, ∑ b : Fin n,
          fderiv ℝ (fun x => G₁ (φ x) a b) y ei * (D ej) a * (D ek) b
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hsum_ei : (∑ p : Fin n, ei p * coordDeriv p (fun x => G₁ (φ x) a b) y) =
            fderiv ℝ (fun x => G₁ (φ x) a b) y ei := (fderiv_apply_eq_sum_real _ y ei).symm
        calc ∑ p : Fin n, ei p * coordDeriv p (fun x => G₁ (φ x) a b) y * (D ej) a * (D ek) b
            = (∑ p : Fin n, ei p * coordDeriv p (fun x => G₁ (φ x) a b) y) * (D ej) a * (D ek) b := by
                simp only [Finset.sum_mul]
          _ = fderiv ℝ (fun x => G₁ (φ x) a b) y ei * (D ej) a * (D ek) b := by rw [hsum_ei]
      · simp_rw [hderiv_comp]
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext a; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.sum_mul]
    rw [hmid, hpb y hy (W ei ej) ek, hpb y hy ej (W ei ek), hD_W ei ej, hD_W ei ek]
    simp only [bilinear_add_left, bilinear_add_right]
    change bilinear G₁ (φ y) (Γvec G₁ (φ y) (D ei) (D ej)) (D ek) +
        bilinear G₁ (φ y) (D ej) (Γvec G₁ (φ y) (D ei) (D ek)) +
        bilinear G₁ (φ y) (fderiv ℝ (fun x => fderiv ℝ φ x ej) y ei) (D ek) +
        bilinear G₁ (φ y) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x ek) y ei) =
      bilinear G₁ (φ y) (fderiv ℝ (fun x => fderiv ℝ φ x ej) y ei) (D ek) +
        bilinear G₁ (φ y) (Γvec G₁ (φ y) (D ei) (D ej)) (D ek) +
        (bilinear G₁ (φ y) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x ek) y ei) +
        bilinear G₁ (φ y) (D ej) (Γvec G₁ (φ y) (D ei) (D ek)))
    ring
  have hW_eq_single : ∀ i j : Fin n,
      W (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        Γvec G₂ y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    koszul_unique G₂ y (hG₂_sym y hy) (hG₂_pos y hy) (hG₂_diff y hy) W hW_sym hW_mc
  have hW_lin_l : ∀ a₁ a₂ b, W (a₁ + a₂) b = W a₁ b + W a₂ b := by
    intro a₁ a₂ b
    apply eL.injective
    change D (W (a₁ + a₂) b) = D (W a₁ b + W a₂ b)
    rw [map_add, hD_W, hD_W, hD_W, hD2_eq, hD2_eq, hD2_eq, map_add, map_add]
    ext c
    simp only [PiLp.add_apply]
    change _ + ∑ i, ∑ j, christoffel G₁ (φ y) c i j * (D a₁ i + D a₂ i) * D b j = _
    have hsum : (∑ i, ∑ j, christoffel G₁ (φ y) c i j * (D a₁ i + D a₂ i) * D b j) =
        (∑ i, ∑ j, christoffel G₁ (φ y) c i j * D a₁ i * D b j) +
        (∑ i, ∑ j, christoffel G₁ (φ y) c i j * D a₂ i * D b j) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    simp only [ContinuousLinearMap.add_apply, PiLp.add_apply]
    change _ = (_ + ∑ i, ∑ j, christoffel G₁ (φ y) c i j * D a₁ i * D b j) +
      (_ + ∑ i, ∑ j, christoffel G₁ (φ y) c i j * D a₂ i * D b j)
    ring
  have hW_smul_l : ∀ (r : ℝ) a b, W (r • a) b = r • W a b := by
    intro r a b
    apply eL.injective
    change D (W (r • a) b) = D (r • W a b)
    rw [map_smul, hD_W, hD_W, hD2_eq, hD2_eq, map_smul, map_smul]
    ext c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change _ + ∑ i, ∑ j, christoffel G₁ (φ y) c i j * (r * D a i) * D b j =
      r * (_ + ∑ i, ∑ j, christoffel G₁ (φ y) c i j * D a i * D b j)
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hΓ_lin_l : ∀ a₁ a₂ b, Γvec G₂ y (a₁ + a₂) b = Γvec G₂ y a₁ b + Γvec G₂ y a₂ b := by
    intro a₁ a₂ b; ext c
    simp only [PiLp.add_apply]
    change (∑ i, ∑ j, christoffel G₂ y c i j * (a₁ i + a₂ i) * b j) =
      (∑ i, ∑ j, christoffel G₂ y c i j * a₁ i * b j) +
      (∑ i, ∑ j, christoffel G₂ y c i j * a₂ i * b j)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hΓ_smul_l : ∀ (r : ℝ) a b, Γvec G₂ y (r • a) b = r • Γvec G₂ y a b := by
    intro r a b; ext c
    simp only [PiLp.smul_apply, smul_eq_mul]
    change (∑ i, ∑ j, christoffel G₂ y c i j * (r * a i) * b j) =
      r * ∑ i, ∑ j, christoffel G₂ y c i j * a i * b j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hW_sum_l : ∀ (s : Finset (Fin n)) (f : Fin n → E n) b,
      W (∑ i ∈ s, f i) b = ∑ i ∈ s, W (f i) b := by
    intro s f b
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := hW_smul_l 0 0 b
      simpa using this
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hW_lin_l, ih, Finset.sum_insert ha]
  have hΓ_sum_l : ∀ (s : Finset (Fin n)) (f : Fin n → E n) b,
      Γvec G₂ y (∑ i ∈ s, f i) b = ∑ i ∈ s, Γvec G₂ y (f i) b := by
    intro s f b
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := hΓ_smul_l 0 0 b
      simpa using this
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hΓ_lin_l, ih, Finset.sum_insert ha]
  have hW_eq : W u v = Γvec G₂ y u v := by
    conv_lhs => rw [e_eq_sum_single u, hW_sum_l]
    conv_rhs => rw [e_eq_sum_single u, hΓ_sum_l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW_smul_l, hΓ_smul_l]
    congr 1
    have hsym_ev : ∀ x ∈ U, ∀ i j, G₂ x i j = G₂ x j i := hG₂_sym
    have hΓsym : ∀ a b, Γvec G₂ y a b = Γvec G₂ y b a := by
      intro a b
      ext m
      change (∑ i, ∑ j, christoffel G₂ y m i j * a i * b j) =
        ∑ i, ∑ j, christoffel G₂ y m i j * b i * a j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hcs : christoffel G₂ y m j i = christoffel G₂ y m i j := by
        unfold christoffel
        refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k _ => ?_)
        have hev : (fun x => G₂ x j i) =ᶠ[nhds y] (fun x => G₂ x i j) := by
          filter_upwards [hU.mem_nhds hy] with x hx; exact hsym_ev x hx j i
        rw [coordDeriv_congr_nhds k hev]; ring
      rw [hcs]; ring
    rw [hW_sym, hΓsym]
    conv_lhs => rw [e_eq_sum_single v, hW_sum_l]
    conv_rhs => rw [e_eq_sum_single v, hΓ_sum_l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW_smul_l, hΓ_smul_l, hW_sym, hΓsym, hW_eq_single i j]
  rw [← hW_eq]
  exact hD_W u v

/-- Helper: `Rvec G z e_i e_j e_b` via `covDeriv` of `Γvec`. -/
lemma Rvec_single_eq {n : ℕ} (G : Coefficients n) (z : E n) (i j b : Fin n)
    (hΓ : ∀ a p q, DifferentiableAt ℝ (fun y => christoffel G y a p q) z) :
    Rvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single b 1) =
      fderiv ℝ (fun y => Γvec G y (EuclideanSpace.single j 1) (EuclideanSpace.single b 1)) z
        (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y => Γvec G y (EuclideanSpace.single i 1) (EuclideanSpace.single b 1)) z
        (EuclideanSpace.single j 1) +
      Γvec G z (EuclideanSpace.single i 1)
        (Γvec G z (EuclideanSpace.single j 1) (EuclideanSpace.single b 1)) -
      Γvec G z (EuclideanSpace.single j 1)
        (Γvec G z (EuclideanSpace.single i 1) (EuclideanSpace.single b 1)) := by
  have hΓs : ∀ p q y a,
      (Γvec G y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) a =
        christoffel G y a p q := by
    intro p q y a
    change (∑ r, ∑ s, christoffel G y a r s *
      EuclideanSpace.single p (1 : ℝ) r * EuclideanSpace.single q (1 : ℝ) s) = _
    simp [EuclideanSpace.single_apply]
  have hdiff_Γ : ∀ p q, DifferentiableAt ℝ
      (fun y => Γvec G y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) z := by
    intro p q
    exact differentiableAt_pi_of_coords fun a => by
      simp_rw [hΓs p q _ a]
      exact hΓ a p q
  ext a
  simp only [PiLp.add_apply, PiLp.sub_apply]
  rw [fderiv_pi_apply _ z _ a (hdiff_Γ j b), fderiv_pi_apply _ z _ a (hdiff_Γ i b)]
  simp_rw [hΓs j b _ a, hΓs i b _ a]
  change (∑ p, ∑ q, ∑ r, curvature G z a p q r *
    EuclideanSpace.single i (1 : ℝ) p * EuclideanSpace.single j (1 : ℝ) q *
    EuclideanSpace.single b (1 : ℝ) r) = _
  simp only [EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold curvature
  have hq : ∀ p q,
      (Γvec G z (EuclideanSpace.single p 1)
        (Γvec G z (EuclideanSpace.single q 1) (EuclideanSpace.single b 1))) a =
      ∑ d : Fin n, christoffel G z a p d * christoffel G z d q b := by
    intro p q
    change (∑ r, ∑ d, christoffel G z a r d * EuclideanSpace.single p (1 : ℝ) r *
      (Γvec G z (EuclideanSpace.single q 1) (EuclideanSpace.single b 1)) d) = _
    simp_rw [hΓs q b z]
    simp [EuclideanSpace.single_apply]
  rw [hq i j, hq j i, Finset.sum_sub_distrib]
  change coordDeriv i (fun y => christoffel G y a j b) z -
      coordDeriv j (fun y => christoffel G y a i b) z +
      (∑ d, christoffel G z a i d * christoffel G z d j b -
        ∑ d, christoffel G z a j d * christoffel G z d i b) =
    coordDeriv i (fun y => christoffel G y a j b) z -
      coordDeriv j (fun y => christoffel G y a i b) z +
      ∑ d, christoffel G z a i d * christoffel G z d j b -
      ∑ d, christoffel G z a j d * christoffel G z d i b
  ring

/-- Curvature pullback identity: `Dφ (Rvec G₂ z u v w) = Rvec G₁ (φ z) (Dφ u) (Dφ v) (Dφ w)`. -/
lemma curvature_pullback {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {φ : E n → E n} (hφ : ContDiffOn ℝ ∞ φ U)
    {G₁ G₂ : Coefficients n}
    (hG₁_sym : ∀ y i j, G₁ y i j = G₁ y j i)
    (hG₂_sym : ∀ y ∈ U, ∀ i j, G₂ y i j = G₂ y j i)
    (hG₁_cd : ∀ y ∈ φ '' U, ∀ i j, ContDiffAt ℝ ∞ (fun w => G₁ w i j) y)
    (hG₂_cd : ∀ y ∈ U, ∀ i j, ContDiffAt ℝ ∞ (fun x => G₂ x i j) y)
    (hG₁_pos : ∀ y ∈ φ '' U, ∀ a : E n, a ≠ 0 → 0 < bilinear G₁ y a a)
    (hG₂_pos : ∀ y ∈ U, ∀ a : E n, a ≠ 0 → 0 < bilinear G₂ y a a)
    (hpb : ∀ y ∈ U, ∀ a b : E n,
      bilinear G₂ y a b = bilinear G₁ (φ y) (fderiv ℝ φ y a) (fderiv ℝ φ y b))
    (hinv : ∀ y ∈ U, Function.Bijective (fderiv ℝ φ y))
    {z : E n} (hz : z ∈ U) (u v w : E n) :
    fderiv ℝ φ z (Rvec G₂ z u v w) =
      Rvec G₁ (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z v) (fderiv ℝ φ z w) := by
  have hchr_diff : ∀ {G : Coefficients n} {y : E n},
      (∀ i j, ContDiffAt ℝ ∞ (fun x => G x i j) y) →
      (∀ i j, G y i j = G y j i) →
      (∀ a : E n, a ≠ 0 → 0 < bilinear G y a a) →
      ∀ a p q, DifferentiableAt ℝ (fun x => christoffel G x a p q) y := by
    intro G y hGcd hGsym hGpos a p q
    have hdet : (G y).det ≠ 0 := by
      intro hd
      obtain ⟨v0, hv0, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      let vE : E n := (EuclideanSpace.equiv (Fin n) ℝ).symm v0
      have hvE : vE ≠ 0 := fun h => hv0 (by simpa [vE] using congrArg (EuclideanSpace.equiv (Fin n) ℝ) h)
      have hb : bilinear G y vE vE = 0 := by
        unfold bilinear
        have hz' : ∀ i, ∑ j, G y i j * v0 j = 0 := fun i => congrFun hz0 i
        calc ∑ i, ∑ j, G y i j * vE i * vE j
            = ∑ i, v0 i * (∑ j, G y i j * v0 j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by change G y i j * v0 i * v0 j = _; ring
          _ = 0 := by simp [hz']
      exact lt_irrefl 0 (hb ▸ hGpos vE hvE)
    have hprod_cd : ∀ {s : Finset (Fin n)} {F : Fin n → E n → ℝ},
        (∀ i ∈ s, ContDiffAt ℝ ∞ (F i) y) →
        ContDiffAt ℝ ∞ (fun x => ∏ i ∈ s, F i x) y := by
      intro s F hF
      induction s using Finset.induction_on with
      | empty => simpa using contDiffAt_const
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hF a (Finset.mem_insert_self a s)).mul
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hdet_cd : ContDiffAt ℝ ∞ (fun x => (G x).det) y := by
      have : (fun x => (G x).det) = fun x =>
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, G x (σ i) i := by
        funext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [this]
      exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
        (hprod_cd fun i _ => hGcd (σ i) i)
    have hinv_cd : ∀ c b, ContDiffAt ℝ ∞ (fun x => (G x)⁻¹ c b) y := by
      intro c b
      have h : (fun x => (G x)⁻¹ c b) = fun x => ((G x).det)⁻¹ * (G x).adjugate c b := by
        funext x; simp [Matrix.inv_def, smul_eq_mul]
      rw [h]
      refine (hdet_cd.inv hdet).mul ?_
      have hadj : (fun x => (G x).adjugate c b) = fun x =>
          ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ i : Fin n, (Matrix.updateRow (G x) b (Pi.single c 1)) (σ i) i := by
        funext x
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        simp [Units.smul_def, zsmul_eq_mul]
      rw [hadj]
      refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (hprod_cd fun i _ => ?_)
      by_cases hi : σ i = b
      · simp only [hi, Matrix.updateRow_self]; exact contDiffAt_const
      · simp only [Matrix.updateRow_ne hi]; exact hGcd (σ i) i
    have hcd_diff : ∀ r s t, DifferentiableAt ℝ (fun x => coordDeriv r (fun w => G w s t) x) y := by
      intro r s t
      have hf : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => G w s t)) y :=
        (hGcd s t).fderiv_right (m := ∞) (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single r 1)).differentiableAt.comp
        y (hf.differentiableAt (by simp)))
    unfold christoffel
    exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun b _ =>
      ((hinv_cd a b).differentiableAt (by simp)).mul
        (((hcd_diff p q b).add (hcd_diff q p b)).sub (hcd_diff b p q)))
  have hchr₁_diff : ∀ a p q, DifferentiableAt ℝ (fun w => christoffel G₁ w a p q) (φ z) :=
    hchr_diff (hG₁_cd (φ z) ⟨z, hz, rfl⟩) (hG₁_sym (φ z)) (hG₁_pos (φ z) ⟨z, hz, rfl⟩)
  have hchr₂_diff : ∀ a p q, DifferentiableAt ℝ (fun x => christoffel G₂ x a p q) z :=
    hchr_diff (hG₂_cd z hz) (hG₂_sym z hz) (hG₂_pos z hz)
  have hφ_cd : ContDiffAt ℝ ∞ φ z := hφ.contDiffAt (hU.mem_nhds hz)
  have hDφ_cd : ContDiffAt ℝ ∞ (fderiv ℝ φ) z :=
    hφ_cd.fderiv_right (m := ∞) (by simp)
  have hDφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) z := hDφ_cd.differentiableAt (by simp)
  have hDφ_app_diff : ∀ a : E n, DifferentiableAt ℝ (fun x => fderiv ℝ φ x a) z :=
    fun a => (ContinuousLinearMap.apply ℝ (E n) a).differentiableAt.comp z hDφ_diff
  have hD2_diff : ∀ a : E n, DifferentiableAt ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' a) x) z := by
    intro a
    have hc : ContDiffAt ℝ ∞ (fun x => fderiv ℝ φ x a) z :=
      (ContinuousLinearMap.apply ℝ (E n) a).contDiff.contDiffAt.comp z hDφ_cd
    exact (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  -- Key lemma: Γvec G₁ bilinear + differentiable
  have hΓ₁_diff_arg : ∀ (X Y : E n → E n), DifferentiableAt ℝ X z → DifferentiableAt ℝ Y z →
      ∀ (v : E n),
        fderiv ℝ (fun x => Γvec G₁ (φ x) (X x) (Y x)) z v =
          (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a =>
            ∑ p, ∑ q, ∑ r,
              (fderiv ℝ φ z v) r * coordDeriv r (fun w => christoffel G₁ w a p q) (φ z) *
                X z p * Y z q) +
          Γvec G₁ (φ z) (fderiv ℝ X z v) (Y z) +
          Γvec G₁ (φ z) (X z) (fderiv ℝ Y z v) := by
    intro X Y hX hY v
    have hXc : ∀ p, DifferentiableAt ℝ (fun x => X x p) z :=
      fun p => (hasFDerivAt_coord p (X z)).differentiableAt.comp z hX
    have hYc : ∀ q, DifferentiableAt ℝ (fun x => Y x q) z :=
      fun q => (hasFDerivAt_coord q (Y z)).differentiableAt.comp z hY
    have hcc : ∀ a p q, DifferentiableAt ℝ (fun x => christoffel G₁ (φ x) a p q) z :=
      fun a p q => (hchr₁_diff a p q).comp z (hφ_cd.differentiableAt (by simp))
    have hΓ_diff : DifferentiableAt ℝ (fun x => Γvec G₁ (φ x) (X x) (Y x)) z :=
      differentiableAt_pi_of_coords fun a => by
        change DifferentiableAt ℝ (fun x => ∑ p : Fin n, ∑ q : Fin n,
          christoffel G₁ (φ x) a p q * X x p * Y x q) z
        exact DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((hcc a p q).mul (hXc p)).mul (hYc q)
    ext a
    rw [fderiv_pi_apply _ z v a hΓ_diff]
    have hsum1 : HasFDerivAt
        (fun x => ∑ p : Fin n, ∑ q : Fin n, christoffel G₁ (φ x) a p q * X x p * Y x q)
        (∑ p : Fin n, fderiv ℝ (fun x => ∑ q : Fin n, christoffel G₁ (φ x) a p q * X x p * Y x q) z) z :=
      HasFDerivAt.fun_sum fun p _ =>
        (HasFDerivAt.fun_sum fun q _ =>
          ((hcc a p q).hasFDerivAt.mul (hXc p).hasFDerivAt).mul (hYc q).hasFDerivAt).differentiableAt.hasFDerivAt
    change fderiv ℝ (fun x => ∑ p : Fin n, ∑ q : Fin n, christoffel G₁ (φ x) a p q * X x p * Y x q) z v = _
    rw [hsum1.fderiv, _root_.sum_apply]
    simp only [PiLp.add_apply]
    have hterm : ∀ p q,
        fderiv ℝ (fun x => christoffel G₁ (φ x) a p q * X x p * Y x q) z v =
          (∑ r, (fderiv ℝ φ z v) r * coordDeriv r (fun w => christoffel G₁ w a p q) (φ z)) *
            X z p * Y z q +
          christoffel G₁ (φ z) a p q * (fderiv ℝ X z v) p * Y z q +
          christoffel G₁ (φ z) a p q * X z p * (fderiv ℝ Y z v) q := by
      intro p q
      have ht : HasFDerivAt (fun x => christoffel G₁ (φ x) a p q * X x p * Y x q)
          ((christoffel G₁ (φ z) a p q * X z p) • fderiv ℝ (fun x => Y x q) z +
           Y z q • (christoffel G₁ (φ z) a p q • fderiv ℝ (fun x => X x p) z +
                    X z p • fderiv ℝ (fun x => christoffel G₁ (φ x) a p q) z)) z :=
        ((hcc a p q).hasFDerivAt.mul (hXc p).hasFDerivAt).mul (hYc q).hasFDerivAt
      rw [ht.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hcomp : HasFDerivAt (fun x => christoffel G₁ (φ x) a p q)
          ((fderiv ℝ (fun w => christoffel G₁ w a p q) (φ z)).comp (fderiv ℝ φ z)) z :=
        (hchr₁_diff a p q).hasFDerivAt.comp z (hφ_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
          fderiv_apply_eq_sum_real (fun w => christoffel G₁ w a p q) (φ z) (fderiv ℝ φ z v),
          ← fderiv_pi_apply X z v p hX,
          ← fderiv_pi_apply Y z v q hY]
      have hmul : (∑ r, (fderiv ℝ φ z v) r * coordDeriv r (fun w => christoffel G₁ w a p q) (φ z)) *
            X z p * Y z q =
          (∑ r, (fderiv ℝ φ z v) r * coordDeriv r (fun w => christoffel G₁ w a p q) (φ z)) *
            (X z p * Y z q) := by ring
      rw [hmul]
      ring
    have hsum2 : ∀ p,
        fderiv ℝ (fun x => ∑ q : Fin n, christoffel G₁ (φ x) a p q * X x p * Y x q) z v =
          ∑ q : Fin n, fderiv ℝ (fun x => christoffel G₁ (φ x) a p q * X x p * Y x q) z v := by
      intro p
      have hs : HasFDerivAt (fun x => ∑ q : Fin n, christoffel G₁ (φ x) a p q * X x p * Y x q)
          (∑ q : Fin n, fderiv ℝ (fun x => christoffel G₁ (φ x) a p q * X x p * Y x q) z) z :=
        HasFDerivAt.fun_sum fun q _ =>
          ((hcc a p q).hasFDerivAt.mul (hXc p).hasFDerivAt).mul (hYc q).hasFDerivAt |>.differentiableAt.hasFDerivAt
      rw [hs.fderiv, _root_.sum_apply]
    calc ∑ p : Fin n, (fderiv ℝ (fun x => ∑ q : Fin n, christoffel G₁ (φ x) a p q * X x p * Y x q) z) v
        = ∑ p : Fin n, ∑ q : Fin n, fderiv ℝ (fun x => christoffel G₁ (φ x) a p q * X x p * Y x q) z v :=
            Finset.sum_congr rfl fun p _ => hsum2 p
      _ = ∑ p : Fin n, ∑ q : Fin n,
            ((∑ r, (fderiv ℝ φ z v) r * coordDeriv r (fun w => christoffel G₁ w a p q) (φ z)) *
              X z p * Y z q +
            christoffel G₁ (φ z) a p q * (fderiv ℝ X z v) p * Y z q +
            christoffel G₁ (φ z) a p q * X z p * (fderiv ℝ Y z v) q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hterm p q
      _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_mul]
            rfl
  -- Prove for basis vectors e_i, e_j, e_b
  have hsingle : ∀ i j b : Fin n,
      fderiv ℝ φ z (Rvec G₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single b 1)) =
      Rvec G₁ (φ z) (fderiv ℝ φ z (EuclideanSpace.single i 1))
        (fderiv ℝ φ z (EuclideanSpace.single j 1))
        (fderiv ℝ φ z (EuclideanSpace.single b 1)) := by
    intro i j b
    let ei : E n := EuclideanSpace.single i 1
    let ej : E n := EuclideanSpace.single j 1
    let eb : E n := EuclideanSpace.single b 1
    let D := fderiv ℝ φ z
    -- Local identity for all x ∈ U: D_x (Γ₂_x(p, q)) = D_x(D_x q) p + Γ₁_{φ x}(D_x p, D_x q)
    have hpb_ev : ∀ p q : E n,
        (fun x => fderiv ℝ φ x (Γvec G₂ x p q)) =ᶠ[nhds z]
        (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' q) x p +
          Γvec G₁ (φ x) (fderiv ℝ φ x p) (fderiv ℝ φ x q)) := by
      intro p q
      filter_upwards [hU.mem_nhds hz] with x hx
      exact christoffel_pullback hU hφ hG₁_sym hG₂_sym
        (fun y hy r s => (hG₁_cd y hy r s).differentiableAt (by simp))
        hG₂_pos
        (fun y hy r s => (hG₂_cd y hy r s).differentiableAt (by simp))
        hpb hinv hx p q
    have hdiff_Γ2 : ∀ p q : Fin n,
        DifferentiableAt ℝ (fun x => Γvec G₂ x (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1)) z := by
      intro p q
      refine differentiableAt_pi_of_coords fun a => ?_
      have : (fun x => Γvec G₂ x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) a) =
          fun x => christoffel G₂ x a p q := by
        funext x
        change (∑ r, ∑ s, christoffel G₂ x a r s *
          EuclideanSpace.single p (1 : ℝ) r * EuclideanSpace.single q (1 : ℝ) s) = _
        simp [EuclideanSpace.single_apply]
      rw [this]
      exact hchr₂_diff a p q
    -- Differentiate hpb_ev (ej, eb) in direction ei
    have hkey : ∀ (p q : Fin n),
        fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ x (EuclideanSpace.single q 1) eb)) z
          (EuclideanSpace.single p 1) =
        fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x (EuclideanSpace.single q 1)) z
          (EuclideanSpace.single p 1) +
        (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a =>
          ∑ r, ∑ s, ∑ t,
            (D (EuclideanSpace.single p 1)) t *
              coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
              (D (EuclideanSpace.single q 1)) r * (D eb) s) +
        Γvec G₁ (φ z)
          (fderiv ℝ (fun x => fderiv ℝ φ x (EuclideanSpace.single q 1)) z (EuclideanSpace.single p 1))
          (D eb) +
        Γvec G₁ (φ z)
          (D (EuclideanSpace.single q 1))
          (fderiv ℝ (fun x => fderiv ℝ φ x eb) z (EuclideanSpace.single p 1)) := by
      intro p q
      have hev := (hpb_ev (EuclideanSpace.single q 1) eb).fderiv_eq (𝕜 := ℝ)
      rw [hev]
      have hd1 : DifferentiableAt ℝ
          (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x (EuclideanSpace.single q 1)) z :=
        ((ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single q 1)).differentiableAt
          (x := fderiv ℝ (fun x' => fderiv ℝ φ x' eb) z)).comp z (hD2_diff eb)
      have hd2 : DifferentiableAt ℝ
          (fun x => Γvec G₁ (φ x) (fderiv ℝ φ x (EuclideanSpace.single q 1)) (fderiv ℝ φ x eb)) z := by
        refine differentiableAt_pi_of_coords fun a => ?_
        change DifferentiableAt ℝ (fun x => ∑ r : Fin n, ∑ s : Fin n,
          christoffel G₁ (φ x) a r s * (fderiv ℝ φ x (EuclideanSpace.single q 1)) r *
            (fderiv ℝ φ x eb) s) z
        exact DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ => by
          have hc1 : DifferentiableAt ℝ (fun x => christoffel G₁ (φ x) a r s) z :=
            (hchr₁_diff a r s).comp z (hφ_cd.differentiableAt (by simp))
          have hc2 : DifferentiableAt ℝ (fun x => (fderiv ℝ φ x (EuclideanSpace.single q 1)) r) z :=
            (EuclideanSpace.proj (𝕜 := ℝ) r).differentiableAt.comp z
              (hDφ_app_diff (EuclideanSpace.single q 1))
          have hc3 : DifferentiableAt ℝ (fun x => (fderiv ℝ φ x eb) s) z :=
            (EuclideanSpace.proj (𝕜 := ℝ) s).differentiableAt.comp z (hDφ_app_diff eb)
          exact (hc1.mul hc2).mul hc3
      rw [fderiv_fun_add hd1 hd2, ContinuousLinearMap.add_apply,
          hΓ₁_diff_arg _ _ (hDφ_app_diff _) (hDφ_app_diff _) _]
      abel
    -- Product rule on LHS of hkey
    have hlhs : ∀ (p q : Fin n),
        fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ x (EuclideanSpace.single q 1) eb)) z
          (EuclideanSpace.single p 1) =
        fderiv ℝ φ z (fderiv ℝ (fun x => Γvec G₂ x (EuclideanSpace.single q 1) eb) z
          (EuclideanSpace.single p 1)) +
        fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z (EuclideanSpace.single q 1) eb)) z
          (EuclideanSpace.single p 1) := by
      intro p q
      have hpr := hDφ_diff.hasFDerivAt.clm_apply (hdiff_Γ2 q b).hasFDerivAt
      rw [hpr.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
      congr 1
      have h : HasFDerivAt
          (fun x => fderiv ℝ φ x (Γvec G₂ z (EuclideanSpace.single q 1) eb))
          ((ContinuousLinearMap.apply ℝ (E n) (Γvec G₂ z (EuclideanSpace.single q 1) eb)).comp
            (fderiv ℝ (fderiv ℝ φ) z)) z :=
        (ContinuousLinearMap.apply ℝ (E n) (Γvec G₂ z (EuclideanSpace.single q 1) eb)).hasFDerivAt.comp
          z hDφ_diff.hasFDerivAt
      rw [h.fderiv]
      rfl
    -- Rewrite D (Γ₂ (e_p) (Γ₂ (e_q) e_b)) using christoffel_pullback
    have hquad : ∀ (p q : Fin n),
        D (Γvec G₂ z (EuclideanSpace.single p 1) (Γvec G₂ z (EuclideanSpace.single q 1) eb)) =
        fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z (EuclideanSpace.single q 1) eb)) z
          (EuclideanSpace.single p 1) +
        Γvec G₁ (φ z) (D (EuclideanSpace.single p 1))
          (fderiv ℝ (fun x => fderiv ℝ φ x eb) z (EuclideanSpace.single q 1)) +
        Γvec G₁ (φ z) (D (EuclideanSpace.single p 1))
          (Γvec G₁ (φ z) (D (EuclideanSpace.single q 1)) (D eb)) := by
      intro p q
      have hcp := christoffel_pullback hU hφ hG₁_sym hG₂_sym
        (fun y hy r s => (hG₁_cd y hy r s).differentiableAt (by simp))
        hG₂_pos
        (fun y hy r s => (hG₂_cd y hy r s).differentiableAt (by simp))
        hpb hinv hz (EuclideanSpace.single p 1) (Γvec G₂ z (EuclideanSpace.single q 1) eb)
      have hcp2 := christoffel_pullback hU hφ hG₁_sym hG₂_sym
        (fun y hy r s => (hG₁_cd y hy r s).differentiableAt (by simp))
        hG₂_pos
        (fun y hy r s => (hG₂_cd y hy r s).differentiableAt (by simp))
        hpb hinv hz (EuclideanSpace.single q 1) eb
      rw [hcp, hcp2]
      have hlin : ∀ v1 v2, Γvec G₁ (φ z) (D (EuclideanSpace.single p 1)) (v1 + v2) =
          Γvec G₁ (φ z) (D (EuclideanSpace.single p 1)) v1 +
          Γvec G₁ (φ z) (D (EuclideanSpace.single p 1)) v2 := by
        intro v1 v2; ext a
        simp only [PiLp.add_apply]
        change (∑ r, ∑ s, christoffel G₁ (φ z) a r s * _ * (v1 s + v2 s)) =
          (∑ r, ∑ s, christoffel G₁ (φ z) a r s * _ * v1 s) +
          (∑ r, ∑ s, christoffel G₁ (φ z) a r s * _ * v2 s)
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hlin]
      abel
    -- Symmetry of D²φ and D³φ
    have hD2_sym : ∀ p q : Fin n,
        fderiv ℝ (fun x => fderiv ℝ φ x (EuclideanSpace.single q 1)) z (EuclideanSpace.single p 1) =
        fderiv ℝ (fun x => fderiv ℝ φ x (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1) := by
      intro p q
      have h1 : HasFDerivAt (fun x => fderiv ℝ φ x (EuclideanSpace.single q 1))
          ((ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single q 1)).comp
            (fderiv ℝ (fderiv ℝ φ) z)) z :=
        ((ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single q 1)).hasFDerivAt (x := fderiv ℝ φ z)).comp
          z hDφ_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun x => fderiv ℝ φ x (EuclideanSpace.single p 1))
          ((ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single p 1)).comp
            (fderiv ℝ (fderiv ℝ φ) z)) z :=
        ((ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.single p 1)).hasFDerivAt (x := fderiv ℝ φ z)).comp
          z hDφ_diff.hasFDerivAt
      rw [h1.fderiv, h2.fderiv]
      have h2le : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ ∞ := by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top
      exact (hφ_cd.isSymmSndFDerivAt h2le).eq _ _
    have hD3_sym :
        fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ej) z ei =
        fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei) z ej := by
      have hg_cd : ContDiffAt ℝ ∞ (fun x' => fderiv ℝ φ x' eb) z :=
        (ContinuousLinearMap.apply ℝ (E n) eb).contDiff.contDiffAt.comp z hDφ_cd
      have hgd : DifferentiableAt ℝ (fderiv ℝ (fun x' => fderiv ℝ φ x' eb)) z :=
        (hg_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ej)
          ((ContinuousLinearMap.apply ℝ (E n) ej).comp
            (fderiv ℝ (fderiv ℝ (fun x' => fderiv ℝ φ x' eb)) z)) z :=
        ((ContinuousLinearMap.apply ℝ (E n) ej).hasFDerivAt (x := _)).comp z hgd.hasFDerivAt
      have h2 : HasFDerivAt (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei)
          ((ContinuousLinearMap.apply ℝ (E n) ei).comp
            (fderiv ℝ (fderiv ℝ (fun x' => fderiv ℝ φ x' eb)) z)) z :=
        ((ContinuousLinearMap.apply ℝ (E n) ei).hasFDerivAt (x := _)).comp z hgd.hasFDerivAt
      rw [h1.fderiv, h2.fderiv]
      have h2le : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ ∞ := by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top
      exact (hg_cd.isSymmSndFDerivAt h2le).eq ei ej
    -- Combine via Rvec_single_eq!
    rw [Rvec_single_eq G₂ z i j b hchr₂_diff, map_sub, map_add, map_sub]
    have h1 := (hlhs i j).symm.trans (hkey i j)
    have h2 := (hlhs j i).symm.trans (hkey j i)
    have h3 := hquad i j
    have h4 := hquad j i
    -- Assemble LHS from h1, h2, h3, h4 using abel
    have hsub1 : D (fderiv ℝ (fun x => Γvec G₂ x ej eb) z ei) =
        fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ej) z ei +
        (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a =>
          ∑ r, ∑ s, ∑ t,
            (D ei) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
              (D ej) r * (D eb) s) +
        Γvec G₁ (φ z) (fderiv ℝ (fun x => fderiv ℝ φ x ej) z ei) (D eb) +
        Γvec G₁ (φ z) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ei) -
        fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ej eb)) z ei := by
      have := h1; exact eq_sub_of_add_eq this
    have hsub2 : D (fderiv ℝ (fun x => Γvec G₂ x ei eb) z ej) =
        fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei) z ej +
        (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a =>
          ∑ r, ∑ s, ∑ t,
            (D ej) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
              (D ei) r * (D eb) s) +
        Γvec G₁ (φ z) (fderiv ℝ (fun x => fderiv ℝ φ x ei) z ej) (D eb) +
        Γvec G₁ (φ z) (D ei) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ej) -
        fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ei eb)) z ej := by
      have := h2; exact eq_sub_of_add_eq this
    rw [hsub1, hsub2, h3, h4, hD3_sym, hD2_sym i j]
    -- All D²φ and D³φ cancel!
    ext a
    simp only [PiLp.add_apply, PiLp.sub_apply]
    change _ = ∑ r, ∑ s, ∑ t, curvature G₁ (φ z) a r s t * (D ei) r * (D ej) s * (D eb) t
    unfold curvature
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap1 :
        (∑ r, ∑ s, ∑ t, (D ei) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
          (D ej) r * (D eb) s) =
        (∑ r, ∑ s, ∑ t, coordDeriv r (fun w => christoffel G₁ w a s t) (φ z) *
          (D ei) r * (D ej) s * (D eb) t) := by
      -- LHS (r, s, t) -> (t, r, s) -> rename to (r, s, t)
      trans ∑ t, ∑ r, ∑ s,
          (D ei) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
            (D ej) r * (D eb) s
      · conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun t _ => by ring
    have hswap2 :
        (∑ r, ∑ s, ∑ t, (D ej) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
          (D ei) r * (D eb) s) =
        (∑ r, ∑ s, ∑ t, coordDeriv s (fun w => christoffel G₁ w a r t) (φ z) *
          (D ei) r * (D ej) s * (D eb) t) := by
      -- LHS (r, s, t) -> (r, t, s)
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hswap3 : ∀ (u1 u2 : E n),
        (Γvec G₁ (φ z) u1 (Γvec G₁ (φ z) u2 (D eb))) a =
        ∑ r, ∑ s, ∑ t, (∑ d, christoffel G₁ (φ z) a r d * christoffel G₁ (φ z) d s t) *
          u1 r * u2 s * (D eb) t := by
      intro u1 u2
      change (∑ r, ∑ d, christoffel G₁ (φ z) a r d * u1 r *
        (∑ s, ∑ t, christoffel G₁ (φ z) d s t * u2 s * (D eb) t)) = _
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => by ring
    have hswap3' :
        (Γvec G₁ (φ z) (D ej) (Γvec G₁ (φ z) (D ei) (D eb))) a =
        ∑ r, ∑ s, ∑ t, (∑ d, christoffel G₁ (φ z) a s d * christoffel G₁ (φ z) d r t) *
          (D ei) r * (D ej) s * (D eb) t := by
      rw [hswap3 (D ej) (D ei)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => by ring
    -- First cancel the duplicate D3, Γ₁(D2, D eb), Γ₁(D ej, D2), and fderiv(Dφ(Γ2)) terms
    have hcancel_eq :
        (fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei) z ej a +
          ∑ r, ∑ s, ∑ t, (D ei) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
            (D ej) r * (D eb) s +
          (Γvec G₁ (φ z) (fderiv ℝ (fun x => fderiv ℝ φ x ei) z ej) (D eb)) a +
          (Γvec G₁ (φ z) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ei)) a -
          (fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ej eb)) z ei) a) -
        (fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei) z ej a +
          ∑ r, ∑ s, ∑ t, (D ej) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
            (D ei) r * (D eb) s +
          (Γvec G₁ (φ z) (fderiv ℝ (fun x => fderiv ℝ φ x ei) z ej) (D eb)) a +
          (Γvec G₁ (φ z) (D ei) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ej)) a -
          (fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ei eb)) z ej) a) +
        ((fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ej eb)) z ei) a +
          (Γvec G₁ (φ z) (D ei) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ej)) a +
          (Γvec G₁ (φ z) (D ei) (Γvec G₁ (φ z) (D ej) (D eb))) a) -
        ((fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ei eb)) z ej) a +
          (Γvec G₁ (φ z) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ei)) a +
          (Γvec G₁ (φ z) (D ej) (Γvec G₁ (φ z) (D ei) (D eb))) a) =
        (∑ r, ∑ s, ∑ t, (D ei) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
          (D ej) r * (D eb) s) -
        (∑ r, ∑ s, ∑ t, (D ej) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
          (D ei) r * (D eb) s) +
        (Γvec G₁ (φ z) (D ei) (Γvec G₁ (φ z) (D ej) (D eb))) a -
        (Γvec G₁ (φ z) (D ej) (Γvec G₁ (φ z) (D ei) (D eb))) a := by
      ring
    -- Apply hcancel_eq, then rewrite the 4 sums
    change (fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei) z ej a +
          ∑ r, ∑ s, ∑ t, (D ei) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
            (D ej) r * (D eb) s +
          (Γvec G₁ (φ z) (fderiv ℝ (fun x => fderiv ℝ φ x ei) z ej) (D eb)) a +
          (Γvec G₁ (φ z) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ei)) a -
          (fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ej eb)) z ei) a) -
        (fderiv ℝ (fun x => fderiv ℝ (fun x' => fderiv ℝ φ x' eb) x ei) z ej a +
          ∑ r, ∑ s, ∑ t, (D ej) t * coordDeriv t (fun w => christoffel G₁ w a r s) (φ z) *
            (D ei) r * (D eb) s +
          (Γvec G₁ (φ z) (fderiv ℝ (fun x => fderiv ℝ φ x ei) z ej) (D eb)) a +
          (Γvec G₁ (φ z) (D ei) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ej)) a -
          (fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ei eb)) z ej) a) +
        ((fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ej eb)) z ei) a +
          (Γvec G₁ (φ z) (D ei) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ej)) a +
          (Γvec G₁ (φ z) (D ei) (Γvec G₁ (φ z) (D ej) (D eb))) a) -
        ((fderiv ℝ (fun x => fderiv ℝ φ x (Γvec G₂ z ei eb)) z ej) a +
          (Γvec G₁ (φ z) (D ej) (fderiv ℝ (fun x => fderiv ℝ φ x eb) z ei)) a +
          (Γvec G₁ (φ z) (D ej) (Γvec G₁ (φ z) (D ei) (D eb))) a) = _
    rw [hcancel_eq, hswap1, hswap2, hswap3 (D ei) (D ej), hswap3']
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => by ring
  -- Expand u, v, w in the standard basis
  have hR_add_1 : ∀ (G : Coefficients n) (y : E n) (a₁ a₂ b c : E n),
      Rvec G y (a₁ + a₂) b c = Rvec G y a₁ b c + Rvec G y a₂ b c := by
    intro G y a₁ a₂ b c; ext m
    change (∑ i, ∑ j, ∑ k, curvature G y m i j k * (a₁ i + a₂ i) * b j * c k) = _
    simp only [PiLp.add_apply]
    change _ = (∑ i, ∑ j, ∑ k, curvature G y m i j k * a₁ i * b j * c k) +
      (∑ i, ∑ j, ∑ k, curvature G y m i j k * a₂ i * b j * c k)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR_smul_1 : ∀ (G : Coefficients n) (y : E n) (r : ℝ) (a b c : E n),
      Rvec G y (r • a) b c = r • Rvec G y a b c := by
    intro G y r a b c; ext m
    change (∑ i, ∑ j, ∑ k, curvature G y m i j k * (r * a i) * b j * c k) = _
    simp only [PiLp.smul_apply, smul_eq_mul]
    change _ = r * ∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * c k
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR_add_2 : ∀ (G : Coefficients n) (y : E n) (a b₁ b₂ c : E n),
      Rvec G y a (b₁ + b₂) c = Rvec G y a b₁ c + Rvec G y a b₂ c := by
    intro G y a b₁ b₂ c; ext m
    change (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * (b₁ j + b₂ j) * c k) = _
    simp only [PiLp.add_apply]
    change _ = (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b₁ j * c k) +
      (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b₂ j * c k)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR_smul_2 : ∀ (G : Coefficients n) (y : E n) (r : ℝ) (a b c : E n),
      Rvec G y a (r • b) c = r • Rvec G y a b c := by
    intro G y r a b c; ext m
    change (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * (r * b j) * c k) = _
    simp only [PiLp.smul_apply, smul_eq_mul]
    change _ = r * ∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * c k
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR_add_3 : ∀ (G : Coefficients n) (y : E n) (a b c₁ c₂ : E n),
      Rvec G y a b (c₁ + c₂) = Rvec G y a b c₁ + Rvec G y a b c₂ := by
    intro G y a b c₁ c₂; ext m
    change (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * (c₁ k + c₂ k)) = _
    simp only [PiLp.add_apply]
    change _ = (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * c₁ k) +
      (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * c₂ k)
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR_smul_3 : ∀ (G : Coefficients n) (y : E n) (r : ℝ) (a b c : E n),
      Rvec G y a b (r • c) = r • Rvec G y a b c := by
    intro G y r a b c; ext m
    change (∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * (r * c k)) = _
    simp only [PiLp.smul_apply, smul_eq_mul]
    change _ = r * ∑ i, ∑ j, ∑ k, curvature G y m i j k * a i * b j * c k
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hR_sum_1 : ∀ (G : Coefficients n) (y : E n) (s : Finset (Fin n)) (f : Fin n → E n) b c,
      Rvec G y (∑ i ∈ s, f i) b c = ∑ i ∈ s, Rvec G y (f i) b c := by
    intro G y s f b c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hR_smul_1 G y 0 0 b c
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hR_add_1, ih, Finset.sum_insert ha]
  have hR_sum_2 : ∀ (G : Coefficients n) (y : E n) (s : Finset (Fin n)) a (f : Fin n → E n) c,
      Rvec G y a (∑ j ∈ s, f j) c = ∑ j ∈ s, Rvec G y a (f j) c := by
    intro G y s a f c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hR_smul_2 G y 0 a 0 c
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp, hR_add_2, ih, Finset.sum_insert hp]
  have hR_sum_3 : ∀ (G : Coefficients n) (y : E n) (s : Finset (Fin n)) a b (f : Fin n → E n),
      Rvec G y a b (∑ k ∈ s, f k) = ∑ k ∈ s, Rvec G y a b (f k) := by
    intro G y s a b f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hR_smul_3 G y 0 a b 0
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp, hR_add_3, ih, Finset.sum_insert hp]
  conv_lhs => rw [e_eq_sum_single u, e_eq_sum_single v, e_eq_sum_single w]
  conv_rhs => rw [e_eq_sum_single u, e_eq_sum_single v, e_eq_sum_single w]
  simp only [map_sum, map_smul, hR_sum_1, hR_sum_2, hR_sum_3, hR_smul_1, hR_smul_2, hR_smul_3]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (fun x => x) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (fun x => u i • v j • w b • x) (hsingle i j b)

/-! Part 3: Multiply warped product curvature obstruction -/

/-- For a standard multiply-warped product metric on an open set `W ⊆ E n`,
`curvature G z c₀ p q r = 0` for all fiber indices `p, q, r ≠ c₀`. -/
lemma warped_curvature_base_zero {n k : ℕ} {d : Fin k → ℕ}
    (c₀ : Fin n) (fib : Fin n → Option (Σ i : Fin k, Fin (d i)))
    (hfib_c₀ : fib c₀ = none)
    (hfib_none : ∀ c, fib c = none → c = c₀)
    (hfib_surj : ∀ p : Σ i : Fin k, Fin (d i), ∃ c : Fin n, fib c = some p)
    (hfib_inj : ∀ c₁ c₂ p, fib c₁ = some p → fib c₂ = some p → c₁ = c₂)
    {lo hi : ℝ} {V : (i : Fin k) → Set (E (d i))}
    {G : (i : Fin k) → Coefficients (d i)} {w : Fin k → ℝ → ℝ}
    (hV_open : ∀ i, IsOpen (V i))
    (hG_smooth : ∀ i a b, ContDiffOn ℝ ∞ (fun y => G i y a b) (V i))
    (hG_sym : ∀ i y, y ∈ V i → ∀ a b, G i y a b = G i y b a)
    (hG_pos : ∀ i y, y ∈ V i → ∀ a : E (d i), a ≠ 0 → 0 < bilinear (G i) y a a)
    (hw_smooth : ∀ i, ContDiffOn ℝ ∞ (w i) (Ioo lo hi))
    (hw_pos : ∀ i s, s ∈ Ioo lo hi → 0 < w i s)
    (proj : (i : Fin k) → E n → E (d i))
    (hproj_def : ∀ i y α c, fib c = some ⟨i, α⟩ → (proj i y) α = y c)
    (W : Set (E n)) (hW_open : IsOpen W)
    (hW_mem : ∀ y ∈ W, y c₀ ∈ Ioo lo hi ∧ ∀ i, proj i y ∈ V i)
    (Gm : Coefficients n)
    (hGm_base : ∀ y ∈ W, Gm y c₀ c₀ = 1)
    (hGm_mix1 : ∀ y ∈ W, ∀ c, c ≠ c₀ → Gm y c₀ c = 0)
    (hGm_mix2 : ∀ y ∈ W, ∀ c, c ≠ c₀ → Gm y c c₀ = 0)
    (hGm_fib : ∀ y ∈ W, ∀ c₁ c₂ i₁ α₁ i₂ α₂,
      fib c₁ = some ⟨i₁, α₁⟩ → fib c₂ = some ⟨i₂, α₂⟩ →
      Gm y c₁ c₂ = if h : i₁ = i₂ then
        (w i₁ (y c₀)) ^ 2 * G i₁ (proj i₁ y) α₁ (h ▸ α₂)
      else 0)
    {z : E n} (hz : z ∈ W)
    {p q r : Fin n} (hp : p ≠ c₀) (hq : q ≠ c₀) (hr : r ≠ c₀) :
    curvature Gm z c₀ p q r = 0 := by
  let hproj_cont : ∀ i, E n →L[ℝ] E (d i) := fun i =>
    LinearMap.toContinuousLinearMap
      { toFun := proj i
        map_add' := fun x y => by
          ext α
          obtain ⟨c, hc⟩ := hfib_surj ⟨i, α⟩
          simp [hproj_def i _ α c hc]
        map_smul' := fun r x => by
          ext α
          obtain ⟨c, hc⟩ := hfib_surj ⟨i, α⟩
          simp [hproj_def i _ α c hc] }
  have hproj_eq : ∀ i y, proj i y = hproj_cont i y := fun _ _ => rfl
  have hproj_single_same : ∀ i α c, fib c = some ⟨i, α⟩ →
      proj i (EuclideanSpace.single c 1) = EuclideanSpace.single α 1 := by
    intro i α c hc
    ext β
    obtain ⟨c', hc'⟩ := hfib_surj ⟨i, β⟩
    rw [hproj_def i _ β c' hc']
    simp only [EuclideanSpace.single_apply]
    by_cases hαβ : β = α
    · subst hαβ
      have : c' = c := hfib_inj c' c ⟨i, β⟩ hc' hc
      simp [this]
    · have : c' ≠ c := fun h => hαβ (by
        have := hc'.symm.trans (h ▸ hc)
        exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj this)).2)
      simp [hαβ, this]
  have hproj_single_diff : ∀ i j α c, i ≠ j → fib c = some ⟨j, α⟩ →
      proj i (EuclideanSpace.single c 1) = 0 := by
    intro i j α c hij hc
    ext β
    obtain ⟨c', hc'⟩ := hfib_surj ⟨i, β⟩
    rw [hproj_def i _ β c' hc']
    have hne : c' ≠ c := fun h => hij (Sigma.mk.inj_iff.mp (Option.some.inj (hc'.symm.trans (h ▸ hc)))).1
    simp [EuclideanSpace.single_apply, hne]
  have hcoord_G_comp : ∀ i (g : E (d i) → ℝ) y, DifferentiableAt ℝ g (proj i y) →
      ∀ c j α, fib c = some ⟨j, α⟩ →
      coordDeriv c (fun x => g (proj i x)) y =
        if h : i = j then coordDeriv (h ▸ α) g (proj i y) else 0 := by
    intro i g y hg c j α hc
    unfold coordDeriv
    have hcomp : HasFDerivAt (fun x => g (proj i x))
        ((fderiv ℝ g (proj i y)).comp (hproj_cont i)) y :=
      hg.hasFDerivAt.comp y (hproj_cont i).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ g (proj i y) (proj i (EuclideanSpace.single c 1)) = _
    by_cases h : i = j
    · subst h
      simp only [dite_true]
      rw [hproj_single_same i α c hc]
    · simp only [dif_neg h]
      rw [hproj_single_diff i j α c h hc, map_zero]
  have hcoord_w_fib : ∀ (f : ℝ → ℝ) y, DifferentiableAt ℝ f (y c₀) →
      ∀ c, c ≠ c₀ → coordDeriv c (fun x => f (x c₀)) y = 0 := by
    intro f y hf c hc
    unfold coordDeriv
    have hcomp : HasFDerivAt (fun x => f (x c₀))
        ((fderiv ℝ f (y c₀)).comp (EuclideanSpace.proj (𝕜 := ℝ) c₀)) y :=
      hf.hasFDerivAt.comp y (hasFDerivAt_coord c₀ y)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ f (y c₀) ((EuclideanSpace.single c (1 : ℝ)) c₀) = 0
    simp [EuclideanSpace.single_apply, Ne.symm hc]
  have sum_fib_eq : ∀ (i : Fin k) (F : Fin (d i) → ℝ),
      (∑ b : Fin n, match fib b with
        | some ⟨ib, β⟩ => if h : ib = i then F (h ▸ β) else 0
        | none => 0) = ∑ β : Fin (d i), F β := by
    intro i F
    have hfilt : (∑ b : Fin n, match fib b with
          | some ⟨ib, β⟩ => if h : ib = i then F (h ▸ β) else 0
          | none => 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => ∃ β : Fin (d i), fib b = some ⟨i, β⟩),
          match fib b with
          | some ⟨ib, β⟩ => if h : ib = i then F (h ▸ β) else 0
          | none => 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hb
      cases hfb : fib b with
      | none => rfl
      | some pb =>
        rcases pb with ⟨ib, β⟩
        by_cases hbi : ib = i
        · subst hbi; exact absurd hfb (hb β)
        · simp [hbi]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun β _ => (hfib_surj ⟨i, β⟩).choose)
      (fun β _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, β, (hfib_surj ⟨i, β⟩).choose_spec⟩)
      (fun β₁ _ β₂ _ heq => by
        have h1' := (hfib_surj ⟨i, β₁⟩).choose_spec
        have h2' := (hfib_surj ⟨i, β₂⟩).choose_spec
        rw [heq] at h1'
        exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (h1'.symm.trans h2'))).2)
      (fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨β, hβ⟩ := hb
        exact ⟨β, Finset.mem_univ _, hfib_inj _ _ ⟨i, β⟩ (hfib_surj ⟨i, β⟩).choose_spec hβ⟩)
      (fun β _ => by simp [(hfib_surj ⟨i, β⟩).choose_spec])
  -- Inverse of Gm on W is block diagonal!
  have hGm_inv : ∀ y ∈ W,
      (Gm y)⁻¹ c₀ c₀ = 1 ∧
      (∀ c, c ≠ c₀ → (Gm y)⁻¹ c₀ c = 0 ∧ (Gm y)⁻¹ c c₀ = 0) ∧
      (∀ c₁ c₂ i₁ α₁ i₂ α₂,
        fib c₁ = some ⟨i₁, α₁⟩ → fib c₂ = some ⟨i₂, α₂⟩ →
        (Gm y)⁻¹ c₁ c₂ = if h : i₁ = i₂ then
          ((w i₁ (y c₀)) ^ 2)⁻¹ * (G i₁ (proj i₁ y))⁻¹ α₁ (h ▸ α₂)
        else 0) := by
    intro y hy
    let B : Matrix (Fin n) (Fin n) ℝ := fun c₁ c₂ =>
      match fib c₁, fib c₂ with
      | none, none => 1
      | some ⟨i₁, α₁⟩, some ⟨i₂, α₂⟩ =>
        if h : i₁ = i₂ then
          ((w i₁ (y c₀)) ^ 2)⁻¹ * (G i₁ (proj i₁ y))⁻¹ α₁ (h ▸ α₂)
        else 0
      | _, _ => 0
    have hmul : Gm y * B = 1 := by
      ext c₁ c₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      cases h1 : fib c₁ with
      | none =>
        have hc₁ : c₁ = c₀ := hfib_none c₁ h1
        subst c₁
        cases h2 : fib c₂ with
        | none =>
          have hc₂ : c₂ = c₀ := hfib_none c₂ h2
          subst c₂
          simp only [ite_true]
          rw [Finset.sum_eq_single c₀]
          · simp [hGm_base y hy, B, hfib_c₀]
          · intro b _ hb; simp [hGm_mix1 y hy b hb]
          · intro h; exact absurd (Finset.mem_univ c₀) h
        | some p₂ =>
          have hc₂ : c₂ ≠ c₀ := fun h => by rw [h, hfib_c₀] at h2; cases h2
          simp only [if_neg (Ne.symm hc₂)]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : b = c₀
          · subst hb; simp [B, hfib_c₀, h2]
          · simp [hGm_mix1 y hy b hb]
      | some p₁ =>
        rcases p₁ with ⟨i₁, α₁⟩
        have hc₁ : c₁ ≠ c₀ := fun h => by rw [h, hfib_c₀] at h1; cases h1
        cases h2 : fib c₂ with
        | none =>
          have hc₂ : c₂ = c₀ := hfib_none c₂ h2
          subst c₂
          simp only [if_neg hc₁]
          refine Finset.sum_eq_zero fun b _ => ?_
          cases hb : fib b with
          | none =>
            have hbc : b = c₀ := hfib_none b hb
            subst b; simp [hGm_mix2 y hy c₁ hc₁]
          | some pb => simp [B, hb, h2]
        | some p₂ =>
          rcases p₂ with ⟨i₂, α₂⟩
          have hc₂ : c₂ ≠ c₀ := fun h => by rw [h, hfib_c₀] at h2; cases h2
          by_cases hi : i₁ = i₂
          · subst hi
            have hGinv := matrix_mul_inv_self_of_posDef (G i₁) (proj i₁ y)
              (hG_sym i₁ _ ((hW_mem y hy).2 i₁)) (hG_pos i₁ _ ((hW_mem y hy).2 i₁))
            have hsum_eq : (∑ b : Fin n, Gm y c₁ b * B b c₂) =
                ∑ β : Fin (d i₁), G i₁ (proj i₁ y) α₁ β * (G i₁ (proj i₁ y))⁻¹ β α₂ := by
              have hw_ne : w i₁ (y c₀) ≠ 0 := (hw_pos i₁ _ (hW_mem y hy).1).ne'
              have hterms : ∀ b, Gm y c₁ b * B b c₂ =
                  match fib b with
                  | some ⟨ib, β⟩ =>
                    if h : ib = i₁ then
                      G i₁ (proj i₁ y) α₁ (h ▸ β) * (G i₁ (proj i₁ y))⁻¹ (h ▸ β) α₂
                    else 0
                  | none => 0 := by
                intro b
                cases hb : fib b with
                | none =>
                  have hbc : b = c₀ := hfib_none b hb
                  subst b; simp [hGm_mix2 y hy c₁ hc₁]
                | some pb =>
                  rcases pb with ⟨ib, β⟩
                  rw [hGm_fib y hy c₁ b i₁ α₁ ib β h1 hb]
                  simp only [B, hb, h2]
                  by_cases hbi : ib = i₁
                  · subst hbi; simp only [dite_true]; field_simp [hw_ne]
                  · simp [Ne.symm hbi, hbi]
              simp_rw [hterms]
              exact sum_fib_eq i₁ (fun β => G i₁ (proj i₁ y) α₁ β * (G i₁ (proj i₁ y))⁻¹ β α₂)
            rw [hsum_eq]
            have hent := congrFun (congrFun hGinv α₁) α₂
            simp only [Matrix.mul_apply, Matrix.one_apply] at hent
            rw [hent]
            have hiff : (c₁ = c₂) ↔ (α₁ = α₂) := by
              constructor
              · intro h; subst h
                exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (h1.symm.trans h2))).2
              · intro h; subst h
                exact hfib_inj c₁ c₂ ⟨i₁, α₁⟩ h1 h2
            simp [hiff]
          · have hne : c₁ ≠ c₂ := fun h => hi (Sigma.mk.inj_iff.mp (Option.some.inj (h1.symm.trans (h ▸ h2)))).1
            simp only [if_neg hne]
            refine Finset.sum_eq_zero fun b _ => ?_
            cases hb : fib b with
            | none =>
              have hbc : b = c₀ := hfib_none b hb
              subst b; simp [hGm_mix2 y hy c₁ hc₁]
            | some pb =>
              rcases pb with ⟨ib, β⟩
              rw [hGm_fib y hy c₁ b i₁ α₁ ib β h1 hb]
              simp only [B, hb, h2]
              by_cases h1b : i₁ = ib
              · subst h1b; simp [hi]
              · simp [h1b]
    have hinv_eq : (Gm y)⁻¹ = B := Matrix.inv_eq_right_inv hmul
    rw [hinv_eq]
    refine ⟨by simp [B, hfib_c₀], fun c hc => ?_, fun c₁ c₂ i₁ α₁ i₂ α₂ h1 h2 => by simp [B, h1, h2]⟩
    cases hc' : fib c with
    | none => exact absurd (hfib_none c hc') hc
    | some pc => simp [B, hfib_c₀, hc']
  -- Christoffel symbols for base index c₀ and fiber indices!
  have hchr_base : ∀ y ∈ W, ∀ a b : Fin n, a ≠ c₀ → b ≠ c₀ →
      ∀ ia αa ib αb, fib a = some ⟨ia, αa⟩ → fib b = some ⟨ib, αb⟩ →
      christoffel Gm y c₀ a b =
        if h : ia = ib then
          -(w ia (y c₀) * deriv (w ia) (y c₀)) * G ia (proj ia y) αa (h ▸ αb)
        else 0 := by
    intro y hy a b ha hb ia αa ib αb hfa hfb
    unfold christoffel
    rw [Finset.sum_eq_single c₀]
    · rw [(hGm_inv y hy).1]
      have h1 : coordDeriv a (fun x => Gm x b c₀) y = 0 := by
        have hev : (fun x => Gm x b c₀) =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
          filter_upwards [hW_open.mem_nhds hy] with x hx; exact hGm_mix2 x hx b hb
        rw [coordDeriv_congr_nhds a hev, coordDeriv_const]
      have h2 : coordDeriv b (fun x => Gm x a c₀) y = 0 := by
        have hev : (fun x => Gm x a c₀) =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
          filter_upwards [hW_open.mem_nhds hy] with x hx; exact hGm_mix2 x hx a ha
        rw [coordDeriv_congr_nhds b hev, coordDeriv_const]
      rw [h1, h2]
      have hev3 : (fun x => Gm x a b) =ᶠ[nhds y]
          (fun x => if h : ia = ib then (w ia (x c₀)) ^ 2 * G ia (proj ia x) αa (h ▸ αb) else 0) := by
        filter_upwards [hW_open.mem_nhds hy] with x hx
        exact hGm_fib x hx a b ia αa ib αb hfa hfb
      rw [coordDeriv_congr_nhds c₀ hev3]
      by_cases hi : ia = ib
      · subst hi
        simp only [dite_true]
        have hwd : HasDerivAt (w ia) (deriv (w ia) (y c₀)) (y c₀) :=
          ((hw_smooth ia).contDiffAt ((isOpen_Ioo).mem_nhds (hW_mem y hy).1)
            |>.differentiableAt (by simp)).hasDerivAt
        have hw2 : DifferentiableAt ℝ (fun x : E n => (w ia (x c₀)) ^ 2) y :=
          (hwd.differentiableAt.comp y (hasFDerivAt_coord c₀ y).differentiableAt).pow 2
        have hGdiff : DifferentiableAt ℝ (fun x : E n => G ia (proj ia x) αa αb) y :=
          (((hG_smooth ia αa αb).contDiffAt ((hV_open ia).mem_nhds ((hW_mem y hy).2 ia))).differentiableAt
            (by simp)).comp y (hproj_cont ia).differentiableAt
        rw [coordDeriv_mul c₀ hw2 hGdiff]
        have hdG : coordDeriv c₀ (fun x : E n => G ia (proj ia x) αa αb) y = 0 := by
          unfold coordDeriv
          have hc : HasFDerivAt (fun x : E n => G ia (proj ia x) αa αb)
              ((fderiv ℝ (fun q => G ia q αa αb) (proj ia y)).comp (hproj_cont ia)) y :=
            (((hG_smooth ia αa αb).contDiffAt
              ((hV_open ia).mem_nhds ((hW_mem y hy).2 ia))).differentiableAt (by simp)).hasFDerivAt.comp
              y (hproj_cont ia).hasFDerivAt
          rw [hc.fderiv, ContinuousLinearMap.comp_apply]
          have h0 : proj ia (EuclideanSpace.single c₀ 1) = 0 := by
            ext β
            obtain ⟨c', hc'⟩ := hfib_surj ⟨ia, β⟩
            rw [hproj_def ia _ β c' hc']
            have hne : c' ≠ c₀ := fun h => by rw [h, hfib_c₀] at hc'; cases hc'
            simp [PiLp.single_apply, hne]
          change fderiv ℝ _ (proj ia y) (proj ia (EuclideanSpace.single c₀ 1)) = 0
          rw [h0, map_zero]
        have hdw2 : coordDeriv c₀ (fun x : E n => (w ia (x c₀)) ^ 2) y =
            2 * w ia (y c₀) * deriv (w ia) (y c₀) := by
          unfold coordDeriv
          have h1 : HasFDerivAt (fun x : E n => (w ia (x c₀)) ^ 2) _ y :=
            (hwd.comp_hasFDerivAt y (hasFDerivAt_coord c₀ y)).pow 2
          rw [h1.fderiv]
          simp [nsmul_eq_mul, PiLp.single_apply, eq_comm]
        rw [hdG, hdw2]
        ring
      · simp only [dif_neg hi, coordDeriv_const]
        ring
    · intro d _ hd
      rw [((hGm_inv y hy).2.1 d hd).1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  have hchr_fib_zero_diff : ∀ y ∈ W, ∀ a b : Fin n, a ≠ c₀ → b ≠ c₀ →
      ∀ ia αa ib αb, fib a = some ⟨ia, αa⟩ → fib b = some ⟨ib, αb⟩ →
      ∀ d : Fin n, d ≠ c₀ →
      ∀ id αd, fib d = some ⟨id, αd⟩ →
      christoffel Gm y d a b =
        if h1 : id = ia then
          if h2 : ia = ib then
            christoffel (G ia) (proj ia y) (h1 ▸ αd) αa (h2 ▸ αb)
          else 0
        else 0 := by
    intro y hy a b ha hb ia αa ib αb hfa hfb idx hidx id αd hfd
    unfold christoffel
    have hinv_id := (hGm_inv y hy).2.2
    have hsum : (∑ c : Fin n, (Gm y)⁻¹ idx c *
        (coordDeriv a (fun x => Gm x b c) y +
         coordDeriv b (fun x => Gm x a c) y -
         coordDeriv c (fun x => Gm x a b) y)) =
      if h1 : id = ia then
        if h2 : ia = ib then
          ∑ β : Fin (d ia), (G ia (proj ia y))⁻¹ (h1 ▸ αd) β *
            (coordDeriv αa (fun u => G ia u (h2 ▸ αb) β) (proj ia y) +
             coordDeriv (h2 ▸ αb) (fun u => G ia u αa β) (proj ia y) -
             coordDeriv β (fun u => G ia u αa (h2 ▸ αb)) (proj ia y))
        else 0
      else 0 := by
      -- Only terms with fib c = some ⟨id, β⟩ survive!
      have hcd_Gm : ∀ u v c iu αu iv αv ic αc,
          fib u = some ⟨iu, αu⟩ → fib v = some ⟨iv, αv⟩ → fib c = some ⟨ic, αc⟩ →
          coordDeriv u (fun x => Gm x v c) y =
            if h1 : iv = ic then
              if h2 : iu = iv then
                (w iv (y c₀)) ^ 2 * coordDeriv (h2 ▸ αu) (fun q => G iv q αv (h1 ▸ αc)) (proj iv y)
              else 0
            else 0 := by
        intro u v c iu αu iv αv ic αc hfu hfv hfc
        have hu_ne : u ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfu; cases hfu
        have hev : (fun x => Gm x v c) =ᶠ[nhds y]
            (fun x => if h : iv = ic then (w iv (x c₀)) ^ 2 * G iv (proj iv x) αv (h ▸ αc) else 0) := by
          filter_upwards [hW_open.mem_nhds hy] with x hx
          exact hGm_fib x hx v c iv αv ic αc hfv hfc
        rw [coordDeriv_congr_nhds u hev]
        by_cases hvc : iv = ic
        · subst hvc
          simp only [dite_true]
          have hw_diff : DifferentiableAt ℝ (fun x : E n => (w iv (x c₀)) ^ 2) y :=
            (((hw_smooth iv).contDiffAt (isOpen_Ioo.mem_nhds (hW_mem y hy).1)).differentiableAt
              (by simp) |>.comp y (hasFDerivAt_coord c₀ y).differentiableAt).pow 2
          have hGd : DifferentiableAt ℝ (fun u' => G iv u' αv αc) (proj iv y) :=
            ((hG_smooth iv αv αc).contDiffAt ((hV_open iv).mem_nhds ((hW_mem y hy).2 iv))).differentiableAt
              (by simp)
          have hGc : DifferentiableAt ℝ (fun x => G iv (proj iv x) αv αc) y :=
            hGd.comp y (hproj_cont iv).differentiableAt
          rw [coordDeriv_mul u hw_diff hGc,
              hcoord_w_fib (fun s => (w iv s) ^ 2) y
                (((hw_smooth iv).contDiffAt (isOpen_Ioo.mem_nhds (hW_mem y hy).1)).differentiableAt
                  (by simp) |>.pow 2) u hu_ne,
              zero_mul, zero_add,
              hcoord_G_comp iv (fun u' => G iv u' αv αc) y hGd u iu αu hfu]
          by_cases huv : iv = iu
          · subst huv; simp
          · simp [huv, Ne.symm huv]
        · simp [hvc, coordDeriv_const]
      by_cases h1 : id = ia
      · subst h1
        by_cases h2 : id = ib
        · subst h2
          simp only [dite_true]
          have hw_ne : w id (y c₀) ≠ 0 := (hw_pos id _ (hW_mem y hy).1).ne'
          calc ∑ c : Fin n, (Gm y)⁻¹ idx c *
                (coordDeriv a (fun x => Gm x b c) y +
                 coordDeriv b (fun x => Gm x a c) y -
                 coordDeriv c (fun x => Gm x a b) y)
              = ∑ c : Fin n, match fib c with
                | some ⟨ic, αc⟩ =>
                  if h : id = ic then
                    (G id (proj id y))⁻¹ αd (h ▸ αc) *
                      (coordDeriv αa (fun q => G id q αb (h ▸ αc)) (proj id y) +
                       coordDeriv αb (fun q => G id q αa (h ▸ αc)) (proj id y) -
                       coordDeriv (h ▸ αc) (fun q => G id q αa αb) (proj id y))
                  else 0
                | none => 0 := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  cases hc : fib c with
                  | none =>
                    have hcc := hfib_none c hc; subst hcc
                    rw [((hGm_inv y hy).2.1 idx hidx).2, zero_mul]
                  | some pc =>
                    rcases pc with ⟨ic, αc⟩
                    rw [hinv_id idx c id αd ic αc hfd hc,
                        hcd_Gm a b c id αa id αb ic αc hfa hfb hc,
                        hcd_Gm b a c id αb id αa ic αc hfb hfa hc,
                        hcd_Gm c a b ic αc id αa id αb hc hfa hfb]
                    by_cases hic : id = ic
                    · subst hic; simp only [dite_true]; field_simp [hw_ne]
                    · simp [hic, Ne.symm hic]
            _ = _ := by
                have heq_f : ∀ c : Fin n,
                    (match fib c with
                    | some ⟨ic, αc⟩ =>
                      if h : id = ic then
                        (G id (proj id y))⁻¹ αd (h ▸ αc) *
                          (coordDeriv αa (fun q => G id q αb (h ▸ αc)) (proj id y) +
                           coordDeriv αb (fun q => G id q αa (h ▸ αc)) (proj id y) -
                           coordDeriv (h ▸ αc) (fun q => G id q αa αb) (proj id y))
                      else 0
                    | none => 0) =
                    (match fib c with
                    | some ⟨ic, αc⟩ =>
                      if h : ic = id then
                        (G id (proj id y))⁻¹ αd (h ▸ αc) *
                          (coordDeriv αa (fun q => G id q αb (h ▸ αc)) (proj id y) +
                           coordDeriv αb (fun q => G id q αa (h ▸ αc)) (proj id y) -
                           coordDeriv (h ▸ αc) (fun q => G id q αa αb) (proj id y))
                      else 0
                    | none => 0) := by
                  intro c; cases fib c with
                  | none => rfl
                  | some pc =>
                    rcases pc with ⟨ic, αc⟩
                    by_cases h : ic = id
                    · subst h; simp
                    · simp [h, Ne.symm h]
                simp_rw [heq_f]
                exact sum_fib_eq id (fun β =>
                  (G id (proj id y))⁻¹ αd β *
                    (coordDeriv αa (fun q => G id q αb β) (proj id y) +
                     coordDeriv αb (fun q => G id q αa β) (proj id y) -
                     coordDeriv β (fun q => G id q αa αb) (proj id y)))
        · simp only [dite_true, dif_neg h2]
          refine Finset.sum_eq_zero fun c _ => ?_
          cases hc : fib c with
          | none =>
            have hcc := hfib_none c hc; subst hcc
            rw [((hGm_inv y hy).2.1 idx hidx).2, zero_mul]
          | some pc =>
            rcases pc with ⟨ic, αc⟩
            rw [hinv_id idx c id αd ic αc hfd hc,
                hcd_Gm a b c id αa ib αb ic αc hfa hfb hc,
                hcd_Gm b a c ib αb id αa ic αc hfb hfa hc,
                hcd_Gm c a b ic αc id αa ib αb hc hfa hfb]
            by_cases hic : id = ic
            · subst hic; simp [h2, Ne.symm h2]
            · simp [hic]
      · simp only [dif_neg h1]
        refine Finset.sum_eq_zero fun c _ => ?_
        cases hc : fib c with
        | none =>
          have hcc := hfib_none c hc; subst hcc
          rw [((hGm_inv y hy).2.1 idx hidx).2, zero_mul]
        | some pc =>
          rcases pc with ⟨ic, αc⟩
          rw [hinv_id idx c id αd ic αc hfd hc,
              hcd_Gm a b c ia αa ib αb ic αc hfa hfb hc,
              hcd_Gm b a c ib αb ia αa ic αc hfb hfa hc,
              hcd_Gm c a b ic αc ia αa ib αb hc hfa hfb]
          by_cases hic : id = ic
          · subst hic; simp [h1, Ne.symm h1]
            intro h h'; exact absurd (h'.trans h).symm h1
          · simp [hic]
    rw [hsum]
    split_ifs <;> simp [christoffel]
  have hchr_base_c0 : ∀ u : Fin n, u ≠ c₀ → christoffel Gm z c₀ c₀ u = 0 := by
    intro u hu
    unfold christoffel
    rw [Finset.sum_eq_single c₀]
    · have h1 : coordDeriv c₀ (fun x => Gm x u c₀) z = 0 := by
        have hev : (fun x => Gm x u c₀) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
          filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_mix2 x hx u hu
        rw [coordDeriv_congr_nhds c₀ hev, coordDeriv_const]
      have h2 : coordDeriv u (fun x => Gm x c₀ c₀) z = 0 := by
        have hev : (fun x => Gm x c₀ c₀) =ᶠ[nhds z] (fun _ => (1 : ℝ)) := by
          filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_base x hx
        rw [coordDeriv_congr_nhds u hev, coordDeriv_const]
      have h3 : coordDeriv c₀ (fun x => Gm x c₀ u) z = 0 := by
        have hev : (fun x => Gm x c₀ u) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
          filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_mix1 x hx u hu
        rw [coordDeriv_congr_nhds c₀ hev, coordDeriv_const]
      rw [h1, h2, h3]; ring
    · intro d _ hd
      rw [((hGm_inv z hz).2.1 d hd).1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c₀) h
  -- Now prove curvature Gm z c₀ p q r = 0!
  cases hfp : fib p with
  | none => exact absurd (hfib_none p hfp) hp
  | some pp =>
    rcases pp with ⟨ip, αp⟩
    cases hfq : fib q with
    | none => exact absurd (hfib_none q hfq) hq
    | some pq =>
      rcases pq with ⟨iq, αq⟩
      cases hfr : fib r with
      | none => exact absurd (hfib_none r hfr) hr
      | some pr =>
        rcases pr with ⟨ir, αr⟩
        unfold curvature
        have hchr_term : ∀ u v iu αu iv αv,
            fib u = some ⟨iu, αu⟩ → fib v = some ⟨iv, αv⟩ →
            (fun y => christoffel Gm y c₀ u v) =ᶠ[nhds z]
            (fun y => if h : iu = iv then
              -(w iu (y c₀) * deriv (w iu) (y c₀)) * G iu (proj iu y) αu (h ▸ αv)
            else 0) := by
          intro u v iu αu iv αv hfu hfv
          have hu : u ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfu; cases hfu
          have hv : v ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfv; cases hfv
          filter_upwards [hW_open.mem_nhds hz] with y hy
          exact hchr_base y hy u v hu hv iu αu iv αv hfu hfv
        have hcd_chr : ∀ s u v is αs iu αu iv αv,
            fib s = some ⟨is, αs⟩ → fib u = some ⟨iu, αu⟩ → fib v = some ⟨iv, αv⟩ →
            coordDeriv s (fun y => christoffel Gm y c₀ u v) z =
              if h1 : iu = iv then
                if h2 : iu = is then
                  -(w iu (z c₀) * deriv (w iu) (z c₀)) *
                    coordDeriv (h2 ▸ αs) (fun q => G iu q αu (h1 ▸ αv)) (proj iu z)
                else 0
              else 0 := by
          intro s u v is αs iu αu iv αv hfs hfu hfv
          have hs_ne : s ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfs; cases hfs
          rw [coordDeriv_congr_nhds s (hchr_term u v iu αu iv αv hfu hfv)]
          by_cases huv : iu = iv
          · subst huv
            simp only [dite_true]
            have hderiv_diff : ∀ (iu : Fin k), DifferentiableAt ℝ (deriv (w iu)) (z c₀) := by
              intro iu
              have h1 := ((hw_smooth iu).contDiffAt (isOpen_Ioo.mem_nhds (hW_mem z hz).1))
              have hf : deriv (w iu) = fun t => fderiv ℝ (w iu) t 1 := by
                funext t
                change deriv (w iu) t = fderiv ℝ (w iu) t 1
                rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
              rw [hf]
              exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp _
                ((h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
            have hwd : DifferentiableAt ℝ (fun y : E n => -(w iu (y c₀) * deriv (w iu) (y c₀))) z := by
              have h1 := ((hw_smooth iu).contDiffAt (isOpen_Ioo.mem_nhds (hW_mem z hz).1))
              have h2 := h1.differentiableAt (by simp)
              have h3 := hderiv_diff iu
              exact ((h2.comp z (hasFDerivAt_coord c₀ z).differentiableAt).mul
                (h3.comp z (hasFDerivAt_coord c₀ z).differentiableAt)).neg
            have hGd : DifferentiableAt ℝ (fun q => G iu q αu αv) (proj iu z) :=
              ((hG_smooth iu αu αv).contDiffAt ((hV_open iu).mem_nhds ((hW_mem z hz).2 iu))).differentiableAt
                (by simp)
            have hGc : DifferentiableAt ℝ (fun x => G iu (proj iu x) αu αv) z :=
              hGd.comp z (hproj_cont iu).differentiableAt
            rw [coordDeriv_mul s hwd hGc]
            have hdw0 : coordDeriv s (fun y : E n => -(w iu (y c₀) * deriv (w iu) (y c₀))) z = 0 :=
              hcoord_w_fib (fun t => -(w iu t * deriv (w iu) t)) z
                (by
                  have h1 := ((hw_smooth iu).contDiffAt (isOpen_Ioo.mem_nhds (hW_mem z hz).1))
                  exact ((h1.differentiableAt (by simp)).mul (hderiv_diff iu)).neg) s hs_ne
            rw [hdw0, zero_mul, zero_add, hcoord_G_comp iu _ z hGd s is αs hfs]
            by_cases his : iu = is
            · subst his; simp
            · simp [his]
          · simp [huv, coordDeriv_const]
        -- Helper for the sum term
        have hsum_term : ∀ s u v is αs iu αu iv αv,
            fib s = some ⟨is, αs⟩ → fib u = some ⟨iu, αu⟩ → fib v = some ⟨iv, αv⟩ →
            (∑ d : Fin n, christoffel Gm z c₀ s d * christoffel Gm z d u v) =
              if h1 : is = iu then
                if h2 : iu = iv then
                  -(w iu (z c₀) * deriv (w iu) (z c₀)) *
                    (1 / 2 : ℝ) *
                    (coordDeriv αu (fun q => G iu q (h2 ▸ αv) (h1 ▸ αs)) (proj iu z) +
                     coordDeriv (h2 ▸ αv) (fun q => G iu q αu (h1 ▸ αs)) (proj iu z) -
                     coordDeriv (h1 ▸ αs) (fun q => G iu q αu (h2 ▸ αv)) (proj iu z))
                else 0
              else 0 := by
          intro s u v is αs iu αu iv αv hfs hfu hfv
          have hs_ne : s ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfs; cases hfs
          have hu_ne : u ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfu; cases hfu
          have hv_ne : v ≠ c₀ := fun h => by rw [h, hfib_c₀] at hfv; cases hfv
          by_cases h1 : is = iu
          · subst h1
            by_cases h2 : is = iv
            · subst h2
              simp only [dite_true]
              -- Pull factor out and use matrix_mul_inv_self_of_posDef
              have hGm_sum : (∑ d : Fin n, christoffel Gm z c₀ s d * christoffel Gm z d u v) =
                  -(w is (z c₀) * deriv (w is) (z c₀)) *
                    ∑ β : Fin (d is), G is (proj is z) αs β *
                      christoffel (G is) (proj is z) β αu αv := by
                have hterms : ∀ d : Fin n,
                    christoffel Gm z c₀ s d * christoffel Gm z d u v =
                    -(w is (z c₀) * deriv (w is) (z c₀)) *
                      match fib d with
                      | some ⟨id, β⟩ =>
                        if h : id = is then
                          G is (proj is z) αs (h ▸ β) *
                            christoffel (G is) (proj is z) (h ▸ β) αu αv
                        else 0
                      | none => 0 := by
                  intro d
                  by_cases hd : d = c₀
                  · subst d
                    have h0 : christoffel Gm z c₀ s c₀ = 0 := by
                      unfold christoffel
                      rw [Finset.sum_eq_single c₀]
                      · have h1 : coordDeriv s (fun x => Gm x c₀ c₀) z = 0 := by
                          have hev : (fun x => Gm x c₀ c₀) =ᶠ[nhds z] (fun _ => (1 : ℝ)) := by
                            filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_base x hx
                          rw [coordDeriv_congr_nhds s hev, coordDeriv_const]
                        have h2 : coordDeriv c₀ (fun x => Gm x s c₀) z = 0 := by
                          have hev : (fun x => Gm x s c₀) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
                            filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_mix2 x hx s hs_ne
                          rw [coordDeriv_congr_nhds c₀ hev, coordDeriv_const]
                        rw [h1, h2]; ring
                      · intro c _ hc; rw [((hGm_inv z hz).2.1 c hc).1, zero_mul]
                      · intro h; exact absurd (Finset.mem_univ c₀) h
                    simp [h0, hfib_c₀]
                  · cases hfd : fib d with
                    | none => exact absurd (hfib_none d hfd) hd
                    | some pd =>
                      rcases pd with ⟨id, β⟩
                      rw [hchr_base z hz s d hs_ne hd is αs id β hfs hfd,
                          hchr_fib_zero_diff z hz u v hu_ne hv_ne is αu is αv hfu hfv d hd id β hfd]
                      by_cases hid : id = is
                      · subst hid; simp [mul_assoc]
                      · simp [hid, Ne.symm hid]
                simp_rw [hterms, ← Finset.mul_sum]
                congr 1
                exact sum_fib_eq is (fun β =>
                  G is (proj is z) αs β * christoffel (G is) (proj is z) β αu αv)
              rw [hGm_sum]
              rw [show -(w is (z c₀) * deriv (w is) (z c₀)) * (1 / 2 : ℝ) *
                    (coordDeriv αu (fun q => G is q αv αs) (proj is z) +
                     coordDeriv αv (fun q => G is q αu αs) (proj is z) -
                     coordDeriv αs (fun q => G is q αu αv) (proj is z)) =
                  -(w is (z c₀) * deriv (w is) (z c₀)) *
                    ((1 / 2 : ℝ) *
                    (coordDeriv αu (fun q => G is q αv αs) (proj is z) +
                     coordDeriv αv (fun q => G is q αu αs) (proj is z) -
                     coordDeriv αs (fun q => G is q αu αv) (proj is z))) by ring]
              congr 1
              unfold christoffel
              have hinv := matrix_mul_inv_self_of_posDef (G is) (proj is z)
                (hG_sym is _ ((hW_mem z hz).2 is)) (hG_pos is _ ((hW_mem z hz).2 is))
              calc ∑ β : Fin (d is), G is (proj is z) αs β *
                    ((1 / 2 : ℝ) * ∑ γ : Fin (d is), (G is (proj is z))⁻¹ β γ *
                      (coordDeriv αu (fun q => G is q αv γ) (proj is z) +
                       coordDeriv αv (fun q => G is q αu γ) (proj is z) -
                       coordDeriv γ (fun q => G is q αu αv) (proj is z)))
                  = (1 / 2 : ℝ) * ∑ γ : Fin (d is),
                      (∑ β : Fin (d is), G is (proj is z) αs β * (G is (proj is z))⁻¹ β γ) *
                      (coordDeriv αu (fun q => G is q αv γ) (proj is z) +
                       coordDeriv αv (fun q => G is q αu γ) (proj is z) -
                       coordDeriv γ (fun q => G is q αu αv) (proj is z)) := by
                      simp only [Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => by ring
                _ = (1 / 2 : ℝ) * ∑ γ : Fin (d is), (if αs = γ then (1 : ℝ) else 0) *
                      (coordDeriv αu (fun q => G is q αv γ) (proj is z) +
                       coordDeriv αv (fun q => G is q αu γ) (proj is z) -
                       coordDeriv γ (fun q => G is q αu αv) (proj is z)) := by
                      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun γ _ => ?_)
                      have hent := congrFun (congrFun hinv αs) γ
                      simp only [Matrix.mul_apply, Matrix.one_apply] at hent
                      rw [hent]
                _ = _ := by simp
            · simp only [dite_true, dif_neg h2]
              refine Finset.sum_eq_zero fun d _ => ?_
              by_cases hd : d = c₀
              · subst d
                have h0 : christoffel Gm z c₀ s c₀ = 0 := by
                  unfold christoffel
                  rw [Finset.sum_eq_single c₀]
                  · have h1 : coordDeriv s (fun x => Gm x c₀ c₀) z = 0 := by
                      have hev : (fun x => Gm x c₀ c₀) =ᶠ[nhds z] (fun _ => (1 : ℝ)) := by
                        filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_base x hx
                      rw [coordDeriv_congr_nhds s hev, coordDeriv_const]
                    have h2 : coordDeriv c₀ (fun x => Gm x s c₀) z = 0 := by
                      have hev : (fun x => Gm x s c₀) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
                        filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_mix2 x hx s hs_ne
                      rw [coordDeriv_congr_nhds c₀ hev, coordDeriv_const]
                    have h3 : coordDeriv c₀ (fun x => Gm x s c₀) z = 0 := h2
                    rw [h1, h2]; ring
                  · intro c _ hc; rw [((hGm_inv z hz).2.1 c hc).1, zero_mul]
                  · intro h; exact absurd (Finset.mem_univ c₀) h
                rw [h0, zero_mul]
              · cases hfd : fib d with
                | none => exact absurd (hfib_none d hfd) hd
                | some pd =>
                  rcases pd with ⟨id, αd⟩
                  rw [hchr_fib_zero_diff z hz u v hu_ne hv_ne is αu iv αv hfu hfv d hd id αd hfd]
                  simp [h2]
          · simp only [dif_neg h1]
            refine Finset.sum_eq_zero fun d _ => ?_
            by_cases hd : d = c₀
            · subst d
              have h0 : christoffel Gm z c₀ s c₀ = 0 := by
                unfold christoffel
                rw [Finset.sum_eq_single c₀]
                · have h1 : coordDeriv s (fun x => Gm x c₀ c₀) z = 0 := by
                    have hev : (fun x => Gm x c₀ c₀) =ᶠ[nhds z] (fun _ => (1 : ℝ)) := by
                      filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_base x hx
                    rw [coordDeriv_congr_nhds s hev, coordDeriv_const]
                  have h2 : coordDeriv c₀ (fun x => Gm x s c₀) z = 0 := by
                    have hev : (fun x => Gm x s c₀) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
                      filter_upwards [hW_open.mem_nhds hz] with x hx; exact hGm_mix2 x hx s hs_ne
                    rw [coordDeriv_congr_nhds c₀ hev, coordDeriv_const]
                  rw [h1, h2]; ring
                · intro c _ hc; rw [((hGm_inv z hz).2.1 c hc).1, zero_mul]
                · intro h; exact absurd (Finset.mem_univ c₀) h
              rw [h0, zero_mul]
            · cases hfd : fib d with
              | none => exact absurd (hfib_none d hfd) hd
              | some pd =>
                rcases pd with ⟨id, αd⟩
                rw [hchr_base z hz s d hs_ne hd is αs id αd hfs hfd,
                    hchr_fib_zero_diff z hz u v hu_ne hv_ne iu αu iv αv hfu hfv d hd id αd hfd]
                by_cases hsid : is = id
                · subst hsid; simp [h1]
                · simp [hsid]
        rw [hcd_chr p q r ip αp iq αq ir αr hfp hfq hfr,
            hcd_chr q p r iq αq ip αp ir αr hfq hfp hfr,
            Finset.sum_sub_distrib,
            hsum_term p q r ip αp iq αq ir αr hfp hfq hfr,
            hsum_term q p r iq αq ip αp ir αr hfq hfp hfr]
        by_cases hpq : ip = iq
        · subst hpq
          by_cases hqr : ip = ir
          · subst hqr
            simp only [dite_true]
            have hsym_ev : ∀ a b c : Fin (d ip),
                coordDeriv a (fun q => G ip q c b) (proj ip z) =
                  coordDeriv a (fun q => G ip q b c) (proj ip z) := by
              intro a b c
              have hev : (fun q => G ip q c b) =ᶠ[nhds (proj ip z)] (fun q => G ip q b c) := by
                filter_upwards [(hV_open ip).mem_nhds ((hW_mem z hz).2 ip)] with q hq
                exact hG_sym ip q hq c b
              exact coordDeriv_congr_nhds a hev
            rw [hsym_ev αp αr αq, hsym_ev αq αr αp, hsym_ev αr αq αp]
            ring
          · simp [hqr, Ne.symm hqr]
        · simp [hpq, Ne.symm hpq]

/-! Part 4: The explicit Ricci-flat 4-metric G₁ -/

def eTerm (c : ℝ) (m : ℕ) (k : ℝ) (z : E 4) : ℝ :=
  c * (z 1) ^ m * Real.exp (k * z 0)

def G₁ (z : E 4) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => eTerm 1 2 (-1) z + eTerm 1 0 3 z
  | 0, 1 => eTerm (-1) 1 (-1) z
  | 1, 0 => eTerm (-1) 1 (-1) z
  | 1, 1 => eTerm 1 0 (-1) z
  | 2, 2 => eTerm 1 2 (-3) z + eTerm 1 0 1 z
  | 2, 3 => eTerm (-1) 1 (-2) z
  | 3, 2 => eTerm (-1) 1 (-2) z
  | 3, 3 => eTerm 1 0 (-1) z
  | _, _ => 0

def G₁inv (z : E 4) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => eTerm 1 0 (-3) z
  | 0, 1 => eTerm 1 1 (-3) z
  | 1, 0 => eTerm 1 1 (-3) z
  | 1, 1 => eTerm 1 2 (-3) z + eTerm 1 0 1 z
  | 2, 2 => eTerm 1 0 (-1) z
  | 2, 3 => eTerm 1 1 (-2) z
  | 3, 2 => eTerm 1 1 (-2) z
  | 3, 3 => eTerm 1 2 (-3) z + eTerm 1 0 1 z
  | _, _ => 0

lemma eTerm_smooth (c : ℝ) (m : ℕ) (k : ℝ) : ContDiff ℝ ∞ (eTerm c m k) := by
  unfold eTerm
  have h0 : ContDiff ℝ ∞ (fun z : E 4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : E 4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  exact (contDiff_const.mul (h1.pow m)).mul (Real.contDiff_exp.comp (contDiff_const.mul h0))

lemma G₁_smooth (i j : Fin 4) : ContDiff ℝ ∞ (fun z => G₁ z i j) := by
  fin_cases i <;> fin_cases j <;> simp only [G₁]
  · exact (eTerm_smooth _ _ _).add (eTerm_smooth _ _ _)
  · exact eTerm_smooth _ _ _
  · exact contDiff_const
  · exact contDiff_const
  · exact eTerm_smooth _ _ _
  · exact eTerm_smooth _ _ _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (eTerm_smooth _ _ _).add (eTerm_smooth _ _ _)
  · exact eTerm_smooth _ _ _
  · exact contDiff_const
  · exact contDiff_const
  · exact eTerm_smooth _ _ _
  · exact eTerm_smooth _ _ _

lemma G₁_symm (z : E 4) (i j : Fin 4) : G₁ z i j = G₁ z j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma exp_pos_pow' (k : ℕ) (z : E 4) :
    Real.exp ((k : ℝ) * z 0) = (Real.exp (z 0)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← ih, ← Real.exp_add]; congr 1; push_cast; ring

private lemma norm_exp_rules' (z : E 4) :
    Real.exp (0 * z 0) = 1 ∧
    Real.exp (1 * z 0) = Real.exp (z 0) ∧
    Real.exp (2 * z 0) = Real.exp (z 0) ^ 2 ∧
    Real.exp (3 * z 0) = Real.exp (z 0) ^ 3 ∧
    Real.exp (-1 * z 0) = (Real.exp (z 0))⁻¹ ∧
    Real.exp (-2 * z 0) = ((Real.exp (z 0))⁻¹) ^ 2 ∧
    Real.exp (-3 * z 0) = ((Real.exp (z 0))⁻¹) ^ 3 ∧
    Real.exp (-4 * z 0) = ((Real.exp (z 0))⁻¹) ^ 4 ∧
    Real.exp (-5 * z 0) = ((Real.exp (z 0))⁻¹) ^ 5 ∧
    Real.exp (-6 * z 0) = ((Real.exp (z 0))⁻¹) ^ 6 ∧
    Real.exp (-z 0) = (Real.exp (z 0))⁻¹ := by
  have hneg : ∀ k : ℕ, Real.exp (-(k : ℝ) * z 0) = (Real.exp (z 0))⁻¹ ^ k := by
    intro k
    rw [show -(k : ℝ) * z 0 = -((k : ℝ) * z 0) by ring, Real.exp_neg, exp_pos_pow' k z, inv_pow]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Real.exp_neg _⟩
  · simpa using exp_pos_pow' 2 z
  · simpa using exp_pos_pow' 3 z
  · simpa using hneg 1
  · simpa using hneg 2
  · simpa using hneg 3
  · simpa using hneg 4
  · simpa using hneg 5
  · simpa using hneg 6

lemma G₁_bilinear_sos (z a : E 4) :
    bilinear G₁ z a a =
      Real.exp (-z 0) * (a 1 - z 1 * a 0) ^ 2 +
      Real.exp (3 * z 0) * (a 0) ^ 2 +
      Real.exp (-z 0) * (a 3 - z 1 * Real.exp (-z 0) * a 2) ^ 2 +
      Real.exp (z 0) * (a 2) ^ 2 := by
  have hnorm := norm_exp_rules' z
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _
  unfold bilinear
  simp only [Fin.sum_univ_four, G₁, eTerm, pow_zero, pow_one, mul_one, one_mul, neg_one_mul,
    zero_mul, mul_zero, add_zero, zero_add]
  simp only [hnorm.2.2.2.1, hnorm.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.2]
  generalize Real.exp (z 0) = E0 at hne ⊢
  field_simp [hne]; ring

lemma G₁_posDef (z a : E 4) (ha : a ≠ 0) : 0 < bilinear G₁ z a a := by
  rw [G₁_bilinear_sos]
  have he1 : 0 < Real.exp (-z 0) := Real.exp_pos _
  have he2 : 0 < Real.exp (3 * z 0) := Real.exp_pos _
  have he3 : 0 < Real.exp (z 0) := Real.exp_pos _
  have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0 := by
    by_contra h
    push_neg at h
    apply ha; ext i; fin_cases i <;> tauto
  rcases hne with h0 | h1 | h2 | h3
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (a 1 - z 1 * a 0),
      sq_nonneg (a 3 - z 1 * Real.exp (-z 0) * a 2), sq_nonneg (a 2)]
  · by_cases ha0 : a 0 = 0
    · simp only [ha0, mul_zero, sub_zero]
      nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (a 3 - z 1 * Real.exp (-z 0) * a 2), sq_nonneg (a 2)]
    · nlinarith [sq_pos_of_ne_zero ha0, sq_nonneg (a 1 - z 1 * a 0),
        sq_nonneg (a 3 - z 1 * Real.exp (-z 0) * a 2), sq_nonneg (a 2)]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (a 1 - z 1 * a 0),
      sq_nonneg (a 3 - z 1 * Real.exp (-z 0) * a 2), sq_nonneg (a 0)]
  · by_cases ha2 : a 2 = 0
    · simp only [ha2, mul_zero, sub_zero]
      nlinarith [sq_pos_of_ne_zero h3, sq_nonneg (a 1 - z 1 * a 0), sq_nonneg (a 0)]
    · nlinarith [sq_pos_of_ne_zero ha2, sq_nonneg (a 1 - z 1 * a 0),
        sq_nonneg (a 3 - z 1 * Real.exp (-z 0) * a 2), sq_nonneg (a 0)]

lemma G₁_mul_G₁inv (z : E 4) : G₁ z * G₁inv z = 1 := by
  have hnorm := norm_exp_rules' z
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _
  have h3' : Real.exp (z 0 * 3) = Real.exp (z 0) ^ 3 := by rw [mul_comm]; exact hnorm.2.2.2.1
  have hn2 : Real.exp (-(z 0 * 2)) = ((Real.exp (z 0))⁻¹) ^ 2 := by
    rw [show -(z 0 * 2) = -2 * z 0 by ring]; exact hnorm.2.2.2.2.2.1
  have hn3 : Real.exp (-(z 0 * 3)) = ((Real.exp (z 0))⁻¹) ^ 3 := by
    rw [show -(z 0 * 3) = -3 * z 0 by ring]; exact hnorm.2.2.2.2.2.2.1
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    (rw [Fin.sum_univ_four]
     simp only [G₁, G₁inv, eTerm, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
       pow_zero, pow_one, mul_one, one_mul, neg_one_mul, zero_mul, mul_zero, add_zero, zero_add,
       hnorm.2.2.2.1, hnorm.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.1,
       hnorm.2.2.2.2.2.2.2.2.2.2, hn2, hn3])
  all_goals field_simp [hne]
  all_goals ring

lemma G₁_inv_eq (z : E 4) : (G₁ z)⁻¹ = G₁inv z :=
  Matrix.inv_eq_right_inv (G₁_mul_G₁inv z)

lemma eTerm_diff (c : ℝ) (m : ℕ) (k : ℝ) (z : E 4) : DifferentiableAt ℝ (eTerm c m k) z :=
  (eTerm_smooth c m k).differentiable (by simp) z

lemma coordDeriv_eTerm (i : Fin 4) (c : ℝ) (m : ℕ) (k : ℝ) (z : E 4) :
    coordDeriv i (eTerm c m k) z =
      match i with
      | 0 => eTerm (c * k) m k z
      | 1 => if m = 0 then 0 else eTerm (c * m) (m - 1) k z
      | 2 => 0
      | 3 => 0 := by
  have h1 : HasFDerivAt (fun y : E 4 => c * (y 1) ^ m)
      ((c * ((m : ℝ) * (z 1) ^ (m - 1))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z := by
    have hp : HasFDerivAt (fun y : E 4 => (y 1) ^ m)
        (((m : ℝ) * (z 1) ^ (m - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z := by
      have h0 := (hasFDerivAt_coord (1 : Fin 4) z).pow m
      exact h0.congr_fderiv (by ext v; simp [nsmul_eq_mul, smul_eq_mul])
    exact (hp.const_mul c).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have h2 : HasFDerivAt (fun y : E 4 => Real.exp (k * y 0))
      ((Real.exp (k * z 0) * k) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z := by
    have hl : HasFDerivAt (fun y : E 4 => k * y 0) (k • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z :=
      (hasFDerivAt_coord (0 : Fin 4) z).const_mul k
    exact hl.exp.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hm : HasFDerivAt (fun y : E 4 => c * (y 1) ^ m * Real.exp (k * y 0)) _ z := h1.mul h2
  unfold coordDeriv eTerm
  rw [hm.fderiv]
  fin_cases i
  · simp [PiLp.single_apply, smul_eq_mul]; ring
  · cases m with
    | zero => simp [PiLp.single_apply, smul_eq_mul]
    | succ m' => simp [PiLp.single_apply, smul_eq_mul]; ring
  · simp [PiLp.single_apply, smul_eq_mul]
  · simp [PiLp.single_apply, smul_eq_mul]

def gam₁ (z : E 4) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 0, 0 => eTerm (-1 / 2) 2 (-4) z + eTerm (3 / 2) 0 0 z
  | 0, 0, 1 => eTerm (1 / 2) 1 (-4) z
  | 0, 1, 0 => eTerm (1 / 2) 1 (-4) z
  | 0, 1, 1 => eTerm (-1 / 2) 0 (-4) z
  | 0, 2, 2 => eTerm (1 / 2) 2 (-6) z + eTerm (-1 / 2) 0 (-2) z
  | 0, 2, 3 => eTerm (-1 / 2) 1 (-5) z
  | 0, 3, 2 => eTerm (-1 / 2) 1 (-5) z
  | 0, 3, 3 => eTerm (1 / 2) 0 (-4) z
  | 1, 0, 0 => eTerm (-1 / 2) 3 (-4) z + eTerm (3 / 2) 1 0 z
  | 1, 0, 1 => eTerm (1 / 2) 2 (-4) z + eTerm (-1 / 2) 0 0 z
  | 1, 1, 0 => eTerm (1 / 2) 2 (-4) z + eTerm (-1 / 2) 0 0 z
  | 1, 1, 1 => eTerm (-1 / 2) 1 (-4) z
  | 1, 2, 2 => eTerm (1 / 2) 3 (-6) z + eTerm (-3 / 2) 1 (-2) z
  | 1, 2, 3 => eTerm (-1 / 2) 2 (-5) z + eTerm (1 / 2) 0 (-1) z
  | 1, 3, 2 => eTerm (-1 / 2) 2 (-5) z + eTerm (1 / 2) 0 (-1) z
  | 1, 3, 3 => eTerm (1 / 2) 1 (-4) z
  | 2, 0, 2 => eTerm (-1 / 2) 2 (-4) z + eTerm (1 / 2) 0 0 z
  | 2, 2, 0 => eTerm (-1 / 2) 2 (-4) z + eTerm (1 / 2) 0 0 z
  | 2, 0, 3 => eTerm (1 / 2) 1 (-3) z
  | 2, 3, 0 => eTerm (1 / 2) 1 (-3) z
  | 2, 1, 2 => eTerm (1 / 2) 1 (-4) z
  | 2, 2, 1 => eTerm (1 / 2) 1 (-4) z
  | 2, 1, 3 => eTerm (-1 / 2) 0 (-3) z
  | 2, 3, 1 => eTerm (-1 / 2) 0 (-3) z
  | 3, 0, 2 => eTerm (-1 / 2) 3 (-5) z + eTerm (3 / 2) 1 (-1) z
  | 3, 2, 0 => eTerm (-1 / 2) 3 (-5) z + eTerm (3 / 2) 1 (-1) z
  | 3, 0, 3 => eTerm (1 / 2) 2 (-4) z + eTerm (-1 / 2) 0 0 z
  | 3, 3, 0 => eTerm (1 / 2) 2 (-4) z + eTerm (-1 / 2) 0 0 z
  | 3, 1, 2 => eTerm (1 / 2) 2 (-5) z + eTerm (-1 / 2) 0 (-1) z
  | 3, 2, 1 => eTerm (1 / 2) 2 (-5) z + eTerm (-1 / 2) 0 (-1) z
  | 3, 1, 3 => eTerm (-1 / 2) 1 (-4) z
  | 3, 3, 1 => eTerm (-1 / 2) 1 (-4) z
  | _, _, _ => 0

lemma exp_neg_mul (a b : ℝ) (z : E 4) :
    Real.exp (a * z 0) * Real.exp (b * z 0) = Real.exp ((a + b) * z 0) := by
  rw [← Real.exp_add]; congr 1; ring

lemma exp_inv_pow (k : ℕ) (z : E 4) :
    Real.exp (-(k : ℝ) * z 0) = (Real.exp (-z 0)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← ih, ← Real.exp_add]; congr 1; push_cast; ring

lemma exp_pos_pow (k : ℕ) (z : E 4) :
    Real.exp ((k : ℝ) * z 0) = (Real.exp (z 0)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← ih, ← Real.exp_add]; congr 1; push_cast; ring

lemma exp_simp_tactic (z : E 4) :
    Real.exp (-z 0) = (Real.exp (z 0))⁻¹ := Real.exp_neg (z 0)

private lemma norm_exp_rules (z : E 4) :
    Real.exp (0 * z 0) = 1 ∧
    Real.exp (1 * z 0) = Real.exp (z 0) ∧
    Real.exp (2 * z 0) = Real.exp (z 0) ^ 2 ∧
    Real.exp (3 * z 0) = Real.exp (z 0) ^ 3 ∧
    Real.exp (-1 * z 0) = (Real.exp (z 0))⁻¹ ∧
    Real.exp (-2 * z 0) = ((Real.exp (z 0))⁻¹) ^ 2 ∧
    Real.exp (-3 * z 0) = ((Real.exp (z 0))⁻¹) ^ 3 ∧
    Real.exp (-4 * z 0) = ((Real.exp (z 0))⁻¹) ^ 4 ∧
    Real.exp (-5 * z 0) = ((Real.exp (z 0))⁻¹) ^ 5 ∧
    Real.exp (-6 * z 0) = ((Real.exp (z 0))⁻¹) ^ 6 ∧
    Real.exp (-z 0) = (Real.exp (z 0))⁻¹ := by
  have hneg : ∀ k : ℕ, Real.exp (-(k : ℝ) * z 0) = (Real.exp (z 0))⁻¹ ^ k := by
    intro k
    rw [show -(k : ℝ) * z 0 = -((k : ℝ) * z 0) by ring, Real.exp_neg, exp_pos_pow k z, inv_pow]
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Real.exp_neg _⟩
  · simpa using exp_pos_pow 2 z
  · simpa using exp_pos_pow 3 z
  · simpa using hneg 1
  · simpa using hneg 2
  · simpa using hneg 3
  · simpa using hneg 4
  · simpa using hneg 5
  · simpa using hneg 6

private lemma coordDeriv_G₁ (p q r : Fin 4) (z : E 4) :
    coordDeriv p (fun y => G₁ y q r) z =
      match q, r with
      | 0, 0 => coordDeriv p (eTerm 1 2 (-1)) z + coordDeriv p (eTerm 1 0 3) z
      | 0, 1 => coordDeriv p (eTerm (-1) 1 (-1)) z
      | 1, 0 => coordDeriv p (eTerm (-1) 1 (-1)) z
      | 1, 1 => coordDeriv p (eTerm 1 0 (-1)) z
      | 2, 2 => coordDeriv p (eTerm 1 2 (-3)) z + coordDeriv p (eTerm 1 0 1) z
      | 2, 3 => coordDeriv p (eTerm (-1) 1 (-2)) z
      | 3, 2 => coordDeriv p (eTerm (-1) 1 (-2)) z
      | 3, 3 => coordDeriv p (eTerm 1 0 (-1)) z
      | _, _ => 0 := by
  fin_cases q <;> fin_cases r
  · exact coordDeriv_add p (eTerm_diff _ _ _ z) (eTerm_diff _ _ _ z)
  · rfl
  · exact coordDeriv_const p 0 z
  · exact coordDeriv_const p 0 z
  · rfl
  · rfl
  · exact coordDeriv_const p 0 z
  · exact coordDeriv_const p 0 z
  · exact coordDeriv_const p 0 z
  · exact coordDeriv_const p 0 z
  · exact coordDeriv_add p (eTerm_diff _ _ _ z) (eTerm_diff _ _ _ z)
  · rfl
  · exact coordDeriv_const p 0 z
  · exact coordDeriv_const p 0 z
  · rfl
  · rfl


private lemma eTerm_val (c : ℝ) (m : ℕ) (k : ℝ) (z : E 4) :
    eTerm c m k z = c * (z 1) ^ m * Real.exp (k * z 0) := rfl

private lemma christoffel_G₁_entry (z : E 4) (a i j : Fin 4) :
    christoffel G₁ z a i j =
      (1 / 2 : ℝ) *
        (G₁inv z a 0 * (coordDeriv i (fun y => G₁ y j 0) z + coordDeriv j (fun y => G₁ y i 0) z - coordDeriv 0 (fun y => G₁ y i j) z) +
         G₁inv z a 1 * (coordDeriv i (fun y => G₁ y j 1) z + coordDeriv j (fun y => G₁ y i 1) z - coordDeriv 1 (fun y => G₁ y i j) z) +
         G₁inv z a 2 * (coordDeriv i (fun y => G₁ y j 2) z + coordDeriv j (fun y => G₁ y i 2) z - coordDeriv 2 (fun y => G₁ y i j) z) +
         G₁inv z a 3 * (coordDeriv i (fun y => G₁ y j 3) z + coordDeriv j (fun y => G₁ y i 3) z - coordDeriv 3 (fun y => G₁ y i j) z)) := by
  unfold christoffel
  rw [G₁_inv_eq, Fin.sum_univ_four]

private lemma e0_0 (z : E 4) : Real.exp (0 * z 0) = 1 := (norm_exp_rules z).1
private lemma e0_1 (z : E 4) : Real.exp (1 * z 0) = Real.exp (z 0) := (norm_exp_rules z).2.1
private lemma e0_3 (z : E 4) : Real.exp (3 * z 0) = Real.exp (z 0) ^ 3 := (norm_exp_rules z).2.2.2.1
private lemma e0_3' (z : E 4) : Real.exp (z 0 * 3) = Real.exp (z 0) ^ 3 := by rw [mul_comm]; exact e0_3 z
private lemma e0_neg (z : E 4) : Real.exp (-z 0) = (Real.exp (z 0))⁻¹ := Real.exp_neg _
private lemma e0_inv_1 (z : E 4) : Real.exp (-1 * z 0) = (Real.exp (z 0))⁻¹ := (norm_exp_rules z).2.2.2.2.1
private lemma e0_inv_2 (z : E 4) : Real.exp (-2 * z 0) = ((Real.exp (z 0))⁻¹) ^ 2 := (norm_exp_rules z).2.2.2.2.2.1
private lemma e0_inv_3 (z : E 4) : Real.exp (-3 * z 0) = ((Real.exp (z 0))⁻¹) ^ 3 := (norm_exp_rules z).2.2.2.2.2.2.1
private lemma e0_inv_4 (z : E 4) : Real.exp (-4 * z 0) = ((Real.exp (z 0))⁻¹) ^ 4 := (norm_exp_rules z).2.2.2.2.2.2.2.1
private lemma e0_inv_5 (z : E 4) : Real.exp (-5 * z 0) = ((Real.exp (z 0))⁻¹) ^ 5 := (norm_exp_rules z).2.2.2.2.2.2.2.2.1
private lemma e0_inv_6 (z : E 4) : Real.exp (-6 * z 0) = ((Real.exp (z 0))⁻¹) ^ 6 := (norm_exp_rules z).2.2.2.2.2.2.2.2.2.1
private lemma e0_inv_2' (z : E 4) : Real.exp (-(z 0 * 2)) = ((Real.exp (z 0))⁻¹) ^ 2 := by rw [show -(z 0 * 2) = -2 * z 0 by ring]; exact e0_inv_2 z
private lemma e0_inv_3' (z : E 4) : Real.exp (-(z 0 * 3)) = ((Real.exp (z 0))⁻¹) ^ 3 := by rw [show -(z 0 * 3) = -3 * z 0 by ring]; exact e0_inv_3 z
private lemma e0_inv_4' (z : E 4) : Real.exp (-(z 0 * 4)) = ((Real.exp (z 0))⁻¹) ^ 4 := by rw [show -(z 0 * 4) = -4 * z 0 by ring]; exact e0_inv_4 z
private lemma e0_inv_5' (z : E 4) : Real.exp (-(z 0 * 5)) = ((Real.exp (z 0))⁻¹) ^ 5 := by rw [show -(z 0 * 5) = -5 * z 0 by ring]; exact e0_inv_5 z
private lemma e0_inv_6' (z : E 4) : Real.exp (-(z 0 * 6)) = ((Real.exp (z 0))⁻¹) ^ 6 := by rw [show -(z 0 * 6) = -6 * z 0 by ring]; exact e0_inv_6 z

private lemma chrG₁_0_0_0 (z : E 4) : christoffel G₁ z 0 0 0 = gam₁ z 0 0 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_0_1 (z : E 4) : christoffel G₁ z 0 0 1 = gam₁ z 0 0 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_0_2 (z : E 4) : christoffel G₁ z 0 0 2 = gam₁ z 0 0 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_0_3 (z : E 4) : christoffel G₁ z 0 0 3 = gam₁ z 0 0 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_1_0 (z : E 4) : christoffel G₁ z 0 1 0 = gam₁ z 0 1 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_1_1 (z : E 4) : christoffel G₁ z 0 1 1 = gam₁ z 0 1 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_1_2 (z : E 4) : christoffel G₁ z 0 1 2 = gam₁ z 0 1 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_1_3 (z : E 4) : christoffel G₁ z 0 1 3 = gam₁ z 0 1 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_2_0 (z : E 4) : christoffel G₁ z 0 2 0 = gam₁ z 0 2 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_2_1 (z : E 4) : christoffel G₁ z 0 2 1 = gam₁ z 0 2 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_2_2 (z : E 4) : christoffel G₁ z 0 2 2 = gam₁ z 0 2 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_2_3 (z : E 4) : christoffel G₁ z 0 2 3 = gam₁ z 0 2 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_3_0 (z : E 4) : christoffel G₁ z 0 3 0 = gam₁ z 0 3 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_3_1 (z : E 4) : christoffel G₁ z 0 3 1 = gam₁ z 0 3 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_3_2 (z : E 4) : christoffel G₁ z 0 3 2 = gam₁ z 0 3 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_0_3_3 (z : E 4) : christoffel G₁ z 0 3 3 = gam₁ z 0 3 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_0_0 (z : E 4) : christoffel G₁ z 1 0 0 = gam₁ z 1 0 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_0_1 (z : E 4) : christoffel G₁ z 1 0 1 = gam₁ z 1 0 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_0_2 (z : E 4) : christoffel G₁ z 1 0 2 = gam₁ z 1 0 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_0_3 (z : E 4) : christoffel G₁ z 1 0 3 = gam₁ z 1 0 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_1_0 (z : E 4) : christoffel G₁ z 1 1 0 = gam₁ z 1 1 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_1_1 (z : E 4) : christoffel G₁ z 1 1 1 = gam₁ z 1 1 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_1_2 (z : E 4) : christoffel G₁ z 1 1 2 = gam₁ z 1 1 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_1_3 (z : E 4) : christoffel G₁ z 1 1 3 = gam₁ z 1 1 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_2_0 (z : E 4) : christoffel G₁ z 1 2 0 = gam₁ z 1 2 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_2_1 (z : E 4) : christoffel G₁ z 1 2 1 = gam₁ z 1 2 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_2_2 (z : E 4) : christoffel G₁ z 1 2 2 = gam₁ z 1 2 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_2_3 (z : E 4) : christoffel G₁ z 1 2 3 = gam₁ z 1 2 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_3_0 (z : E 4) : christoffel G₁ z 1 3 0 = gam₁ z 1 3 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_3_1 (z : E 4) : christoffel G₁ z 1 3 1 = gam₁ z 1 3 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_3_2 (z : E 4) : christoffel G₁ z 1 3 2 = gam₁ z 1 3 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_1_3_3 (z : E 4) : christoffel G₁ z 1 3 3 = gam₁ z 1 3 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_0_0 (z : E 4) : christoffel G₁ z 2 0 0 = gam₁ z 2 0 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_0_1 (z : E 4) : christoffel G₁ z 2 0 1 = gam₁ z 2 0 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_0_2 (z : E 4) : christoffel G₁ z 2 0 2 = gam₁ z 2 0 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_0_3 (z : E 4) : christoffel G₁ z 2 0 3 = gam₁ z 2 0 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_1_0 (z : E 4) : christoffel G₁ z 2 1 0 = gam₁ z 2 1 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_1_1 (z : E 4) : christoffel G₁ z 2 1 1 = gam₁ z 2 1 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_1_2 (z : E 4) : christoffel G₁ z 2 1 2 = gam₁ z 2 1 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_1_3 (z : E 4) : christoffel G₁ z 2 1 3 = gam₁ z 2 1 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_2_0 (z : E 4) : christoffel G₁ z 2 2 0 = gam₁ z 2 2 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_2_1 (z : E 4) : christoffel G₁ z 2 2 1 = gam₁ z 2 2 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_2_2 (z : E 4) : christoffel G₁ z 2 2 2 = gam₁ z 2 2 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_2_3 (z : E 4) : christoffel G₁ z 2 2 3 = gam₁ z 2 2 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_3_0 (z : E 4) : christoffel G₁ z 2 3 0 = gam₁ z 2 3 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_3_1 (z : E 4) : christoffel G₁ z 2 3 1 = gam₁ z 2 3 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_3_2 (z : E 4) : christoffel G₁ z 2 3 2 = gam₁ z 2 3 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_2_3_3 (z : E 4) : christoffel G₁ z 2 3 3 = gam₁ z 2 3 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_0_0 (z : E 4) : christoffel G₁ z 3 0 0 = gam₁ z 3 0 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_0_1 (z : E 4) : christoffel G₁ z 3 0 1 = gam₁ z 3 0 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_0_2 (z : E 4) : christoffel G₁ z 3 0 2 = gam₁ z 3 0 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_0_3 (z : E 4) : christoffel G₁ z 3 0 3 = gam₁ z 3 0 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_1_0 (z : E 4) : christoffel G₁ z 3 1 0 = gam₁ z 3 1 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_1_1 (z : E 4) : christoffel G₁ z 3 1 1 = gam₁ z 3 1 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_1_2 (z : E 4) : christoffel G₁ z 3 1 2 = gam₁ z 3 1 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_1_3 (z : E 4) : christoffel G₁ z 3 1 3 = gam₁ z 3 1 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_2_0 (z : E 4) : christoffel G₁ z 3 2 0 = gam₁ z 3 2 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_2_1 (z : E 4) : christoffel G₁ z 3 2 1 = gam₁ z 3 2 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_2_2 (z : E 4) : christoffel G₁ z 3 2 2 = gam₁ z 3 2 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_2_3 (z : E 4) : christoffel G₁ z 3 2 3 = gam₁ z 3 2 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_3_0 (z : E 4) : christoffel G₁ z 3 3 0 = gam₁ z 3 3 0 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_3_1 (z : E 4) : christoffel G₁ z 3 3 1 = gam₁ z 3 3 1 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_3_2 (z : E 4) : christoffel G₁ z 3 3 2 = gam₁ z 3 3 2 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma chrG₁_3_3_3 (z : E 4) : christoffel G₁ z 3 3 3 = gam₁ z 3 3 3 := by
  rw [christoffel_G₁_entry]
  simp only [coordDeriv_G₁, coordDeriv_eTerm, G₁inv, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
lemma christoffel_G₁_eq (z : E 4) (a i j : Fin 4) : christoffel G₁ z a i j = gam₁ z a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j
  · exact chrG₁_0_0_0 z
  · exact chrG₁_0_0_1 z
  · exact chrG₁_0_0_2 z
  · exact chrG₁_0_0_3 z
  · exact chrG₁_0_1_0 z
  · exact chrG₁_0_1_1 z
  · exact chrG₁_0_1_2 z
  · exact chrG₁_0_1_3 z
  · exact chrG₁_0_2_0 z
  · exact chrG₁_0_2_1 z
  · exact chrG₁_0_2_2 z
  · exact chrG₁_0_2_3 z
  · exact chrG₁_0_3_0 z
  · exact chrG₁_0_3_1 z
  · exact chrG₁_0_3_2 z
  · exact chrG₁_0_3_3 z
  · exact chrG₁_1_0_0 z
  · exact chrG₁_1_0_1 z
  · exact chrG₁_1_0_2 z
  · exact chrG₁_1_0_3 z
  · exact chrG₁_1_1_0 z
  · exact chrG₁_1_1_1 z
  · exact chrG₁_1_1_2 z
  · exact chrG₁_1_1_3 z
  · exact chrG₁_1_2_0 z
  · exact chrG₁_1_2_1 z
  · exact chrG₁_1_2_2 z
  · exact chrG₁_1_2_3 z
  · exact chrG₁_1_3_0 z
  · exact chrG₁_1_3_1 z
  · exact chrG₁_1_3_2 z
  · exact chrG₁_1_3_3 z
  · exact chrG₁_2_0_0 z
  · exact chrG₁_2_0_1 z
  · exact chrG₁_2_0_2 z
  · exact chrG₁_2_0_3 z
  · exact chrG₁_2_1_0 z
  · exact chrG₁_2_1_1 z
  · exact chrG₁_2_1_2 z
  · exact chrG₁_2_1_3 z
  · exact chrG₁_2_2_0 z
  · exact chrG₁_2_2_1 z
  · exact chrG₁_2_2_2 z
  · exact chrG₁_2_2_3 z
  · exact chrG₁_2_3_0 z
  · exact chrG₁_2_3_1 z
  · exact chrG₁_2_3_2 z
  · exact chrG₁_2_3_3 z
  · exact chrG₁_3_0_0 z
  · exact chrG₁_3_0_1 z
  · exact chrG₁_3_0_2 z
  · exact chrG₁_3_0_3 z
  · exact chrG₁_3_1_0 z
  · exact chrG₁_3_1_1 z
  · exact chrG₁_3_1_2 z
  · exact chrG₁_3_1_3 z
  · exact chrG₁_3_2_0 z
  · exact chrG₁_3_2_1 z
  · exact chrG₁_3_2_2 z
  · exact chrG₁_3_2_3 z
  · exact chrG₁_3_3_0 z
  · exact chrG₁_3_3_1 z
  · exact chrG₁_3_3_2 z
  · exact chrG₁_3_3_3 z


lemma coordDeriv_gam₁ (p a i j : Fin 4) (z : E 4) :
    coordDeriv p (fun y => christoffel G₁ y a i j) z = coordDeriv p (fun y => gam₁ y a i j) z := by
  have h : (fun y => christoffel G₁ y a i j) = (fun y => gam₁ y a i j) :=
    funext fun y => christoffel_G₁_eq y a i j
  rw [h]

private lemma coordDeriv_gam₁_eval (p a q r : Fin 4) (z : E 4) :
    coordDeriv p (fun y => gam₁ y a q r) z =
      match a, q, r with
      | 0, 0, 0 => coordDeriv p (eTerm (-1 / 2) 2 (-4)) z + coordDeriv p (eTerm (3 / 2) 0 0) z
      | 0, 0, 1 => coordDeriv p (eTerm (1 / 2) 1 (-4)) z
      | 0, 1, 0 => coordDeriv p (eTerm (1 / 2) 1 (-4)) z
      | 0, 1, 1 => coordDeriv p (eTerm (-1 / 2) 0 (-4)) z
      | 0, 2, 2 => coordDeriv p (eTerm (1 / 2) 2 (-6)) z + coordDeriv p (eTerm (-1 / 2) 0 (-2)) z
      | 0, 2, 3 => coordDeriv p (eTerm (-1 / 2) 1 (-5)) z
      | 0, 3, 2 => coordDeriv p (eTerm (-1 / 2) 1 (-5)) z
      | 0, 3, 3 => coordDeriv p (eTerm (1 / 2) 0 (-4)) z
      | 1, 0, 0 => coordDeriv p (eTerm (-1 / 2) 3 (-4)) z + coordDeriv p (eTerm (3 / 2) 1 0) z
      | 1, 0, 1 => coordDeriv p (eTerm (1 / 2) 2 (-4)) z + coordDeriv p (eTerm (-1 / 2) 0 0) z
      | 1, 1, 0 => coordDeriv p (eTerm (1 / 2) 2 (-4)) z + coordDeriv p (eTerm (-1 / 2) 0 0) z
      | 1, 1, 1 => coordDeriv p (eTerm (-1 / 2) 1 (-4)) z
      | 1, 2, 2 => coordDeriv p (eTerm (1 / 2) 3 (-6)) z + coordDeriv p (eTerm (-3 / 2) 1 (-2)) z
      | 1, 2, 3 => coordDeriv p (eTerm (-1 / 2) 2 (-5)) z + coordDeriv p (eTerm (1 / 2) 0 (-1)) z
      | 1, 3, 2 => coordDeriv p (eTerm (-1 / 2) 2 (-5)) z + coordDeriv p (eTerm (1 / 2) 0 (-1)) z
      | 1, 3, 3 => coordDeriv p (eTerm (1 / 2) 1 (-4)) z
      | 2, 0, 2 => coordDeriv p (eTerm (-1 / 2) 2 (-4)) z + coordDeriv p (eTerm (1 / 2) 0 0) z
      | 2, 2, 0 => coordDeriv p (eTerm (-1 / 2) 2 (-4)) z + coordDeriv p (eTerm (1 / 2) 0 0) z
      | 2, 0, 3 => coordDeriv p (eTerm (1 / 2) 1 (-3)) z
      | 2, 3, 0 => coordDeriv p (eTerm (1 / 2) 1 (-3)) z
      | 2, 1, 2 => coordDeriv p (eTerm (1 / 2) 1 (-4)) z
      | 2, 2, 1 => coordDeriv p (eTerm (1 / 2) 1 (-4)) z
      | 2, 1, 3 => coordDeriv p (eTerm (-1 / 2) 0 (-3)) z
      | 2, 3, 1 => coordDeriv p (eTerm (-1 / 2) 0 (-3)) z
      | 3, 0, 2 => coordDeriv p (eTerm (-1 / 2) 3 (-5)) z + coordDeriv p (eTerm (3 / 2) 1 (-1)) z
      | 3, 2, 0 => coordDeriv p (eTerm (-1 / 2) 3 (-5)) z + coordDeriv p (eTerm (3 / 2) 1 (-1)) z
      | 3, 0, 3 => coordDeriv p (eTerm (1 / 2) 2 (-4)) z + coordDeriv p (eTerm (-1 / 2) 0 0) z
      | 3, 3, 0 => coordDeriv p (eTerm (1 / 2) 2 (-4)) z + coordDeriv p (eTerm (-1 / 2) 0 0) z
      | 3, 1, 2 => coordDeriv p (eTerm (1 / 2) 2 (-5)) z + coordDeriv p (eTerm (-1 / 2) 0 (-1)) z
      | 3, 2, 1 => coordDeriv p (eTerm (1 / 2) 2 (-5)) z + coordDeriv p (eTerm (-1 / 2) 0 (-1)) z
      | 3, 1, 3 => coordDeriv p (eTerm (-1 / 2) 1 (-4)) z
      | 3, 3, 1 => coordDeriv p (eTerm (-1 / 2) 1 (-4)) z
      | _, _, _ => 0 := by
  fin_cases a <;> fin_cases q <;> fin_cases r
  all_goals dsimp only [gam₁]
  all_goals first
    | exact coordDeriv_add p (eTerm_diff _ _ _ z) (eTerm_diff _ _ _ z)
    | exact coordDeriv_const p 0 z
    | rfl


private lemma ricci_G₁_entry (z : E 4) (i j : Fin 4) :
    ricci G₁ z i j =
      (coordDeriv 0 (fun y => gam₁ y 0 i j) z - coordDeriv i (fun y => gam₁ y 0 0 j) z +
        ((gam₁ z 0 0 0 * gam₁ z 0 i j - gam₁ z 0 i 0 * gam₁ z 0 0 j) +
         (gam₁ z 0 0 1 * gam₁ z 1 i j - gam₁ z 0 i 1 * gam₁ z 1 0 j) +
         (gam₁ z 0 0 2 * gam₁ z 2 i j - gam₁ z 0 i 2 * gam₁ z 2 0 j) +
         (gam₁ z 0 0 3 * gam₁ z 3 i j - gam₁ z 0 i 3 * gam₁ z 3 0 j))) +
      (coordDeriv 1 (fun y => gam₁ y 1 i j) z - coordDeriv i (fun y => gam₁ y 1 1 j) z +
        ((gam₁ z 1 1 0 * gam₁ z 0 i j - gam₁ z 1 i 0 * gam₁ z 0 1 j) +
         (gam₁ z 1 1 1 * gam₁ z 1 i j - gam₁ z 1 i 1 * gam₁ z 1 1 j) +
         (gam₁ z 1 1 2 * gam₁ z 2 i j - gam₁ z 1 i 2 * gam₁ z 2 1 j) +
         (gam₁ z 1 1 3 * gam₁ z 3 i j - gam₁ z 1 i 3 * gam₁ z 3 1 j))) +
      (coordDeriv 2 (fun y => gam₁ y 2 i j) z - coordDeriv i (fun y => gam₁ y 2 2 j) z +
        ((gam₁ z 2 2 0 * gam₁ z 0 i j - gam₁ z 2 i 0 * gam₁ z 0 2 j) +
         (gam₁ z 2 2 1 * gam₁ z 1 i j - gam₁ z 2 i 1 * gam₁ z 1 2 j) +
         (gam₁ z 2 2 2 * gam₁ z 2 i j - gam₁ z 2 i 2 * gam₁ z 2 2 j) +
         (gam₁ z 2 2 3 * gam₁ z 3 i j - gam₁ z 2 i 3 * gam₁ z 3 2 j))) +
      (coordDeriv 3 (fun y => gam₁ y 3 i j) z - coordDeriv i (fun y => gam₁ y 3 3 j) z +
        ((gam₁ z 3 3 0 * gam₁ z 0 i j - gam₁ z 3 i 0 * gam₁ z 0 3 j) +
         (gam₁ z 3 3 1 * gam₁ z 1 i j - gam₁ z 3 i 1 * gam₁ z 1 3 j) +
         (gam₁ z 3 3 2 * gam₁ z 2 i j - gam₁ z 3 i 2 * gam₁ z 2 3 j) +
         (gam₁ z 3 3 3 * gam₁ z 3 i j - gam₁ z 3 i 3 * gam₁ z 3 3 j))) := by
  unfold ricci curvature
  simp_rw [coordDeriv_gam₁, christoffel_G₁_eq]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]

private lemma ricG₁_0_0 (z : E 4) : ricci G₁ z 0 0 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_0_1 (z : E 4) : ricci G₁ z 0 1 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_0_2 (z : E 4) : ricci G₁ z 0 2 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_0_3 (z : E 4) : ricci G₁ z 0 3 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_1_0 (z : E 4) : ricci G₁ z 1 0 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_1_1 (z : E 4) : ricci G₁ z 1 1 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_1_2 (z : E 4) : ricci G₁ z 1 2 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_1_3 (z : E 4) : ricci G₁ z 1 3 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_2_0 (z : E 4) : ricci G₁ z 2 0 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_2_1 (z : E 4) : ricci G₁ z 2 1 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_2_2 (z : E 4) : ricci G₁ z 2 2 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_2_3 (z : E 4) : ricci G₁ z 2 3 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_3_0 (z : E 4) : ricci G₁ z 3 0 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_3_1 (z : E 4) : ricci G₁ z 3 1 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_3_2 (z : E 4) : ricci G₁ z 3 2 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
private lemma ricG₁_3_3 (z : E 4) : ricci G₁ z 3 3 = 0 := by
  rw [ricci_G₁_entry]
  simp_rw [coordDeriv_gam₁_eval]; simp only [coordDeriv_eTerm, gam₁, eTerm, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, Real.exp_zero, e0_0, e0_1, e0_3, e0_3', e0_neg, e0_inv_1, e0_inv_2, e0_inv_3, e0_inv_4, e0_inv_5, e0_inv_6, e0_inv_2', e0_inv_3', e0_inv_4', e0_inv_5', e0_inv_6']
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _; field_simp [hne]; ring
lemma ricci_G₁ (z : E 4) (i j : Fin 4) : ricci G₁ z i j = 0 := by
  fin_cases i <;> fin_cases j
  · exact ricG₁_0_0 z
  · exact ricG₁_0_1 z
  · exact ricG₁_0_2 z
  · exact ricG₁_0_3 z
  · exact ricG₁_1_0 z
  · exact ricG₁_1_1 z
  · exact ricG₁_1_2 z
  · exact ricG₁_1_3 z
  · exact ricG₁_2_0 z
  · exact ricG₁_2_1 z
  · exact ricG₁_2_2 z
  · exact ricG₁_2_3 z
  · exact ricG₁_3_0 z
  · exact ricG₁_3_1 z
  · exact ricG₁_3_2 z
  · exact ricG₁_3_3 z

lemma G₁_at_zero : G₁ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G₁, eTerm]

private lemma eTerm_at_zero (c : ℝ) (m : ℕ) (k : ℝ) :
    eTerm c m k 0 = if m = 0 then c else 0 := by
  unfold eTerm
  change c * ((0 : ℝ) ^ m) * Real.exp (k * 0) = _
  cases m <;> simp

private lemma coordDeriv_eTerm_at_zero (i : Fin 4) (c : ℝ) (m : ℕ) (k : ℝ) :
    coordDeriv i (eTerm c m k) 0 =
      match i with
      | 0 => if m = 0 then c * k else 0
      | 1 => if m = 1 then c else 0
      | 2 => 0
      | 3 => 0 := by
  rw [coordDeriv_eTerm]
  fin_cases i
  · exact eTerm_at_zero _ _ _
  · cases m with
    | zero => rfl
    | succ m' =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [eTerm_at_zero]
      cases m' <;> simp
  · rfl
  · rfl

private lemma curvature_G₁_zero_entry (a i j b : Fin 4) :
    curvature G₁ 0 a i j b =
      (coordDeriv i (fun y => gam₁ y a j b) 0 - coordDeriv j (fun y => gam₁ y a i b) 0 +
        (gam₁ 0 a i 0 * gam₁ 0 0 j b - gam₁ 0 a j 0 * gam₁ 0 0 i b +
         (gam₁ 0 a i 1 * gam₁ 0 1 j b - gam₁ 0 a j 1 * gam₁ 0 1 i b) +
         (gam₁ 0 a i 2 * gam₁ 0 2 j b - gam₁ 0 a j 2 * gam₁ 0 2 i b) +
         (gam₁ 0 a i 3 * gam₁ 0 3 j b - gam₁ 0 a j 3 * gam₁ 0 3 i b))) := by
  unfold curvature
  simp_rw [coordDeriv_gam₁, christoffel_G₁_eq]
  rw [Fin.sum_univ_four]

def J1 (v : E 4) : E 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-(v 1), v 0, -(v 3), v 2]

def J2 (v : E 4) : E 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-(v 2), v 3, v 0, -(v 1)]

def J3 (v : E 4) : E 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-(v 3), -(v 2), v 1, v 0]

lemma J1_orth (v : E 4) : bilinear G₁ 0 v (J1 v) = 0 := by
  unfold bilinear
  rw [G₁_at_zero]
  simp [Fin.sum_univ_four, J1]
  ring

lemma J2_orth (v : E 4) : bilinear G₁ 0 v (J2 v) = 0 := by
  unfold bilinear
  rw [G₁_at_zero]
  simp [Fin.sum_univ_four, J2]
  ring

lemma J3_orth (v : E 4) : bilinear G₁ 0 v (J3 v) = 0 := by
  unfold bilinear
  rw [G₁_at_zero]
  simp [Fin.sum_univ_four, J3]
  ring

private lemma gam0_val_0 (q r : Fin 4) : gam₁ 0 0 q r =
    match q, r with
    | 0, 0 => 3 / 2 | 1, 1 => -1 / 2 | 2, 2 => -1 / 2 | 3, 3 => 1 / 2
    | _, _ => 0 := by
  fin_cases q <;> fin_cases r <;> simp [gam₁, eTerm_at_zero] <;> norm_num

private lemma gam0_val_1 (q r : Fin 4) : gam₁ 0 1 q r =
    match q, r with
    | 0, 1 => -1 / 2 | 1, 0 => -1 / 2 | 2, 3 => 1 / 2 | 3, 2 => 1 / 2
    | _, _ => 0 := by
  fin_cases q <;> fin_cases r <;> simp [gam₁, eTerm_at_zero] <;> norm_num

private lemma gam0_val_2 (q r : Fin 4) : gam₁ 0 2 q r =
    match q, r with
    | 0, 2 => 1 / 2 | 2, 0 => 1 / 2 | 1, 3 => -1 / 2 | 3, 1 => -1 / 2
    | _, _ => 0 := by
  fin_cases q <;> fin_cases r <;> simp [gam₁, eTerm_at_zero] <;> norm_num

private lemma gam0_val_3 (q r : Fin 4) : gam₁ 0 3 q r =
    match q, r with
    | 0, 3 => -1 / 2 | 3, 0 => -1 / 2 | 1, 2 => -1 / 2 | 2, 1 => -1 / 2
    | _, _ => 0 := by
  fin_cases q <;> fin_cases r <;> simp [gam₁, eTerm_at_zero] <;> norm_num

private lemma c0_0_0_0_0 : curvature G₁ 0 0 0 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_0_1 : curvature G₁ 0 0 0 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_0_2 : curvature G₁ 0 0 0 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_0_3 : curvature G₁ 0 0 0 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_1_0 : curvature G₁ 0 0 0 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_1_1 : curvature G₁ 0 0 0 1 1 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_1_2 : curvature G₁ 0 0 0 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_1_3 : curvature G₁ 0 0 0 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_2_0 : curvature G₁ 0 0 0 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_2_1 : curvature G₁ 0 0 0 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_2_2 : curvature G₁ 0 0 0 2 2 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_2_3 : curvature G₁ 0 0 0 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_3_0 : curvature G₁ 0 0 0 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_3_1 : curvature G₁ 0 0 0 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_3_2 : curvature G₁ 0 0 0 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_0_3_3 : curvature G₁ 0 0 0 3 3 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_0_0 : curvature G₁ 0 0 1 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_0_1 : curvature G₁ 0 0 1 0 1 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_0_2 : curvature G₁ 0 0 1 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_0_3 : curvature G₁ 0 0 1 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_1_0 : curvature G₁ 0 0 1 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_1_1 : curvature G₁ 0 0 1 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_1_2 : curvature G₁ 0 0 1 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_1_3 : curvature G₁ 0 0 1 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_2_0 : curvature G₁ 0 0 1 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_2_1 : curvature G₁ 0 0 1 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_2_2 : curvature G₁ 0 0 1 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_2_3 : curvature G₁ 0 0 1 2 3 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_3_0 : curvature G₁ 0 0 1 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_3_1 : curvature G₁ 0 0 1 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_3_2 : curvature G₁ 0 0 1 3 2 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_1_3_3 : curvature G₁ 0 0 1 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_0_0 : curvature G₁ 0 0 2 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_0_1 : curvature G₁ 0 0 2 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_0_2 : curvature G₁ 0 0 2 0 2 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_0_3 : curvature G₁ 0 0 2 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_1_0 : curvature G₁ 0 0 2 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_1_1 : curvature G₁ 0 0 2 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_1_2 : curvature G₁ 0 0 2 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_1_3 : curvature G₁ 0 0 2 1 3 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_2_0 : curvature G₁ 0 0 2 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_2_1 : curvature G₁ 0 0 2 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_2_2 : curvature G₁ 0 0 2 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_2_3 : curvature G₁ 0 0 2 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_3_0 : curvature G₁ 0 0 2 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_3_1 : curvature G₁ 0 0 2 3 1 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_3_2 : curvature G₁ 0 0 2 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_2_3_3 : curvature G₁ 0 0 2 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_0_0 : curvature G₁ 0 0 3 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_0_1 : curvature G₁ 0 0 3 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_0_2 : curvature G₁ 0 0 3 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_0_3 : curvature G₁ 0 0 3 0 3 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_1_0 : curvature G₁ 0 0 3 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_1_1 : curvature G₁ 0 0 3 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_1_2 : curvature G₁ 0 0 3 1 2 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_1_3 : curvature G₁ 0 0 3 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_2_0 : curvature G₁ 0 0 3 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_2_1 : curvature G₁ 0 0 3 2 1 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_2_2 : curvature G₁ 0 0 3 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_2_3 : curvature G₁ 0 0 3 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_3_0 : curvature G₁ 0 0 3 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_3_1 : curvature G₁ 0 0 3 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_3_2 : curvature G₁ 0 0 3 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_0_3_3_3 : curvature G₁ 0 0 3 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_0_0 : curvature G₁ 0 1 0 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_0_1 : curvature G₁ 0 1 0 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_0_2 : curvature G₁ 0 1 0 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_0_3 : curvature G₁ 0 1 0 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_1_0 : curvature G₁ 0 1 0 1 0 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_1_1 : curvature G₁ 0 1 0 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_1_2 : curvature G₁ 0 1 0 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_1_3 : curvature G₁ 0 1 0 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_2_0 : curvature G₁ 0 1 0 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_2_1 : curvature G₁ 0 1 0 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_2_2 : curvature G₁ 0 1 0 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_2_3 : curvature G₁ 0 1 0 2 3 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_3_0 : curvature G₁ 0 1 0 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_3_1 : curvature G₁ 0 1 0 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_3_2 : curvature G₁ 0 1 0 3 2 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_0_3_3 : curvature G₁ 0 1 0 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_0_0 : curvature G₁ 0 1 1 0 0 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_0_1 : curvature G₁ 0 1 1 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_0_2 : curvature G₁ 0 1 1 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_0_3 : curvature G₁ 0 1 1 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_1_0 : curvature G₁ 0 1 1 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_1_1 : curvature G₁ 0 1 1 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_1_2 : curvature G₁ 0 1 1 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_1_3 : curvature G₁ 0 1 1 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_2_0 : curvature G₁ 0 1 1 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_2_1 : curvature G₁ 0 1 1 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_2_2 : curvature G₁ 0 1 1 2 2 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_2_3 : curvature G₁ 0 1 1 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_3_0 : curvature G₁ 0 1 1 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_3_1 : curvature G₁ 0 1 1 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_3_2 : curvature G₁ 0 1 1 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_1_3_3 : curvature G₁ 0 1 1 3 3 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_0_0 : curvature G₁ 0 1 2 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_0_1 : curvature G₁ 0 1 2 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_0_2 : curvature G₁ 0 1 2 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_0_3 : curvature G₁ 0 1 2 0 3 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_1_0 : curvature G₁ 0 1 2 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_1_1 : curvature G₁ 0 1 2 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_1_2 : curvature G₁ 0 1 2 1 2 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_1_3 : curvature G₁ 0 1 2 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_2_0 : curvature G₁ 0 1 2 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_2_1 : curvature G₁ 0 1 2 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_2_2 : curvature G₁ 0 1 2 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_2_3 : curvature G₁ 0 1 2 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_3_0 : curvature G₁ 0 1 2 3 0 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_3_1 : curvature G₁ 0 1 2 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_3_2 : curvature G₁ 0 1 2 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_2_3_3 : curvature G₁ 0 1 2 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_0_0 : curvature G₁ 0 1 3 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_0_1 : curvature G₁ 0 1 3 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_0_2 : curvature G₁ 0 1 3 0 2 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_0_3 : curvature G₁ 0 1 3 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_1_0 : curvature G₁ 0 1 3 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_1_1 : curvature G₁ 0 1 3 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_1_2 : curvature G₁ 0 1 3 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_1_3 : curvature G₁ 0 1 3 1 3 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_2_0 : curvature G₁ 0 1 3 2 0 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_2_1 : curvature G₁ 0 1 3 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_2_2 : curvature G₁ 0 1 3 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_2_3 : curvature G₁ 0 1 3 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_3_0 : curvature G₁ 0 1 3 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_3_1 : curvature G₁ 0 1 3 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_3_2 : curvature G₁ 0 1 3 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_1_3_3_3 : curvature G₁ 0 1 3 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_0_0 : curvature G₁ 0 2 0 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_0_1 : curvature G₁ 0 2 0 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_0_2 : curvature G₁ 0 2 0 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_0_3 : curvature G₁ 0 2 0 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_1_0 : curvature G₁ 0 2 0 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_1_1 : curvature G₁ 0 2 0 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_1_2 : curvature G₁ 0 2 0 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_1_3 : curvature G₁ 0 2 0 1 3 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_2_0 : curvature G₁ 0 2 0 2 0 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_2_1 : curvature G₁ 0 2 0 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_2_2 : curvature G₁ 0 2 0 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_2_3 : curvature G₁ 0 2 0 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_3_0 : curvature G₁ 0 2 0 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_3_1 : curvature G₁ 0 2 0 3 1 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_3_2 : curvature G₁ 0 2 0 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_0_3_3 : curvature G₁ 0 2 0 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_0_0 : curvature G₁ 0 2 1 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_0_1 : curvature G₁ 0 2 1 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_0_2 : curvature G₁ 0 2 1 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_0_3 : curvature G₁ 0 2 1 0 3 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_1_0 : curvature G₁ 0 2 1 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_1_1 : curvature G₁ 0 2 1 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_1_2 : curvature G₁ 0 2 1 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_1_3 : curvature G₁ 0 2 1 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_2_0 : curvature G₁ 0 2 1 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_2_1 : curvature G₁ 0 2 1 2 1 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_2_2 : curvature G₁ 0 2 1 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_2_3 : curvature G₁ 0 2 1 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_3_0 : curvature G₁ 0 2 1 3 0 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_3_1 : curvature G₁ 0 2 1 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_3_2 : curvature G₁ 0 2 1 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_1_3_3 : curvature G₁ 0 2 1 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_0_0 : curvature G₁ 0 2 2 0 0 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_0_1 : curvature G₁ 0 2 2 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_0_2 : curvature G₁ 0 2 2 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_0_3 : curvature G₁ 0 2 2 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_1_0 : curvature G₁ 0 2 2 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_1_1 : curvature G₁ 0 2 2 1 1 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_1_2 : curvature G₁ 0 2 2 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_1_3 : curvature G₁ 0 2 2 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_2_0 : curvature G₁ 0 2 2 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_2_1 : curvature G₁ 0 2 2 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_2_2 : curvature G₁ 0 2 2 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_2_3 : curvature G₁ 0 2 2 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_3_0 : curvature G₁ 0 2 2 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_3_1 : curvature G₁ 0 2 2 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_3_2 : curvature G₁ 0 2 2 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_2_3_3 : curvature G₁ 0 2 2 3 3 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_0_0 : curvature G₁ 0 2 3 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_0_1 : curvature G₁ 0 2 3 0 1 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_0_2 : curvature G₁ 0 2 3 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_0_3 : curvature G₁ 0 2 3 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_1_0 : curvature G₁ 0 2 3 1 0 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_1_1 : curvature G₁ 0 2 3 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_1_2 : curvature G₁ 0 2 3 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_1_3 : curvature G₁ 0 2 3 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_2_0 : curvature G₁ 0 2 3 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_2_1 : curvature G₁ 0 2 3 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_2_2 : curvature G₁ 0 2 3 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_2_3 : curvature G₁ 0 2 3 2 3 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_3_0 : curvature G₁ 0 2 3 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_3_1 : curvature G₁ 0 2 3 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_3_2 : curvature G₁ 0 2 3 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_2_3_3_3 : curvature G₁ 0 2 3 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_0_0 : curvature G₁ 0 3 0 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_0_1 : curvature G₁ 0 3 0 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_0_2 : curvature G₁ 0 3 0 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_0_3 : curvature G₁ 0 3 0 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_1_0 : curvature G₁ 0 3 0 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_1_1 : curvature G₁ 0 3 0 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_1_2 : curvature G₁ 0 3 0 1 2 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_1_3 : curvature G₁ 0 3 0 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_2_0 : curvature G₁ 0 3 0 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_2_1 : curvature G₁ 0 3 0 2 1 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_2_2 : curvature G₁ 0 3 0 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_2_3 : curvature G₁ 0 3 0 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_3_0 : curvature G₁ 0 3 0 3 0 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_3_1 : curvature G₁ 0 3 0 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_3_2 : curvature G₁ 0 3 0 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_0_3_3 : curvature G₁ 0 3 0 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_0_0 : curvature G₁ 0 3 1 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_0_1 : curvature G₁ 0 3 1 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_0_2 : curvature G₁ 0 3 1 0 2 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_0_3 : curvature G₁ 0 3 1 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_1_0 : curvature G₁ 0 3 1 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_1_1 : curvature G₁ 0 3 1 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_1_2 : curvature G₁ 0 3 1 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_1_3 : curvature G₁ 0 3 1 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_2_0 : curvature G₁ 0 3 1 2 0 = 1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_2_1 : curvature G₁ 0 3 1 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_2_2 : curvature G₁ 0 3 1 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_2_3 : curvature G₁ 0 3 1 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_3_0 : curvature G₁ 0 3 1 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_3_1 : curvature G₁ 0 3 1 3 1 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_3_2 : curvature G₁ 0 3 1 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_1_3_3 : curvature G₁ 0 3 1 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_0_0 : curvature G₁ 0 3 2 0 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_0_1 : curvature G₁ 0 3 2 0 1 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_0_2 : curvature G₁ 0 3 2 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_0_3 : curvature G₁ 0 3 2 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_1_0 : curvature G₁ 0 3 2 1 0 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_1_1 : curvature G₁ 0 3 2 1 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_1_2 : curvature G₁ 0 3 2 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_1_3 : curvature G₁ 0 3 2 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_2_0 : curvature G₁ 0 3 2 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_2_1 : curvature G₁ 0 3 2 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_2_2 : curvature G₁ 0 3 2 2 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_2_3 : curvature G₁ 0 3 2 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_3_0 : curvature G₁ 0 3 2 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_3_1 : curvature G₁ 0 3 2 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_3_2 : curvature G₁ 0 3 2 3 2 = -1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_2_3_3 : curvature G₁ 0 3 2 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_0_0 : curvature G₁ 0 3 3 0 0 = -1 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_0_1 : curvature G₁ 0 3 3 0 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_0_2 : curvature G₁ 0 3 3 0 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_0_3 : curvature G₁ 0 3 3 0 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_1_0 : curvature G₁ 0 3 3 1 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_1_1 : curvature G₁ 0 3 3 1 1 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_1_2 : curvature G₁ 0 3 3 1 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_1_3 : curvature G₁ 0 3 3 1 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_2_0 : curvature G₁ 0 3 3 2 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_2_1 : curvature G₁ 0 3 3 2 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_2_2 : curvature G₁ 0 3 3 2 2 = 1/2 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_2_3 : curvature G₁ 0 3 3 2 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_3_0 : curvature G₁ 0 3 3 3 0 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_3_1 : curvature G₁ 0 3 3 3 1 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_3_2 : curvature G₁ 0 3 3 3 2 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num
private lemma c0_3_3_3_3 : curvature G₁ 0 3 3 3 3 = 0 := by
  rw [curvature_G₁_zero_entry]; simp_rw [coordDeriv_gam₁_eval]
  simp only [gam0_val_0, gam0_val_1, gam0_val_2, gam0_val_3, coordDeriv_eTerm_at_zero, Fin.isValue, Nat.reduceEqDiff, ite_true, ite_false]; norm_num

lemma G₁_no_warped_vector {v : E 4} (hv : v ≠ 0) :
    0 < bilinear G₁ 0 (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) v := by
  have hval : bilinear G₁ 0 (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) v =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 / 2 := by
    unfold bilinear
    rw [G₁_at_zero]
    have hdiag : ∀ w : E 4,
        (∑ i : Fin 4, ∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * w i * v j) =
          w 0 * v 0 + w 1 * v 1 + w 2 * v 2 + w 3 * v 3 := by
      intro w; simp [Fin.sum_univ_four, Matrix.one_apply]
    rw [hdiag]
    have hJ1 : ∀ i : Fin 4, (J1 v) i =
        match i with | 0 => -(v 1) | 1 => v 0 | 2 => -(v 3) | 3 => v 2 := fun i => by fin_cases i <;> rfl
    have hJ2 : ∀ i : Fin 4, (J2 v) i =
        match i with | 0 => -(v 2) | 1 => v 3 | 2 => v 0 | 3 => -(v 1) := fun i => by fin_cases i <;> rfl
    have hJ3 : ∀ i : Fin 4, (J3 v) i =
        match i with | 0 => -(v 3) | 1 => -(v 2) | 2 => v 1 | 3 => v 0 := fun i => by fin_cases i <;> rfl
    have hR0 : (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) 0 = v 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by
      change (∑ i, ∑ j, ∑ b, curvature G₁ 0 0 i j b * (J2 v) i * (J3 v) j * (J1 v) b) = _
      rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
      simp only [c0_0_0_0_0, c0_0_0_0_1, c0_0_0_0_2, c0_0_0_0_3, c0_0_0_1_0, c0_0_0_1_1, c0_0_0_1_2, c0_0_0_1_3, c0_0_0_2_0, c0_0_0_2_1, c0_0_0_2_2, c0_0_0_2_3, c0_0_0_3_0, c0_0_0_3_1, c0_0_0_3_2, c0_0_0_3_3, c0_0_1_0_0, c0_0_1_0_1, c0_0_1_0_2, c0_0_1_0_3, c0_0_1_1_0, c0_0_1_1_1, c0_0_1_1_2, c0_0_1_1_3, c0_0_1_2_0, c0_0_1_2_1, c0_0_1_2_2, c0_0_1_2_3, c0_0_1_3_0, c0_0_1_3_1, c0_0_1_3_2, c0_0_1_3_3, c0_0_2_0_0, c0_0_2_0_1, c0_0_2_0_2, c0_0_2_0_3, c0_0_2_1_0, c0_0_2_1_1, c0_0_2_1_2, c0_0_2_1_3, c0_0_2_2_0, c0_0_2_2_1, c0_0_2_2_2, c0_0_2_2_3, c0_0_2_3_0, c0_0_2_3_1, c0_0_2_3_2, c0_0_2_3_3, c0_0_3_0_0, c0_0_3_0_1, c0_0_3_0_2, c0_0_3_0_3, c0_0_3_1_0, c0_0_3_1_1, c0_0_3_1_2, c0_0_3_1_3, c0_0_3_2_0, c0_0_3_2_1, c0_0_3_2_2, c0_0_3_2_3, c0_0_3_3_0, c0_0_3_3_1, c0_0_3_3_2, c0_0_3_3_3, hJ1, hJ2, hJ3, Fin.isValue]; ring
    have hR1 : (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) 1 = v 1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by
      change (∑ i, ∑ j, ∑ b, curvature G₁ 0 1 i j b * (J2 v) i * (J3 v) j * (J1 v) b) = _
      rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
      simp only [c0_1_0_0_0, c0_1_0_0_1, c0_1_0_0_2, c0_1_0_0_3, c0_1_0_1_0, c0_1_0_1_1, c0_1_0_1_2, c0_1_0_1_3, c0_1_0_2_0, c0_1_0_2_1, c0_1_0_2_2, c0_1_0_2_3, c0_1_0_3_0, c0_1_0_3_1, c0_1_0_3_2, c0_1_0_3_3, c0_1_1_0_0, c0_1_1_0_1, c0_1_1_0_2, c0_1_1_0_3, c0_1_1_1_0, c0_1_1_1_1, c0_1_1_1_2, c0_1_1_1_3, c0_1_1_2_0, c0_1_1_2_1, c0_1_1_2_2, c0_1_1_2_3, c0_1_1_3_0, c0_1_1_3_1, c0_1_1_3_2, c0_1_1_3_3, c0_1_2_0_0, c0_1_2_0_1, c0_1_2_0_2, c0_1_2_0_3, c0_1_2_1_0, c0_1_2_1_1, c0_1_2_1_2, c0_1_2_1_3, c0_1_2_2_0, c0_1_2_2_1, c0_1_2_2_2, c0_1_2_2_3, c0_1_2_3_0, c0_1_2_3_1, c0_1_2_3_2, c0_1_2_3_3, c0_1_3_0_0, c0_1_3_0_1, c0_1_3_0_2, c0_1_3_0_3, c0_1_3_1_0, c0_1_3_1_1, c0_1_3_1_2, c0_1_3_1_3, c0_1_3_2_0, c0_1_3_2_1, c0_1_3_2_2, c0_1_3_2_3, c0_1_3_3_0, c0_1_3_3_1, c0_1_3_3_2, c0_1_3_3_3, hJ1, hJ2, hJ3, Fin.isValue]; ring
    have hR2 : (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) 2 = v 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by
      change (∑ i, ∑ j, ∑ b, curvature G₁ 0 2 i j b * (J2 v) i * (J3 v) j * (J1 v) b) = _
      rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
      simp only [c0_2_0_0_0, c0_2_0_0_1, c0_2_0_0_2, c0_2_0_0_3, c0_2_0_1_0, c0_2_0_1_1, c0_2_0_1_2, c0_2_0_1_3, c0_2_0_2_0, c0_2_0_2_1, c0_2_0_2_2, c0_2_0_2_3, c0_2_0_3_0, c0_2_0_3_1, c0_2_0_3_2, c0_2_0_3_3, c0_2_1_0_0, c0_2_1_0_1, c0_2_1_0_2, c0_2_1_0_3, c0_2_1_1_0, c0_2_1_1_1, c0_2_1_1_2, c0_2_1_1_3, c0_2_1_2_0, c0_2_1_2_1, c0_2_1_2_2, c0_2_1_2_3, c0_2_1_3_0, c0_2_1_3_1, c0_2_1_3_2, c0_2_1_3_3, c0_2_2_0_0, c0_2_2_0_1, c0_2_2_0_2, c0_2_2_0_3, c0_2_2_1_0, c0_2_2_1_1, c0_2_2_1_2, c0_2_2_1_3, c0_2_2_2_0, c0_2_2_2_1, c0_2_2_2_2, c0_2_2_2_3, c0_2_2_3_0, c0_2_2_3_1, c0_2_2_3_2, c0_2_2_3_3, c0_2_3_0_0, c0_2_3_0_1, c0_2_3_0_2, c0_2_3_0_3, c0_2_3_1_0, c0_2_3_1_1, c0_2_3_1_2, c0_2_3_1_3, c0_2_3_2_0, c0_2_3_2_1, c0_2_3_2_2, c0_2_3_2_3, c0_2_3_3_0, c0_2_3_3_1, c0_2_3_3_2, c0_2_3_3_3, hJ1, hJ2, hJ3, Fin.isValue]; ring
    have hR3 : (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) 3 = v 3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by
      change (∑ i, ∑ j, ∑ b, curvature G₁ 0 3 i j b * (J2 v) i * (J3 v) j * (J1 v) b) = _
      rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
      simp only [c0_3_0_0_0, c0_3_0_0_1, c0_3_0_0_2, c0_3_0_0_3, c0_3_0_1_0, c0_3_0_1_1, c0_3_0_1_2, c0_3_0_1_3, c0_3_0_2_0, c0_3_0_2_1, c0_3_0_2_2, c0_3_0_2_3, c0_3_0_3_0, c0_3_0_3_1, c0_3_0_3_2, c0_3_0_3_3, c0_3_1_0_0, c0_3_1_0_1, c0_3_1_0_2, c0_3_1_0_3, c0_3_1_1_0, c0_3_1_1_1, c0_3_1_1_2, c0_3_1_1_3, c0_3_1_2_0, c0_3_1_2_1, c0_3_1_2_2, c0_3_1_2_3, c0_3_1_3_0, c0_3_1_3_1, c0_3_1_3_2, c0_3_1_3_3, c0_3_2_0_0, c0_3_2_0_1, c0_3_2_0_2, c0_3_2_0_3, c0_3_2_1_0, c0_3_2_1_1, c0_3_2_1_2, c0_3_2_1_3, c0_3_2_2_0, c0_3_2_2_1, c0_3_2_2_2, c0_3_2_2_3, c0_3_2_3_0, c0_3_2_3_1, c0_3_2_3_2, c0_3_2_3_3, c0_3_3_0_0, c0_3_3_0_1, c0_3_3_0_2, c0_3_3_0_3, c0_3_3_1_0, c0_3_3_1_1, c0_3_3_1_2, c0_3_3_1_3, c0_3_3_2_0, c0_3_3_2_1, c0_3_3_2_2, c0_3_3_2_3, c0_3_3_3_0, c0_3_3_3_1, c0_3_3_3_2, c0_3_3_3_3, hJ1, hJ2, hJ3, Fin.isValue]; ring
    rw [hR0, hR1, hR2, hR3]; ring
  rw [hval]
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
      by_contra h; push_neg at h; apply hv; ext i; fin_cases i <;> tauto
    rcases hne with h | h | h | h <;> nlinarith [sq_pos_of_ne_zero h,
      sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  nlinarith [sq_pos_of_pos hpos]

/-! Part 5: Disconnected manifold M = ULift (Bool × E 4) and main disproof -/

abbrev M4 : Type u := ULift.{u} (Bool × E 4)

def mChart (b : Bool) : OpenPartialHomeomorph M4 (E 4) where
  toFun p := p.down.2
  invFun z := ULift.up (b, z)
  source := {p : M4 | p.down.1 = b}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' p hp := by
    cases p with | up q => cases q with | mk b' z =>
      change b' = b at hp
      subst hp; rfl
  right_inv' _ _ := rfl
  open_source := (isOpen_discrete {b}).preimage (continuous_fst.comp continuous_uliftDown)
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_snd.comp continuous_uliftDown).continuousOn
  continuousOn_invFun := (continuous_uliftUp.comp (continuous_const.prodMk continuous_id)).continuousOn

def instChartedSpaceM4 : ChartedSpace (E 4) M4 where
  atlas := {mChart false, mChart true}
  chartAt p := mChart p.down.1
  mem_chart_source p := rfl
  chart_mem_atlas p := by cases p.down.1 <;> simp

def instIsManifoldM4 :
    letI : ChartedSpace (E 4) M4 := instChartedSpaceM4
    IsManifold (𝓡 4) ∞ M4 := by
  letI : ChartedSpace (E 4) M4 := instChartedSpaceM4
  letI : HasGroupoid M4 (contDiffGroupoid ∞ (𝓡 4)) := ⟨?_⟩
  · exact IsManifold.mk
  intro e₁ e₂ he₁ he₂
  change e₁ ∈ ({mChart false, mChart true} : Set (OpenPartialHomeomorph M4 (E 4))) at he₁
  change e₂ ∈ ({mChart false, mChart true} : Set (OpenPartialHomeomorph M4 (E 4))) at he₂
  have hdir : ∀ b₁ b₂ : Bool,
      ContDiffOn ℝ ∞ ((mChart b₁).symm.trans (mChart b₂))
        ((mChart b₁).symm.trans (mChart b₂)).source := by
    intro b₁ b₂
    by_cases hb : b₁ = b₂
    · subst hb
      exact contDiffOn_id.congr fun z _ => rfl
    · have hempty : ((mChart b₁).symm.trans (mChart b₂)).source = ∅ := by
        ext z
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mChart, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ,
          true_and, Set.mem_empty_iff_false, iff_false]
        exact hb
      rw [hempty]
      exact contDiffOn_empty
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
    (rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
     exact ⟨by simpa [contDiffPregroupoid, extChartAt_model_space_eq_id] using hdir _ _,
            by simpa [contDiffPregroupoid, extChartAt_model_space_eq_id] using hdir _ _⟩)

/-- Convert a matrix `A` to a continuous bilinear form on `E 4`. -/
def matrixToCLM (A : Matrix (Fin 4) (Fin 4) ℝ) : E 4 →L[ℝ] E 4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (A i j) • ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j))

lemma matrixToCLM_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (a b : E 4) :
    matrixToCLM A a b = ∑ i : Fin 4, ∑ j : Fin 4, A i j * a i * b j := by
  unfold matrixToCLM
  simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change A i j * (a i * b j) = A i j * a i * b j
    ring

lemma contDiff_matrixToCLM {G : Coefficients 4}
    (hG : ∀ i j, ContDiff ℝ ∞ (fun z => G z i j)) :
    ContDiff ℝ ∞ (fun z => matrixToCLM (G z)) := by
  letI : NormedAddCommGroup (E 4 →L[ℝ] E 4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E 4 →L[ℝ] E 4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hsmul : ∀ (f : E 4 → ℝ) (c : E 4 →L[ℝ] E 4 →L[ℝ] ℝ),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun z => f z • c) := fun f c hf =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight c).contDiff.comp hf
  have hinner : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z =>
      ∑ j : Fin 4, (G z i j) • ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j))) := by
    intro i
    have hL : ∀ j : Fin 4, ContDiff ℝ ∞ (fun z =>
        (G z i j) • ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j))) :=
      fun j => hsmul _ _ (hG i j)
    exact ContDiff.sum fun j _ => hL j
  unfold matrixToCLM
  exact ContDiff.sum fun i _ => hinner i

lemma isVonNBounded_of_posDef (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hpos : ∀ a : E 4, a ≠ 0 → 0 < matrixToCLM A a a) :
    Bornology.IsVonNBounded ℝ {v : E 4 | matrixToCLM A v v < 1} := by
  have hcont : Continuous (fun v : E 4 => matrixToCLM A v v) :=
    (matrixToCLM A).continuous.clm_apply continuous_id
  have hne : (Metric.sphere (0 : E 4) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere]⟩
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E 4) 1).exists_isMinOn hne hcont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0] at hv₀; simp [Metric.mem_sphere] at hv₀
  set c := matrixToCLM A v₀ v₀ with hc_def
  have hc_pos : 0 < c := hpos v₀ hv₀_ne
  rw [NormedSpace.isVonNBounded_iff, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt c⁻¹ + 1, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]; positivity
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E 4) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le)]
      exact inv_mul_cancel₀ hnv.ne'
    have hle : c ≤ matrixToCLM A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hunit
    have hscale : matrixToCLM A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * matrixToCLM A v v := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp [hnv.ne']
    rw [hscale] at hle
    have hlt1 : matrixToCLM A v v < 1 := hv
    have hsq : ‖v‖ ^ 2 ≤ c⁻¹ := by
      have h1 : c * ‖v‖ ^ 2 ≤ matrixToCLM A v v := by
        have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
        have h2 : (‖v‖ ^ 2)⁻¹ * matrixToCLM A v v * ‖v‖ ^ 2 = matrixToCLM A v v := by
          field_simp [hnv.ne']
        linarith
      have h2 : c * ‖v‖ ^ 2 ≤ 1 := le_trans h1 hlt1.le
      exact (le_inv_mul_iff₀ hc_pos).mpr (by simpa [mul_one, mul_comm] using h2) |> fun h => by
        simpa [mul_one] using h
    have hle_sqrt : ‖v‖ ≤ Real.sqrt c⁻¹ := by
      rw [← Real.sqrt_sq hnv.le]
      exact Real.sqrt_le_sqrt hsq
    linarith

def gM4Coeffs (b : Bool) : Coefficients 4 :=
  if b then fun _ => 1 else G₁

def gM4 :
    letI : ChartedSpace (E 4) (M4.{u}) := instChartedSpaceM4.{u}
    letI : IsManifold (𝓡 4) ∞ (M4.{u}) := instIsManifoldM4.{u}
    SmoothMetric (n := 4) (M := M4.{u}) := by
  letI : ChartedSpace (E 4) (M4.{u}) := instChartedSpaceM4.{u}
  letI : IsManifold (𝓡 4) ∞ (M4.{u}) := instIsManifoldM4.{u}
  refine
    { inner := fun p => matrixToCLM (gM4Coeffs p.down.1 p.down.2)
      symm := fun p v w => ?_
      pos := fun p v hv => ?_
      isVonNBounded := fun p => ?_
      contMDiff := ?_ }
  · change matrixToCLM (gM4Coeffs p.down.1 p.down.2) (v : E 4) (w : E 4) =
        matrixToCLM (gM4Coeffs p.down.1 p.down.2) (w : E 4) (v : E 4)
    have h1 := matrixToCLM_apply (gM4Coeffs p.down.1 p.down.2) (v : E 4) (w : E 4)
    have h2 := matrixToCLM_apply (gM4Coeffs p.down.1 p.down.2) (w : E 4) (v : E 4)
    rw [h1, h2]
    change bilinear (gM4Coeffs p.down.1) p.down.2 v w = bilinear (gM4Coeffs p.down.1) p.down.2 w v
    refine bilinear_symm _ _ ?_ v w
    intro i j
    cases p.down.1
    · exact G₁_symm _ i j
    · simp [gM4Coeffs, Matrix.one_apply, eq_comm]
  · change 0 < matrixToCLM (gM4Coeffs p.down.1 p.down.2) (v : E 4) (v : E 4)
    rw [matrixToCLM_apply (gM4Coeffs p.down.1 p.down.2) (v : E 4) (v : E 4)]
    change 0 < bilinear (gM4Coeffs p.down.1) p.down.2 v v
    cases p.down.1
    · exact G₁_posDef _ v hv
    · unfold bilinear
      simp only [gM4Coeffs, ite_true, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      let vE : E 4 := v
      have hne : ∃ i : Fin 4, vE i ≠ 0 := by
        by_contra h; push_neg at h; apply hv; exact (EuclideanSpace.equiv (Fin 4) ℝ).injective (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      have : 0 < vE i₀ * vE i₀ := mul_self_pos.mpr hi₀
      exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ => mul_self_nonneg (vE i)) (Finset.mem_univ i₀))
  · refine isVonNBounded_of_posDef _ fun v hv => ?_
    rw [matrixToCLM_apply]
    change 0 < bilinear (gM4Coeffs p.down.1) p.down.2 v v
    cases p.down.1
    · exact G₁_posDef _ v hv
    · unfold bilinear
      simp only [gM4Coeffs, ite_true, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hne : ∃ i : Fin 4, v i ≠ 0 := by
        by_contra h; push_neg at h; apply hv; ext i; exact h i
      obtain ⟨i₀, hi₀⟩ := hne
      exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i₀))
  · intro p
    have hcd : ContDiff ℝ ∞ (fun z => matrixToCLM (gM4Coeffs p.down.1 z)) := by
      cases p.down.1
      · exact contDiff_matrixToCLM G₁_smooth
      · exact contDiff_matrixToCLM fun i j => contDiff_const
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    rw [contMDiffAt_iff]
    have hopen : IsOpen {q : M4 | q.down.1 = p.down.1} :=
      (isOpen_discrete {p.down.1}).preimage (continuous_fst.comp continuous_uliftDown)
    have htriv_eq : ∀ q : M4, q.down.1 = p.down.1 →
        (trivializationAt (E 4 →L[ℝ] E 4 →L[ℝ] ℝ)
          (fun x : M4 => TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) p
          (TotalSpace.mk' (E 4 →L[ℝ] E 4 →L[ℝ] ℝ) q (matrixToCLM (gM4Coeffs q.down.1 q.down.2)))).2 =
          matrixToCLM (gM4Coeffs p.down.1 q.down.2) := by
      intro q hq
      have htcc_pq : tangentCoordChange (𝓡 4) p q q = ContinuousLinearMap.id ℝ (E 4) := by
        rw [tangentCoordChange_def]
        have hch : extChartAt (𝓡 4) q ∘ (extChartAt (𝓡 4) p).symm = id := by
          funext x; change (mChart.{u} q.down.1) (ULift.up.{u} (p.down.1, x)) = x; rfl
        rw [hch]
        exact fderivWithin_id (by simpa [modelWithCornersSelf_coe] using uniqueDiffWithinAt_univ)
      have hq_base : q ∈ (trivializationAt (E 4) (TangentSpace (𝓡 4) (M := M4)) p).baseSet := by
        change q ∈ (chartAt (E 4) p).source
        exact hq
      have hsymm_eq : (trivializationAt (E 4) (TangentSpace (𝓡 4) (M := M4)) p).symmL ℝ q =
          ContinuousLinearMap.id ℝ (E 4) := by
        rw [TangentBundle.symmL_trivializationAt_eq_core hq_base]
        exact htcc_pq
      have hq_base_hom : q ∈ (trivializationAt (E 4 →L[ℝ] ℝ)
          (fun x : M4 => TangentSpace (𝓡 4) x →L[ℝ] ℝ) p).baseSet := by
        rw [hom_trivializationAt_baseSet]
        exact ⟨hq_base, by simp⟩
      have hq_base_R : q ∈ (trivializationAt ℝ (Bundle.Trivial M4 ℝ) p).baseSet := by simp
      have htriv_R : (trivializationAt ℝ (Bundle.Trivial M4 ℝ) p).continuousLinearMapAt ℝ q =
          ContinuousLinearMap.id ℝ ℝ := by
        ext; simp
      have hlin_hom : ∀ (φ : TangentSpace (𝓡 4) q →L[ℝ] ℝ),
          (trivializationAt (E 4 →L[ℝ] ℝ)
            (fun x : M4 => TangentSpace (𝓡 4) x →L[ℝ] ℝ) p).continuousLinearMapAt ℝ q φ =
          φ.comp ((trivializationAt (E 4) (TangentSpace (𝓡 4) (M := M4)) p).symmL ℝ q) := by
        intro φ
        rw [Trivialization.continuousLinearMapAt_apply,
          Trivialization.coe_linearMapAt_of_mem _ hq_base_hom]
        change ContinuousLinearMap.inCoordinates (E 4) (TangentSpace (𝓡 4) (M := M4))
          ℝ (Bundle.Trivial M4 ℝ) p q p q φ = _
        rw [ContinuousLinearMap.inCoordinates, htriv_R, ContinuousLinearMap.id_comp]
      change ContinuousLinearMap.inCoordinates (E 4) (TangentSpace (𝓡 4) (M := M4))
        (E 4 →L[ℝ] ℝ) (fun x : M4 => TangentSpace (𝓡 4) x →L[ℝ] ℝ) p q p q
        (matrixToCLM (gM4Coeffs q.down.1 q.down.2)) =
        matrixToCLM (gM4Coeffs p.down.1 q.down.2)
      dsimp only [ContinuousLinearMap.inCoordinates]
      ext v w
      simp only [ContinuousLinearMap.comp_apply, hlin_hom, hsymm_eq, hq]
      rfl
    have hcont : ContinuousAt (fun q : M4 => (trivializationAt (E 4 →L[ℝ] E 4 →L[ℝ] ℝ)
        (fun x : M4 => TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) p
        (TotalSpace.mk' (E 4 →L[ℝ] E 4 →L[ℝ] ℝ) q (matrixToCLM (gM4Coeffs q.down.1 q.down.2)))).2) p := by
      refine (hcd.continuous.comp (continuous_snd.comp continuous_uliftDown)).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds rfl] with q hq
      exact htriv_eq q hq
    refine ⟨hcont, ?_⟩
    refine (hcd.contDiffAt.contDiffWithinAt (s := Set.range (𝓡 4))).congr ?_ ?_
    · intro z _
      exact htriv_eq (ULift.up (p.down.1, z)) rfl
    · exact htriv_eq p rfl

def fM4 (p : M4) : ℝ :=
  if p.down.1 then (1 / 2 : ℝ) * ∑ i : Fin 4, (p.down.2 i) ^ 2 else 0

def rateM4 (p : M4) : ℝ :=
  if p.down.1 then 1 else 0

lemma mfderiv_mChart_symm (b : Bool) (z : E 4) (v : E 4) :
    letI : ChartedSpace (E 4) (M4.{u}) := instChartedSpaceM4.{u}
    letI : IsManifold (𝓡 4) ∞ (M4.{u}) := instIsManifoldM4.{u}
    (mfderiv (𝓡 4) (𝓡 4) (mChart.{u} b).symm z) v = v := by
  letI : ChartedSpace (E 4) (M4.{u}) := instChartedSpaceM4.{u}
  letI : IsManifold (𝓡 4) ∞ (M4.{u}) := instIsManifoldM4.{u}
  have hwr : writtenInExtChartAt (𝓡 4) (𝓡 4) z (mChart.{u} b).symm = id := by
    funext y
    change (mChart.{u} ((mChart.{u} b).symm y).down.1) ((mChart.{u} b).symm y) = y
    rfl
  have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) (mChart.{u} b).symm z := by
    rw [mdifferentiableAt_iff]
    refine ⟨(mChart.{u} b).continuousOn_invFun.continuousAt (isOpen_univ.mem_nhds (Set.mem_univ z)), ?_⟩
    rw [hwr]
    exact differentiableWithinAt_id
  have hmf := hmd.mfderiv
  change (mfderiv (𝓡 4) (𝓡 4) (mChart.{u} b).symm z) v = v
  rw [hmf, hwr]
  change fderivWithin ℝ id (Set.range (𝓡 4)) ((extChartAt (𝓡 4) z) z) v = v
  simp [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, fderivWithin_univ]

lemma gM4_isGradientAlmostSoliton :
    letI : ChartedSpace (E 4) M4 := instChartedSpaceM4
    letI : IsManifold (𝓡 4) ∞ M4 := instIsManifoldM4
    IsGradientAlmostSoliton gM4 fM4 rateM4 := by
  letI : ChartedSpace (E 4) M4 := instChartedSpaceM4
  letI : IsManifold (𝓡 4) ∞ M4 := instIsManifoldM4
  have hf_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fM4 := by
    intro p
    rw [contMDiffAt_iff]
    have hcd : ContDiff ℝ ∞ (fun z : E 4 => if p.down.1 then (1 / 2 : ℝ) * ∑ i : Fin 4, (z i) ^ 2 else 0) := by
      cases p.down.1
      · exact contDiff_const
      · exact contDiff_const.mul (ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2)
    refine ⟨?_, ?_⟩
    · refine (hcd.continuous.comp (continuous_snd.comp continuous_uliftDown)).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_discrete {p.down.1}).preimage (continuous_fst.comp continuous_uliftDown)
        |>.mem_nhds rfl] with q hq
      simp only [fM4, Function.comp_apply]
      have : q.down.1 = p.down.1 := hq
      simp [this]
    · exact (hcd.contDiffAt.contDiffWithinAt).congr (fun z _ => rfl) rfl
  have hr_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ rateM4 := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · refine continuousAt_const.congr_of_eventuallyEq (f := fun _ => rateM4 p) ?_
      filter_upwards [(isOpen_discrete {p.down.1}).preimage (continuous_fst.comp continuous_uliftDown)
        |>.mem_nhds rfl] with q hq
      simp only [rateM4]
      have : q.down.1 = p.down.1 := hq
      simp [this]
    · exact contDiffWithinAt_const.congr (fun z _ => rfl) rfl
  have hf_nc : ∃ x y : M4, fM4 x ≠ fM4 y := by
    refine ⟨ULift.up (false, 0), ULift.up (true, EuclideanSpace.single 0 1), ?_⟩
    simp [fM4, EuclideanSpace.single_apply]
  have hr_nc : ∃ x y : M4, rateM4 x ≠ rateM4 y := by
    refine ⟨ULift.up (false, 0), ULift.up (true, 0), ?_⟩
    simp [rateM4]
  refine ⟨hf_smooth, hr_smooth, hf_nc, hr_nc, fun p z _ i j => ?_⟩
  have hG_eq : metricInChart gM4 p = gM4Coeffs p.down.1 := by
    funext y a b
    unfold metricInChart
    have hc : chartAt (E 4) p = mChart p.down.1 := rfl
    dsimp only []
    rw [hc, mfderiv_mChart_symm, mfderiv_mChart_symm]
    change matrixToCLM (gM4Coeffs p.down.1 y) (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      gM4Coeffs p.down.1 y a b
    rw [matrixToCLM_apply]
    change bilinear (gM4Coeffs p.down.1) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = _
    exact bilinear_single_single _ y a b
  rw [hG_eq]
  cases hb : p.down.1
  · -- false: G₁, f = 0, rate = 0
    have hf0 : (fun v => fM4 ((chartAt (E 4) p).symm v)) = fun _ => (0 : ℝ) := by
      funext v; change fM4 (ULift.up (p.down.1, v)) = 0; simp [fM4, hb]
    have hr0 : rateM4 ((chartAt (E 4) p).symm z) = 0 := by
      change rateM4 (ULift.up (p.down.1, z)) = 0; simp [rateM4, hb]
    simp only [gM4Coeffs, Bool.false_eq_true, ite_false, hf0, hr0, zero_mul]
    rw [ricci_G₁ z i j, zero_add]
    unfold hessian
    have hd0 : coordDeriv j (fun _ : E 4 => (0 : ℝ)) = fun _ => 0 :=
      funext fun y => coordDeriv_const j 0 y
    rw [hd0]
    simp [coordDeriv_const]
  · -- true: flat metric 1, f = (1/2) * ∑ (v k)^2, rate = 1
    have hft : (fun v => fM4 ((chartAt (E 4) p).symm v)) =
        fun v => (1 / 2 : ℝ) * ∑ k : Fin 4, (v k) ^ 2 := by
      funext v; change fM4 (ULift.up (p.down.1, v)) = _; simp [fM4, hb]
    have hrt : rateM4 ((chartAt (E 4) p).symm z) = 1 := by
      change rateM4 (ULift.up (p.down.1, z)) = 1; simp [rateM4, hb]
    simp only [gM4Coeffs, ite_true, hft, hrt, one_mul]
    have hchr0 : ∀ y a r s, christoffel (fun _ : E 4 => (1 : Matrix (Fin 4) (Fin 4) ℝ)) y a r s = 0 := by
      intro y a r s; unfold christoffel; simp [coordDeriv_const]
    have hric0 : ricci (fun _ : E 4 => (1 : Matrix (Fin 4) (Fin 4) ℝ)) z i j = 0 := by
      unfold ricci curvature; simp [hchr0, coordDeriv_const]
    rw [hric0, zero_add]
    unfold hessian
    simp only [hchr0, zero_mul, Finset.sum_const_zero, sub_zero]
    have hdj : coordDeriv j (fun v : E 4 => (1 / 2 : ℝ) * ∑ k : Fin 4, (v k) ^ 2) = fun y => y j := by
      funext y
      have hsq_diff : ∀ k : Fin 4, DifferentiableAt ℝ (fun v : E 4 => (v k) ^ 2) y :=
        fun k => (hasFDerivAt_coord k y).differentiableAt.pow 2
      rw [coordDeriv_const_mul j (1 / 2) (DifferentiableAt.fun_sum fun k _ => hsq_diff k),
          coordDeriv_sum Finset.univ j (fun k v => (v k) ^ 2) y (fun k _ => hsq_diff k)]
      have hsq : ∀ k : Fin 4, coordDeriv j (fun v : E 4 => (v k) ^ 2) y =
          if j = k then 2 * y k else 0 := by
        intro k
        unfold coordDeriv
        have hp : HasFDerivAt (fun v : E 4 => (v k) ^ 2) _ y := (hasFDerivAt_coord k y).pow 2
        rw [hp.fderiv]
        simp [nsmul_eq_mul, PiLp.single_apply, eq_comm]
      simp_rw [hsq]
      simp
    rw [hdj, fderiv_apply_single_coord i j z, Matrix.one_apply]

lemma not_hasMultiplyWarpedNeighborhood_M4 :
    letI : ChartedSpace (E 4) M4 := instChartedSpaceM4
    letI : IsManifold (𝓡 4) ∞ M4 := instIsManifoldM4
    ¬ HasMultiplyWarpedNeighborhood gM4 (ULift.up (false, 0)) := by
  letI : ChartedSpace (E 4) M4 := instChartedSpaceM4
  letI : IsManifold (𝓡 4) ∞ M4 := instIsManifoldM4
  intro ⟨k, d, split, lo, hi, V, G, w, e, hfib_prop, hw_prop, hsrc, hp_tgt, he_cd, he_sym_cd, hmetric⟩
  let p₀ : M4 := ULift.up (false, 0)
  let z₀ : E 4 := e.symm p₀
  have hz₀_src : z₀ ∈ e.source := e.map_target hp_tgt
  have hz₀_val : e z₀ = p₀ := e.right_inv hp_tgt
  -- Open neighborhood where e maps into the false component
  let U₀ : Set (E 4) := e.source ∩ e ⁻¹' {q : M4 | q.down.1 = false}
  have hU₀_open : IsOpen U₀ :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      ((isOpen_discrete {false}).preimage (continuous_fst.comp continuous_uliftDown))
  have hz₀_U₀ : z₀ ∈ U₀ := ⟨hz₀_src, by change (e z₀).down.1 = false; rw [hz₀_val]⟩
  let φ : E 4 → E 4 := fun z => (e z).down.2
  let ψ : E 4 → E 4 := fun y => e.symm (ULift.up (false, y))
  let W₀ : Set (E 4) := (fun y : E 4 => ULift.up (false, y)) ⁻¹' e.target
  have hW₀_open : IsOpen W₀ :=
    e.open_target.preimage (continuous_uliftUp.comp (continuous_const.prodMk continuous_id))
  have hφ_cd : ContDiffOn ℝ ∞ φ U₀ := by
    intro z hz
    have hcmd := he_cd z hz.1
    rw [contMDiffWithinAt_iff] at hcmd
    have hcd_U₀ : ContDiffWithinAt ℝ ∞ φ U₀ z := by
      have h1 := (hcmd.2.mono (show U₀ ⊆ (extChartAt (𝓡 4) z).symm ⁻¹' e.source ∩ Set.range (𝓡 4) by
        intro x hx; exact ⟨hx.1, by simp⟩))
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x _
        change (e x).down.2 = (chartAt (E 4) (e z)) (e x)
        have hc : chartAt (E 4) (e z) = mChart (e z).down.1 := rfl
        rw [hc]; rfl
      · change (e z).down.2 = (chartAt (E 4) (e z)) (e z)
        have hc : chartAt (E 4) (e z) = mChart (e z).down.1 := rfl
        rw [hc]; rfl
    exact hcd_U₀
  have hψ_cd : ContDiffOn ℝ ∞ ψ W₀ := by
    intro y hy
    have hcmd := he_sym_cd (ULift.up (false, y)) hy
    rw [contMDiffWithinAt_iff] at hcmd
    exact hcmd.2.mono (fun x hx => ⟨hx, by simp⟩)
  have hφ_maps : ∀ z ∈ U₀, φ z ∈ W₀ := fun z hz => by
    change ULift.up (false, (e z).down.2) ∈ e.target
    have hzb : (e z).down.1 = false := hz.2
    have heq : ULift.up (false, (e z).down.2) = e z := by
      cases h : e z with | up q => cases q with | mk b v =>
        rw [h] at hzb; simp only at hzb; subst hzb; rfl
    rw [heq]; exact e.map_source hz.1
  have hψ_φ : ∀ z ∈ U₀, ψ (φ z) = z := fun z hz => by
    have hzb : (e z).down.1 = false := hz.2
    have heq : ULift.up (false, (e z).down.2) = e z := by
      cases h : e z with | up q => cases q with | mk b v =>
        rw [h] at hzb; simp only at hzb; subst hzb; rfl
    simp only [ψ, φ, heq]
    exact e.left_inv hz.1
  have hφ_ψ : ∀ y ∈ W₀, φ (ψ y) = y := fun y hy => by
    simp only [φ, ψ, e.right_inv hy]
  -- fderiv φ z is bijective on U₀ and equals mfderiv e z
  have hφ_bij : ∀ z ∈ U₀, Function.Bijective (fderiv ℝ φ z) := by
    intro z hz
    have h1 := (hψ_cd.contDiffAt (hW₀_open.mem_nhds (hφ_maps z hz))).differentiableAt (by simp)
    have h2 := (hφ_cd.contDiffAt (hU₀_open.mem_nhds hz)).differentiableAt (by simp)
    have hcomp1 : (ψ ∘ φ) =ᶠ[nhds z] id := by
      filter_upwards [hU₀_open.mem_nhds hz] with x hx; exact hψ_φ x hx
    have hcomp2 : (φ ∘ ψ) =ᶠ[nhds (φ z)] id := by
      filter_upwards [hW₀_open.mem_nhds (hφ_maps z hz)] with y hy; exact hφ_ψ y hy
    have hd1 : (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ (E 4) := by
      have hc : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z)) z :=
        h1.hasFDerivAt.comp z h2.hasFDerivAt
      have hfd := hc.fderiv
      rw [hcomp1.fderiv_eq, fderiv_id] at hfd
      exact hfd.symm
    have hd2 : (fderiv ℝ φ z).comp (fderiv ℝ ψ (φ z)) = ContinuousLinearMap.id ℝ (E 4) := by
      have hψφ : ψ (φ z) = z := hψ_φ z hz
      have h2' : DifferentiableAt ℝ φ (ψ (φ z)) := by rwa [hψφ]
      have hc : HasFDerivAt (φ ∘ ψ) ((fderiv ℝ φ (ψ (φ z))).comp (fderiv ℝ ψ (φ z))) (φ z) :=
        h2'.hasFDerivAt.comp (φ z) h1.hasFDerivAt
      have hfd := hc.fderiv
      rw [hcomp2.fderiv_eq, fderiv_id] at hfd
      have := hfd.symm
      rwa [hψφ] at this
    refine ⟨fun a b hab => ?_, fun b => ⟨fderiv ℝ ψ (φ z) b, ?_⟩⟩
    · have := congrArg (fderiv ℝ ψ (φ z)) hab
      have h1a := congrFun (congrArg DFunLike.coe hd1) a
      have h1b := congrFun (congrArg DFunLike.coe hd1) b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1a h1b
      rw [← h1a, ← h1b, this]
    · have := congrFun (congrArg DFunLike.coe hd2) b
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  have hmfderiv_eq : ∀ z ∈ U₀, ∀ v : E 4,
      (mfderiv (𝓡 4) (𝓡 4) e z) v = fderiv ℝ φ z v := by
    intro z hz v
    have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) e z :=
      (he_cd.contMDiffAt (e.open_source.mem_nhds hz.1)).mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    have hev : writtenInExtChartAt (𝓡 4) (𝓡 4) z e =ᶠ[nhds z] φ := by
      filter_upwards [hU₀_open.mem_nhds hz] with x hx
      change (chartAt (E 4) (e z)) (e x) = (e x).down.2
      rfl
    change fderivWithin ℝ (writtenInExtChartAt (𝓡 4) (𝓡 4) z e) (Set.range (𝓡 4))
      ((extChartAt (𝓡 4) z) z) v = fderiv ℝ φ z v
    have hrange : Set.range (𝓡 4) = Set.univ := by simp
    have hzz : (extChartAt (𝓡 4) z) z = z := rfl
    rw [hrange, hzz, fderivWithin_univ, hev.fderiv_eq]
  -- Construct index equivalence Fin 4 ≃ Option (Σ i : Fin k, Fin (d i))
  have hcard : Fintype.card (Fin 4) = Fintype.card (Option (Σ i : Fin k, Fin (d i))) := by
    have hdim := split.toLinearEquiv.finrank_eq
    simp only [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi_fintype] at hdim
    simp only [Fintype.card_fin, Fintype.card_option, Fintype.card_sigma]
    omega
  let eIdx : Fin 4 ≃ Option (Σ i : Fin k, Fin (d i)) := Fintype.equivOfCardEq hcard
  let c₀ : Fin 4 := eIdx.symm none
  let fib : Fin 4 → Option (Σ i : Fin k, Fin (d i)) := eIdx
  have hfib_c₀ : fib c₀ = none := eIdx.apply_symm_apply none
  have hfib_none : ∀ c, fib c = none → c = c₀ := fun c hc => by
    apply eIdx.injective
    change fib c = fib c₀
    rw [hc, hfib_c₀]
  have hfib_surj : ∀ p : Σ i : Fin k, Fin (d i), ∃ c : Fin 4, fib c = some p :=
    fun p => ⟨eIdx.symm (some p), eIdx.apply_symm_apply (some p)⟩
  have hfib_inj : ∀ c₁ c₂ p, fib c₁ = some p → fib c₂ = some p → c₁ = c₂ :=
    fun c₁ c₂ p h1 h2 => eIdx.injective (h1.trans h2.symm)
  -- Linear equivalence L : E 4 ≃ₗ[ℝ] E 4 aligning standard basis with split
  let stdToProd : E 4 ≃ₗ[ℝ] ℝ × ((i : Fin k) → E (d i)) :=
    { toFun := fun x => (x c₀, fun i => (EuclideanSpace.equiv (Fin (d i)) ℝ).symm
        (fun α => x (eIdx.symm (some ⟨i, α⟩))))
      invFun := fun q => (EuclideanSpace.equiv (Fin 4) ℝ).symm fun c =>
        match fib c with
        | none => q.1
        | some ⟨i, α⟩ => q.2 i α
      map_add' := fun x y => by
        ext
        · rfl
        · rfl
      map_smul' := fun r x => by
        ext
        · rfl
        · rfl
      left_inv := fun x => by
        ext c
        change (match fib c with
          | none => x c₀
          | some ⟨i, α⟩ => x (eIdx.symm (some ⟨i, α⟩))) = x c
        cases hc : fib c with
        | none => exact congrArg x (hfib_none c hc).symm
        | some pc =>
          rcases pc with ⟨i, α⟩
          have : eIdx.symm (some ⟨i, α⟩) = c := eIdx.injective (by simpa [fib] using hc.symm)
          simp [this]
      right_inv := fun q => by
        ext
        · change (match fib c₀ with | none => q.1 | some ⟨i, α⟩ => q.2 i α) = q.1
          simp [hfib_c₀]
        · change (match fib (eIdx.symm (some ⟨_, _⟩)) with | none => q.1 | some ⟨i, α⟩ => q.2 i α) = _
          simp [fib] }
  let L : E 4 ≃L[ℝ] E 4 := (stdToProd.trans split.symm.toLinearEquiv).toContinuousLinearEquiv
  have hsplit_L : ∀ x : E 4, split (L x) = stdToProd x := fun x => split.apply_symm_apply _
  let proj : (i : Fin k) → E 4 → E (d i) := fun i x => (stdToProd x).2 i
  have hproj_def : ∀ i x α c, fib c = some ⟨i, α⟩ → (proj i x) α = x c := by
    intro i x α c hc
    have : eIdx.symm (some ⟨i, α⟩) = c := eIdx.injective (by simpa [fib] using hc.symm)
    change x (eIdx.symm (some ⟨i, α⟩)) = x c
    rw [this]
  -- Pull back φ by L
  let Φ : E 4 → E 4 := fun y => φ (L y)
  let U₁ : Set (E 4) := L ⁻¹' U₀
  have hU₁_open : IsOpen U₁ := hU₀_open.preimage L.continuous
  let y₀ : E 4 := L.symm z₀
  have hy₀_U₁ : y₀ ∈ U₁ := by change L (L.symm z₀) ∈ U₀; simpa using hz₀_U₀
  have hΦ_y₀ : Φ y₀ = 0 := by
    change φ (L (L.symm z₀)) = 0
    rw [L.apply_symm_apply]
    change (e z₀).down.2 = 0
    rw [hz₀_val]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U₁ :=
    hφ_cd.comp L.contDiff.contDiffOn (fun y hy => hy)
  have hfderiv_Φ : ∀ y ∈ U₁, ∀ a : E 4, fderiv ℝ Φ y a = fderiv ℝ φ (L y) (L a) := by
    intro y hy a
    have h1 := (hφ_cd.contDiffAt (hU₀_open.mem_nhds hy)).differentiableAt (by simp)
    have hc : HasFDerivAt Φ ((fderiv ℝ φ (L y)).comp L.toContinuousLinearMap) y :=
      h1.hasFDerivAt.comp y L.hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hΦ_bij : ∀ y ∈ U₁, Function.Bijective (fderiv ℝ Φ y) := by
    intro y hy
    have heq : ⇑(fderiv ℝ Φ y) = (⇑(fderiv ℝ φ (L y))) ∘ (⇑L) := funext (hfderiv_Φ y hy)
    rw [heq]
    exact (hφ_bij (L y) hy).comp L.bijective
  -- Define the exact multiply-warped metric Gm on E 4
  let Gm : Coefficients 4 := fun y c₁ c₂ =>
    match fib c₁, fib c₂ with
    | none, none => 1
    | some ⟨i₁, α₁⟩, some ⟨i₂, α₂⟩ =>
      if h : i₁ = i₂ then (w i₁ (y c₀)) ^ 2 * G i₁ (proj i₁ y) α₁ (h ▸ α₂) else 0
    | _, _ => 0
  have hU₁_mem : ∀ y ∈ U₁, y c₀ ∈ Ioo lo hi ∧ ∀ i, proj i y ∈ V i := by
    intro y hy
    have hys : L y ∈ e.source := hy.1
    rw [hsrc] at hys
    have hys' := hys
    rw [Set.mem_setOf_eq, hsplit_L] at hys'
    exact hys'
  have hGm_base : ∀ y ∈ U₁, Gm y c₀ c₀ = 1 := fun y _ => by simp [Gm, hfib_c₀]
  have hGm_mix1 : ∀ y ∈ U₁, ∀ c, c ≠ c₀ → Gm y c₀ c = 0 := fun y _ c hc => by
    cases hc' : fib c with
    | none => exact absurd (hfib_none c hc') hc
    | some _ => simp [Gm, hfib_c₀, hc']
  have hGm_mix2 : ∀ y ∈ U₁, ∀ c, c ≠ c₀ → Gm y c c₀ = 0 := fun y _ c hc => by
    cases hc' : fib c with
    | none => exact absurd (hfib_none c hc') hc
    | some _ => simp [Gm, hfib_c₀, hc']
  have hGm_fib : ∀ y ∈ U₁, ∀ c₁ c₂ i₁ α₁ i₂ α₂,
      fib c₁ = some ⟨i₁, α₁⟩ → fib c₂ = some ⟨i₂, α₂⟩ →
      Gm y c₁ c₂ = if h : i₁ = i₂ then (w i₁ (y c₀)) ^ 2 * G i₁ (proj i₁ y) α₁ (h ▸ α₂) else 0 :=
    fun y _ c₁ c₂ i₁ α₁ i₂ α₂ h1 h2 => by simp [Gm, h1, h2]
  have hGm_sym : ∀ y ∈ U₁, ∀ c₁ c₂, Gm y c₁ c₂ = Gm y c₂ c₁ := by
    intro y hy c₁ c₂
    cases h1 : fib c₁ with
    | none =>
      cases h2 : fib c₂ with
      | none => simp [Gm, h1, h2]
      | some _ => simp [Gm, h1, h2]
    | some p₁ =>
      rcases p₁ with ⟨i₁, α₁⟩
      cases h2 : fib c₂ with
      | none => simp [Gm, h1, h2]
      | some p₂ =>
        rcases p₂ with ⟨i₂, α₂⟩
        simp only [Gm, h1, h2]
        by_cases hi : i₁ = i₂
        · subst hi
          simp only [dite_true]
          rw [((hfib_prop i₁).2.2.2.1 _ ((hU₁_mem y hy).2 i₁)).1 α₁ α₂]
        · simp [hi, Ne.symm hi]
  have hpb : ∀ y ∈ U₁, ∀ a b : E 4,
      bilinear Gm y a b = bilinear G₁ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) := by
    intro y hy a b
    have hm := hmetric (L y) hy.1 (L a) (L b)
    dsimp only [] at hm
    rw [hmfderiv_eq (L y) hy (L a), hmfderiv_eq (L y) hy (L b),
        ← hfderiv_Φ y hy a, ← hfderiv_Φ y hy b] at hm
    have hinner : gM4.inner (e (L y)) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) =
        bilinear G₁ (Φ y) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) := by
      change matrixToCLM (gM4Coeffs (e (L y)).down.1 (e (L y)).down.2) (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = _
      rw [matrixToCLM_apply]
      have hfb : (e (L y)).down.1 = false := hy.2
      rw [hfb]
      rfl
    rw [hinner, hsplit_L, hsplit_L, hsplit_L] at hm
    rw [hm]
    unfold bilinear
    calc ∑ c₁ : Fin 4, ∑ c₂ : Fin 4, Gm y c₁ c₂ * a c₁ * b c₂
        = ∑ p₁ : Option (Σ i : Fin k, Fin (d i)), ∑ p₂ : Option (Σ i : Fin k, Fin (d i)),
            (match p₁, p₂ with
             | none, none => (1 : ℝ) * a c₀ * b c₀
             | some ⟨i₁, α₁⟩, some ⟨i₂, α₂⟩ =>
               if h : i₁ = i₂ then
                 (w i₁ (y c₀)) ^ 2 * G i₁ (proj i₁ y) α₁ (h ▸ α₂) *
                   a (eIdx.symm (some ⟨i₁, α₁⟩)) * b (eIdx.symm (some ⟨i₂, α₂⟩))
               else 0
             | _, _ => 0) := by
            refine Fintype.sum_equiv eIdx _ _ fun c₁ =>
              Fintype.sum_equiv eIdx _ _ fun c₂ => ?_
            cases h1 : eIdx c₁ with
            | none =>
              have hc₁ := hfib_none c₁ h1
              subst hc₁
              cases h2 : eIdx c₂ with
              | none =>
                have hc₂ := hfib_none c₂ h2
                subst hc₂
                simp [Gm, fib, h1, h2]
              | some p₂ => simp [Gm, fib, h1, h2]
            | some p₁ =>
              rcases p₁ with ⟨i₁, α₁⟩
              have hc₁ : eIdx.symm (some ⟨i₁, α₁⟩) = c₁ := eIdx.injective (by simpa using h1.symm)
              cases h2 : eIdx c₂ with
              | none => simp [Gm, fib, h1, h2]
              | some p₂ =>
                rcases p₂ with ⟨i₂, α₂⟩
                have hc₂ : eIdx.symm (some ⟨i₂, α₂⟩) = c₂ := eIdx.injective (by simpa using h2.symm)
                simp [Gm, fib, h1, h2, hc₁, hc₂]
      _ = (stdToProd a).1 * (stdToProd b).1 +
            ∑ i : Fin k, (w i (y c₀)) ^ 2 *
              ∑ α : Fin (d i), ∑ β : Fin (d i),
                G i (proj i y) α β * (stdToProd a).2 i α * (stdToProd b).2 i β := by
            rw [Fintype.sum_option]
            simp only [Fintype.sum_option, one_mul, Finset.sum_const_zero, add_zero, zero_add]
            congr 1
            rw [Fintype.sum_sigma]
            simp_rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_eq_single i]
            · simp only [dite_true, Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => by
                change _ = (w i (y c₀)) ^ 2 * (G i (proj i y) α β *
                  a (eIdx.symm (some ⟨i, α⟩)) * b (eIdx.symm (some ⟨i, β⟩)))
                ring
            · intro j _ hji
              refine Finset.sum_eq_zero fun β _ => by simp [Ne.symm hji]
            · intro h; exact absurd (Finset.mem_univ i) h
  -- Apply curvature_pullback at y₀!
  have hGm_pos : ∀ y ∈ U₁, ∀ a : E 4, a ≠ 0 → 0 < bilinear Gm y a a := by
    intro y hy a ha
    rw [hpb y hy a a]
    exact G₁_posDef _ _ (fun h0 => ha ((hΦ_bij y hy).1 (by simpa using h0)))
  have hGm_cd : ∀ y ∈ U₁, ∀ c₁ c₂, ContDiffAt ℝ ∞ (fun x => Gm x c₁ c₂) y := by
    intro y hy c₁ c₂
    cases h1 : fib c₁ with
    | none =>
      cases h2 : fib c₂ with
      | none => exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [hU₁_open.mem_nhds hy] with x _; simp [Gm, h1, h2])
      | some _ => exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [hU₁_open.mem_nhds hy] with x _; simp [Gm, h1, h2])
    | some p₁ =>
      rcases p₁ with ⟨i₁, α₁⟩
      cases h2 : fib c₂ with
      | none => exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [hU₁_open.mem_nhds hy] with x _; simp [Gm, h1, h2])
      | some p₂ =>
        rcases p₂ with ⟨i₂, α₂⟩
        by_cases hi : i₁ = i₂
        · subst hi
          have h1' : ContDiffAt ℝ ∞ (fun x : E 4 => (w i₁ (x c₀)) ^ 2) y :=
            (((hw_prop i₁).1.contDiffAt (isOpen_Ioo.mem_nhds (hU₁_mem y hy).1)).comp y
              (EuclideanSpace.proj (𝕜 := ℝ) c₀).contDiff.contDiffAt).pow 2
          have h2' : ContDiffAt ℝ ∞ (fun x : E 4 => G i₁ (proj i₁ x) α₁ α₂) y :=
            ((hfib_prop i₁).2.2.1 α₁ α₂).contDiffAt ((hfib_prop i₁).2.1.mem_nhds ((hU₁_mem y hy).2 i₁))
              |>.comp y (by
                have hlin : ContDiff ℝ ∞ (proj i₁) :=
                  ((EuclideanSpace.equiv (Fin (d i₁)) ℝ).symm.toContinuousLinearMap.comp
                    (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (𝕜 := ℝ) (eIdx.symm (some ⟨i₁, α⟩)))).contDiff
                exact hlin.contDiffAt)
          exact (h1'.mul h2').congr_of_eventuallyEq (by
            filter_upwards [hU₁_open.mem_nhds hy] with x _; simp [Gm, h1, h2])
        · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
            filter_upwards [hU₁_open.mem_nhds hy] with x _; simp [Gm, h1, h2, hi])
  let D := fderiv ℝ Φ y₀
  let v : E 4 := D (EuclideanSpace.single c₀ 1)
  have hv_ne : v ≠ 0 := fun h0 => by
    have : EuclideanSpace.single c₀ (1 : ℝ) = 0 := (hΦ_bij y₀ hy₀_U₁).1 (by simpa [v] using h0)
    have := congrArg (fun x : E 4 => x c₀) this
    simp [EuclideanSpace.single_apply] at this
  let eD : E 4 ≃ₗ[ℝ] E 4 := LinearEquiv.ofBijective D.toLinearMap (hΦ_bij y₀ hy₀_U₁)
  let a : E 4 := eD.symm (J2 v)
  let b : E 4 := eD.symm (J3 v)
  let c : E 4 := eD.symm (J1 v)
  have horth_c0 : ∀ u : E 4, bilinear G₁ 0 v (D u) = 0 → u c₀ = 0 := by
    intro u hu
    have h1 := hpb y₀ hy₀_U₁ (EuclideanSpace.single c₀ 1) u
    rw [hΦ_y₀] at h1
    change bilinear Gm y₀ (EuclideanSpace.single c₀ 1) u = bilinear G₁ 0 v (D u) at h1
    rw [hu] at h1
    rw [bilinear_single_left] at h1
    have hsum : (∑ j : Fin 4, Gm y₀ c₀ j * u j) = u c₀ := by
      rw [Finset.sum_eq_single c₀]
      · simp [hGm_base y₀ hy₀_U₁]
      · intro j _ hj; simp [hGm_mix1 y₀ hy₀_U₁ j hj]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    linarith
  have ha0 : a c₀ = 0 := horth_c0 a (by
    change bilinear G₁ 0 v (eD (eD.symm (J2 v))) = 0; rw [eD.apply_symm_apply]; exact J2_orth v)
  have hb0 : b c₀ = 0 := horth_c0 b (by
    change bilinear G₁ 0 v (eD (eD.symm (J3 v))) = 0; rw [eD.apply_symm_apply]; exact J3_orth v)
  have hc0 : c c₀ = 0 := horth_c0 c (by
    change bilinear G₁ 0 v (eD (eD.symm (J1 v))) = 0; rw [eD.apply_symm_apply]; exact J1_orth v)
  have hcurv := curvature_pullback hU₁_open hΦ_cd G₁_symm hGm_sym
    (fun y _ i j => (G₁_smooth i j).contDiffAt)
    hGm_cd
    (fun y _ => G₁_posDef y)
    hGm_pos
    hpb hΦ_bij hy₀_U₁ a b c
  rw [hΦ_y₀] at hcurv
  have hR_zero : (Rvec Gm y₀ a b c) c₀ = 0 := by
    change ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
      curvature Gm y₀ c₀ p q r * a p * b q * c r = 0
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases hp : p = c₀
    · subst hp; simp [ha0]
    · by_cases hq : q = c₀
      · subst hq; simp [hb0]
      · by_cases hr : r = c₀
        · subst hr; simp [hc0]
        · have hz := warped_curvature_base_zero c₀ fib hfib_c₀ hfib_none hfib_surj hfib_inj
            (fun i => (hfib_prop i).2.1) (fun i => (hfib_prop i).2.2.1)
            (fun i y hy => ((hfib_prop i).2.2.2.1 y hy).1)
            (fun i y hy => ((hfib_prop i).2.2.2.1 y hy).2)
            (fun i => (hw_prop i).1) (fun i s hs => (hw_prop i).2 s hs)
            proj hproj_def U₁ hU₁_open hU₁_mem Gm hGm_base hGm_mix1 hGm_mix2 hGm_fib hy₀_U₁ hp hq hr
          simp [hz]
  have hbil0 : bilinear G₁ 0 (Rvec G₁ 0 (J2 v) (J3 v) (J1 v)) v = 0 := by
    have hDa : D a = J2 v := eD.apply_symm_apply _
    have hDb : D b = J3 v := eD.apply_symm_apply _
    have hDc : D c = J1 v := eD.apply_symm_apply _
    have hpb2 := hpb y₀ hy₀_U₁ (Rvec Gm y₀ a b c) (EuclideanSpace.single c₀ 1)
    rw [hΦ_y₀, hcurv, hDa, hDb, hDc] at hpb2
    rw [← hpb2, bilinear_single_right]
    have hsum : (∑ i : Fin 4, Gm y₀ i c₀ * (Rvec Gm y₀ a b c) i) = (Rvec Gm y₀ a b c) c₀ := by
      rw [Finset.sum_eq_single c₀]
      · simp [hGm_base y₀ hy₀_U₁]
      · intro i _ hi; simp [hGm_mix2 y₀ hy₀_U₁ i hi]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    rw [hsum, hR_zero]
  exact lt_irrefl 0 (hbil0 ▸ G₁_no_warped_vector hv_ne)

instance : T2Space M4 := by
  refine ⟨fun x y hxy => ?_⟩
  have hne : x.down ≠ y.down := fun h => hxy (congrArg ULift.up h)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
  exact ⟨ULift.down ⁻¹' u, ULift.down ⁻¹' v,
    hu.preimage continuous_uliftDown, hv.preimage continuous_uliftDown,
    hxu, hyv, huv.preimage ULift.down⟩

instance : SecondCountableTopology M4 :=
  (Topology.IsInducing.of_comp (f := ULift.down) (g := ULift.up)
    continuous_uliftDown continuous_uliftUp
    (by
      have : ULift.up ∘ ULift.down = (id : M4 → M4) := rfl
      rw [this]; exact Topology.IsInducing.id)).secondCountableTopology

end

end OMA.Mo492460Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492460.main) := by
  intro hmain
  letI : ChartedSpace (E 4) OMA.Mo492460Disproof.M4 := OMA.Mo492460Disproof.instChartedSpaceM4
  letI : IsManifold (𝓡 4) ∞ OMA.Mo492460Disproof.M4 := OMA.Mo492460Disproof.instIsManifoldM4
  have h := hmain 4 (by norm_num) OMA.Mo492460Disproof.M4
    OMA.Mo492460Disproof.gM4 OMA.Mo492460Disproof.fM4 OMA.Mo492460Disproof.rateM4
    OMA.Mo492460Disproof.gM4_isGradientAlmostSoliton (ULift.up (false, 0))
  exact OMA.Mo492460Disproof.not_hasMultiplyWarpedNeighborhood_M4 h
