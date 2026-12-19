import OMAStatements.S_mo_177036

noncomputable section

namespace Disproof_mo_177036

open OMA.S_mo_177036
open Filter Metric
open scoped Manifold ContDiff Topology BigOperators

/-! ### Section 1: Manifold M5 = S^2 x S^3 and smooth immersion eMap -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin (2 + 1))
abbrev E4 := EuclideanSpace ℝ (Fin (3 + 1))
abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev E27 := EuclideanSpace ℝ (Fin 27)
abbrev PM3 := ProjectionMatrix 3

abbrev S2 := Metric.sphere (0 : E3) 1
abbrev S3 := Metric.sphere (0 : E4) 1
abbrev M5 := S2 × S3

local instance instFactE3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance instFactE4 : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
local instance instChartedSpaceS2 : ChartedSpace E2 S2 := EuclideanSpace.instChartedSpaceSphere
local instance instChartedSpaceS3 : ChartedSpace E3 S3 := EuclideanSpace.instChartedSpaceSphere
local instance instIsManifoldS2 : IsManifold (𝓡 2) ω S2 := EuclideanSpace.instIsManifoldSphere
local instance instIsManifoldS3 : IsManifold (𝓡 3) ω S3 := EuclideanSpace.instIsManifoldSphere

/-- Linear equivalence between E2 x E3 and E5. -/
def e23ToE5Lin : (E2 × E3) ≃ₗ[ℝ] E5 where
  toFun p := (EuclideanSpace.equiv (Fin 5) ℝ).symm
    ![p.1 0, p.1 1, p.2 0, p.2 1, p.2 2]
  invFun v := ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 0, v 1],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![v 2, v 3, v 4])
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' r p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    ext i
    · fin_cases i <;> simp
    · fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

def e23ToE5 : (E2 × E3) ≃L[ℝ] E5 :=
  e23ToE5Lin.toContinuousLinearEquiv

/-- ChartedSpace E5 M5 obtained by transporting the product atlas of S2 x S3 along e23ToE5. -/
abbrev chartedSpaceM5 : ChartedSpace E5 M5 where
  atlas := (fun φ : OpenPartialHomeomorph M5 (ModelProd E2 E3) =>
    φ.trans e23ToE5.toHomeomorph.toOpenPartialHomeomorph) '' atlas (ModelProd E2 E3) M5
  chartAt p := (chartAt (ModelProd E2 E3) p).trans e23ToE5.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source p := by
    simp [mem_chart_source]
  chart_mem_atlas p := ⟨chartAt (ModelProd E2 E3) p, chart_mem_atlas (ModelProd E2 E3) p, rfl⟩

lemma isManifoldM5 :
    letI : ChartedSpace E5 M5 := chartedSpaceM5
    IsManifold 𝓘(ℝ, E5) ∞ M5 := by
  let : ChartedSpace E5 M5 := chartedSpaceM5
  apply isManifold_of_contDiffOn 𝓘(ℝ, E5) ∞ M5
  rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
  have hmem := (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)))
    hφ₁ hφ₂).1
  have hL : ContDiff ℝ ∞ (e23ToE5 : E2 × E3 → E5) := e23ToE5.contDiff
  have hLinv : ContDiff ℝ ∞ (e23ToE5.symm : E5 → E2 × E3) := e23ToE5.symm.contDiff
  have hcomp : ContDiffOn ℝ ∞
      (fun x : E5 => e23ToE5 (((𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) ∘ (φ₁.symm.trans φ₂) ∘
        (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)).symm) (e23ToE5.symm x)))
      (((φ₁.trans e23ToE5.toHomeomorph.toOpenPartialHomeomorph).symm.trans
        (φ₂.trans e23ToE5.toHomeomorph.toOpenPartialHomeomorph)).source) := by
    refine hL.comp_contDiffOn (hmem.comp hLinv.contDiffOn fun x hx => ?_)
    refine ⟨?_, ⟨e23ToE5.symm x, rfl⟩⟩
    change e23ToE5.symm x ∈ (φ₁.symm.trans φ₂).source
    simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_source] using hx
  refine hcomp.congr_mono (fun x _ => ?_) (fun x hx => ?_)
  · simp [OpenPartialHomeomorph.trans_apply]
  · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hx

/-- Rank-1 Hermitian projection matrix P(x) associated to x in E3. -/
def Pmat (x : E3) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => (((1 + x 2) / 2 : ℝ) : ℂ)
  | 0, 1 => ⟨x 0 / 2, -(x 1 / 2)⟩
  | 1, 0 => ⟨x 0 / 2, x 1 / 2⟩
  | 1, 1 => (((1 - x 2) / 2 : ℝ) : ℂ)

/-- SU(2)-type 2x2 complex matrix linear in y in E4. -/
def Gmat (y : E4) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => ⟨y 0, y 1⟩
  | 0, 1 => ⟨-y 2, y 3⟩
  | 1, 0 => ⟨y 2, y 3⟩
  | 1, 1 => ⟨y 0, -y 1⟩

/-- Ambient smooth map E3 x E4 -> ProjectionMatrix 3. -/
def E_amb (xy : E3 × E4) : PM3 := fun ij =>
  if h1 : ij.1.val < 2 then
    if h2 : ij.2.val < 2 then
      (1 / 2 : ℂ) * Pmat xy.1 ⟨ij.1.val, h1⟩ ⟨ij.2.val, h2⟩
    else
      (1 / 2 : ℂ) * ∑ k : Fin 2,
        Pmat xy.1 ⟨ij.1.val, h1⟩ k * star (Gmat xy.2 ⟨ij.2.val - 2, by omega⟩ k)
  else
    if h2 : ij.2.val < 2 then
      (1 / 2 : ℂ) * ∑ k : Fin 2,
        Gmat xy.2 ⟨ij.1.val - 2, by omega⟩ k * Pmat xy.1 k ⟨ij.2.val, h2⟩
    else
      (1 / 2 : ℂ) * ∑ k : Fin 2, ∑ l : Fin 2,
        Gmat xy.2 ⟨ij.1.val - 2, by omega⟩ k * Pmat xy.1 k l *
          star (Gmat xy.2 ⟨ij.2.val - 2, by omega⟩ l)

def eMap (p : M5) : PM3 := E_amb (p.1.1, p.2.1)

lemma contDiff_coord_E3 (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_coord_E4 (i : Fin 4) : ContDiff ℝ ∞ (fun y : E4 => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_Pmat (a b : Fin 2) : ContDiff ℝ ∞ (fun x : E3 => Pmat x a b) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : E3 => ((x i : ℝ) : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_coord_E3 i)
  fin_cases a <;> fin_cases b <;> dsimp [Pmat]
  · have : (fun x : E3 => (((1 + x 2) / 2 : ℝ) : ℂ)) =
        fun x => (1 + ((x 2 : ℝ) : ℂ)) * (1 / 2 : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact (contDiff_const.add (hc 2)).mul contDiff_const
  · have : (fun x : E3 => (⟨x 0 / 2, -(x 1 / 2)⟩ : ℂ)) =
        fun x => ((x 0 : ℝ) : ℂ) * (1 / 2 : ℂ) + ((x 1 : ℝ) : ℂ) * (-(1 / 2 : ℂ) * Complex.I) := by
      funext x; apply Complex.ext <;> simp <;> ring
    rw [this]; exact ((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)
  · have : (fun x : E3 => (⟨x 0 / 2, x 1 / 2⟩ : ℂ)) =
        fun x => ((x 0 : ℝ) : ℂ) * (1 / 2 : ℂ) + ((x 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * Complex.I) := by
      funext x; apply Complex.ext <;> simp <;> ring
    rw [this]; exact ((hc 0).mul contDiff_const).add ((hc 1).mul contDiff_const)
  · have : (fun x : E3 => (((1 - x 2) / 2 : ℝ) : ℂ)) =
        fun x => (1 - ((x 2 : ℝ) : ℂ)) * (1 / 2 : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact (contDiff_const.sub (hc 2)).mul contDiff_const

lemma contDiff_Gmat (a b : Fin 2) : ContDiff ℝ ∞ (fun y : E4 => Gmat y a b) := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : E4 => ((y i : ℝ) : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_coord_E4 i)
  fin_cases a <;> fin_cases b <;> dsimp [Gmat]
  · have : (fun y : E4 => (⟨y 0, y 1⟩ : ℂ)) =
        fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [this]; exact (hc 0).add ((hc 1).mul contDiff_const)
  · have : (fun y : E4 => (⟨-y 2, y 3⟩ : ℂ)) =
        fun y => -((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [this]; exact (hc 2).neg.add ((hc 3).mul contDiff_const)
  · have : (fun y : E4 => (⟨y 2, y 3⟩ : ℂ)) =
        fun y => ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [this]; exact (hc 2).add ((hc 3).mul contDiff_const)
  · have : (fun y : E4 => (⟨y 0, -y 1⟩ : ℂ)) =
        fun y => ((y 0 : ℝ) : ℂ) + (-((y 1 : ℝ) : ℂ)) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [this]; exact (hc 0).add ((hc 1).neg.mul contDiff_const)

lemma contDiff_E_amb : ContDiff ℝ ∞ E_amb := by
  rw [contDiff_pi]
  intro ij
  dsimp [E_amb]
  split_ifs with h1 h2 h2
  · exact contDiff_const.mul ((contDiff_Pmat _ _).comp contDiff_fst)
  · refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
    exact ((contDiff_Pmat _ _).comp contDiff_fst).mul
      (Complex.conjCLE.contDiff.comp ((contDiff_Gmat _ _).comp contDiff_snd))
  · refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
    exact ((contDiff_Gmat _ _).comp contDiff_snd).mul ((contDiff_Pmat _ _).comp contDiff_fst)
  · refine contDiff_const.mul (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_)
    exact (((contDiff_Gmat _ _).comp contDiff_snd).mul
      ((contDiff_Pmat _ _).comp contDiff_fst)).mul
      (Complex.conjCLE.contDiff.comp ((contDiff_Gmat _ _).comp contDiff_snd))

/-- Gmat is R-linear in y. -/
lemma Gmat_add (y₁ y₂ : E4) (a b : Fin 2) : Gmat (y₁ + y₂) a b = Gmat y₁ a b + Gmat y₂ a b := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [Gmat] <;> ring

lemma Gmat_smul (r : ℝ) (y : E4) (a b : Fin 2) : Gmat (r • y) a b = (r : ℂ) * Gmat y a b := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [Gmat]

/-- Gmat(y)^* * Gmat(y) = (sum y_i^2) * I_2. -/
lemma Gmat_star_mul_Gmat (y : E4) (a b : Fin 2) :
    ∑ k : Fin 2, star (Gmat y k a) * Gmat y k b =
      if a = b then ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 : ℝ) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_two, Gmat, Fin.isValue, ↓reduceIte, Fin.zero_eta,
      Fin.reduceEq] <;>
    apply Complex.ext <;> simp [pow_two] <;> ring

lemma fderiv_E_amb_injective (xy : E3 × E4) : Function.Injective (fderiv ℝ E_amb xy) := by
  rw [injective_iff_map_eq_zero]
  intro dxy hdxy
  have hdiff : DifferentiableAt ℝ E_amb xy := contDiff_E_amb.differentiable (by simp) xy
  have hcoord : ∀ ij : Fin 4 × Fin 4,
      HasDerivAt (fun t : ℝ => E_amb (xy + t • dxy) ij) 0 0 := by
    intro ij
    have h1 : HasFDerivAt E_amb (fderiv ℝ E_amb xy) xy := hdiff.hasFDerivAt
    let pr : PM3 →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × Fin 4 => ℂ) ij
    have h2 : HasFDerivAt (fun p => E_amb p ij) (pr.comp (fderiv ℝ E_amb xy)) xy :=
      pr.hasFDerivAt.comp xy h1
    have h3 : HasDerivAt (fun t : ℝ => xy + t • dxy) dxy (0 : ℝ) := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const dxy).const_add xy
      simpa using this
    have h30 : (xy + (0 : ℝ) • dxy) = xy := by simp
    have h4 : HasDerivAt (fun t : ℝ => E_amb (xy + t • dxy) ij)
        ((pr.comp (fderiv ℝ E_amb xy)) dxy) (0 : ℝ) := by
      have h2' : HasFDerivAt (fun p => E_amb p ij) (pr.comp (fderiv ℝ E_amb xy))
          ((fun t : ℝ => xy + t • dxy) 0) := by
        simpa [h30] using h2
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2' h3
    simpa [pr, hdxy] using h4
  have hdx2 : dxy.1 2 = 0 := by
    have h := hcoord (0, 0)
    have hval : (fun t : ℝ => E_amb (xy + t • dxy) (0, 0)) =
        fun t : ℝ => (((1 + xy.1 2) / 4 : ℝ) : ℂ) + (t : ℂ) * (((dxy.1 2 / 4 : ℝ) : ℂ)) := by
      ext t; simp [E_amb, Pmat]; apply Complex.ext <;> simp <;> ring
    rw [hval] at h
    have h' : HasDerivAt (fun t : ℝ => (((1 + xy.1 2) / 4 : ℝ) : ℂ) +
        (t : ℂ) * (((dxy.1 2 / 4 : ℝ) : ℂ))) (((dxy.1 2 / 4 : ℝ) : ℂ)) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (((dxy.1 2 / 4 : ℝ) : ℂ))).const_add (((1 + xy.1 2) / 4 : ℝ) : ℂ)
      simpa using this
    have heq := h.unique h'
    have hre := congrArg Complex.re heq
    simp at hre
    linarith
  have hdx01 : dxy.1 0 = 0 ∧ dxy.1 1 = 0 := by
    have h := hcoord (1, 0)
    have hval : (fun t : ℝ => E_amb (xy + t • dxy) (1, 0)) =
        fun t : ℝ => (1 / 2 : ℂ) * Pmat xy.1 1 0 +
          (t : ℂ) * ((1 / 2 : ℂ) * ⟨dxy.1 0 / 2, dxy.1 1 / 2⟩) := by
      ext t; simp [E_amb, Pmat]; apply Complex.ext <;> simp <;> ring
    rw [hval] at h
    have h' : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) * Pmat xy.1 1 0 +
        (t : ℂ) * ((1 / 2 : ℂ) * ⟨dxy.1 0 / 2, dxy.1 1 / 2⟩))
        ((1 / 2 : ℂ) * ⟨dxy.1 0 / 2, dxy.1 1 / 2⟩) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        ((1 / 2 : ℂ) * ⟨dxy.1 0 / 2, dxy.1 1 / 2⟩)).const_add ((1 / 2 : ℂ) * Pmat xy.1 1 0)
      simpa using this
    have heq := h.unique h'
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp at hre him
    exact ⟨by linarith, by linarith⟩
  have hdx : dxy.1 = 0 := by
    ext i
    fin_cases i
    · exact hdx01.1
    · exact hdx01.2
    · exact hdx2
  have hGmulP : ∀ (a b : Fin 2), ∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b = 0 := by
    intro a b
    let i4 : Fin 4 := ⟨a.val + 2, by omega⟩
    let j4 : Fin 4 := ⟨b.val, by omega⟩
    have h := hcoord (i4, j4)
    have hval : (fun t : ℝ => E_amb (xy + t • dxy) (i4, j4)) =
        fun t : ℝ => (1 / 2 : ℂ) * (∑ k : Fin 2, Gmat xy.2 a k * Pmat xy.1 k b) +
          (t : ℂ) * ((1 / 2 : ℂ) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b)) := by
      ext t
      have hfst : (xy + t • dxy).1 = xy.1 := by simp [hdx]
      have hsnd : (xy + t • dxy).2 = xy.2 + t • dxy.2 := rfl
      simp only [E_amb, i4, j4, show ¬ (a.val + 2 < 2) by omega, show b.val < 2 by omega,
        ↓reduceDIte, hfst, hsnd, Nat.add_sub_cancel, Fin.eta]
      simp_rw [Gmat_add, Gmat_smul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hval] at h
    have h' : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) * (∑ k : Fin 2, Gmat xy.2 a k * Pmat xy.1 k b) +
        (t : ℂ) * ((1 / 2 : ℂ) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b)))
        ((1 / 2 : ℂ) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b)) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        ((1 / 2 : ℂ) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b))).const_add
        ((1 / 2 : ℂ) * (∑ k : Fin 2, Gmat xy.2 a k * Pmat xy.1 k b))
      simpa using this
    have heq := h.unique h'
    have h12 : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp heq.symm).resolve_left h12
  have hnorm_zero : dxy.2 0 ^ 2 + dxy.2 1 ^ 2 + dxy.2 2 ^ 2 + dxy.2 3 ^ 2 = 0 := by
    have h0 : ∑ b : Fin 2, ∑ a : Fin 2,
        star (Gmat dxy.2 a b) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b) = 0 := by
      simp [hGmulP]
    have h1 : ∑ b : Fin 2, ∑ a : Fin 2,
        star (Gmat dxy.2 a b) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b) =
        ((dxy.2 0 ^ 2 + dxy.2 1 ^ 2 + dxy.2 2 ^ 2 + dxy.2 3 ^ 2 : ℝ) : ℂ) *
          (Pmat xy.1 0 0 + Pmat xy.1 1 1) := by
      calc
        ∑ b : Fin 2, ∑ a : Fin 2,
            star (Gmat dxy.2 a b) * (∑ k : Fin 2, Gmat dxy.2 a k * Pmat xy.1 k b)
          = ∑ b : Fin 2, ∑ k : Fin 2,
              (∑ a : Fin 2, star (Gmat dxy.2 a b) * Gmat dxy.2 a k) * Pmat xy.1 k b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ b : Fin 2, ∑ k : Fin 2,
              (if b = k then ((dxy.2 0 ^ 2 + dxy.2 1 ^ 2 + dxy.2 2 ^ 2 + dxy.2 3 ^ 2 : ℝ) : ℂ)
               else 0) * Pmat xy.1 k b := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Gmat_star_mul_Gmat]
        _ = ((dxy.2 0 ^ 2 + dxy.2 1 ^ 2 + dxy.2 2 ^ 2 + dxy.2 3 ^ 2 : ℝ) : ℂ) *
              (Pmat xy.1 0 0 + Pmat xy.1 1 1) := by
            simp [Fin.sum_univ_two]
            ring
    have htr : Pmat xy.1 0 0 + Pmat xy.1 1 1 = 1 := by
      simp only [Pmat]
      apply Complex.ext <;> simp <;> ring
    rw [h1, htr, mul_one] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hdy : dxy.2 = 0 := by
    ext i
    have hsq : dxy.2 0 ^ 2 = 0 ∧ dxy.2 1 ^ 2 = 0 ∧ dxy.2 2 ^ 2 = 0 ∧ dxy.2 3 ^ 2 = 0 := by
      refine ⟨by nlinarith [sq_nonneg (dxy.2 1), sq_nonneg (dxy.2 2), sq_nonneg (dxy.2 3)],
        by nlinarith [sq_nonneg (dxy.2 0), sq_nonneg (dxy.2 2), sq_nonneg (dxy.2 3)],
        by nlinarith [sq_nonneg (dxy.2 0), sq_nonneg (dxy.2 1), sq_nonneg (dxy.2 3)],
        by nlinarith [sq_nonneg (dxy.2 0), sq_nonneg (dxy.2 1), sq_nonneg (dxy.2 2)]⟩
    fin_cases i
    · exact sq_eq_zero_iff.mp hsq.1
    · exact sq_eq_zero_iff.mp hsq.2.1
    · exact sq_eq_zero_iff.mp hsq.2.2.1
    · exact sq_eq_zero_iff.mp hsq.2.2.2
  exact Prod.ext hdx hdy

lemma contDiff_stereographic'_symm (n : ℕ) [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) =>
      ((stereographic' n v).symm w : EuclideanSpace ℝ (Fin (n + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  have H₂ : ContDiff ℝ ω ((stereoInvFunAux (v : E) ∘ (ℝ ∙ (v : E))ᗮ.subtypeL) ∘ U.symm) :=
    (contDiff_stereoInvFunAux (m := ω) (v := v.val) |>.comp
      (ℝ ∙ (v : E))ᗮ.subtypeL.contDiff).comp U.symm.contDiff
  have heq : (fun w : EuclideanSpace ℝ (Fin n) => ((stereographic' n v).symm w : E)) =
      ((stereoInvFunAux (v : E) ∘ (ℝ ∙ (v : E))ᗮ.subtypeL) ∘ U.symm) := by
    funext w
    simp [stereographic'_symm_apply, stereoInvFunAux, U]
  rw [heq]
  exact H₂.of_le (by simp)

/-- Derivative of stereographic'_symm composed with sphere coercion is injective. -/
lemma fderiv_stereographic'_symm_injective (n : ℕ)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) =>
      ((stereographic' n v).symm w : EuclideanSpace ℝ (Fin (n + 1)))) u) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  let g : EuclideanSpace ℝ (Fin n) → E := fun w => ((stereographic' n v).symm w : E)
  let h : E → EuclideanSpace ℝ (Fin n) := fun z => U (stereoToFun (v : E) z)
  have hg_diff : DifferentiableAt ℝ g u :=
    (contDiff_stereographic'_symm n v).differentiable (by simp) u
  have hgv_ne : (stereographic' n v).symm u ≠ v := by
    have hmem : (stereographic' n v).symm u ∈ (stereographic' n v).source :=
      (stereographic' n v).map_target (by simp)
    simpa [stereographic'_source] using hmem
  have hinner_ne : innerSL ℝ (v : E) (g u) ≠ 1 := by
    intro h1
    apply hgv_ne
    rw [sphere_ext_iff]
    simpa [g, innerSL_apply_apply, real_inner_comm] using h1
  have hh_diff : DifferentiableAt ℝ h (g u) := by
    have hcont : ContDiffOn ℝ ω h {x : E | innerSL ℝ (v : E) x ≠ 1} :=
      U.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (n := ω))
    have hopen : IsOpen {x : E | innerSL ℝ (v : E) x ≠ 1} :=
      isOpen_ne.preimage (innerSL ℝ (v : E)).continuous
    have hcd : ContDiffAt ℝ ∞ h (g u) :=
      (hcont.contDiffAt (hopen.mem_nhds hinner_ne)).of_le (by simp)
    exact hcd.differentiableAt (by simp)
  have hcomp_id : h ∘ g = id := by
    funext w
    have hw : (stereographic' n v) ((stereographic' n v).symm w) = w :=
      (stereographic' n v).right_inv (by simp)
    simpa [h, g, stereographic', stereographic, U] using hw
  have hchain : (fderiv ℝ h (g u)).comp (fderiv ℝ g u) = ContinuousLinearMap.id ℝ _ := by
    have h1 := hh_diff.hasFDerivAt.comp u hg_diff.hasFDerivAt
    rw [hcomp_id] at h1
    exact h1.unique (hasFDerivAt_id u)
  intro w₁ w₂ hw
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w₁) hchain
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L w₂) hchain
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hw]

/-- Extending an injective R-linear map E5 ->L[R] PM3 to a ContinuousLinearEquiv (E5 x E27) ≃L[R] PM3. -/
lemma exists_equiv_extending (L : E5 →L[ℝ] PM3) (hL : Function.Injective L) :
    ∃ equiv : (E5 × E27) ≃L[ℝ] PM3, ∀ u : E5, equiv (u, 0) = L u := by
  have hdim_E5 : Module.finrank ℝ E5 = 5 := finrank_euclideanSpace_fin
  have hdim_E27 : Module.finrank ℝ E27 = 27 := finrank_euclideanSpace_fin
  have hdim_PM3 : Module.finrank ℝ PM3 = 32 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range L.toLinearMap)
  have hdim_range : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 5 := by
    rw [LinearMap.finrank_range_of_inj hL, hdim_E5]
  have hdim_K : Module.finrank ℝ K = 27 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hK
    omega
  have eK : E27 ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq E27 K (by rw [hdim_E27, hdim_K])
  let eRange : E5 ≃ₗ[ℝ] LinearMap.range L.toLinearMap := LinearEquiv.ofInjective L.toLinearMap hL
  let eProd : (E5 × E27) ≃ₗ[ℝ] PM3 :=
    (eRange.prodCongr eK).trans (Submodule.prodEquivOfIsCompl _ _ hK)
  refine ⟨eProd.toContinuousLinearEquiv, fun u => ?_⟩
  change (eRange u : PM3) + (eK 0 : PM3) = L u
  simp [eRange]

/-- Restricting a chart in maximalAtlas to an open subset stays in maximalAtlas. -/
lemma restrOpen_mem_maximalAtlas_self {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M)
    {V : Set M} (hV : IsOpen V) :
    φ.restrOpen V hV ∈ IsManifold.maximalAtlas I ∞ M := by
  rw [IsManifold.mem_maximalAtlas_iff] at hφ ⊢
  intro e' he'
  have hcomp := hφ e' he'
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hcomp ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine hcomp.1.1.congr_mono (fun x _ => ?_) (fun x hx => ?_)
    · simp [OpenPartialHomeomorph.restrOpen]
    · simp only [Set.mem_preimage, Set.mem_inter_iff, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source,
        OpenPartialHomeomorph.restrOpen] at hx ⊢
      exact ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩
  · refine hcomp.1.2.congr_mono (fun x _ => ?_) (fun x hx => ?_)
    · simp [OpenPartialHomeomorph.restrOpen]
    · simp only [Set.mem_preimage, Set.mem_inter_iff, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source,
        OpenPartialHomeomorph.restrOpen] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩
  · refine hcomp.2.1.congr_mono (fun x _ => ?_) (fun x hx => ?_)
    · simp [OpenPartialHomeomorph.restrOpen]
    · simp only [Set.mem_preimage, Set.mem_inter_iff, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source,
        OpenPartialHomeomorph.restrOpen] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩
  · refine hcomp.2.2.congr_mono (fun x _ => ?_) (fun x hx => ?_)
    · simp [OpenPartialHomeomorph.restrOpen]
    · simp only [Set.mem_preimage, Set.mem_inter_iff, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source,
        OpenPartialHomeomorph.restrOpen] at hx ⊢
      exact ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩

/-- General criterion: eMap is a C^∞ immersion M5 -> PM3. -/
lemma isImmersion_eMap :
    letI : ChartedSpace E5 M5 := chartedSpaceM5
    Manifold.IsImmersion 𝓘(ℝ, E5) 𝓘(ℝ, PM3) ∞ eMap := by
  letI : ChartedSpace E5 M5 := chartedSpaceM5
  haveI : IsManifold 𝓘(ℝ, E5) ∞ M5 := isManifoldM5
  apply Manifold.IsImmersionOfComplement.isImmersion (F := E27)
  intro p
  let φ : OpenPartialHomeomorph M5 E5 := chartAt E5 p
  let u₀ : E5 := φ p
  let f : E5 → PM3 := fun u => eMap (φ.symm u)
  let g2 : E2 → E3 := fun w => ((stereographic' 2 (-p.1)).symm w : E3)
  let g3 : E3 → E4 := fun w => ((stereographic' 3 (-p.2)).symm w : E4)
  have hf_eq : f = fun u => E_amb (g2 (e23ToE5.symm u).1, g3 (e23ToE5.symm u).2) := by
    funext u
    rfl
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_eq]
    have hg2 : ContDiff ℝ ∞ g2 := contDiff_stereographic'_symm 2 (-p.1)
    have hg3 : ContDiff ℝ ∞ g3 := contDiff_stereographic'_symm 3 (-p.2)
    exact contDiff_E_amb.comp ((hg2.comp (contDiff_fst.comp e23ToE5.symm.contDiff)).prodMk
      (hg3.comp (contDiff_snd.comp e23ToE5.symm.contDiff)))
  have hf_inj : Function.Injective (fderiv ℝ f u₀) := by
    have hg2_diff : DifferentiableAt ℝ g2 (e23ToE5.symm u₀).1 :=
      (contDiff_stereographic'_symm 2 (-p.1)).differentiable (by simp) _
    have hg3_diff : DifferentiableAt ℝ g3 (e23ToE5.symm u₀).2 :=
      (contDiff_stereographic'_symm 3 (-p.2)).differentiable (by simp) _
    let hpair : E2 × E3 → E3 × E4 := fun q => (g2 q.1, g3 q.2)
    have hhpair : HasFDerivAt hpair
        ((fderiv ℝ g2 (e23ToE5.symm u₀).1).prodMap (fderiv ℝ g3 (e23ToE5.symm u₀).2))
        (e23ToE5.symm u₀) :=
      (hg2_diff.hasFDerivAt.comp (e23ToE5.symm u₀) hasFDerivAt_fst).prodMk
        (hg3_diff.hasFDerivAt.comp (e23ToE5.symm u₀) hasFDerivAt_snd)
    have hE_diff : HasFDerivAt E_amb (fderiv ℝ E_amb (hpair (e23ToE5.symm u₀)))
        (hpair (e23ToE5.symm u₀)) :=
      (contDiff_E_amb.differentiable (by simp) _).hasFDerivAt
    have hf_fderiv : HasFDerivAt f
        ((fderiv ℝ E_amb (hpair (e23ToE5.symm u₀))).comp
          (((fderiv ℝ g2 (e23ToE5.symm u₀).1).prodMap (fderiv ℝ g3 (e23ToE5.symm u₀).2)).comp
            e23ToE5.symm.toContinuousLinearMap)) u₀ := by
      rw [hf_eq]
      exact hE_diff.comp u₀ (hhpair.comp u₀ e23ToE5.symm.hasFDerivAt)
    rw [hf_fderiv.fderiv]
    refine (fderiv_E_amb_injective _).comp ?_
    refine (Function.Injective.prodMap ?_ ?_).comp e23ToE5.symm.injective
    · exact fderiv_stereographic'_symm_injective 2 (-p.1) _
    · exact fderiv_stereographic'_symm_injective 3 (-p.2) _
  obtain ⟨equiv, hequiv⟩ := exists_equiv_extending (fderiv ℝ f u₀) hf_inj
  let Φ : E5 × E27 → PM3 := fun uv => f uv.1 + equiv (0, uv.2)
  have hΦ_smooth : ContDiff ℝ ∞ Φ :=
    (hf_smooth.comp contDiff_fst).add
      (equiv.contDiff.comp (contDiff_const.prodMk contDiff_snd))
  have hΦ_fderiv : HasFDerivAt Φ (equiv : (E5 × E27) →L[ℝ] PM3) (u₀, (0 : E27)) := by
    have h1 : HasFDerivAt (fun uv : E5 × E27 => f uv.1)
        ((fderiv ℝ f u₀).comp (ContinuousLinearMap.fst ℝ E5 E27)) (u₀, (0 : E27)) := by
      have hf0 : HasFDerivAt f (fderiv ℝ f u₀) (Prod.fst (u₀, (0 : E27))) :=
        (hf_smooth.differentiable (by simp) u₀).hasFDerivAt
      exact hf0.comp (u₀, (0 : E27)) (hasFDerivAt_fst (𝕜 := ℝ))
    have h2 : HasFDerivAt (fun uv : E5 × E27 => equiv (0, uv.2))
        (equiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.inr ℝ E5 E27).comp (ContinuousLinearMap.snd ℝ E5 E27)))
        (u₀, (0 : E27)) := by
      have hpair : HasFDerivAt (fun uv : E5 × E27 => ((0 : E5), uv.2))
          ((ContinuousLinearMap.inr ℝ E5 E27).comp (ContinuousLinearMap.snd ℝ E5 E27))
          (u₀, (0 : E27)) := by
        have hp0 := (hasFDerivAt_const (0 : E5) (u₀, (0 : E27))).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (E := E5) (F := E27) (p := (u₀, (0 : E27))))
        have hleq : (0 : (E5 × E27) →L[ℝ] E5).prod (ContinuousLinearMap.snd ℝ E5 E27) =
            (ContinuousLinearMap.inr ℝ E5 E27).comp (ContinuousLinearMap.snd ℝ E5 E27) := by
          apply ContinuousLinearMap.ext; intro v; simp
        rwa [hleq] at hp0
      exact equiv.hasFDerivAt.comp (u₀, (0 : E27)) hpair
    have hsum := h1.add h2
    have hleq : (fderiv ℝ f u₀).comp (ContinuousLinearMap.fst ℝ E5 E27) +
        equiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.inr ℝ E5 E27).comp (ContinuousLinearMap.snd ℝ E5 E27)) =
        (equiv : (E5 × E27) →L[ℝ] PM3) := by
      apply ContinuousLinearMap.ext
      rintro ⟨du, dv⟩
      change (fderiv ℝ f u₀) du + equiv (0, dv) = equiv (du, dv)
      rw [← hequiv du, ← map_add]
      simp
    rwa [hleq] at hsum
  let ψ : OpenPartialHomeomorph (E5 × E27) PM3 :=
    (hΦ_smooth.contDiffAt).toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  -- Shrink ψ to an open neighborhood W₀ of (u₀, 0) where ‖1 - equiv.symm ∘ fderiv Φ‖ < 1
  let endMap : (E5 × E27) → ((E5 × E27) →L[ℝ] (E5 × E27)) :=
    fun uv => equiv.symm.toContinuousLinearMap.comp (fderiv ℝ Φ uv)
  have hend_cont : Continuous endMap :=
    ((ContinuousLinearMap.compL ℝ (E5 × E27) PM3 (E5 × E27)) equiv.symm.toContinuousLinearMap).continuous.comp
      (hΦ_smooth.continuous_fderiv (by simp))
  have hend_at : ‖(1 : (E5 × E27) →L[ℝ] (E5 × E27)) - endMap (u₀, (0 : E27))‖ < 1 := by
    have heq : endMap (u₀, (0 : E27)) = 1 := by
      apply ContinuousLinearMap.ext
      intro x
      dsimp only [endMap]
      rw [hΦ_fderiv.fderiv]
      simp
    rw [heq, sub_self, norm_zero]
    norm_num
  let W₀ : Set (E5 × E27) := {uv | ‖(1 : (E5 × E27) →L[ℝ] (E5 × E27)) - endMap uv‖ < 1} ∩ ψ.source
  have hW₀_open : IsOpen W₀ :=
    (isOpen_lt (continuous_const.sub hend_cont).norm continuous_const).inter ψ.open_source
  have hW₀_mem : (u₀, (0 : E27)) ∈ W₀ :=
    ⟨hend_at, (hΦ_smooth.contDiffAt).mem_toOpenPartialHomeomorph_source hΦ_fderiv (by simp)⟩
  let ψW : OpenPartialHomeomorph (E5 × E27) PM3 := ψ.restrOpen W₀ hW₀_open
  let codChart : OpenPartialHomeomorph PM3 PM3 :=
    ψW.symm.trans equiv.toHomeomorph.toOpenPartialHomeomorph
  have hcod_cd : ContDiffOn ℝ ∞ codChart codChart.source := by
    intro y hy
    have hy_t : y ∈ ψW.target := by simpa [codChart] using hy
    let uv := ψW.symm y
    have huv_s : uv ∈ ψW.source := ψW.map_target hy_t
    have huv_W : uv ∈ W₀ := (by simpa [ψW] using huv_s : uv ∈ ψ.source ∧ uv ∈ W₀).2
    have hψ_uv : ψ uv = y := ψW.right_inv hy_t
    have hT_inj : Function.Injective (endMap uv) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have h1 : ‖v‖ = ‖((1 : (E5 × E27) →L[ℝ] (E5 × E27)) - endMap uv) v‖ := by
        simp [hv]
      have h2 : ‖((1 : (E5 × E27) →L[ℝ] (E5 × E27)) - endMap uv) v‖ ≤
          ‖(1 : (E5 × E27) →L[ℝ] (E5 × E27)) - endMap uv‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have h3 : ‖(1 : (E5 × E27) →L[ℝ] (E5 × E27)) - endMap uv‖ * ‖v‖ < 1 * ‖v‖ :=
        mul_lt_mul_of_pos_right huv_W.1 (norm_pos_iff.mpr hv0)
      linarith
    have hT_bij : Function.Bijective (endMap uv).toLinearMap :=
      ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
    let eT : (E5 × E27) ≃L[ℝ] (E5 × E27) :=
      (LinearEquiv.ofBijective (endMap uv).toLinearMap hT_bij).toContinuousLinearEquiv
    let e_uv : (E5 × E27) ≃L[ℝ] PM3 := eT.trans equiv
    have he_uv : (e_uv : (E5 × E27) →L[ℝ] PM3) = fderiv ℝ Φ uv := by
      apply ContinuousLinearMap.ext
      intro v
      simp [e_uv, eT, endMap]
    have hfd_uv : HasFDerivAt Φ (e_uv : (E5 × E27) →L[ℝ] PM3) uv := by
      rw [he_uv]
      exact (hΦ_smooth.differentiable (by simp) uv).hasFDerivAt
    have hinv_smooth : ContDiffAt ℝ ∞ ψ.symm y := by
      have hy_ψ : y ∈ ψ.target := (by simpa [ψW, OpenPartialHomeomorph.restrOpen] using hy_t : y ∈ ψ.target ∧ _).1
      have huv_eq : ψ.symm y = uv := rfl
      have hfd_uv' : HasFDerivAt ψ (e_uv : (E5 × E27) →L[ℝ] PM3) (ψ.symm y) := by
        rw [huv_eq]; exact hfd_uv
      have hcd_uv' : ContDiffAt ℝ ∞ ψ (ψ.symm y) := hΦ_smooth.contDiffAt
      exact ψ.contDiffAt_symm hy_ψ hfd_uv' hcd_uv'
    have hcod_at : ContDiffAt ℝ ∞ codChart y := by
      have h1 : ContDiffAt ℝ ∞ (equiv ∘ ψ.symm) y := equiv.contDiff.contDiffAt.comp y hinv_smooth
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ψW.open_target.mem_nhds hy_t] with z hz
      simp [codChart, ψW, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.restrOpen]
    exact hcod_at.contDiffWithinAt
  have hcod_symm_cd : ContDiffOn ℝ ∞ codChart.symm codChart.target := by
    intro y _
    have h1 : ContDiffAt ℝ ∞ (Φ ∘ equiv.symm) y :=
      hΦ_smooth.contDiffAt.comp y equiv.symm.contDiff.contDiffAt
    have heq : (codChart.symm : PM3 → PM3) = Φ ∘ equiv.symm := by
      funext z
      simp [codChart, ψW, ψ, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.restrOpen]
    rw [heq]
    exact h1.contDiffWithinAt
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, PM3) ∞ PM3 := by
    rw [IsManifold.mem_maximalAtlas_iff]
    intro e' he'
    have heq : e' = OpenPartialHomeomorph.refl PM3 := by simpa [atlas] using he'
    subst heq
    simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans,
      OpenPartialHomeomorph.trans_refl, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, Set.preimage_id, Set.inter_univ, Function.comp_id, Function.id_comp,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.symm_target]
    exact ⟨⟨hcod_symm_cd, hcod_cd⟩, ⟨hcod_cd, hcod_symm_cd⟩⟩
  let V : Set M5 := φ.source ∩ φ ⁻¹' {u : E5 | (u, (0 : E27)) ∈ W₀}
  have hV_open : IsOpen V :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source
      (hW₀_open.preimage (continuous_id.prodMk continuous_const))
  have hp_V : p ∈ V := ⟨mem_chart_source E5 p, hW₀_mem⟩
  let domChart : OpenPartialHomeomorph M5 E5 := φ.restrOpen V hV_open
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E5) ∞ M5 :=
    restrOpen_mem_maximalAtlas_self 𝓘(ℝ, E5)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas E5 p)) hV_open
  have hp_dom : p ∈ domChart.source := ⟨mem_chart_source E5 p, hp_V⟩
  have hfp_cod : eMap p ∈ codChart.source := by
    have hfp : eMap p = Φ (u₀, 0) := by
      simp [Φ, f, u₀, φ, (chartAt E5 p).left_inv (mem_chart_source E5 p)]
    rw [hfp]
    have hmem : (u₀, (0 : E27)) ∈ ψW.source := ⟨hW₀_mem.2, hW₀_mem⟩
    have hmap : ψW (u₀, 0) ∈ ψW.target := ψW.map_source hmem
    simpa [codChart, ψW, ψ] using hmap
  have heMap_cont : ContinuousAt eMap p := by
    have h1 : ContinuousAt (fun q : M5 => f (φ q)) p :=
      (hf_smooth.continuous.continuousAt).comp (φ.continuousAt (mem_chart_source E5 p))
    refine h1.congr ?_
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source E5 p)] with q hq
    simp [f, φ.left_inv hq]
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt heMap_cont equiv
    domChart codChart hp_dom hfp_cod hdom_mem hcod_mem
  intro u hu
  have hu_t : u ∈ domChart.target := by simpa using hu
  have hdom_symm : domChart.symm u = φ.symm u := rfl
  have hu_V : φ.symm u ∈ V := (by simpa [domChart] using domChart.map_target hu_t : _ ∧ _).2
  have hu_W : (u, (0 : E27)) ∈ W₀ := by
    have h2 : φ (φ.symm u) = u := φ.right_inv
      (by simpa [domChart, OpenPartialHomeomorph.restrOpen] using hu_t : u ∈ φ.target ∧ _).1
    have := hu_V.2
    simpa [h2] using this
  have hu_ψW : (u, (0 : E27)) ∈ ψW.source := ⟨hu_W.2, hu_W⟩
  have hfu : eMap (domChart.symm u) = ψW (u, 0) := by
    simp [hdom_symm, ψW, ψ, Φ, f]
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq]
  rw [hfu]
  simp only [codChart, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  rw [ψW.left_inv hu_ψW]

abbrev chartedSpaceULiftM5.{u} : ChartedSpace E5 (ULift.{u} M5) where
  atlas := (fun φ : OpenPartialHomeomorph M5 E5 =>
    Homeomorph.ulift.toOpenPartialHomeomorph.trans φ) ''
      chartedSpaceM5.atlas
  chartAt p := Homeomorph.ulift.toOpenPartialHomeomorph.trans
    (chartedSpaceM5.chartAt p.down)
  mem_chart_source p := by
    change p ∈ Homeomorph.ulift.toOpenPartialHomeomorph.source ∧
      Homeomorph.ulift p ∈ (chartedSpaceM5.chartAt p.down).source
    exact ⟨trivial, chartedSpaceM5.mem_chart_source p.down⟩
  chart_mem_atlas p :=
    ⟨chartedSpaceM5.chartAt p.down, chartedSpaceM5.chart_mem_atlas p.down, rfl⟩

lemma isManifoldULiftM5.{u} :
    letI : ChartedSpace E5 (ULift.{u} M5) := chartedSpaceULiftM5.{u}
    IsManifold 𝓘(ℝ, E5) ∞ (ULift.{u} M5) := by
  letI : ChartedSpace E5 (ULift.{u} M5) := chartedSpaceULiftM5.{u}
  apply isManifold_of_contDiffOn 𝓘(ℝ, E5) ∞ (ULift.{u} M5)
  rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
  letI : ChartedSpace E5 M5 := chartedSpaceM5
  haveI : IsManifold 𝓘(ℝ, E5) ∞ M5 := isManifoldM5
  have hmem := (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E5)) hφ₁ hφ₂).1
  refine hmem.congr_mono (fun x _ => ?_) (fun x hx => ?_)
  · simp [OpenPartialHomeomorph.trans_apply]
  · simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hx

def eMapULift.{u} (p : ULift.{u} M5) : PM3 := eMap p.down

lemma range_eMapULift.{u} : Set.range eMapULift.{u} = Set.range eMap := by
  ext A
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p.down, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨ULift.up p, rfl⟩

lemma isImmersion_eMapULift.{u} :
    letI : ChartedSpace E5 (ULift.{u} M5) := chartedSpaceULiftM5.{u}
    Manifold.IsImmersion 𝓘(ℝ, E5) 𝓘(ℝ, PM3) ∞ eMapULift.{u} := by
  letI : ChartedSpace E5 (ULift.{u} M5) := chartedSpaceULiftM5.{u}
  haveI : IsManifold 𝓘(ℝ, E5) ∞ (ULift.{u} M5) := isManifoldULiftM5.{u}
  letI : ChartedSpace E5 M5 := chartedSpaceM5
  haveI : IsManifold 𝓘(ℝ, E5) ∞ M5 := isManifoldM5
  have himm := isImmersion_eMap
  refine ⟨himm.complement, inferInstance, inferInstance, fun p => ?_⟩
  have h := himm.isImmersionOfComplement_complement p.down
  let domChart' : OpenPartialHomeomorph (ULift.{u} M5) E5 :=
    Homeomorph.ulift.toOpenPartialHomeomorph.trans h.domChart
  have hdom_mem : domChart' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E5) ∞ (ULift.{u} M5) := by
    rw [IsManifold.mem_maximalAtlas_iff]
    rintro _ ⟨φ, hφ, rfl⟩
    have hcompat := (IsManifold.mem_maximalAtlas_iff.mp h.domChart_mem_maximalAtlas) φ hφ
    have htr1 : ∀ x : E5,
        ((Homeomorph.ulift.toOpenPartialHomeomorph.trans φ).symm.trans domChart') x =
          (φ.symm.trans h.domChart) x := fun x => by
      simp [domChart', OpenPartialHomeomorph.trans_apply]
    have htr2 : ∀ x : E5,
        (domChart'.symm.trans (Homeomorph.ulift.toOpenPartialHomeomorph.trans φ)) x =
          (h.domChart.symm.trans φ) x := fun x => by
      simp [domChart', OpenPartialHomeomorph.trans_apply]
    have hsrc1 : ((Homeomorph.ulift.toOpenPartialHomeomorph.trans φ).symm.trans domChart').source =
        (φ.symm.trans h.domChart).source := by
      ext x; simp [domChart', OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    have hsrc2 : (domChart'.symm.trans (Homeomorph.ulift.toOpenPartialHomeomorph.trans φ)).source =
        (h.domChart.symm.trans φ).source := by
      ext x; simp [domChart', OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    have htgt1 : ((Homeomorph.ulift.toOpenPartialHomeomorph.trans φ).symm.trans domChart').target =
        (φ.symm.trans h.domChart).target := by
      ext x; simp [domChart', OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target]
    have htgt2 : (domChart'.symm.trans (Homeomorph.ulift.toOpenPartialHomeomorph.trans φ)).target =
        (h.domChart.symm.trans φ).target := by
      ext x; simp [domChart', OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact hcompat.1.1.congr_mono (fun x _ => htr2 x) (fun x hx => by
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
          Set.preimage_id, Set.inter_univ] at hx ⊢
        rwa [← hsrc2])
    · exact hcompat.1.2.congr_mono (fun x _ => htr1 x) (fun x hx => by
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
          Set.preimage_id, Set.inter_univ] at hx ⊢
        rwa [← htgt2])
    · exact hcompat.2.1.congr_mono (fun x _ => htr1 x) (fun x hx => by
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
          Set.preimage_id, Set.inter_univ] at hx ⊢
        rwa [← hsrc1])
    · exact hcompat.2.2.congr_mono (fun x _ => htr2 x) (fun x hx => by
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
          Set.preimage_id, Set.inter_univ] at hx ⊢
        rwa [← htgt1])
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts h.equiv domChart' h.codChart
    ⟨trivial, h.mem_domChart_source⟩ h.mem_codChart_source hdom_mem h.codChart_mem_maximalAtlas
  · intro q hq
    exact h.source_subset_preimage_source hq.2
  · intro x hx
    have hx' : x ∈ (h.domChart.extend 𝓘(ℝ, E5)).target := by
      simpa [domChart', OpenPartialHomeomorph.trans_target] using hx
    have hw := h.writtenInCharts hx'
    simpa [domChart', eMapULift, Homeomorph.ulift] using hw

/-! ### Section 2: Range characterization and non-algebraicity -/

def normSqSum (z : Coordinates 3) : ℝ := ∑ i : Fin 4, Complex.normSq (z i)

lemma normSqSum_pos_iff (z : Coordinates 3) : 0 < normSqSum z ↔ z ≠ 0 := by
  constructor
  · intro h hz; subst hz; simp [normSqSum] at h
  · intro hz
    have hne : ∃ i : Fin 4, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨i, hi⟩ := hne
    have hpos : 0 < Complex.normSq (z i) := Complex.normSq_pos.mpr hi
    have hle : Complex.normSq (z i) ≤ normSqSum z :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
    linarith

lemma projection_eq_iff_exists_smul {z w : Coordinates 3} (hz : z ≠ 0) (hw : w ≠ 0) :
    projection z = projection w ↔ ∃ c : ℂ, c ≠ 0 ∧ z = fun i => c * w i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, w j ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    have hnz : (normSqSum z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt ((normSqSum_pos_iff z).mpr hz))
    have hnw : (normSqSum w : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt ((normSqSum_pos_iff w).mpr hw))
    have hjj := congrFun h (j, j)
    simp only [projection] at hjj
    change z j * star (z j) / (normSqSum z : ℂ) = w j * star (w j) / (normSqSum w : ℂ) at hjj
    have hzj_ne : z j ≠ 0 := by
      intro hzj
      rw [hzj, zero_mul, zero_div] at hjj
      have hnum : w j * star (w j) ≠ 0 := mul_ne_zero hj (star_ne_zero.mpr hj)
      exact div_ne_zero hnum hnw hjj.symm
    let c : ℂ := (normSqSum z : ℂ) * star (w j) / ((normSqSum w : ℂ) * star (z j))
    have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hnz (star_ne_zero.mpr hj))
      (mul_ne_zero hnw (star_ne_zero.mpr hzj_ne))
    refine ⟨c, hc_ne, ?_⟩
    funext i
    have hij := congrFun h (i, j)
    simp only [projection] at hij
    change z i * star (z j) / (normSqSum z : ℂ) = w i * star (w j) / (normSqSum w : ℂ) at hij
    have h1 : z i * star (z j) * (normSqSum w : ℂ) = w i * star (w j) * (normSqSum z : ℂ) := by
      field_simp [hnz, hnw] at hij
      linear_combination hij
    have hzj_star : star (z j) ≠ 0 := star_ne_zero.mpr hzj_ne
    dsimp only [c]
    field_simp [hnw, hzj_star]
    linear_combination h1
  · rintro ⟨c, hc, rfl⟩
    funext ⟨i, j⟩
    simp only [projection]
    have hsum : (∑ k : Fin 4, Complex.normSq (c * w k)) =
        Complex.normSq c * ∑ k : Fin 4, Complex.normSq (w k) := by
      simp_rw [map_mul, ← Finset.mul_sum]
    rw [hsum, Complex.ofReal_mul]
    have hcc : c * star c = (Complex.normSq c : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hc2 : (Complex.normSq c : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hc))
    have hnum : (c * w i) * star (c * w j) = (Complex.normSq c : ℂ) * (w i * star (w j)) := by
      rw [star_mul, ← hcc]
      ring
    rw [hnum, mul_div_mul_left _ _ hc2]

lemma sphere_normSq_E3 (x : S2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h : ‖x.1‖ = 1 := by simpa [Metric.mem_sphere] using x.2
  have h2 : ‖x.1‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h2

lemma sphere_normSq_E4 (y : S3) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
  have h : ‖y.1‖ = 1 := by simpa [Metric.mem_sphere] using y.2
  have h2 : ‖y.1‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using h2

private lemma exists_of_mem_range_eMap {A : PM3} (hA : A ∈ Set.range eMap) :
    ∃ z : Coordinates 3,
      Complex.normSq (z 0) + Complex.normSq (z 1) =
        Complex.normSq (z 2) + Complex.normSq (z 3) ∧
      z ≠ 0 ∧ A = projection z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := hA
  have hx := sphere_normSq_E3 x
  have hy := sphere_normSq_E4 y
  have hex_u : ∃ (u : Fin 2 → ℂ) (r : ℝ), 0 < r ∧
      Complex.normSq (u 0) + Complex.normSq (u 1) = r ∧
      ∀ a b : Fin 2, u a * star (u b) = (r : ℂ) * Pmat x.1 a b := by
    by_cases hx2 : 0 ≤ x.1 2
    · refine ⟨![(((1 + x.1 2) / 2 : ℝ) : ℂ), ⟨x.1 0 / 2, x.1 1 / 2⟩], (1 + x.1 2) / 2,
        by linarith, ?_, ?_⟩
      · simp [Complex.normSq_apply]; nlinarith
      · intro a b
        fin_cases a <;> fin_cases b <;>
          (apply Complex.ext <;> simp [Pmat] <;> nlinarith)
    · refine ⟨![⟨x.1 0 / 2, -(x.1 1 / 2)⟩, (((1 - x.1 2) / 2 : ℝ) : ℂ)], (1 - x.1 2) / 2,
        by linarith, ?_, ?_⟩
      · simp [Complex.normSq_apply]; nlinarith
      · intro a b
        fin_cases a <;> fin_cases b <;>
          (apply Complex.ext <;> simp [Pmat] <;> nlinarith)
  obtain ⟨u, r, hr, hu_norm, hu_mat⟩ := hex_u
  let v : Fin 2 → ℂ := fun a => ∑ k : Fin 2, Gmat y.1 a k * u k
  let z : Coordinates 3 := ![u 0, u 1, v 0, v 1]
  have hv_norm : Complex.normSq (v 0) + Complex.normSq (v 1) = r := by
    have h1 : ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) =
        ∑ a : Fin 2, v a * star (v a) := by
      simp [Fin.sum_univ_two, Complex.mul_conj]
    have h2 : ∑ a : Fin 2, v a * star (v a) = ∑ k : Fin 2, u k * star (u k) := by
      calc
        ∑ a : Fin 2, v a * star (v a)
          = ∑ a : Fin 2, (∑ k : Fin 2, Gmat y.1 a k * u k) *
              (∑ l : Fin 2, star (Gmat y.1 a l) * star (u l)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [v, star_sum, star_mul, mul_comm]
        _ = ∑ k : Fin 2, ∑ l : Fin 2,
              (∑ a : Fin 2, star (Gmat y.1 a l) * Gmat y.1 a k) * (u k * star (u l)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ k : Fin 2, ∑ l : Fin 2, (if l = k then (1 : ℂ) else 0) * (u k * star (u l)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Gmat_star_mul_Gmat, hy]
            simp
        _ = ∑ k : Fin 2, u k * star (u k) := by
            simp
    have h3 : ∑ k : Fin 2, u k * star (u k) = (r : ℂ) := by
      rw [← hu_norm]
      simp [Fin.sum_univ_two, Complex.mul_conj]
    rw [h2, h3] at h1
    exact_mod_cast h1
  have hnorm_eq : Complex.normSq (z 0) + Complex.normSq (z 1) =
      Complex.normSq (z 2) + Complex.normSq (z 3) := by
    simp [z, hu_norm, hv_norm]
  have htot : ∑ i : Fin 4, Complex.normSq (z i) = 2 * r := by
    rw [Fin.sum_univ_four]
    have h01 : Complex.normSq (z 0) + Complex.normSq (z 1) = r := hu_norm
    have h23 : Complex.normSq (z 2) + Complex.normSq (z 3) = r := hv_norm
    linarith
  have hz_ne : z ≠ 0 := (normSqSum_pos_iff z).mp (by rw [normSqSum, htot]; linarith)
  refine ⟨z, hnorm_eq, hz_ne, ?_⟩
  funext ⟨i, j⟩
  simp only [eMap, E_amb, projection, htot]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hP_eq : ∀ a b : Fin 2, Pmat x.1 a b = u a * star (u b) / (r : ℂ) := fun a b => by
    rw [hu_mat, mul_div_cancel_left₀ _ hr_ne]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by rfl,
      Nat.lt_succ_self, Nat.reduceLT, ↓reduceDIte, Nat.sub_self, show 3 - 2 = 1 by rfl,
      z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, v, Fin.sum_univ_two, hP_eq]
  all_goals
    push_cast
    field_simp [hr_ne]
    try simp only [Complex.star_def, map_add, map_mul]
    try ring

private lemma mem_range_eMap_of_exists (z : Coordinates 3)
    (heq : Complex.normSq (z 0) + Complex.normSq (z 1) =
      Complex.normSq (z 2) + Complex.normSq (z 3))
    (hz_ne : z ≠ 0) :
    projection z ∈ Set.range eMap := by
  let r : ℝ := Complex.normSq (z 0) + Complex.normSq (z 1)
  have hr : 0 < r := by
    have htot : normSqSum z = 2 * r := by
      simp [normSqSum, Fin.sum_univ_four, r, heq]; ring
    have hpos := (normSqSum_pos_iff z).mpr hz_ne
    linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr
  let xvec : E3 := (EuclideanSpace.equiv (Fin (2 + 1)) ℝ).symm
    ![2 * (z 0 * star (z 1)).re / r,
      -2 * (z 0 * star (z 1)).im / r,
      (Complex.normSq (z 0) - Complex.normSq (z 1)) / r]
  have hx0 : xvec 0 = 2 * (z 0 * star (z 1)).re / r := by simp [xvec]
  have hx1 : xvec 1 = -2 * (z 0 * star (z 1)).im / r := by simp [xvec]
  have hx2 : xvec 2 = (Complex.normSq (z 0) - Complex.normSq (z 1)) / r := by simp [xvec]
  have hx_mem : xvec ∈ S2 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖xvec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin 3, ‖xvec i‖ ^ 2 = 1
      rw [Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, hx0, hx1, hx2]
      have hreim : (z 0 * star (z 1)).re ^ 2 + (z 0 * star (z 1)).im ^ 2 =
          Complex.normSq (z 0) * Complex.normSq (z 1) := by
        have h1 := Complex.normSq_apply (z 0 * star (z 1))
        have h2 : Complex.normSq (z 0 * star (z 1)) = Complex.normSq (z 0) * Complex.normSq (z 1) := by
          rw [map_mul, Complex.star_def, Complex.normSq_conj]
        rw [h2] at h1
        nlinarith [h1]
      field_simp [hr_ne]
      dsimp only [r] at *
      nlinarith [hreim]
    nlinarith [norm_nonneg xvec]
  let a : ℂ := (z 2 * star (z 0) + star (z 3) * z 1) / (r : ℂ)
  let b : ℂ := (z 3 * star (z 0) - star (z 2) * z 1) / (r : ℂ)
  let yvec : E4 := (EuclideanSpace.equiv (Fin (3 + 1)) ℝ).symm ![a.re, a.im, b.re, b.im]
  have hy0 : yvec 0 = a.re := by simp [yvec]
  have hy1 : yvec 1 = a.im := by simp [yvec]
  have hy2 : yvec 2 = b.re := by simp [yvec]
  have hy3 : yvec 3 = b.im := by simp [yvec]
  have hy_mem : yvec ∈ S3 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖yvec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin 4, ‖yvec i‖ ^ 2 = 1
      rw [Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hy0, hy1, hy2, hy3]
      have hab : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 =
          Complex.normSq a + Complex.normSq b := by
        simp [Complex.normSq_apply, pow_two]; ring
      rw [hab]
      have hab_eq : Complex.normSq a + Complex.normSq b = 1 := by
        have h1 : Complex.normSq (z 2 * star (z 0) + star (z 3) * z 1) +
            Complex.normSq (z 3 * star (z 0) - star (z 2) * z 1) =
            (Complex.normSq (z 2) + Complex.normSq (z 3)) *
              (Complex.normSq (z 0) + Complex.normSq (z 1)) := by
          simp [Complex.normSq_apply]; ring
        dsimp only [a, b]
        rw [map_div₀, map_div₀, Complex.normSq_ofReal, ← add_div, h1, ← heq]
        change r * r / (r * r) = 1
        exact div_self (mul_ne_zero hr_ne hr_ne)
      exact hab_eq
    nlinarith [norm_nonneg yvec]
  refine ⟨(⟨xvec, hx_mem⟩, ⟨yvec, hy_mem⟩), ?_⟩
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hP : ∀ i j : Fin 2, Pmat xvec i j =
      (if i = 0 then z 0 else z 1) * star (if j = 0 then z 0 else z 1) / (r : ℂ) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change Pmat xvec 0 0 = z 0 * star (z 0) / (r : ℂ)
      apply Complex.ext
      · simp only [Pmat, hx2, Complex.ofReal_re, Complex.div_ofReal_re]
        have h1 : (z 0 * star (z 0)).re = Complex.normSq (z 0) := by
          simp [Complex.normSq_apply]
        rw [h1]; field_simp [hr_ne]; dsimp only [r]; ring
      · simp only [Pmat, Complex.ofReal_im, Complex.div_ofReal_im, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
    · change Pmat xvec 0 1 = z 0 * star (z 1) / (r : ℂ)
      apply Complex.ext
      · simp only [Pmat, hx0, Complex.div_ofReal_re]; field_simp [hr_ne]
      · simp only [Pmat, hx1, Complex.div_ofReal_im]; field_simp [hr_ne]
    · change Pmat xvec 1 0 = z 1 * star (z 0) / (r : ℂ)
      apply Complex.ext
      · simp only [Pmat, hx0, Complex.div_ofReal_re]
        have h1 : (z 1 * star (z 0)).re = (z 0 * star (z 1)).re := by simp; ring
        rw [h1]; field_simp [hr_ne]
      · simp only [Pmat, hx1, Complex.div_ofReal_im]
        have h1 : (z 1 * star (z 0)).im = -(z 0 * star (z 1)).im := by simp; ring
        rw [h1]; field_simp [hr_ne]
    · change Pmat xvec 1 1 = z 1 * star (z 1) / (r : ℂ)
      apply Complex.ext
      · simp only [Pmat, hx2, Complex.ofReal_re, Complex.div_ofReal_re]
        have h1 : (z 1 * star (z 1)).re = Complex.normSq (z 1) := by
          simp [Complex.normSq_apply]
        rw [h1]; field_simp [hr_ne]; dsimp only [r]; ring
      · simp only [Pmat, Complex.ofReal_im, Complex.div_ofReal_im, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
  have hG00 : Gmat yvec 0 0 = a := by apply Complex.ext <;> simp [Gmat, hy0, hy1]
  have hG01 : Gmat yvec 0 1 = -star b := by apply Complex.ext <;> simp [Gmat, hy2, hy3]
  have hG10 : Gmat yvec 1 0 = b := by apply Complex.ext <;> simp [Gmat, hy2, hy3]
  have hG11 : Gmat yvec 1 1 = star a := by apply Complex.ext <;> simp [Gmat, hy0, hy1]
  have hr_c : (r : ℂ) = z 0 * star (z 0) + z 1 * star (z 1) := by
    simp [r, Complex.mul_conj]
  have hGz0 : Gmat yvec 0 0 * z 0 + Gmat yvec 0 1 * z 1 = z 2 := by
    rw [hG00, hG01]
    dsimp only [a, b]
    simp only [star_div₀, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    field_simp [hrc]
    rw [hr_c]; simp only [Complex.star_def]; ring
  have hGz1 : Gmat yvec 1 0 * z 0 + Gmat yvec 1 1 * z 1 = z 3 := by
    rw [hG10, hG11]
    dsimp only [a, b]
    simp only [star_div₀, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    field_simp [hrc]
    rw [hr_c]; simp only [Complex.star_def]; ring
  have hGz0' : star (Gmat yvec 0 0) * star (z 0) + star (Gmat yvec 0 1) * star (z 1) = star (z 2) := by
    have h := congrArg star hGz0
    simpa [star_add, star_mul, mul_comm] using h
  have hGz1' : star (Gmat yvec 1 0) * star (z 0) + star (Gmat yvec 1 1) * star (z 1) = star (z 3) := by
    have h := congrArg star hGz1
    simpa [star_add, star_mul, mul_comm] using h
  have hGz : ∀ k : Fin 2,
      Gmat yvec k 0 * z 0 + Gmat yvec k 1 * z 1 = if k = 0 then z 2 else z 3 := by
    intro k; fin_cases k
    · exact hGz0
    · exact hGz1
  have hGz' : ∀ k : Fin 2,
      star (Gmat yvec k 0) * star (z 0) + star (Gmat yvec k 1) * star (z 1) =
        star (if k = 0 then z 2 else z 3) := by
    intro k; fin_cases k
    · exact hGz0'
    · exact hGz1'
  have htot : ∑ i : Fin 4, Complex.normSq (z i) = 2 * r := by
    simp [Fin.sum_univ_four, r, heq]; ring
  funext ⟨i, j⟩
  simp only [eMap, E_amb, projection, htot]
  have hzi_lt : ∀ (i : Fin 4) (hi : i.val < 2),
      (if (⟨i.val, hi⟩ : Fin 2) = 0 then z 0 else z 1) = z i := by
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · simp at hi
    · simp at hi
  have hzi_ge : ∀ (i : Fin 4) (hi : ¬ i.val < 2),
      (if (⟨i.val - 2, by omega⟩ : Fin 2) = 0 then z 2 else z 3) = z i := by
    intro i hi
    fin_cases i
    · simp at hi
    · simp at hi
    · rfl
    · rfl
  split_ifs with h1 h2 h2
  · rw [hP, hzi_lt i h1, hzi_lt j h2]
    push_cast; field_simp [hrc]
  · rw [Fin.sum_univ_two, hP, hP, hzi_lt i h1]
    have hG := hGz' ⟨j.val - 2, by omega⟩
    rw [hzi_ge j h2] at hG
    have h0 : ((0 : Fin 2) = 0) := rfl
    have h1ne : ((1 : Fin 2) ≠ 0) := by decide
    simp only [if_pos h0, if_neg h1ne, if_true]
    have hLHS : z i * star (z 0) / (r : ℂ) * star (Gmat yvec ⟨j.val - 2, by omega⟩ 0) +
        z i * star (z 1) / (r : ℂ) * star (Gmat yvec ⟨j.val - 2, by omega⟩ 1) =
        z i * (star (Gmat yvec ⟨j.val - 2, by omega⟩ 0) * star (z 0) +
          star (Gmat yvec ⟨j.val - 2, by omega⟩ 1) * star (z 1)) / (r : ℂ) := by ring
    rw [hLHS, hG]
    push_cast; field_simp [hrc]
  · rw [Fin.sum_univ_two, hP, hP, hzi_lt j h2]
    have hG := hGz ⟨i.val - 2, by omega⟩
    rw [hzi_ge i h1] at hG
    have h0 : ((0 : Fin 2) = 0) := rfl
    have h1ne : ((1 : Fin 2) ≠ 0) := by decide
    simp only [if_pos h0, if_neg h1ne, if_true]
    have hLHS : Gmat yvec ⟨i.val - 2, by omega⟩ 0 * (z 0 * star (z j) / (r : ℂ)) +
        Gmat yvec ⟨i.val - 2, by omega⟩ 1 * (z 1 * star (z j) / (r : ℂ)) =
        (Gmat yvec ⟨i.val - 2, by omega⟩ 0 * z 0 + Gmat yvec ⟨i.val - 2, by omega⟩ 1 * z 1) *
          star (z j) / (r : ℂ) := by ring
    rw [hLHS, hG]
    push_cast; field_simp [hrc]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hP, hP, hP, hP]
    have h0 : ((0 : Fin 2) = 0) := rfl
    have h1ne : ((1 : Fin 2) ≠ 0) := by decide
    simp only [if_pos h0, if_neg h1ne, if_true]
    have hGi := hGz ⟨i.val - 2, by omega⟩
    have hGj := hGz' ⟨j.val - 2, by omega⟩
    rw [hzi_ge i h1] at hGi
    rw [hzi_ge j h2] at hGj
    have hLHS : (Gmat yvec ⟨i.val - 2, by omega⟩ 0 * (z 0 * star (z 0) / (r : ℂ)) *
          star (Gmat yvec ⟨j.val - 2, by omega⟩ 0) +
        Gmat yvec ⟨i.val - 2, by omega⟩ 0 * (z 0 * star (z 1) / (r : ℂ)) *
          star (Gmat yvec ⟨j.val - 2, by omega⟩ 1)) +
        (Gmat yvec ⟨i.val - 2, by omega⟩ 1 * (z 1 * star (z 0) / (r : ℂ)) *
          star (Gmat yvec ⟨j.val - 2, by omega⟩ 0) +
        Gmat yvec ⟨i.val - 2, by omega⟩ 1 * (z 1 * star (z 1) / (r : ℂ)) *
          star (Gmat yvec ⟨j.val - 2, by omega⟩ 1)) =
        (Gmat yvec ⟨i.val - 2, by omega⟩ 0 * z 0 + Gmat yvec ⟨i.val - 2, by omega⟩ 1 * z 1) *
        (star (Gmat yvec ⟨j.val - 2, by omega⟩ 0) * star (z 0) +
          star (Gmat yvec ⟨j.val - 2, by omega⟩ 1) * star (z 1)) / (r : ℂ) := by ring
    rw [hLHS, hGi, hGj]
    push_cast; field_simp [hrc]

lemma mem_range_eMap_iff (A : PM3) :
    A ∈ Set.range eMap ↔
      ∃ z : Coordinates 3,
        Complex.normSq (z 0) + Complex.normSq (z 1) =
          Complex.normSq (z 2) + Complex.normSq (z 3) ∧
        z ≠ 0 ∧ A = projection z :=
  ⟨exists_of_mem_range_eMap, fun ⟨z, heq, hz_ne, hA⟩ => hA ▸ mem_range_eMap_of_exists z heq hz_ne⟩

lemma range_eMap_subset_projection :
    Set.range eMap ⊆ projection '' {z : Coordinates 3 | z ≠ 0} := by
  intro A hA
  obtain ⟨z, _, hz, rfl⟩ := (mem_range_eMap_iff A).mp hA
  exact ⟨z, hz, rfl⟩

lemma isHomogeneous_eval_smul {n j : ℕ} {p : OMA.S_mo_177036.Polynomial n}
    (hp : p.IsHomogeneous j) (c : ℂ) (z : Coordinates n) :
    MvPolynomial.eval (c • z) p = c ^ j * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = j := by
    have hne : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hwt := hp hne
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hwt
  have hprod : ∏ i, (c * z i) ^ d i = c ^ j * ∏ i, z i ^ d i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring

/-- Set.range eMap is not the projective zero locus of any family of homogeneous polynomials. -/
lemma not_algebraic_range_eMap :
    ¬ ∃ P : Set (OMA.S_mo_177036.Polynomial 3),
        (∀ p ∈ P, ∃ j : ℕ, p.IsHomogeneous j) ∧ Set.range eMap = zeroLocus P := by
  rintro ⟨P, hPhom, hPeq⟩
  let z₀ : Coordinates 3 := ![1, 0, 2, 0]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [z₀] at this
  have hmem : projection z₀ ∈ zeroLocus P := by
    refine ⟨z₀, ⟨hz₀_ne, fun p hp => ?_⟩, rfl⟩
    obtain ⟨j, hj⟩ := hPhom p hp
    let q : _root_.Polynomial ℂ :=
      MvPolynomial.aeval ![1, 0, _root_.Polynomial.X, 0] p
    have hq_eval : ∀ w : ℂ, q.eval w = MvPolynomial.eval ![1, 0, w, 0] p := by
      intro w
      dsimp only [q]
      suffices ∀ (p' : OMA.S_mo_177036.Polynomial 3),
          (MvPolynomial.aeval ![1, 0, _root_.Polynomial.X, 0] p').eval w =
            MvPolynomial.eval ![1, 0, w, 0] p' from this p
      intro p'
      induction p' using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ i ih =>
        simp only [map_mul, _root_.Polynomial.eval_mul, ih, MvPolynomial.aeval_X,
          MvPolynomial.eval_X]
        fin_cases i <;> simp
    have hroots : ∀ θ : ℝ, q.IsRoot (Complex.exp (θ * Complex.I)) := by
      intro θ
      rw [_root_.Polynomial.IsRoot, hq_eval]
      let zθ : Coordinates 3 := ![1, 0, Complex.exp (θ * Complex.I), 0]
      have hzθ_norm : Complex.normSq (zθ 0) + Complex.normSq (zθ 1) =
          Complex.normSq (zθ 2) + Complex.normSq (zθ 3) := by
        simp [zθ, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      have hzθ_ne : zθ ≠ 0 := by
        intro h; have := congrFun h 0; simp [zθ] at this
      have hproj_in : projection zθ ∈ zeroLocus P := by
        rw [← hPeq]
        exact (mem_range_eMap_iff _).mpr ⟨zθ, hzθ_norm, hzθ_ne, rfl⟩
      obtain ⟨z', ⟨hz'_ne, hz'_eval⟩, hproj_eq⟩ := hproj_in
      obtain ⟨c, hc_ne, hz'_eq⟩ := (projection_eq_iff_exists_smul hz'_ne hzθ_ne).mp hproj_eq
      have heval_zero : MvPolynomial.eval z' p = 0 := hz'_eval p hp
      have hhom := isHomogeneous_eval_smul hj c zθ
      have hz'_smul : z' = c • zθ := by funext i; exact congrFun hz'_eq i
      rw [hz'_smul, hhom] at heval_zero
      exact (mul_eq_zero.mp heval_zero).resolve_left (pow_ne_zero j hc_ne)
    have hinf : Set.Infinite {w : ℂ | q.IsRoot w} := by
      have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Set.Ioo 0 1) := by
        intro x hx y hy hxy
        rw [Complex.exp_eq_exp_iff_exists_int] at hxy
        obtain ⟨k, hk⟩ := hxy
        have h1 : (x : ℂ) - y = k * (2 * Real.pi) := by
          have := congrArg (· / Complex.I) hk
          field_simp [Complex.I_ne_zero] at this
          linear_combination this
        have hreal : x - y = k * (2 * Real.pi) := by exact_mod_cast h1
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hlt : |x - y| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hk0 : k = 0 := by
          by_contra hk0
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
            exact_mod_cast this
          have hge : 6 < |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by linarith)]
            nlinarith
          rw [← hreal] at hge
          linarith
        subst hk0
        simp at hreal
        linarith
      exact (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hinj |>.mono
        (by rintro _ ⟨θ, _, rfl⟩; exact hroots θ)
    have hq0 : q = 0 := by
      by_contra hq_ne
      exact hinf (q.roots.toFinset.finite_toSet.subset fun w hw => by
        simpa [_root_.Polynomial.mem_roots hq_ne] using hw)
    have := hq_eval 2
    rw [hq0, _root_.Polynomial.eval_zero] at this
    exact this.symm
  rw [← hPeq] at hmem
  obtain ⟨⟨x, y⟩, hxy⟩ := hmem
  have h00 := congrFun hxy (0, 0)
  have h11 := congrFun hxy (1, 1)
  have hsum : eMap (x, y) (0, 0) + eMap (x, y) (1, 1) =
      projection z₀ (0, 0) + projection z₀ (1, 1) := by rw [h00, h11]
  have hlhs : eMap (x, y) (0, 0) + eMap (x, y) (1, 1) = (1 / 2 : ℂ) := by
    simp only [eMap, E_amb, Pmat, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceLT, ↓reduceDIte]
    apply Complex.ext <;> simp <;> ring
  have hrhs : projection z₀ (0, 0) + projection z₀ (1, 1) = (1 / 5 : ℂ) := by
    simp [projection, z₀, Fin.sum_univ_four]
    norm_num
  rw [hlhs, hrhs] at hsum
  norm_num at hsum

/-! ### Section 3: Homogeneous prime ideals of rational curves in CP^3 -/

abbrev R2 := MvPolynomial (Fin 2) ℂ
abbrev R4 := OMA.S_mo_177036.Polynomial 3

/-- Dehomogenization setting X 0 = 1 and X 1 = X. -/
def dehom0 : R2 →ₐ[ℂ] _root_.Polynomial ℂ :=
  MvPolynomial.aeval ![1, _root_.Polynomial.X]

/-- Homogenization of a univariate polynomial to degree D. -/
def hom0 (D : ℕ) (f : _root_.Polynomial ℂ) : R2 :=
  ∑ k ∈ Finset.range (D + 1),
    MvPolynomial.C (f.coeff k) * MvPolynomial.X 0 ^ (D - k) * MvPolynomial.X 1 ^ k

lemma hom0_isHomogeneous (D : ℕ) (f : _root_.Polynomial ℂ) : (hom0 D f).IsHomogeneous D := by
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (MvPolynomial.C (f.coeff k) * MvPolynomial.X (0 : Fin 2) ^ (D - k) : R2).IsHomogeneous
      (0 + 1 * (D - k)) :=
    (MvPolynomial.isHomogeneous_C _ _).mul ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow _)
  have h2 : (MvPolynomial.X (1 : Fin 2) ^ k : R2).IsHomogeneous (1 * k) :=
    (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow k
  have h3 := h1.mul h2
  convert h3 using 1
  omega

lemma hom0_add (D : ℕ) (f g : _root_.Polynomial ℂ) :
    hom0 D (f + g) = hom0 D f + hom0 D g := by
  simp only [hom0, _root_.Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma hom0_sum (D : ℕ) {ι : Type*} (s : Finset ι) (u : ι → _root_.Polynomial ℂ) :
    hom0 D (∑ i ∈ s, u i) = ∑ i ∈ s, hom0 D (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hom0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hom0_add, ih]

lemma hom0_one (D : ℕ) : hom0 D 1 = MvPolynomial.X 0 ^ D := by
  rw [hom0, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [_root_.Polynomial.coeff_one, hk0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) h

lemma hom0_monomial {D k : ℕ} (hk : k ≤ D) (c : ℂ) :
    hom0 D (_root_.Polynomial.monomial k c) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ (D - k) * MvPolynomial.X 1 ^ k := by
  rw [hom0, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [_root_.Polynomial.coeff_monomial, Ne.symm hjk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

lemma hom0_mul {D₁ D₂ : ℕ} {f g : _root_.Polynomial ℂ}
    (hf : f.natDegree ≤ D₁) (hg : g.natDegree ≤ D₂) :
    hom0 (D₁ + D₂) (f * g) = hom0 D₁ f * hom0 D₂ g := by
  have hf_sum : f = ∑ i ∈ Finset.range (D₁ + 1), _root_.Polynomial.monomial i (f.coeff i) := by
    ext n
    rw [_root_.Polynomial.finsetSum_coeff]
    by_cases hn : n ≤ D₁
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [_root_.Polynomial.coeff_monomial, hjn]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
    · rw [Finset.sum_eq_zero]
      · exact _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j hj
        have hjD : j ≤ D₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [_root_.Polynomial.coeff_monomial, show j ≠ n by omega]
  have hg_sum : g = ∑ j ∈ Finset.range (D₂ + 1), _root_.Polynomial.monomial j (g.coeff j) := by
    ext n
    rw [_root_.Polynomial.finsetSum_coeff]
    by_cases hn : n ≤ D₂
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [_root_.Polynomial.coeff_monomial, hjn]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
    · rw [Finset.sum_eq_zero]
      · exact _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j hj
        have hjD : j ≤ D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [_root_.Polynomial.coeff_monomial, show j ≠ n by omega]
  conv_lhs => rw [hf_sum, hg_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, _root_.Polynomial.monomial_mul_monomial]
  rw [hom0_sum]
  simp_rw [hom0_sum]
  rw [hom0, hom0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hiD : i ≤ D₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjD : j ≤ D₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hom0_monomial (by omega : i + j ≤ D₁ + D₂), map_mul]
  have hexp : D₁ + D₂ - (i + j) = (D₁ - i) + (D₂ - j) := by omega
  rw [hexp, pow_add, pow_add]
  ring

lemma dehom0_eval (H : R2) (t : ℂ) :
    (dehom0 H).eval t = MvPolynomial.eval ![1, t] H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [dehom0]
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p₁ i ih =>
    rw [map_mul, _root_.Polynomial.eval_mul, ih, map_mul, MvPolynomial.eval_X]
    dsimp only [dehom0]
    rw [MvPolynomial.aeval_X]
    fin_cases i <;> simp

lemma hom0_dehom0_of_isHomogeneous {N : ℕ} {H : R2} (hH : H.IsHomogeneous N) :
    hom0 N (dehom0 H) = H := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum, hom0_sum]
  conv_rhs => rw [H.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 = N := by
    have hne : MvPolynomial.coeff d H ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hwt := hH hne
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d H) =
      MvPolynomial.C (MvPolynomial.coeff d H) *
        MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hmon]
  have hdeh : dehom0 (MvPolynomial.C (MvPolynomial.coeff d H) *
      MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
      _root_.Polynomial.monomial (d 1) (MvPolynomial.coeff d H) := by
    simp [dehom0, _root_.Polynomial.C_mul_X_pow_eq_monomial]
  rw [hdeh, hom0_monomial (by omega : d 1 ≤ N)]
  have hsub : N - d 1 = d 0 := by omega
  rw [hsub]

/-- If homogeneous polynomials P, Q in C[s, t] of degree N > 0 have no common nonzero zero,
then X_0^(D1+N) and X_1^(D2+N) lie in (P, Q) with homogeneous coefficients of degree D1, D2. -/
lemma exists_hom_comb_X0 {N : ℕ} (hN : 0 < N) {P Q : R2}
    (hP : P.IsHomogeneous N) (hQ : Q.IsHomogeneous N)
    (hnozero : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      MvPolynomial.eval ![s, t] P ≠ 0 ∨ MvPolynomial.eval ![s, t] Q ≠ 0) :
    ∃ (D : ℕ) (A B : R2), A.IsHomogeneous D ∧ B.IsHomogeneous D ∧
      A * P + B * Q = MvPolynomial.X 0 ^ (D + N) := by
  let p₀ := dehom0 P
  let q₀ := dehom0 Q
  let g := EuclideanDomain.gcd p₀ q₀
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hp0 : p₀ = 0 := by
      have hdvd : g ∣ p₀ := EuclideanDomain.gcd_dvd_left p₀ q₀
      rw [hg0, zero_dvd_iff] at hdvd; exact hdvd
    have hq0 : q₀ = 0 := by
      have hdvd : g ∣ q₀ := EuclideanDomain.gcd_dvd_right p₀ q₀
      rw [hg0, zero_dvd_iff] at hdvd; exact hdvd
    have h0 := hnozero 1 0 (by simp)
    rw [← dehom0_eval, ← dehom0_eval] at h0
    simp [p₀, q₀, hp0, hq0] at h0
  have hg_deg : g.degree = 0 := by
    by_contra hdeg
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root g hdeg
    have hp_root : p₀.eval t₀ = 0 := by
      obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
      rw [hk, _root_.Polynomial.eval_mul, ht₀, zero_mul]
    have hq_root : q₀.eval t₀ = 0 := by
      obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
      rw [hk, _root_.Polynomial.eval_mul, ht₀, zero_mul]
    have h0 := hnozero 1 t₀ (by simp)
    rw [← dehom0_eval, ← dehom0_eval] at h0
    exact h0.elim (fun h => h hp_root) (fun h => h hq_root)
  have hg_C : g = _root_.Polynomial.C (g.coeff 0) :=
    _root_.Polynomial.eq_C_of_degree_eq_zero hg_deg
  have hc_ne : g.coeff 0 ≠ 0 := by
    intro h0; apply hg_ne; rw [hg_C, h0, map_zero]
  let a := _root_.Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p₀ q₀
  let b := _root_.Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p₀ q₀
  have hab : a * p₀ + b * q₀ = 1 := by
    have hbez : g = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ :=
      EuclideanDomain.gcd_eq_gcd_ab p₀ q₀
    have h1 : _root_.Polynomial.C (g.coeff 0)⁻¹ * g = 1 := by
      conv_lhs => rhs; rw [hg_C]
      rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    calc
      a * p₀ + b * q₀
        = _root_.Polynomial.C (g.coeff 0)⁻¹ * (p₀ * EuclideanDomain.gcdA p₀ q₀ +
            q₀ * EuclideanDomain.gcdB p₀ q₀) := by dsimp only [a, b]; ring
      _ = _root_.Polynomial.C (g.coeff 0)⁻¹ * g := by rw [← hbez]
      _ = 1 := h1
  have hp₀_deg : p₀.natDegree ≤ N := by
    by_contra hlt
    push Not at hlt
    have hnz : p₀.coeff p₀.natDegree ≠ 0 :=
      _root_.Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hlt)
    have hsum : dehom0 P = ∑ d ∈ P.support,
        _root_.Polynomial.monomial (d 1) (MvPolynomial.coeff d P) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp [dehom0, _root_.Polynomial.C_mul_X_pow_eq_monomial]
    have hcoeff : p₀.coeff p₀.natDegree = 0 := by
      change (dehom0 P).coeff p₀.natDegree = 0
      rw [hsum, _root_.Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdeg : d 0 + d 1 = N := by
        have hwt := hP (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
      simp [_root_.Polynomial.coeff_monomial, show d 1 ≠ p₀.natDegree by omega]
    exact hnz hcoeff
  have hq₀_deg : q₀.natDegree ≤ N := by
    by_contra hlt
    push Not at hlt
    have hnz : q₀.coeff q₀.natDegree ≠ 0 :=
      _root_.Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hlt)
    have hsum : dehom0 Q = ∑ d ∈ Q.support,
        _root_.Polynomial.monomial (d 1) (MvPolynomial.coeff d Q) := by
      conv_lhs => rw [Q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp [dehom0, _root_.Polynomial.C_mul_X_pow_eq_monomial]
    have hcoeff : q₀.coeff q₀.natDegree = 0 := by
      change (dehom0 Q).coeff q₀.natDegree = 0
      rw [hsum, _root_.Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdeg : d 0 + d 1 = N := by
        have hwt := hQ (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
      simp [_root_.Polynomial.coeff_monomial, show d 1 ≠ q₀.natDegree by omega]
    exact hnz hcoeff
  let D := max a.natDegree b.natDegree
  refine ⟨D, hom0 D a, hom0 D b, hom0_isHomogeneous D a, hom0_isHomogeneous D b, ?_⟩
  rw [← hom0_dehom0_of_isHomogeneous hP, ← hom0_dehom0_of_isHomogeneous hQ,
    ← hom0_mul (le_max_left _ _) hp₀_deg, ← hom0_mul (le_max_right _ _) hq₀_deg,
    ← hom0_add, hab, hom0_one]

/-- Symmetric version for X_1^(D+N) via swapping the two variables of R2. -/
lemma exists_hom_comb_X1 {N : ℕ} (hN : 0 < N) {P Q : R2}
    (hP : P.IsHomogeneous N) (hQ : Q.IsHomogeneous N)
    (hnozero : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      MvPolynomial.eval ![s, t] P ≠ 0 ∨ MvPolynomial.eval ![s, t] Q ≠ 0) :
    ∃ (D : ℕ) (A B : R2), A.IsHomogeneous D ∧ B.IsHomogeneous D ∧
      A * P + B * Q = MvPolynomial.X 1 ^ (D + N) := by
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
  let e : R2 ≃ₐ[ℂ] R2 := MvPolynomial.renameEquiv ℂ sw
  have he_hom : ∀ (d : ℕ) (H : R2), H.IsHomogeneous d → (e H).IsHomogeneous d := by
    intro d H hH
    rw [H.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    have hdeg : m 0 + m 1 = d := by
      have hwt := hH (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, map_mul, map_mul, map_pow, map_pow]
    have hC : (e (MvPolynomial.C (MvPolynomial.coeff m H))).IsHomogeneous 0 := by
      simpa [e] using MvPolynomial.isHomogeneous_C (Fin 2) (MvPolynomial.coeff m H)
    have hX0 : (e (MvPolynomial.X 0) ^ m 0).IsHomogeneous (1 * m 0) := by
      have : e (MvPolynomial.X 0) = MvPolynomial.X 1 := by simp [e, sw]
      rw [this]; exact (MvPolynomial.isHomogeneous_X ℂ 1).pow (m 0)
    have hX1 : (e (MvPolynomial.X 1) ^ m 1).IsHomogeneous (1 * m 1) := by
      have : e (MvPolynomial.X 1) = MvPolynomial.X 0 := by simp [e, sw]
      rw [this]; exact (MvPolynomial.isHomogeneous_X ℂ 0).pow (m 1)
    convert hC.mul (hX0.mul hX1) using 1
    omega
  have he_inv : ∀ H : R2, e (e H) = H := by
    intro H
    simp only [e, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
    have hcomp : (sw : Fin 2 → Fin 2) ∘ sw = id := by
      funext i; fin_cases i <;> simp [sw]
    rw [hcomp, MvPolynomial.rename_id]
    rfl
  have he_eval : ∀ (H : R2) (s t : ℂ), MvPolynomial.eval ![s, t] (e H) = MvPolynomial.eval ![t, s] H := by
    intro H s t
    simp only [e, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
    congr 2; funext i; fin_cases i <;> simp [sw]
  have hnozero' : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      MvPolynomial.eval ![s, t] (e P) ≠ 0 ∨ MvPolynomial.eval ![s, t] (e Q) ≠ 0 := by
    intro s t hst
    rw [he_eval, he_eval]
    exact hnozero t s (fun h => hst (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
  obtain ⟨D, A, B, hA, hB, hAB⟩ := exists_hom_comb_X0 hN (he_hom N P hP) (he_hom N Q hQ) hnozero'
  refine ⟨D, e A, e B, he_hom D A hA, he_hom D B hB, ?_⟩
  have h1 := congrArg e hAB
  simp only [map_add, map_mul, map_pow, he_inv] at h1
  have hX0 : e (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    simp [e, MvPolynomial.renameEquiv_apply, sw]
  rwa [hX0] at h1

/-- Integral extension preserves ringKrullDim (Going-Up + Incomparability). -/
lemma ringKrullDim_eq_of_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
    apply iSup_le
    intro p
    have hlift : ∀ (k : ℕ) (f : Fin (k + 1) → PrimeSpectrum A), StrictMono f →
        ∃ g : Fin (k + 1) → PrimeSpectrum B, StrictMono g ∧
          ∀ i, (g i).asIdeal.comap (algebraMap A B) = (f i).asIdeal := by
      intro k
      induction k with
      | zero =>
        intro f _
        have hker : (⊥ : Ideal B).comap (algebraMap A B) ≤ (f 0).asIdeal := by
          have hinj := FaithfulSMul.algebraMap_injective A B
          rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
          exact bot_le
        obtain ⟨Q, _, hQp, hQc⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (f 0).asIdeal (⊥ : Ideal B) hker
        refine ⟨fun _ => ⟨Q, hQp⟩, ?_, fun i => by fin_cases i; exact hQc⟩
        intro i j hij; omega
      | succ k ih =>
        intro f hf
        have hcast : StrictMono (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) :=
          fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h
        obtain ⟨g₀, hg₀_mono, hg₀_over⟩ := ih (f ∘ Fin.castSucc) (hf.comp hcast)
        have hlt_last : Fin.castSucc (Fin.last k) < Fin.last (k + 1) :=
          Fin.castSucc_lt_last (Fin.last k)
        have hle : (g₀ (Fin.last k)).asIdeal.comap (algebraMap A B) ≤
            (f (Fin.last (k + 1))).asIdeal := by
          rw [hg₀_over (Fin.last k)]
          exact le_of_lt (hf hlt_last)
        obtain ⟨Q, hQge, hQp, hQc⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (f (Fin.last (k + 1))).asIdeal
            (g₀ (Fin.last k)).asIdeal hle
        have hQgt : g₀ (Fin.last k) < ⟨Q, hQp⟩ := by
          apply lt_of_le_of_ne hQge
          intro heq
          have h1 : (g₀ (Fin.last k)).asIdeal.comap (algebraMap A B) =
              Q.comap (algebraMap A B) := congrArg (Ideal.comap (algebraMap A B)) heq
          rw [hg₀_over, hQc] at h1
          exact ne_of_lt (hf hlt_last) (PrimeSpectrum.ext h1)
        let g : Fin (k + 2) → PrimeSpectrum B := Fin.snoc g₀ ⟨Q, hQp⟩
        refine ⟨g, ?_, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i
            simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (hg₀_mono.monotone (Fin.le_last i')) hQgt
          · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' hi' => ?_) i
            simp only [g, Fin.snoc_castSucc]
            exact hg₀_mono (Fin.castSucc_lt_castSucc_iff.mp hi')
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [g] using hQc
          · simpa [g] using hg₀_over i'
    obtain ⟨g, hg_mono, _⟩ := hlift p.length p.toFun p.strictMono
    let q : LTSeries (PrimeSpectrum B) :=
      { length := p.length
        toFun := g
        step := fun i => hg_mono (by simp [Fin.lt_def]) }
    exact le_iSup_of_le q le_rfl
  · rw [ringKrullDim, ringKrullDim]
    apply Order.krullDim_le_of_strictMono
      (fun Q : PrimeSpectrum B => (⟨Q.asIdeal.comap (algebraMap A B), inferInstance⟩ : PrimeSpectrum A))
    intro Q₁ Q₂ hlt
    have hltI : Q₁.asIdeal < Q₂.asIdeal := hlt
    obtain ⟨x, hx₂, hx₁⟩ := SetLike.exists_of_lt hltI
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hltI.le ⟨hx₂, hx₁⟩
      (Algebra.IsIntegral.isIntegral x)

/-- Given 4 homogeneous polynomials F : Fin 4 -> C[s, t] of the same degree N > 0
such that F 0 and F 1 have no common nonzero zero in C^2, their vanishing ideal S
is homogeneous, spans a prime ideal of Krull dimension 2, and has zeroLocus equal to the image of F. -/
lemma curve_ideal_of_hom_param {N : ℕ} (hN : 0 < N) (F : Fin 4 → R2)
    (hFhom : ∀ r : Fin 4, (F r).IsHomogeneous N)
    (hFnozero : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      MvPolynomial.eval ![s, t] (F 0) ≠ 0 ∨ MvPolynomial.eval ![s, t] (F 1) ≠ 0) :
    ∃ S : Set R4,
      (∀ p ∈ S, ∃ j : ℕ, p.IsHomogeneous j) ∧
      (Ideal.span S).IsPrime ∧
      ringKrullDim (R4 ⧸ Ideal.span S) = 2 ∧
      zeroLocus S = projection '' {z : Coordinates 3 |
        ∃ s t : ℂ, (s, t) ≠ (0, 0) ∧ z = fun r => MvPolynomial.eval ![s, t] (F r)} := by
  let ψ : R4 →ₐ[ℂ] R2 := MvPolynomial.aeval F
  let I : Ideal R4 := RingHom.ker ψ.rangeRestrict.toRingHom
  have hI_iff : ∀ p : R4, p ∈ I ↔ ψ p = 0 := fun p => by
    simp [I, Subtype.ext_iff]
  let S : Set R4 := {p ∈ I | ∃ j : ℕ, p.IsHomogeneous j}
  have hψ_hom : ∀ (j : ℕ) (p : R4), p.IsHomogeneous j → (ψ p).IsHomogeneous (j * N) := by
    intro j p hp
    rw [p.as_sum, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro d hd
    have hdeg : ∑ r : Fin 4, d r = j := by
      have hwt := hp (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hwt
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod]
    have hprod : (∏ r : Fin 4, ψ (MvPolynomial.X r ^ d r)).IsHomogeneous (∑ r : Fin 4, N * d r) := by
      apply MvPolynomial.IsHomogeneous.prod
      intro r _
      rw [map_pow]
      simpa [ψ, MvPolynomial.aeval_X] using (hFhom r).pow (d r)
    have hC : (ψ (MvPolynomial.C (MvPolynomial.coeff d p))).IsHomogeneous 0 := by
      simpa [ψ] using MvPolynomial.isHomogeneous_C (Fin 2) (MvPolynomial.coeff d p)
    have hmul := hC.mul hprod
    have heq : 0 + ∑ r : Fin 4, N * d r = j * N := by
      rw [zero_add, ← Finset.mul_sum, hdeg, mul_comm]
    simpa [heq] using hmul
  have hspan_eq : Ideal.span S = I := by
    apply le_antisymm
    · exact Ideal.span_le.mpr fun p hp => hp.1
    · intro p hp
      rw [← MvPolynomial.sum_homogeneousComponent p]
      apply Ideal.sum_mem
      intro j _
      apply Ideal.subset_span
      refine ⟨?_, j, MvPolynomial.homogeneousComponent_isHomogeneous j p⟩
      rw [hI_iff]
      have hzero : MvPolynomial.homogeneousComponent (j * N) (ψ p) = 0 := by
        have hp0 : ψ p = 0 := (hI_iff p).mp hp
        rw [hp0, map_zero]
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, map_sum] at hzero
      have hterm : ∀ k ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent (j * N) (ψ (MvPolynomial.homogeneousComponent k p)) =
            if k = j then ψ (MvPolynomial.homogeneousComponent j p) else 0 := by
        intro k _
        have hk := hψ_hom k (MvPolynomial.homogeneousComponent k p)
          (MvPolynomial.homogeneousComponent_isHomogeneous k p)
        have hmem : ψ (MvPolynomial.homogeneousComponent k p) ∈
            MvPolynomial.homogeneousSubmodule (Fin 2) ℂ (k * N) :=
          (MvPolynomial.mem_homogeneousSubmodule (k * N) _).mpr hk
        rw [MvPolynomial.homogeneousComponent_of_mem hmem]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : j * N ≠ k * N := fun h => hkj (Nat.eq_of_mul_eq_mul_right hN h).symm
          simp [hkj, hne]
      rw [Finset.sum_congr rfl hterm] at hzero
      by_cases hj : j ∈ Finset.range (p.totalDegree + 1)
      · simpa [hj] using hzero
      · have hgt : p.totalDegree < j := by simp [Finset.mem_range] at hj; omega
        have h0 : MvPolynomial.homogeneousComponent j p = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero j p hgt
        rw [h0, map_zero]
  have hprime : (Ideal.span S).IsPrime := by
    rw [hspan_eq]
    exact RingHom.ker_isPrime ψ.rangeRestrict.toRingHom
  obtain ⟨D₁, A₁, B₁, hA₁, hB₁, hAB₁⟩ := exists_hom_comb_X0 hN (hFhom 0) (hFhom 1) hFnozero
  obtain ⟨D₂, A₂, B₂, hA₂, hB₂, hAB₂⟩ := exists_hom_comb_X1 hN (hFhom 0) (hFhom 1) hFnozero
  let M : ℕ := max (D₁ + N) (D₂ + N)
  let genSet : Finset R2 :=
    (Finset.range M ×ˢ Finset.range M).image
      (fun ab => MvPolynomial.X 0 ^ ab.1 * MvPolynomial.X 1 ^ ab.2)
  have hspan_top : Submodule.span ψ.range (genSet : Set R2) = ⊤ := by
    rw [eq_top_iff]
    have hmon : ∀ d : ℕ, ∀ a b : ℕ, a + b = d →
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : R2) ∈
          Submodule.span ψ.range (genSet : Set R2) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a b hab
        have hpoly_lt : ∀ H : R2, (∀ e ∈ H.support, e 0 + e 1 < d) →
            H ∈ Submodule.span ψ.range (genSet : Set R2) := by
          intro H hH
          rw [H.as_sum]
          apply Submodule.sum_mem
          intro e he
          have he_lt : e 0 + e 1 < d := hH e he
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          have hCmem : MvPolynomial.C (MvPolynomial.coeff e H) ∈ ψ.range :=
            ⟨MvPolynomial.C (MvPolynomial.coeff e H), by simp [ψ]⟩
          have hsmul : (⟨MvPolynomial.C (MvPolynomial.coeff e H), hCmem⟩ : ψ.range) •
              (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 : R2) ∈
              Submodule.span ψ.range (genSet : Set R2) :=
            Submodule.smul_mem _ _ (ih (e 0 + e 1) he_lt (e 0) (e 1) rfl)
          simpa [Algebra.smul_def] using hsmul
        by_cases ha : a < M
        · by_cases hb : b < M
          · apply Submodule.subset_span
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩)
          · have hbM : D₂ + N ≤ b := by omega
            have hdecomp : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : R2) =
                F 0 * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - (D₂ + N)) * A₂) +
                F 1 * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - (D₂ + N)) * B₂) := by
              have hsplit : (MvPolynomial.X (1 : Fin 2) ^ b : R2) =
                  MvPolynomial.X 1 ^ (b - (D₂ + N)) * MvPolynomial.X 1 ^ (D₂ + N) := by
                rw [← pow_add, Nat.sub_add_cancel hbM]
              rw [hsplit, ← hAB₂]; ring
            rw [hdecomp]
            have hF0 : F 0 ∈ ψ.range := ⟨MvPolynomial.X 0, by simp [ψ]⟩
            have hF1 : F 1 ∈ ψ.range := ⟨MvPolynomial.X 1, by simp [ψ]⟩
            have htermA : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - (D₂ + N)) * A₂ ∈
                Submodule.span ψ.range (genSet : Set R2) := by
              apply hpoly_lt
              intro e he
              have hhom : (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ (b - (D₂ + N)) * A₂).IsHomogeneous
                  (a + (b - (D₂ + N)) + D₂) := by
                have h1 : (MvPolynomial.X (0 : Fin 2) ^ a : R2).IsHomogeneous (1 * a) :=
                  (MvPolynomial.isHomogeneous_X ℂ 0).pow a
                have h2 : (MvPolynomial.X (1 : Fin 2) ^ (b - (D₂ + N)) : R2).IsHomogeneous
                    (1 * (b - (D₂ + N))) :=
                  (MvPolynomial.isHomogeneous_X ℂ 1).pow _
                simpa [one_mul] using (h1.mul h2).mul hA₂
              have hwt := hhom (MvPolynomial.mem_support_iff.mp he)
              have hsum : e 0 + e 1 = a + (b - (D₂ + N)) + D₂ := by
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
              omega
            have htermB : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - (D₂ + N)) * B₂ ∈
                Submodule.span ψ.range (genSet : Set R2) := by
              apply hpoly_lt
              intro e he
              have hhom : (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ (b - (D₂ + N)) * B₂).IsHomogeneous
                  (a + (b - (D₂ + N)) + D₂) := by
                have h1 : (MvPolynomial.X (0 : Fin 2) ^ a : R2).IsHomogeneous (1 * a) :=
                  (MvPolynomial.isHomogeneous_X ℂ 0).pow a
                have h2 : (MvPolynomial.X (1 : Fin 2) ^ (b - (D₂ + N)) : R2).IsHomogeneous
                    (1 * (b - (D₂ + N))) :=
                  (MvPolynomial.isHomogeneous_X ℂ 1).pow _
                simpa [one_mul] using (h1.mul h2).mul hB₂
              have hwt := hhom (MvPolynomial.mem_support_iff.mp he)
              have hsum : e 0 + e 1 = a + (b - (D₂ + N)) + D₂ := by
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
              omega
            exact Submodule.add_mem _
              (Submodule.smul_mem _ (⟨F 0, hF0⟩ : ψ.range) htermA)
              (Submodule.smul_mem _ (⟨F 1, hF1⟩ : ψ.range) htermB)
        · have haM : D₁ + N ≤ a := by omega
          have hdecomp : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : R2) =
              F 0 * (MvPolynomial.X 0 ^ (a - (D₁ + N)) * MvPolynomial.X 1 ^ b * A₁) +
              F 1 * (MvPolynomial.X 0 ^ (a - (D₁ + N)) * MvPolynomial.X 1 ^ b * B₁) := by
            have hsplit : (MvPolynomial.X (0 : Fin 2) ^ a : R2) =
                MvPolynomial.X 0 ^ (a - (D₁ + N)) * MvPolynomial.X 0 ^ (D₁ + N) := by
              rw [← pow_add, Nat.sub_add_cancel haM]
            rw [hsplit, ← hAB₁]; ring
          rw [hdecomp]
          have hF0 : F 0 ∈ ψ.range := ⟨MvPolynomial.X 0, by simp [ψ]⟩
          have hF1 : F 1 ∈ ψ.range := ⟨MvPolynomial.X 1, by simp [ψ]⟩
          have htermA : MvPolynomial.X 0 ^ (a - (D₁ + N)) * MvPolynomial.X 1 ^ b * A₁ ∈
              Submodule.span ψ.range (genSet : Set R2) := by
            apply hpoly_lt
            intro e he
            have hhom : (MvPolynomial.X (0 : Fin 2) ^ (a - (D₁ + N)) * MvPolynomial.X 1 ^ b * A₁).IsHomogeneous
                ((a - (D₁ + N)) + b + D₁) := by
              have h1 : (MvPolynomial.X (0 : Fin 2) ^ (a - (D₁ + N)) : R2).IsHomogeneous
                  (1 * (a - (D₁ + N))) :=
                (MvPolynomial.isHomogeneous_X ℂ 0).pow _
              have h2 : (MvPolynomial.X (1 : Fin 2) ^ b : R2).IsHomogeneous (1 * b) :=
                (MvPolynomial.isHomogeneous_X ℂ 1).pow b
              simpa [one_mul] using (h1.mul h2).mul hA₁
            have hwt := hhom (MvPolynomial.mem_support_iff.mp he)
            have hsum : e 0 + e 1 = (a - (D₁ + N)) + b + D₁ := by
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
            omega
          have htermB : MvPolynomial.X 0 ^ (a - (D₁ + N)) * MvPolynomial.X 1 ^ b * B₁ ∈
              Submodule.span ψ.range (genSet : Set R2) := by
            apply hpoly_lt
            intro e he
            have hhom : (MvPolynomial.X (0 : Fin 2) ^ (a - (D₁ + N)) * MvPolynomial.X 1 ^ b * B₁).IsHomogeneous
                ((a - (D₁ + N)) + b + D₁) := by
              have h1 : (MvPolynomial.X (0 : Fin 2) ^ (a - (D₁ + N)) : R2).IsHomogeneous
                  (1 * (a - (D₁ + N))) :=
                (MvPolynomial.isHomogeneous_X ℂ 0).pow _
              have h2 : (MvPolynomial.X (1 : Fin 2) ^ b : R2).IsHomogeneous (1 * b) :=
                (MvPolynomial.isHomogeneous_X ℂ 1).pow b
              simpa [one_mul] using (h1.mul h2).mul hB₁
            have hwt := hhom (MvPolynomial.mem_support_iff.mp he)
            have hsum : e 0 + e 1 = (a - (D₁ + N)) + b + D₁ := by
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hwt
            omega
          exact Submodule.add_mem _
            (Submodule.smul_mem _ (⟨F 0, hF0⟩ : ψ.range) htermA)
            (Submodule.smul_mem _ (⟨F 1, hF1⟩ : ψ.range) htermB)
    intro H _
    rw [H.as_sum]
    apply Submodule.sum_mem
    intro e _
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    have hCmem : MvPolynomial.C (MvPolynomial.coeff e H) ∈ ψ.range :=
      ⟨MvPolynomial.C (MvPolynomial.coeff e H), by simp [ψ]⟩
    have hsmul : (⟨MvPolynomial.C (MvPolynomial.coeff e H), hCmem⟩ : ψ.range) •
        (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 : R2) ∈
        Submodule.span ψ.range (genSet : Set R2) :=
      Submodule.smul_mem _ _ (hmon (e 0 + e 1) (e 0) (e 1) rfl)
    simpa [Algebra.smul_def] using hsmul
  have hfin : Module.Finite ψ.range R2 := ⟨⟨genSet, hspan_top⟩⟩
  have hint : Algebra.IsIntegral ψ.range R2 := Algebra.IsIntegral.of_finite ψ.range R2
  have hfaith : FaithfulSMul ψ.range R2 :=
    (faithfulSMul_iff_algebraMap_injective ψ.range R2).mpr Subtype.val_injective
  have hkrull : ringKrullDim (R4 ⧸ Ideal.span S) = 2 := by
    rw [hspan_eq]
    have heq1 : ringKrullDim (R4 ⧸ I) = ringKrullDim ψ.range :=
      ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective
        (f := ψ.rangeRestrict) ψ.rangeRestrict_surjective).toRingEquiv
    have heq2 : ringKrullDim ψ.range = ringKrullDim R2 := ringKrullDim_eq_of_isIntegral
    have heq3 : ringKrullDim R2 = 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ]
      simp
    rw [heq1, heq2, heq3]
  have hzeroLocus : zeroLocus S = projection '' {z : Coordinates 3 |
      ∃ s t : ℂ, (s, t) ≠ (0, 0) ∧ z = fun r => MvPolynomial.eval ![s, t] (F r)} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, ⟨hz_ne, hz_vanish⟩, rfl⟩
      have hI_le : I ≤ RingHom.ker (MvPolynomial.aeval z : R4 →ₐ[ℂ] ℂ).toRingHom := by
        rw [← hspan_eq, Ideal.span_le]
        intro p hp
        change MvPolynomial.eval z p = 0
        exact hz_vanish p hp
      let evQ : (R4 ⧸ I) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval z)
        (fun p hp => hI_le hp)
      let eQ : ψ.range ≃ₐ[ℂ] (R4 ⧸ I) :=
        (Ideal.quotientKerAlgEquivOfSurjective (f := ψ.rangeRestrict)
          ψ.rangeRestrict_surjective).symm
      let evR : ψ.range →ₐ[ℂ] ℂ := evQ.comp eQ.toAlgHom
      have hevR_apply : ∀ p : R4, evR ⟨ψ p, ⟨p, rfl⟩⟩ = MvPolynomial.eval z p := by
        intro p
        have h1 : eQ ⟨ψ p, ⟨p, rfl⟩⟩ = Ideal.Quotient.mk I p := by
          let e := Ideal.quotientKerAlgEquivOfSurjective (f := ψ.rangeRestrict)
            ψ.rangeRestrict_surjective
          apply e.injective
          change e (e.symm ⟨ψ p, ⟨p, rfl⟩⟩) = e (Ideal.Quotient.mk I p)
          rw [e.apply_symm_apply]
          rfl
        change evQ (eQ ⟨ψ p, ⟨p, rfl⟩⟩) = MvPolynomial.eval z p
        rw [h1]
        rfl
      have hevR_surj : Function.Surjective evR := fun c =>
        ⟨algebraMap ℂ ψ.range c, evR.commutes c⟩
      let m : Ideal ψ.range := RingHom.ker evR.toRingHom
      have hm_max : m.IsMaximal :=
        RingHom.ker_isMaximal_of_surjective evR.toRingHom hevR_surj
      have hker_le : RingHom.ker (algebraMap ψ.range R2) ≤ m := by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
        exact bot_le
      obtain ⟨Mmax, hMmax, hM_over⟩ :=
        Ideal.exists_ideal_over_maximal_of_isIntegral m hker_le
      haveI : Mmax.IsMaximal := hMmax
      letI : Field (R2 ⧸ Mmax) := Ideal.Quotient.field Mmax
      have hcomp_eq : (Ideal.Quotient.mk Mmax).comp (algebraMap ψ.range R2) =
          (algebraMap ℂ (R2 ⧸ Mmax)).comp evR.toRingHom := by
        ext ⟨g, p, rfl⟩
        have hsub : (⟨ψ p, ⟨p, rfl⟩⟩ : ψ.range) -
            algebraMap ℂ ψ.range (evR ⟨ψ p, ⟨p, rfl⟩⟩) ∈ m := by
          change evR _ = 0
          simp [evR.commutes]
        rw [← hM_over] at hsub
        have hsubM : ψ p - MvPolynomial.C (evR ⟨ψ p, ⟨p, rfl⟩⟩) ∈ Mmax := hsub
        exact Ideal.Quotient.eq.mpr hsubM
      have hsurjC : Function.Surjective (algebraMap ℂ (R2 ⧸ Mmax)) := by
        intro x
        obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hintH : IsIntegral ψ.range H := Algebra.IsIntegral.isIntegral H
        obtain ⟨Pmon, hPmon, hPeval⟩ := hintH
        let qC : _root_.Polynomial ℂ := Pmon.map evR.toRingHom
        have hqC_mon : qC.Monic := hPmon.map evR.toRingHom
        have hqC_root : _root_.Polynomial.aeval (Ideal.Quotient.mk Mmax H) qC = 0 := by
          have h0 := congrArg (Ideal.Quotient.mk Mmax) hPeval
          rw [map_zero, _root_.Polynomial.eval₂_eq_sum_range, map_sum] at h0
          rw [_root_.Polynomial.aeval_def, _root_.Polynomial.eval₂_map,
            _root_.Polynomial.eval₂_eq_sum_range]
          convert h0 using 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_mul, map_pow]
          congr 1
          exact (RingHom.congr_fun hcomp_eq (Pmon.coeff k)).symm
        have hK_int : IsIntegral ℂ (Ideal.Quotient.mk Mmax H) := ⟨qC, hqC_mon, hqC_root⟩
        let μ := minpoly ℂ (Ideal.Quotient.mk Mmax H)
        have hμ_irred : Irreducible μ := minpoly.irreducible hK_int
        have hμ_mon : μ.Monic := minpoly.monic hK_int
        have hμ_deg : μ.degree ≠ 0 := by
          intro hd
          have hC := _root_.Polynomial.eq_C_of_degree_eq_zero hd
          have h1 : μ = 1 := by
            have hlc : μ.leadingCoeff = 1 := hμ_mon
            rw [hC, _root_.Polynomial.leadingCoeff_C] at hlc
            rw [hC, hlc, map_one]
          exact hμ_irred.not_isUnit (h1 ▸ isUnit_one)
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root μ hμ_deg
        have hdvd : _root_.Polynomial.X - _root_.Polynomial.C c ∣ μ :=
          _root_.Polynomial.dvd_iff_isRoot.mpr hc
        obtain ⟨u, hu⟩ := hdvd
        have hX_not_unit : ¬ IsUnit (_root_.Polynomial.X - _root_.Polynomial.C c) := by
          intro hunit
          have hdeg0 := _root_.Polynomial.natDegree_eq_zero_of_isUnit hunit
          simp at hdeg0
        have hu_unit : IsUnit u := (hμ_irred.isUnit_or_isUnit hu).resolve_left hX_not_unit
        have hμ_eq : μ = _root_.Polynomial.X - _root_.Polynomial.C c := by
          have hdeg_u : u.natDegree = 0 := _root_.Polynomial.natDegree_eq_zero_of_isUnit hu_unit
          have huC : u = _root_.Polynomial.C (u.coeff 0) :=
            _root_.Polynomial.eq_C_of_natDegree_eq_zero hdeg_u
          have hlc : u.coeff 0 = 1 := by
            have h1 := congrArg _root_.Polynomial.leadingCoeff hu
            rw [hμ_mon.leadingCoeff, _root_.Polynomial.leadingCoeff_mul,
              (_root_.Polynomial.monic_X_sub_C c).leadingCoeff, one_mul,
              huC, _root_.Polynomial.leadingCoeff_C] at h1
            exact h1.symm
          rw [hu, huC, hlc, map_one, mul_one]
        have haeval0 : _root_.Polynomial.aeval (Ideal.Quotient.mk Mmax H) μ = 0 :=
          minpoly.aeval ℂ (Ideal.Quotient.mk Mmax H)
        rw [hμ_eq, map_sub, _root_.Polynomial.aeval_X, _root_.Polynomial.aeval_C, sub_eq_zero] at haeval0
        exact ⟨c, haeval0.symm⟩
      obtain ⟨s₀, hs₀⟩ := hsurjC (Ideal.Quotient.mk Mmax (MvPolynomial.X 0))
      obtain ⟨t₀, ht₀⟩ := hsurjC (Ideal.Quotient.mk Mmax (MvPolynomial.X 1))
      have hmk_eq : ∀ H : R2, Ideal.Quotient.mk Mmax H =
          algebraMap ℂ (R2 ⧸ Mmax) (MvPolynomial.eval ![s₀, t₀] H) := by
        intro H
        induction H using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.eval_C]; rfl
        | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | mul_X p₁ i ih =>
          simp only [map_mul, ih, MvPolynomial.eval_X]
          fin_cases i
          · simp [hs₀]
          · simp [ht₀]
      have hz_eq : z = fun r => MvPolynomial.eval ![s₀, t₀] (F r) := by
        funext r
        apply (algebraMap ℂ (R2 ⧸ Mmax)).injective
        rw [← hmk_eq (F r)]
        have h1 := RingHom.congr_fun hcomp_eq ⟨F r, MvPolynomial.X r, by simp [ψ]⟩
        have h2 : evR ⟨F r, MvPolynomial.X r, by simp [ψ]⟩ = z r := by
          have := hevR_apply (MvPolynomial.X r)
          simpa [ψ] using this
        rw [← h2]
        exact h1.symm
      have hst_ne : (s₀, t₀) ≠ (0, 0) := by
        intro h0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        apply hz_ne
        rw [hz_eq]
        funext r
        have h := isHomogeneous_eval_smul (hFhom r) 0 ![1, 1]
        have hsmul : (0 : ℂ) • (![1, 1] : Coordinates 1) = ![0, 0] := by
          funext i; fin_cases i <;> simp
        rw [hsmul, zero_pow (Nat.ne_of_gt hN), zero_mul] at h
        exact h
      exact ⟨z, ⟨s₀, t₀, hst_ne, hz_eq⟩, rfl⟩
    · rintro _ ⟨z, ⟨s, t, hst, rfl⟩, rfl⟩
      have hz_ne : (fun r => MvPolynomial.eval ![s, t] (F r)) ≠ 0 := by
        intro h0
        have h00 := congrFun h0 0
        have h01 := congrFun h0 1
        exact (hFnozero s t hst).elim (fun h => h h00) (fun h => h h01)
      refine ⟨fun r => MvPolynomial.eval ![s, t] (F r), ⟨hz_ne, fun p hp => ?_⟩, rfl⟩
      have hpI : ψ p = 0 := (hI_iff p).mp hp.1
      have hev : ∀ p' : R4, MvPolynomial.eval (fun r => MvPolynomial.eval ![s, t] (F r)) p' =
          MvPolynomial.eval ![s, t] (ψ p') := by
        intro p'
        dsimp only [ψ]
        induction p' using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | mul_X p₁ i ih => simp [ih]
      rw [hev p, hpI, map_zero]
  exact ⟨S, fun p hp => hp.2, hprime, hkrull, hzeroLocus⟩

/-! ### Section 4: Density of M_open, comb rational curves, and Hausdorff convergence -/

def norm2 (z : Coordinates 3) : ℝ := Real.sqrt (normSqSum z)

lemma norm2_eq_euclid (z : Coordinates 3) :
    norm2 z = ‖(EuclideanSpace.equiv (Fin 4) ℂ).symm z‖ := by
  rw [norm2, EuclideanSpace.norm_eq]
  congr 1
  simp only [normSqSum, Complex.normSq_eq_norm_sq]
  rfl

lemma norm2_nonneg (z : Coordinates 3) : 0 ≤ norm2 z := Real.sqrt_nonneg _

lemma norm2_pos_iff (z : Coordinates 3) : 0 < norm2 z ↔ z ≠ 0 := by
  rw [norm2, Real.sqrt_pos, normSqSum_pos_iff]

lemma norm2_sq (z : Coordinates 3) : norm2 z ^ 2 = normSqSum z :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i))

lemma norm2_add_le (z w : Coordinates 3) : norm2 (z + w) ≤ norm2 z + norm2 w := by
  rw [norm2_eq_euclid, norm2_eq_euclid, norm2_eq_euclid]
  exact norm_add_le _ _

lemma abs_norm2_sub_norm2_le (z w : Coordinates 3) : |norm2 z - norm2 w| ≤ norm2 (z - w) := by
  rw [norm2_eq_euclid, norm2_eq_euclid, norm2_eq_euclid]
  exact abs_norm_sub_norm_le _ _

lemma norm2_smul_real (c : ℝ) (z : Coordinates 3) :
    norm2 (fun i => (c : ℂ) * z i) = |c| * norm2 z := by
  rw [norm2, norm2, normSqSum, normSqSum]
  have h : (∑ i : Fin 4, Complex.normSq ((c : ℂ) * z i)) =
      c ^ 2 * ∑ i : Fin 4, Complex.normSq (z i) := by
    simp_rw [map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, pow_two]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma norm_coord_le_norm2 (z : Coordinates 3) (i : Fin 4) : ‖z i‖ ≤ norm2 z := by
  rw [norm2_eq_euclid]
  exact PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 4) ℂ).symm z) i

/-- Universal Lipschitz bound for the projection map C^4 \ {0} -> ProjectionMatrix 3. -/
lemma dist_projection_le {z w : Coordinates 3} (hz : z ≠ 0) (hw : w ≠ 0) :
    dist (projection z) (projection w) ≤ 4 * norm2 (z - w) / norm2 w := by
  have hnz : 0 < norm2 z := (norm2_pos_iff z).mpr hz
  have hnw : 0 < norm2 w := (norm2_pos_iff w).mpr hw
  let u : Coordinates 3 := fun i => (((norm2 z)⁻¹ : ℝ) : ℂ) * z i
  let v : Coordinates 3 := fun i => (((norm2 w)⁻¹ : ℝ) : ℂ) * w i
  have hu_norm : norm2 u = 1 := by
    rw [norm2_smul_real, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ (ne_of_gt hnz)]
  have hv_norm : norm2 v = 1 := by
    rw [norm2_smul_real, abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ (ne_of_gt hnw)]
  have hproj_u : ∀ i j : Fin 4, projection z (i, j) = u i * star (u j) := by
    intro i j
    simp only [projection, u, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv,
      map_inv₀]
    have hsq : ((∑ k : Fin 4, Complex.normSq (z k) : ℝ) : ℂ) = (norm2 z : ℂ) * (norm2 z : ℂ) := by
      rw [← Complex.ofReal_mul, ← pow_two, norm2_sq]; rfl
    rw [hsq]
    have hzc : (norm2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnz)
    field_simp [hzc]
  have hproj_v : ∀ i j : Fin 4, projection w (i, j) = v i * star (v j) := by
    intro i j
    simp only [projection, v, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv,
      map_inv₀]
    have hsq : ((∑ k : Fin 4, Complex.normSq (w k) : ℝ) : ℂ) = (norm2 w : ℂ) * (norm2 w : ℂ) := by
      rw [← Complex.ofReal_mul, ← pow_two, norm2_sq]; rfl
    rw [hsq]
    have hwc : (norm2 w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnw)
    field_simp [hwc]
  have huv : norm2 (u - v) ≤ 2 * norm2 (z - w) / norm2 w := by
    have hsplit : u - v = (fun i => (((norm2 w)⁻¹ : ℝ) : ℂ) * (z - w) i) +
        (fun i => ((((norm2 w - norm2 z) / norm2 w : ℝ) : ℂ) * u i)) := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, u, v]
      have hzc : (norm2 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnz)
      have hwc : (norm2 w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnw)
      push_cast
      field_simp [hzc, hwc]
      ring
    rw [hsplit]
    calc
      norm2 _ ≤ norm2 (fun i => (((norm2 w)⁻¹ : ℝ) : ℂ) * (z - w) i) +
          norm2 (fun i => ((((norm2 w - norm2 z) / norm2 w : ℝ) : ℂ) * u i)) :=
        norm2_add_le _ _
      _ = |(norm2 w)⁻¹| * norm2 (z - w) + |(norm2 w - norm2 z) / norm2 w| * norm2 u := by
        rw [norm2_smul_real, norm2_smul_real]
      _ = norm2 (z - w) / norm2 w + |norm2 z - norm2 w| / norm2 w := by
        rw [hu_norm, mul_one, abs_of_pos (inv_pos.mpr hnw), inv_mul_eq_div, abs_div,
          abs_of_pos hnw, abs_sub_comm]
      _ ≤ norm2 (z - w) / norm2 w + norm2 (z - w) / norm2 w := by
        gcongr; exact abs_norm2_sub_norm2_le z w
      _ = 2 * norm2 (z - w) / norm2 w := by ring
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (norm2_nonneg _)) (le_of_lt hnw))]
  rintro ⟨i, j⟩
  simp only [Pi.sub_apply, hproj_u, hproj_v]
  have h1 : u i * star (u j) - v i * star (v j) =
      (u i - v i) * star (u j) + v i * star (u j - v j) := by
    rw [star_sub]; ring
  rw [h1]
  calc
    ‖(u i - v i) * star (u j) + v i * star (u j - v j)‖
      ≤ ‖(u i - v i) * star (u j)‖ + ‖v i * star (u j - v j)‖ := norm_add_le _ _
    _ = ‖u i - v i‖ * ‖u j‖ + ‖v i‖ * ‖u j - v j‖ := by
      simp only [norm_mul, norm_star]
    _ ≤ norm2 (u - v) * 1 + 1 * norm2 (u - v) := by
      have hui : ‖u i - v i‖ ≤ norm2 (u - v) := norm_coord_le_norm2 (u - v) i
      have huj : ‖u j‖ ≤ 1 := hu_norm ▸ norm_coord_le_norm2 u j
      have hvi : ‖v i‖ ≤ 1 := hv_norm ▸ norm_coord_le_norm2 v i
      have hvj : ‖u j - v j‖ ≤ norm2 (u - v) := norm_coord_le_norm2 (u - v) j
      nlinarith [norm_nonneg (u i - v i), norm_nonneg (u j), norm_nonneg (v i),
        norm_nonneg (u j - v j), norm2_nonneg (u - v)]
    _ = 2 * norm2 (u - v) := by ring
    _ ≤ 2 * (2 * norm2 (z - w) / norm2 w) := by linarith
    _ = 4 * norm2 (z - w) / norm2 w := by ring

/-- Parametric points in the dense open subset M_open of M = Set.range eMap. -/
def mParam (a c : ℂ) (θ : ℝ) : Coordinates 3 :=
  ![1 - c * star a, a + c,
    1 - c * Complex.exp (θ * Complex.I) * star a,
    a + c * Complex.exp (θ * Complex.I)]

lemma mParam_half_normSq (a c : ℂ) :
    Complex.normSq (1 - c * star a) + Complex.normSq (a + c) =
      (1 + Complex.normSq a) * (1 + Complex.normSq c) := by
  simp [Complex.normSq_apply]; ring

lemma mParam_normSq_eq (a c : ℂ) (θ : ℝ) :
    Complex.normSq (mParam a c θ 0) + Complex.normSq (mParam a c θ 1) =
      Complex.normSq (mParam a c θ 2) + Complex.normSq (mParam a c θ 3) := by
  change Complex.normSq (1 - c * star a) + Complex.normSq (a + c) =
    Complex.normSq (1 - c * Complex.exp (θ * Complex.I) * star a) +
      Complex.normSq (a + c * Complex.exp (θ * Complex.I))
  rw [mParam_half_normSq, mParam_half_normSq]
  have hexp : Complex.normSq (c * Complex.exp (θ * Complex.I)) = Complex.normSq c := by
    rw [map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
    ring
  rw [hexp]

lemma mParam_normSqSum (a c : ℂ) (θ : ℝ) :
    normSqSum (mParam a c θ) = 2 * (1 + Complex.normSq a) * (1 + Complex.normSq c) := by
  rw [normSqSum, Fin.sum_univ_four]
  have heq := mParam_normSq_eq a c θ
  have h01 : Complex.normSq (mParam a c θ 0) + Complex.normSq (mParam a c θ 1) =
      (1 + Complex.normSq a) * (1 + Complex.normSq c) := mParam_half_normSq a c
  linarith

lemma mParam_ne_zero (a c : ℂ) (θ : ℝ) : mParam a c θ ≠ 0 := by
  rw [← normSqSum_pos_iff, mParam_normSqSum]
  nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg c]

lemma norm2_mParam_ge (a c : ℂ) (θ : ℝ) : Real.sqrt 2 ≤ norm2 (mParam a c θ) := by
  rw [norm2, mParam_normSqSum]
  apply Real.sqrt_le_sqrt
  nlinarith [Complex.normSq_nonneg a, Complex.normSq_nonneg c]

lemma projection_mParam_mem (a c : ℂ) (θ : ℝ) :
    projection (mParam a c θ) ∈ Set.range eMap :=
  (mem_range_eMap_iff _).mpr ⟨mParam a c θ, mParam_normSq_eq a c θ, mParam_ne_zero a c θ, rfl⟩

lemma continuous_projection_mParam_a (c : ℂ) (θ : ℝ) :
    Continuous (fun a : ℂ => projection (mParam a c θ)) := by
  rw [continuous_pi_iff]
  rintro ⟨i, j⟩
  have hcont_m : ∀ k : Fin 4, Continuous (fun a : ℂ => mParam a c θ k) := by
    intro k
    fin_cases k <;> dsimp [mParam] <;> fun_prop
  have hden : ∀ a : ℂ, ((∑ k : Fin 4, Complex.normSq (mParam a c θ k) : ℝ) : ℂ) ≠ 0 := by
    intro a
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ((normSqSum_pos_iff _).mpr (mParam_ne_zero a c θ)))
  refine Continuous.div ?_ ?_ hden
  · exact (hcont_m i).mul (continuous_star.comp (hcont_m j))
  · refine Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ => ?_)
    exact Complex.continuous_normSq.comp (hcont_m k)

/-- Every point of Set.range eMap can be approximated arbitrarily closely by projection (mParam a c θ). -/
lemma dense_mParam (A : PM3) (hA : A ∈ Set.range eMap) {η : ℝ} (hη : 0 < η) :
    ∃ (a c : ℂ) (θ : ℝ), dist A (projection (mParam a c θ)) < η := by
  obtain ⟨z, hzeq, hz_ne, rfl⟩ := (mem_range_eMap_iff A).mp hA
  let r : ℝ := Complex.normSq (z 0) + Complex.normSq (z 1)
  have hr : 0 < r := by
    have htot : normSqSum z = 2 * r := by
      simp [normSqSum, Fin.sum_univ_four, r, hzeq]; ring
    linarith [(normSqSum_pos_iff z).mpr hz_ne]
  let zt : ℝ → Coordinates 3 := fun t =>
    ![z 0, z 1,
      (Real.cos t : ℂ) * z 2 - (Real.sin t : ℂ) * star (z 3),
      (Real.cos t : ℂ) * z 3 + (Real.sin t : ℂ) * star (z 2)]
  have hzt_norm : ∀ t : ℝ,
      Complex.normSq (zt t 2) + Complex.normSq (zt t 3) = r := by
    intro t
    change Complex.normSq ((Real.cos t : ℂ) * z 2 - (Real.sin t : ℂ) * star (z 3)) +
      Complex.normSq ((Real.cos t : ℂ) * z 3 + (Real.sin t : ℂ) * star (z 2)) = r
    have h1 : Complex.normSq ((Real.cos t : ℂ) * z 2 - (Real.sin t : ℂ) * star (z 3)) +
        Complex.normSq ((Real.cos t : ℂ) * z 3 + (Real.sin t : ℂ) * star (z 2)) =
        (Real.cos t ^ 2 + Real.sin t ^ 2) * (Complex.normSq (z 2) + Complex.normSq (z 3)) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, Real.cos_sq_add_sin_sq, one_mul, ← hzeq]
  have hzt_ne : ∀ t : ℝ, zt t ≠ 0 := by
    intro t
    rw [← normSqSum_pos_iff, normSqSum, Fin.sum_univ_four]
    have h23 := hzt_norm t
    have h01 : Complex.normSq (zt t 0) + Complex.normSq (zt t 1) = r := rfl
    linarith
  have hzt_cont : Continuous (fun t : ℝ => projection (zt t)) := by
    rw [continuous_pi_iff]
    rintro ⟨i, j⟩
    have hc : ∀ k : Fin 4, Continuous (fun t : ℝ => zt t k) := by
      intro k; fin_cases k <;> dsimp [zt] <;> fun_prop
    refine Continuous.div ((hc i).mul (continuous_star.comp (hc j))) ?_ (fun t =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt ((normSqSum_pos_iff _).mpr (hzt_ne t))))
    exact Complex.continuous_ofReal.comp (continuous_finset_sum _ fun k _ =>
      Complex.continuous_normSq.comp (hc k))
  have hzt0 : zt 0 = z := by
    funext i; fin_cases i <;> simp [zt]
  have htend : Filter.Tendsto (fun t : ℝ => projection (zt t)) (𝓝 0) (𝓝 (projection z)) := by
    simpa [hzt0] using hzt_cont.tendsto 0
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp (htend η hη)
  let t₀ : ℝ := min (δ / 2) (Real.pi / 4)
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by positivity)
  have ht₀_lt_pi4 : t₀ ≤ Real.pi / 4 := min_le_right _ _
  -- Check at least one of the 4 points t = k * t₀ / 5 (k = 1, 2, 3, 4) avoids both bad equations
  let pts : Fin 4 → ℝ := fun k => ((k.val : ℝ) + 1) * t₀ / 5
  have hpts_pos : ∀ k : Fin 4, 0 < pts k := fun k => by dsimp [pts]; positivity
  have hpts_lt_pi4 : ∀ k : Fin 4, pts k < Real.pi / 4 := fun k => by
    dsimp [pts]
    have hk : (k.val : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    nlinarith
  have hpts_dist : ∀ k : Fin 4, dist (projection z) (projection (zt (pts k))) < η := by
    intro k
    rw [dist_comm]
    apply hδ_ball
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpts_pos k)]
    dsimp [pts]
    have hk : (k.val : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hle : t₀ ≤ δ / 2 := min_le_left _ _
    nlinarith
  have hpts_inj : Function.Injective pts := by
    intro k₁ k₂ heq
    dsimp [pts] at heq
    have h1 : (k₁.val : ℝ) = (k₂.val : ℝ) := by
      have : ((k₁.val : ℝ) + 1) * t₀ = ((k₂.val : ℝ) + 1) * t₀ := by linarith
      have := mul_right_cancel₀ (ne_of_gt ht₀_pos) this
      linarith
    exact Fin.ext (Nat.cast_injective h1)
  let bad1 (t : ℝ) : Prop := zt t 3 = z 1
  let bad2 (t : ℝ) : Prop := z 0 * zt t 3 - z 1 * zt t 2 = 0
  have hbad1_card : (Finset.univ.filter (fun k : Fin 4 => bad1 (pts k))).card ≤ 2 := by
    -- Half-angle tangent u = tan(t/2) maps bad1 to roots of a nonzero degree <= 2 polynomial
    let q1 : _root_.Polynomial ℂ :=
      _root_.Polynomial.C (z 3 - z 1) +
      _root_.Polynomial.C (2 * star (z 2)) * _root_.Polynomial.X +
      _root_.Polynomial.C (-z 3 - z 1) * _root_.Polynomial.X ^ 2
    have hq1_ne : q1 ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : _root_.Polynomial ℂ => p.coeff 0) h0
      have hc1 := congrArg (fun p : _root_.Polynomial ℂ => p.coeff 1) h0
      have hc2 := congrArg (fun p : _root_.Polynomial ℂ => p.coeff 2) h0
      simp only [q1, _root_.Polynomial.coeff_add, _root_.Polynomial.coeff_C,
        _root_.Polynomial.coeff_C_mul_X, _root_.Polynomial.coeff_C_mul_X_pow,
        _root_.Polynomial.coeff_zero] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      have hz2 : z 2 = 0 := hc1
      have hz3 : z 3 = 0 := by linear_combination (hc0 - hc2) / 2
      have h23 : Complex.normSq (z 2) + Complex.normSq (z 3) = 0 := by simp [hz2, hz3]
      linarith
    have hq1_deg : q1.natDegree ≤ 2 := by
      dsimp only [q1]
      refine le_trans (_root_.Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (_root_.Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (_root_.Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (_root_.Polynomial.natDegree_C_mul_le _ _) (by simp)
    let umap : Fin 4 → ℂ := fun k => (Real.tan (pts k / 2) : ℂ)
    have humap_inj : Function.Injective umap := by
      intro k₁ k₂ heq
      have hreal : Real.tan (pts k₁ / 2) = Real.tan (pts k₂ / 2) := Complex.ofReal_injective heq
      have h1 : pts k₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hpts_pos k₁, Real.pi_pos], by linarith [hpts_lt_pi4 k₁]⟩
      have h2 : pts k₂ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hpts_pos k₂, Real.pi_pos], by linarith [hpts_lt_pi4 k₂]⟩
      have h3 := Real.strictMonoOn_tan.injOn h1 h2 hreal
      exact hpts_inj (by linarith)
    have hroot : ∀ k : Fin 4, bad1 (pts k) → umap k ∈ q1.roots.toFinset := by
      intro k hk
      rw [Multiset.mem_toFinset, _root_.Polynomial.mem_roots hq1_ne, _root_.Polynomial.IsRoot]
      have hcos_pos : 0 < Real.cos (pts k / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hpts_pos k, Real.pi_pos], by linarith [hpts_lt_pi4 k]⟩
      have hcos_ne : Real.cos (pts k / 2) ≠ 0 := ne_of_gt hcos_pos
      let u : ℝ := Real.tan (pts k / 2)
      have hcos_t : Real.cos (pts k) = (1 - u ^ 2) / (1 + u ^ 2) := by
        have h2 : pts k = 2 * (pts k / 2) := by ring
        rw [h2, Real.cos_two_mul]
        dsimp only [u]
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_ne]
        have hsc := Real.sin_sq_add_cos_sq (pts k / 2)
        nlinarith
      have hsin_t : Real.sin (pts k) = 2 * u / (1 + u ^ 2) := by
        have h2 : pts k = 2 * (pts k / 2) := by ring
        rw [h2, Real.sin_two_mul]
        dsimp only [u]
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_ne]
        have hsc : Real.cos (pts k / 2) ^ 2 + Real.sin (pts k / 2) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        rw [hsc]; ring
      have hden_ne : (1 + (u : ℂ) ^ 2) ≠ 0 := by
        have hpos : 0 < 1 + u ^ 2 := by positivity
        exact_mod_cast ne_of_gt hpos
      have hk' : ((Real.cos (pts k) : ℂ) * z 3 + (Real.sin (pts k) : ℂ) * star (z 2)) = z 1 := hk
      rw [hcos_t, hsin_t] at hk'
      simp only [q1, umap, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_C, _root_.Polynomial.eval_X, _root_.Polynomial.eval_pow]
      change (z 3 - z 1) + 2 * star (z 2) * (u : ℂ) + (-z 3 - z 1) * (u : ℂ) ^ 2 = 0
      push_cast at hk'
      field_simp [hden_ne] at hk'
      linear_combination hk'
    have hsub : (Finset.univ.filter (fun k : Fin 4 => bad1 (pts k))).image umap ⊆ q1.roots.toFinset := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hroot k (Finset.mem_filter.mp hk).2
    calc
      (Finset.univ.filter (fun k : Fin 4 => bad1 (pts k))).card
        = ((Finset.univ.filter (fun k : Fin 4 => bad1 (pts k))).image umap).card :=
          (Finset.card_image_of_injective _ humap_inj).symm
      _ ≤ q1.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q1.roots.card := Multiset.toFinset_card_le _
      _ ≤ q1.natDegree := _root_.Polynomial.card_roots' q1
      _ ≤ 2 := hq1_deg
  have hbad2_card : (Finset.univ.filter (fun k : Fin 4 => bad2 (pts k))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    have hb1 : bad2 (pts k₁) := (Finset.mem_filter.mp hk₁).2
    have hb2 : bad2 (pts k₂) := (Finset.mem_filter.mp hk₂).2
    let A2 : ℂ := z 0 * z 3 - z 1 * z 2
    let B2 : ℂ := z 0 * star (z 2) + z 1 * star (z 3)
    have hAB : Complex.normSq A2 + Complex.normSq B2 = r ^ 2 := by
      have h1 : Complex.normSq A2 + Complex.normSq B2 =
          (Complex.normSq (z 0) + Complex.normSq (z 1)) *
            (Complex.normSq (z 2) + Complex.normSq (z 3)) := by
        simp [A2, B2, Complex.normSq_apply]; ring
      rw [h1, ← hzeq]; dsimp only [r]; ring
    have heq1 : (Real.cos (pts k₁) : ℂ) * A2 + (Real.sin (pts k₁) : ℂ) * B2 = 0 := by
      change z 0 * ((Real.cos (pts k₁) : ℂ) * z 3 + (Real.sin (pts k₁) : ℂ) * star (z 2)) -
        z 1 * ((Real.cos (pts k₁) : ℂ) * z 2 - (Real.sin (pts k₁) : ℂ) * star (z 3)) = 0 at hb1
      dsimp only [A2, B2]; linear_combination hb1
    have heq2 : (Real.cos (pts k₂) : ℂ) * A2 + (Real.sin (pts k₂) : ℂ) * B2 = 0 := by
      change z 0 * ((Real.cos (pts k₂) : ℂ) * z 3 + (Real.sin (pts k₂) : ℂ) * star (z 2)) -
        z 1 * ((Real.cos (pts k₂) : ℂ) * z 2 - (Real.sin (pts k₂) : ℂ) * star (z 3)) = 0 at hb2
      dsimp only [A2, B2]; linear_combination hb2
    have hc1 : (Real.cos (pts k₁) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpts_pos k₁, Real.pi_pos], by linarith [hpts_lt_pi4 k₁]⟩))
    have hc2 : (Real.cos (pts k₂) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpts_pos k₂, Real.pi_pos], by linarith [hpts_lt_pi4 k₂]⟩))
    by_cases hB2 : B2 = 0
    · rw [hB2, mul_zero, add_zero] at heq1
      have hA2 : A2 = 0 := (mul_eq_zero.mp heq1).resolve_left hc1
      rw [hA2, hB2] at hAB
      simp at hAB
      nlinarith
    · have ht1 : (Real.tan (pts k₁) : ℂ) = -A2 / B2 := by
        rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
        field_simp [hc1, hB2]
        linear_combination heq1
      have ht2 : (Real.tan (pts k₂) : ℂ) = -A2 / B2 := by
        rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
        field_simp [hc2, hB2]
        linear_combination heq2
      have htan : Real.tan (pts k₁) = Real.tan (pts k₂) := by
        exact_mod_cast ht1.trans ht2.symm
      have h1 : pts k₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hpts_pos k₁, Real.pi_pos], by linarith [hpts_lt_pi4 k₁]⟩
      have h2 : pts k₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hpts_pos k₂, Real.pi_pos], by linarith [hpts_lt_pi4 k₂]⟩
      exact hpts_inj (Real.strictMonoOn_tan.injOn h1 h2 htan)
  have hex_good : ∃ k : Fin 4, ¬ bad1 (pts k) ∧ ¬ bad2 (pts k) := by
    by_contra hall
    push Not at hall
    have hcov : (Finset.univ : Finset (Fin 4)) ⊆
        Finset.univ.filter (fun k : Fin 4 => bad1 (pts k)) ∪
        Finset.univ.filter (fun k : Fin 4 => bad2 (pts k)) := by
      intro k _
      by_cases h1 : bad1 (pts k)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall k h1⟩)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    simp at hcard
    omega
  obtain ⟨k, hk1, hk2⟩ := hex_good
  let z' : Coordinates 3 := zt (pts k)
  let d₀ : ℂ := z' 2 - z' 0
  let d₁ : ℂ := z' 3 - z' 1
  have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr hk1
  let a : ℂ := -star (d₀ / d₁)
  have hden_a : (1 + Complex.normSq a : ℂ) ≠ 0 := by
    have hpos : 0 < 1 + Complex.normSq a := by linarith [Complex.normSq_nonneg a]
    exact_mod_cast ne_of_gt hpos
  let α : ℂ := (z' 0 + z' 1 * star a) / (1 + Complex.normSq a : ℂ)
  let β : ℂ := (-z' 0 * a + z' 1) / (1 + Complex.normSq a : ℂ)
  let β' : ℂ := (-z' 2 * a + z' 3) / (1 + Complex.normSq a : ℂ)
  have hstar_a : star a = -d₀ / d₁ := by
    simp [a, neg_div]
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    apply div_ne_zero _ hden_a
    rw [hstar_a]
    intro h0
    apply hk2
    have h1 : z' 0 * d₁ - z' 1 * d₀ = 0 := by
      field_simp [hd₁_ne] at h0
      linear_combination h0
    dsimp only [d₀, d₁, z', zt, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linear_combination h1
  have hα' : (z' 2 + z' 3 * star a) / (1 + Complex.normSq a : ℂ) = α := by
    dsimp only [α]
    congr 1
    rw [hstar_a]
    field_simp [hd₁_ne]
    dsimp only [d₀, d₁]; ring
  have hnorm_β : Complex.normSq β' = Complex.normSq β := by
    have hde1 : (1 + Complex.normSq a) * (Complex.normSq α + Complex.normSq β) =
        Complex.normSq (z' 0) + Complex.normSq (z' 1) := by
      dsimp only [α, β]
      rw [map_div₀, map_div₀, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal,
        ← add_div]
      have hnum : Complex.normSq (z' 0 + z' 1 * star a) + Complex.normSq (-z' 0 * a + z' 1) =
          (1 + Complex.normSq a) * (Complex.normSq (z' 0) + Complex.normSq (z' 1)) := by
        simp [Complex.normSq_apply]; ring
      rw [hnum]
      have hpos : 0 < 1 + Complex.normSq a := by linarith [Complex.normSq_nonneg a]
      field_simp [ne_of_gt hpos]
    have hde2 : (1 + Complex.normSq a) * (Complex.normSq α + Complex.normSq β') =
        Complex.normSq (z' 2) + Complex.normSq (z' 3) := by
      rw [← hα']
      dsimp only [β']
      rw [map_div₀, map_div₀, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal,
        ← add_div]
      have hnum : Complex.normSq (z' 2 + z' 3 * star a) + Complex.normSq (-z' 2 * a + z' 3) =
          (1 + Complex.normSq a) * (Complex.normSq (z' 2) + Complex.normSq (z' 3)) := by
        simp [Complex.normSq_apply]; ring
      rw [hnum]
      have hpos : 0 < 1 + Complex.normSq a := by linarith [Complex.normSq_nonneg a]
      field_simp [ne_of_gt hpos]
    have h23 := hzt_norm (pts k)
    have h01 : Complex.normSq (z' 0) + Complex.normSq (z' 1) = r := rfl
    have hpos : 0 < 1 + Complex.normSq a := by linarith [Complex.normSq_nonneg a]
    nlinarith
  have hex_θ : ∃ θ : ℝ, β' = Complex.exp (θ * Complex.I) * β := by
    by_cases hβ : β = 0
    · refine ⟨0, ?_⟩
      have hβ' : β' = 0 := by
        rw [hβ, map_zero] at hnorm_β
        exact Complex.normSq_eq_zero.mp hnorm_β
      simp [hβ, hβ']
    · refine ⟨Complex.arg (β' / β), ?_⟩
      have hnorm_div : ‖β' / β‖ = 1 := by
        have hsq : ‖β' / β‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, map_div₀, hnorm_β,
            div_self (ne_of_gt (Complex.normSq_pos.mpr hβ))]
        nlinarith [norm_nonneg (β' / β)]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (β' / β)
      rw [hnorm_div, Complex.ofReal_one, one_mul] at hpolar
      rw [hpolar, div_mul_cancel₀ _ hβ]
  obtain ⟨θ, hθ⟩ := hex_θ
  let c : ℂ := β / α
  have hz'_eq : z' = fun i => α * mParam a c θ i := by
    have haa : (1 : ℂ) + (Complex.normSq a : ℂ) = 1 + a * star a := by
      simp [Complex.star_def, Complex.mul_conj]
    funext i
    fin_cases i
    · change z' 0 = α * (1 - c * star a)
      have hmul : α * (1 - c * star a) = α - β * star a := by
        dsimp only [c]; field_simp [hα_ne]
      rw [hmul]
      dsimp only [α, β]
      field_simp [hden_a]
      rw [haa]; ring
    · change z' 1 = α * (a + c)
      have hmul : α * (a + c) = α * a + β := by
        dsimp only [c]; field_simp [hα_ne]
      rw [hmul]
      dsimp only [α, β]
      field_simp [hden_a]
      rw [haa]; ring
    · change z' 2 = α * (1 - c * Complex.exp (θ * Complex.I) * star a)
      have hmul : α * (1 - c * Complex.exp (θ * Complex.I) * star a) = α - β' * star a := by
        dsimp only [c]; rw [hθ]; field_simp [hα_ne]
      rw [hmul, ← hα']
      dsimp only [β']
      field_simp [hden_a]
      rw [haa]; ring
    · change z' 3 = α * (a + c * Complex.exp (θ * Complex.I))
      have hmul : α * (a + c * Complex.exp (θ * Complex.I)) = α * a + β' := by
        dsimp only [c]; rw [hθ]; field_simp [hα_ne]
      rw [hmul, ← hα']
      dsimp only [β']
      field_simp [hden_a]
      rw [haa]; ring
  have hproj_eq : projection z' = projection (mParam a c θ) :=
    (projection_eq_iff_exists_smul (hzt_ne (pts k)) (mParam_ne_zero a c θ)).mpr ⟨α, hα_ne, hz'_eq⟩
  refine ⟨a, c, θ, ?_⟩
  rw [← hproj_eq]
  exact hpts_dist k

/-- Finite ε/2-net of Set.range eMap inside M_open with pairwise distinct attachment points a_j. -/
lemma exists_distinct_net {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (a c : Fin m → ℂ) (θ : Fin m → ℝ),
      Function.Injective a ∧
      ∀ A ∈ Set.range eMap, ∃ k : Fin m,
        dist A (projection (mParam (a k) (c k) (θ k))) < ε / 2 := by
  have hcont_e : Continuous eMap := by
    letI : ChartedSpace E5 M5 := chartedSpaceM5
    exact isImmersion_eMap.contMDiff.continuous
  have hcomp : IsCompact (Set.range eMap) := isCompact_range hcont_e
  have hcov : Set.range eMap ⊆ ⋃ p : M5, Metric.ball (eMap p) (ε / 6) := by
    rintro _ ⟨p, rfl⟩
    exact Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun p : M5 => Metric.ball (eMap p) (ε / 6))
    (fun _ => Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA : projection (mParam 0 0 0) ∈ Set.range eMap := projection_mParam_mem 0 0 0
    have := ht hA
    simp [hemp] at this
  let m := t.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ht_ne
  let eFin : Fin m ≃ t := (Fintype.equivFinOfCardEq (by simp [m])).symm
  -- Approximate each center eMap (eFin k) by projection (mParam (a₀ k) (c k) (θ k))
  have happrox : ∀ k : Fin m, ∃ acθ : ℂ × ℂ × ℝ,
      dist (eMap (eFin k).1) (projection (mParam acθ.1 acθ.2.1 acθ.2.2)) < ε / 6 := by
    intro k
    obtain ⟨a, c, θ, h⟩ := dense_mParam (eMap (eFin k).1) ⟨(eFin k).1, rfl⟩ (by linarith : 0 < ε / 6)
    exact ⟨(a, c, θ), h⟩
  choose f₀ hf₀ using happrox
  let a₀ : Fin m → ℂ := fun k => (f₀ k).1
  let c : Fin m → ℂ := fun k => (f₀ k).2.1
  let θ : Fin m → ℝ := fun k => (f₀ k).2.2
  -- Perturb a₀ inductively to make a injective while moving each point by < ε / 6
  have hpert : ∀ (n : ℕ) (hle : n ≤ m),
      ∃ a : Fin n → ℂ, Function.Injective a ∧
        ∀ i : Fin n, dist (projection (mParam (a₀ ⟨i.val, by omega⟩) (c ⟨i.val, by omega⟩) (θ ⟨i.val, by omega⟩)))
          (projection (mParam (a i) (c ⟨i.val, by omega⟩) (θ ⟨i.val, by omega⟩))) < ε / 6 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      intro hle
      obtain ⟨a_prev, hinj_prev, hdist_prev⟩ := ih (Nat.le_of_succ_le hle)
      let idx : Fin m := ⟨n, hle⟩
      have hcont := (continuous_projection_mParam_a (c idx) (θ idx)).continuousAt (x := a₀ idx)
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨r, hr_pos, hr_ball⟩ := hcont (ε / 6) (by linarith)
      let used : Finset ℂ := Finset.univ.image a_prev
      have hex_new : ∃ z : ℂ, z ∈ Metric.ball (a₀ idx) r ∧ z ∉ used := by
        have hinf : (Metric.ball (a₀ idx) r).Infinite := by
          have hinj_r : Set.InjOn (fun x : ℝ => a₀ idx + (x : ℂ)) (Set.Ioo 0 r) := by
            intro x _ y _ hxy
            have h1 : (x : ℂ) = (y : ℂ) := add_left_cancel hxy
            exact_mod_cast h1
          exact ((Set.Ioo_infinite hr_pos).image hinj_r).mono (by
            rintro _ ⟨x, hx, rfl⟩
            rw [Metric.mem_ball, dist_eq_norm]
            simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
            exact hx.2)
        exact (hinf.diff used.finite_toSet).nonempty
      obtain ⟨z_new, hz_ball, hz_not⟩ := hex_new
      let a_new : Fin (n + 1) → ℂ := Fin.snoc a_prev z_new
      refine ⟨a_new, ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases (fun _ => rfl) (fun i' hi' => ?_) i
          simp only [a_new, Fin.snoc_castSucc, Fin.snoc_last] at hi'
          exact absurd (hi' ▸ Finset.mem_image_of_mem a_prev (Finset.mem_univ i')) hz_not
        · refine Fin.lastCases (fun hi' => ?_) (fun i' hi' => ?_) i
          · simp only [a_new, Fin.snoc_castSucc, Fin.snoc_last] at hi'
            exact absurd (hi'.symm ▸ Finset.mem_image_of_mem a_prev (Finset.mem_univ j')) hz_not
          · simp only [a_new, Fin.snoc_castSucc] at hi'
            exact congrArg Fin.castSucc (hinj_prev hi')
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [a_new, Fin.snoc_last, Fin.val_last]
          rw [dist_comm]
          exact hr_ball hz_ball
        · simp only [a_new, Fin.snoc_castSucc, Fin.val_castSucc]
          exact hdist_prev i'
  obtain ⟨a, ha_inj, ha_dist⟩ := hpert m le_rfl
  refine ⟨m, hm_pos, a, c, θ, ha_inj, ?_⟩
  intro A hA
  have hmem := ht hA
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨p, hp_mem, hp_ball⟩ := hmem
  let k : Fin m := eFin.symm ⟨p, hp_mem⟩
  have hk_eq : (eFin k).1 = p := by simp [k]
  refine ⟨k, ?_⟩
  have h1 : dist A (eMap (eFin k).1) < ε / 6 := by rw [hk_eq]; exact hp_ball
  have h2 : dist (eMap (eFin k).1) (projection (mParam (a₀ k) (c k) (θ k))) < ε / 6 := hf₀ k
  have h3 : dist (projection (mParam (a₀ k) (c k) (θ k)))
      (projection (mParam (a k) (c k) (θ k))) < ε / 6 := ha_dist k
  calc
    dist A (projection (mParam (a k) (c k) (θ k)))
      ≤ dist A (eMap (eFin k).1) + dist (eMap (eFin k).1) (projection (mParam (a k) (c k) (θ k))) :=
        dist_triangle _ _ _
    _ ≤ dist A (eMap (eFin k).1) +
        (dist (eMap (eFin k).1) (projection (mParam (a₀ k) (c k) (θ k))) +
         dist (projection (mParam (a₀ k) (c k) (θ k))) (projection (mParam (a k) (c k) (θ k)))) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 6 + (ε / 6 + ε / 6) := by linarith
    _ = ε / 2 := by ring

/-- The comb rational curve polynomials F : Fin 4 -> C[s, t] of degree m + 1. -/
def combD (m : ℕ) (a : Fin m → ℂ) : R2 :=
  ∏ j : Fin m, (MvPolynomial.X 1 - MvPolynomial.C (a j) * MvPolynomial.X 0)

def combDj (m : ℕ) (a : Fin m → ℂ) (j : Fin m) : R2 :=
  ∏ i ∈ Finset.univ.erase j, (MvPolynomial.X 1 - MvPolynomial.C (a i) * MvPolynomial.X 0)

def combF (m : ℕ) (a : Fin m → ℂ) (θ : Fin m → ℝ) (δ : ℝ) : Fin 4 → R2
  | 0 => MvPolynomial.X 0 * combD m a +
      MvPolynomial.C (δ : ℂ) * MvPolynomial.X 0 ^ 2 *
        ∑ j : Fin m, MvPolynomial.C (-star (a j)) * combDj m a j
  | 1 => MvPolynomial.X 1 * combD m a +
      MvPolynomial.C (δ : ℂ) * MvPolynomial.X 0 ^ 2 *
        ∑ j : Fin m, combDj m a j
  | 2 => MvPolynomial.X 0 * combD m a +
      MvPolynomial.C (δ : ℂ) * MvPolynomial.X 0 ^ 2 *
        ∑ j : Fin m, MvPolynomial.C (Complex.exp (θ j * Complex.I) * (-star (a j))) * combDj m a j
  | 3 => MvPolynomial.X 1 * combD m a +
      MvPolynomial.C (δ : ℂ) * MvPolynomial.X 0 ^ 2 *
        ∑ j : Fin m, MvPolynomial.C (Complex.exp (θ j * Complex.I)) * combDj m a j

lemma isHomogeneous_linFactor (c : ℂ) :
    (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X 0 : R2).IsHomogeneous 1 := by
  rw [sub_eq_add_neg]
  apply (MvPolynomial.isHomogeneous_X ℂ 1).add
  have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
  simpa using h1.neg

lemma combD_isHomogeneous (m : ℕ) (a : Fin m → ℂ) : (combD m a).IsHomogeneous m := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun j : Fin m => (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (a j) * MvPolynomial.X 0 : R2))
    (fun _ => 1) (fun j _ => isHomogeneous_linFactor (a j))
  simpa [combD] using h

lemma combDj_isHomogeneous {m : ℕ} (hm : 0 < m) (a : Fin m → ℂ) (j : Fin m) :
    (combDj m a j).IsHomogeneous (m - 1) := by
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase j)
    (fun i : Fin m => (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (a i) * MvPolynomial.X 0 : R2))
    (fun _ => 1) (fun i _ => isHomogeneous_linFactor (a i))
  have hcard : (Finset.univ.erase j).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  simpa [combDj, hcard] using h

lemma combF_isHomogeneous {m : ℕ} (hm : 0 < m) (a : Fin m → ℂ) (θ : Fin m → ℝ) (δ : ℝ) (r : Fin 4) :
    (combF m a θ δ r).IsHomogeneous (m + 1) := by
  have hX0 : (MvPolynomial.X (0 : Fin 2) : R2).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 0
  have hX1 : (MvPolynomial.X (1 : Fin 2) : R2).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 1
  have hD := combD_isHomogeneous m a
  have hCδ : (MvPolynomial.C (δ : ℂ) : R2).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  have hX02 : (MvPolynomial.X (0 : Fin 2) ^ 2 : R2).IsHomogeneous 2 := by
    simpa using hX0.pow 2
  have hpref : (MvPolynomial.C (δ : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 2 : R2).IsHomogeneous 2 := by
    simpa using hCδ.mul hX02
  have hsum_deg : 2 + (m - 1) = m + 1 := by omega
  have h1m : 1 + m = m + 1 := by omega
  fin_cases r <;> dsimp [combF]
  · refine (h1m ▸ hX0.mul hD).add (hsum_deg ▸ hpref.mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_))
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (-star (a j))).mul (combDj_isHomogeneous hm a j)
  · refine (h1m ▸ hX1.mul hD).add (hsum_deg ▸ hpref.mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_))
    exact combDj_isHomogeneous hm a j
  · refine (h1m ▸ hX0.mul hD).add (hsum_deg ▸ hpref.mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_))
    have hmul := (MvPolynomial.isHomogeneous_C (Fin 2) (Complex.exp (θ j * Complex.I) * (-star (a j)))).mul
      (combDj_isHomogeneous hm a j)
    simpa [Complex.star_def] using hmul
  · refine (h1m ▸ hX1.mul hD).add (hsum_deg ▸ hpref.mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_))
    have hmul := (MvPolynomial.isHomogeneous_C (Fin 2) (Complex.exp (θ j * Complex.I))).mul
      (combDj_isHomogeneous hm a j)
    simpa only [zero_add] using hmul

lemma combF_eval_one_div {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (δ : ℝ) (t : ℂ)
    (ht : ∀ j : Fin m, t ≠ a j) :
    let Dval := ∏ j : Fin m, (t - a j)
    Dval ≠ 0 ∧
    (fun r : Fin 4 => MvPolynomial.eval ![1, t] (combF m a θ δ r) / Dval) =
      ![1 + ∑ j : Fin m, (δ : ℂ) / (t - a j) * (-star (a j)),
        t + ∑ j : Fin m, (δ : ℂ) / (t - a j),
        1 + ∑ j : Fin m, (δ : ℂ) / (t - a j) * (Complex.exp (θ j * Complex.I) * (-star (a j))),
        t + ∑ j : Fin m, (δ : ℂ) / (t - a j) * Complex.exp (θ j * Complex.I)] := by
  intro Dval
  have hDne : Dval ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht j)
  refine ⟨hDne, ?_⟩
  have hDj : ∀ j : Fin m, MvPolynomial.eval ![1, t] (combDj m a j) / Dval = (t - a j)⁻¹ := by
    intro j
    have h1 : MvPolynomial.eval ![1, t] (combDj m a j) =
        ∏ i ∈ Finset.univ.erase j, (t - a i) := by
      simp [combDj, map_prod]
    have h2 : Dval = (t - a j) * ∏ i ∈ Finset.univ.erase j, (t - a i) :=
      (Finset.mul_prod_erase Finset.univ (fun i => t - a i) (Finset.mem_univ j)).symm
    have hsub : t - a j ≠ 0 := sub_ne_zero.mpr (ht j)
    rw [h1, h2]
    have hprod_ne : (∏ i ∈ Finset.univ.erase j, (t - a i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i)
    field_simp [hsub, hprod_ne]
  have hDval : MvPolynomial.eval ![1, t] (combD m a) = Dval := by
    simp [combD, Dval, map_prod]
  funext r
  fin_cases r <;>
    simp only [combF, map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      hDval, one_pow, mul_one, one_mul, add_div, div_self hDne, mul_div_cancel_right₀ _ hDne,
      Finset.mul_sum, Finset.sum_div]
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hDj j
    have hmul : (δ : ℂ) * (-star (a j) * MvPolynomial.eval ![1, t] (combDj m a j)) / Dval =
        (δ : ℂ) * (-star (a j)) * (MvPolynomial.eval ![1, t] (combDj m a j) / Dval) := by ring
    rw [hmul, hj, div_eq_mul_inv]; ring
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, hDj j, div_eq_mul_inv]
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hDj j
    have hmul : (δ : ℂ) * (Complex.exp (θ j * Complex.I) * (-star (a j)) *
        MvPolynomial.eval ![1, t] (combDj m a j)) / Dval =
        (δ : ℂ) * (Complex.exp (θ j * Complex.I) * (-star (a j))) *
          (MvPolynomial.eval ![1, t] (combDj m a j) / Dval) := by ring
    rw [hmul, hj, div_eq_mul_inv]; ring
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hDj j
    have hmul : (δ : ℂ) * (Complex.exp (θ j * Complex.I) *
        MvPolynomial.eval ![1, t] (combDj m a j)) / Dval =
        (δ : ℂ) * Complex.exp (θ j * Complex.I) *
          (MvPolynomial.eval ![1, t] (combDj m a j) / Dval) := by ring
    rw [hmul, hj, div_eq_mul_inv]; ring

private lemma comb_norm2_of_coords (v : Coordinates 3) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i : Fin 4, ‖v i‖ ≤ B) : norm2 v ≤ 2 * B := by
  rw [norm2, normSqSum, Fin.sum_univ_four]
  have hsq : Complex.normSq (v 0) + Complex.normSq (v 1) +
      Complex.normSq (v 2) + Complex.normSq (v 3) ≤ (2 * B) ^ 2 := by
    have h0 : Complex.normSq (v 0) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hv 0, norm_nonneg (v 0)]
    have h1 : Complex.normSq (v 1) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hv 1, norm_nonneg (v 1)]
    have h2 : Complex.normSq (v 2) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hv 2, norm_nonneg (v 2)]
    have h3 : Complex.normSq (v 3) ≤ B ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hv 3, norm_nonneg (v 3)]
    nlinarith
  calc
    Real.sqrt _ ≤ Real.sqrt ((2 * B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * B := Real.sqrt_sq (by linarith)

private lemma comb_sum_bound {m : ℕ} (a : Fin m → ℂ) {s : ℝ} (hs_pos : 0 < s)
    (t : ℂ) (Sset : Finset (Fin m)) (f : Fin m → ℂ)
    (ht : ∀ j ∈ Sset, s ≤ ‖t - a j‖) (hf : ∀ j ∈ Sset, ‖f j‖ ≤ 1) :
    let W : ℝ := 1 + ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j))
    let δ : ℝ := s ^ 2
    ‖∑ j ∈ Sset, (δ : ℂ) / (t - a j) * (f j * (-star (a j)))‖ ≤ W * s ∧
    ‖∑ j ∈ Sset, (δ : ℂ) / (t - a j) * f j‖ ≤ W * s := by
  intro W δ
  have hδ_pos : 0 < δ := sq_pos_of_pos hs_pos
  have ha_le : ∀ j : Fin m, ‖a j‖ ≤ Real.sqrt (1 + Complex.normSq (a j)) := fun j => by
    rw [← Real.sqrt_sq (norm_nonneg (a j)), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1_le : ∀ j : Fin m, (1 : ℝ) ≤ Real.sqrt (1 + Complex.normSq (a j)) := fun j => by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + Complex.normSq (a j)) := Real.sqrt_le_sqrt (by linarith [Complex.normSq_nonneg (a j)])
  constructor
  · calc
      ‖∑ j ∈ Sset, (δ : ℂ) / (t - a j) * (f j * (-star (a j)))‖
        ≤ ∑ j ∈ Sset, ‖(δ : ℂ) / (t - a j) * (f j * (-star (a j)))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Sset, s * Real.sqrt (1 + Complex.normSq (a j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ_pos, norm_neg, norm_star]
        have hdiv : δ / ‖t - a j‖ ≤ s := by
          rw [div_le_iff₀ (lt_of_lt_of_le hs_pos (ht j hj))]
          dsimp only [δ]; nlinarith [ht j hj]
        have hfa : ‖f j‖ * ‖a j‖ ≤ Real.sqrt (1 + Complex.normSq (a j)) :=
          le_trans (by nlinarith [hf j hj, norm_nonneg (a j)]) (ha_le j)
        exact mul_le_mul hdiv hfa (by positivity) (le_of_lt hs_pos)
      _ ≤ ∑ j : Fin m, s * Real.sqrt (1 + Complex.normSq (a j)) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
      _ = s * ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j)) := by rw [← Finset.mul_sum]
      _ ≤ W * s := by dsimp only [W]; nlinarith [hs_pos]
  · calc
      ‖∑ j ∈ Sset, (δ : ℂ) / (t - a j) * f j‖
        ≤ ∑ j ∈ Sset, ‖(δ : ℂ) / (t - a j) * f j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Sset, s * Real.sqrt (1 + Complex.normSq (a j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
        have hdiv : δ / ‖t - a j‖ ≤ s := by
          rw [div_le_iff₀ (lt_of_lt_of_le hs_pos (ht j hj))]
          dsimp only [δ]; nlinarith [ht j hj]
        exact mul_le_mul hdiv (le_trans (hf j hj) (h1_le j)) (norm_nonneg _) (le_of_lt hs_pos)
      _ ≤ ∑ j : Fin m, s * Real.sqrt (1 + Complex.normSq (a j)) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
      _ = s * ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j)) := by rw [← Finset.mul_sum]
      _ ≤ W * s := by dsimp only [W]; nlinarith [hs_pos]

private lemma comb_case1 {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) {s : ℝ}
    (hs_pos : 0 < s)
    (hs_W1 : 4 * (1 + ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j))) * s ≤ 1 / 2)
    (t : ℂ) (ht : ∀ j : Fin m, s ≤ ‖t - a j‖) :
    let W : ℝ := 1 + ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j))
    let z := fun r : Fin 4 => MvPolynomial.eval ![1, t] (combF m a θ (s ^ 2) r) / ∏ j : Fin m, (t - a j)
    let z₀ := mParam t 0 0
    (z 0 ≠ 0 ∨ z 1 ≠ 0) ∧ dist (projection z) (projection z₀) ≤ 8 * W * s := by
  intro W z z₀
  have hW_ge : 1 ≤ W := by
    dsimp only [W]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin m) _ =>
      Real.sqrt_nonneg (1 + Complex.normSq (a j))]
  have ht_ne : ∀ j : Fin m, t ≠ a j := fun j h => by
    have := ht j; rw [h, sub_self, norm_zero] at this; linarith
  obtain ⟨_, hz_eq⟩ := combF_eval_one_div a θ (s ^ 2) t ht_ne
  have hb1 := comb_sum_bound a hs_pos t Finset.univ (fun _ => 1) (fun j _ => ht j) (fun _ _ => by simp)
  have hb2 := comb_sum_bound a hs_pos t Finset.univ (fun j => Complex.exp (θ j * Complex.I))
    (fun j _ => ht j) (fun j _ => by simp [Complex.norm_exp_ofReal_mul_I])
  have hcoords : ∀ i : Fin 4, ‖(z - z₀) i‖ ≤ W * s := by
    intro i
    fin_cases i
    · change ‖z 0 - z₀ 0‖ ≤ W * s
      have hzi : z 0 = 1 + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * (-star (a j)) := congrFun hz_eq 0
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_zero, zero_mul, sub_zero, add_sub_cancel_left]
      simpa only [one_mul] using hb1.1
    · change ‖z 1 - z₀ 1‖ ≤ W * s
      have hzi : z 1 = t + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) := congrFun hz_eq 1
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, add_zero, add_sub_cancel_left]
      simpa only [mul_one] using hb1.2
    · change ‖z 2 - z₀ 2‖ ≤ W * s
      have hzi : z 2 = 1 + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) *
          (Complex.exp (θ j * Complex.I) * (-star (a j))) := congrFun hz_eq 2
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_sub_cancel_left]
      exact hb2.1
    · change ‖z 3 - z₀ 3‖ ≤ W * s
      have hzi : z 3 = t + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) *
          Complex.exp (θ j * Complex.I) := congrFun hz_eq 3
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_three, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, add_sub_cancel_left]
      exact hb2.2
  have hdiff : norm2 (z - z₀) ≤ 2 * (W * s) :=
    comb_norm2_of_coords (z - z₀) (W * s) (by nlinarith) hcoords
  have hz0_ne : z 0 ≠ 0 := by
    intro h0
    have h1 : ‖(z - z₀) 0‖ = 1 := by simp [h0, z₀, mParam]
    have h2 := hcoords 0
    linarith
  have hz_ne : z ≠ 0 := fun h => hz0_ne (congrFun h 0)
  have hdist : dist (projection z) (projection z₀) ≤ 8 * W * s := by
    have hlip := dist_projection_le hz_ne (mParam_ne_zero t 0 0)
    have hge1 : 1 ≤ norm2 z₀ := le_trans (by
      have h12 : (1 : ℝ) ≤ 2 := by norm_num
      simpa using Real.sqrt_le_sqrt h12) (norm2_mParam_ge t 0 0)
    calc
      dist (projection z) (projection z₀)
        ≤ 4 * norm2 (z - z₀) / norm2 z₀ := hlip
      _ ≤ 4 * (2 * (W * s)) / 1 := by gcongr
      _ = 8 * W * s := by ring
  exact ⟨Or.inl hz0_ne, hdist⟩

private lemma comb_case2 {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) {s d_min : ℝ}
    (hs_pos : 0 < s) (hs_dmin : s ≤ d_min / 3)
    (hd_min_le : ∀ i j : Fin m, i ≠ j → d_min ≤ ‖a i - a j‖)
    (hs_W1 : 4 * (1 + ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j))) * s ≤ 1 / 2)
    (k : Fin m) (t : ℂ) (htk : t ≠ a k) (hlt : ‖t - a k‖ < s) :
    let W : ℝ := 1 + ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j))
    let z := fun r : Fin 4 => MvPolynomial.eval ![1, t] (combF m a θ (s ^ 2) r) / ∏ j : Fin m, (t - a j)
    let c_t : ℂ := ((s ^ 2 : ℝ) : ℂ) / (t - a k)
    let z₀ := mParam (a k) c_t (θ k)
    (z 0 ≠ 0 ∨ z 1 ≠ 0) ∧ dist (projection z) (projection z₀) ≤ 16 * W * s := by
  intro W z c_t z₀
  have hW_ge : 1 ≤ W := by
    dsimp only [W]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin m) _ =>
      Real.sqrt_nonneg (1 + Complex.normSq (a j))]
  have hother : ∀ j ∈ Finset.univ.erase k, s ≤ ‖t - a j‖ := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hsep : d_min ≤ ‖a k - a j‖ := hd_min_le k j hjk.symm
    have htri : ‖a k - a j‖ ≤ ‖t - a k‖ + ‖t - a j‖ := by
      have : a k - a j = (t - a j) - (t - a k) := by ring
      rw [this]
      have := norm_sub_le (t - a j) (t - a k)
      linarith
    linarith
  have ht_ne : ∀ j : Fin m, t ≠ a j := fun j h => by
    by_cases hjk : j = k
    · exact htk (hjk ▸ h)
    · have := hother j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
      rw [h, sub_self, norm_zero] at this; linarith
  obtain ⟨_, hz_eq⟩ := combF_eval_one_div a θ (s ^ 2) t ht_ne
  have hb1 := comb_sum_bound a hs_pos t (Finset.univ.erase k) (fun _ => 1) hother (fun _ _ => by simp)
  have hb2 := comb_sum_bound a hs_pos t (Finset.univ.erase k)
    (fun j => Complex.exp (θ j * Complex.I)) hother
    (fun j _ => by simp [Complex.norm_exp_ofReal_mul_I])
  have hcoords : ∀ i : Fin 4, ‖(z - z₀) i‖ ≤ 2 * W * s := by
    intro i
    fin_cases i
    · change ‖z 0 - z₀ 0‖ ≤ 2 * W * s
      have hzi : z 0 = 1 + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * (-star (a j)) := congrFun hz_eq 0
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hsimpl : (1 + (((s ^ 2 : ℝ) : ℂ) / (t - a k) * -star (a k) +
          ∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * -star (a j))) -
          (1 - c_t * star (a k)) =
          ∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * (1 * -star (a j)) := by
        dsimp only [c_t]; simp only [one_mul]; ring
      rw [hsimpl]
      nlinarith [hb1.1, hW_ge, hs_pos]
    · change ‖z 1 - z₀ 1‖ ≤ 2 * W * s
      have hzi : z 1 = t + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) := congrFun hz_eq 1
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hsimpl : (t + (((s ^ 2 : ℝ) : ℂ) / (t - a k) +
          ∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j))) - (a k + c_t) =
          (t - a k) + ∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * 1 := by
        dsimp only [c_t]; simp only [mul_one]; ring
      rw [hsimpl]
      calc
        ‖(t - a k) + ∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * 1‖
          ≤ ‖t - a k‖ + ‖∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * 1‖ := norm_add_le _ _
        _ ≤ s + W * s := by linarith [hlt, hb1.2]
        _ ≤ 2 * W * s := by nlinarith [hW_ge, hs_pos]
    · change ‖z 2 - z₀ 2‖ ≤ 2 * W * s
      have hzi : z 2 = 1 + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) *
          (Complex.exp (θ j * Complex.I) * (-star (a j))) := congrFun hz_eq 2
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hsimpl : (1 + (((s ^ 2 : ℝ) : ℂ) / (t - a k) * (Complex.exp (θ k * Complex.I) * -star (a k)) +
          ∑ j ∈ Finset.univ.erase k,
            ((s ^ 2 : ℝ) : ℂ) / (t - a j) * (Complex.exp (θ j * Complex.I) * -star (a j)))) -
          (1 - c_t * Complex.exp (θ k * Complex.I) * star (a k)) =
          ∑ j ∈ Finset.univ.erase k,
            ((s ^ 2 : ℝ) : ℂ) / (t - a j) * (Complex.exp (θ j * Complex.I) * -star (a j)) := by
        dsimp only [c_t]; ring
      rw [hsimpl]
      nlinarith [hb2.1, hW_ge, hs_pos]
    · change ‖z 3 - z₀ 3‖ ≤ 2 * W * s
      have hzi : z 3 = t + ∑ j : Fin m, ((s ^ 2 : ℝ) : ℂ) / (t - a j) *
          Complex.exp (θ j * Complex.I) := congrFun hz_eq 3
      rw [hzi]; simp only [z₀, mParam, Matrix.cons_val_three, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hsimpl : (t + (((s ^ 2 : ℝ) : ℂ) / (t - a k) * Complex.exp (θ k * Complex.I) +
          ∑ j ∈ Finset.univ.erase k, ((s ^ 2 : ℝ) : ℂ) / (t - a j) * Complex.exp (θ j * Complex.I))) -
          (a k + c_t * Complex.exp (θ k * Complex.I)) =
          (t - a k) + ∑ j ∈ Finset.univ.erase k,
            ((s ^ 2 : ℝ) : ℂ) / (t - a j) * Complex.exp (θ j * Complex.I) := by
        dsimp only [c_t]; ring
      rw [hsimpl]
      calc
        ‖(t - a k) + ∑ j ∈ Finset.univ.erase k,
            ((s ^ 2 : ℝ) : ℂ) / (t - a j) * Complex.exp (θ j * Complex.I)‖
          ≤ ‖t - a k‖ + ‖∑ j ∈ Finset.univ.erase k,
              ((s ^ 2 : ℝ) : ℂ) / (t - a j) * Complex.exp (θ j * Complex.I)‖ := norm_add_le _ _
        _ ≤ s + W * s := by linarith [hlt, hb2.2]
        _ ≤ 2 * W * s := by nlinarith [hW_ge, hs_pos]
  have hdiff : norm2 (z - z₀) ≤ 4 * W * s := by
    have := comb_norm2_of_coords (z - z₀) (2 * W * s) (by nlinarith) hcoords
    linarith
  have hz01_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0sq : Complex.normSq (z₀ 0) + Complex.normSq (z₀ 1) ≥ 1 := by
      simp only [z₀, mParam, Matrix.cons_val_zero, Matrix.cons_val_one, mParam_half_normSq]
      nlinarith [Complex.normSq_nonneg (a k), Complex.normSq_nonneg c_t]
    have h0le : Complex.normSq (z₀ 0) + Complex.normSq (z₀ 1) ≤ (2 * W * s) ^ 2 + (2 * W * s) ^ 2 := by
      have h0 : ‖z₀ 0‖ ≤ 2 * W * s := by simpa [hboth.1] using hcoords 0
      have h1 : ‖z₀ 1‖ ≤ 2 * W * s := by simpa [hboth.2] using hcoords 1
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (z₀ 0), norm_nonneg (z₀ 1)]
    have hWs_pos : 0 ≤ W * s := by nlinarith [hW_ge, hs_pos]
    have hWs_le : 2 * W * s ≤ 1 / 4 := by linarith [hs_W1]
    nlinarith
  have hz_ne : z ≠ 0 := fun h => hz01_ne.elim (fun h0 => h0 (congrFun h 0)) (fun h1 => h1 (congrFun h 1))
  have hdist : dist (projection z) (projection z₀) ≤ 16 * W * s := by
    have hlip := dist_projection_le hz_ne (mParam_ne_zero (a k) c_t (θ k))
    have hge1 : 1 ≤ norm2 z₀ := le_trans (by
      have h12 : (1 : ℝ) ≤ 2 := by norm_num
      simpa using Real.sqrt_le_sqrt h12) (norm2_mParam_ge (a k) c_t (θ k))
    calc
      dist (projection z) (projection z₀)
        ≤ 4 * norm2 (z - z₀) / norm2 z₀ := hlip
      _ ≤ 4 * (4 * W * s) / 1 := by gcongr
      _ = 16 * W * s := by ring
  exact ⟨hz01_ne, hdist⟩

/-- For every ε > 0, there exists an irreducible projective curve S of Krull dimension 2
whose zero locus is within Hausdorff distance ENNReal.ofReal ε of Set.range eMap. -/
lemma exists_curve_hausdorff_close {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set R4,
      (∀ p ∈ S, ∃ j : ℕ, p.IsHomogeneous j) ∧
      (Ideal.span S).IsPrime ∧
      ringKrullDim (R4 ⧸ Ideal.span S) = 2 ∧
      Metric.hausdorffEDist (zeroLocus S) (Set.range eMap) ≤ ENNReal.ofReal ε := by
  obtain ⟨m, hm_pos, a, c, θ, ha_inj, hnet⟩ := exists_distinct_net hε
  -- Compute separation d_min, max weight W, and min nonzero |c_k|
  let d_min : ℝ :=
    if h : ∃ i j : Fin m, i ≠ j then
      ((Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2)).inf'
        (by obtain ⟨i, j, hij⟩ := h; exact ⟨(i, j), by simp [hij]⟩)
        (fun ij => ‖a ij.1 - a ij.2‖)
    else 1
  have hd_min_pos : 0 < d_min := by
    dsimp only [d_min]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      rintro ⟨i, j⟩ hij
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h0 => hne (ha_inj h0)))
    · norm_num
  have hd_min_le : ∀ i j : Fin m, i ≠ j → d_min ≤ ‖a i - a j‖ := by
    intro i j hij
    dsimp only [d_min]
    rw [dif_pos ⟨i, j, hij⟩]
    exact Finset.inf'_le (f := fun ij : Fin m × Fin m => ‖a ij.1 - a ij.2‖)
      (b := (i, j)) (by simp [hij])
  let W : ℝ := 1 + ∑ j : Fin m, Real.sqrt (1 + Complex.normSq (a j))
  have hW_ge : 1 ≤ W := by
    dsimp only [W]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin m) _ =>
      Real.sqrt_nonneg (1 + Complex.normSq (a j))]
  let c_min : ℝ :=
    if h : ∃ k : Fin m, c k ≠ 0 then
      (Finset.univ.filter (fun k : Fin m => c k ≠ 0)).inf'
        (by obtain ⟨k, hk⟩ := h; exact ⟨k, by simp [hk]⟩)
        (fun k => ‖c k‖)
    else 1
  have hc_min_pos : 0 < c_min := by
    dsimp only [c_min]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro k hk
      exact norm_pos_iff.mpr (Finset.mem_filter.mp hk).2
    · norm_num
  have hc_min_le : ∀ k : Fin m, c k ≠ 0 → c_min ≤ ‖c k‖ := by
    intro k hk
    dsimp only [c_min]
    rw [dif_pos ⟨k, hk⟩]
    exact Finset.inf'_le (fun k : Fin m => ‖c k‖) (by simp [hk])
  -- Choose s = sqrt(δ) > 0 small enough for all bounds simultaneously
  let s : ℝ := min (min (d_min / 3) (c_min / 2)) (min (1 / (8 * W)) (ε / (32 * W)))
  have hs_pos : 0 < s := by
    dsimp only [s]
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))
  have hs_dmin : s ≤ d_min / 3 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hs_cmin : s ≤ c_min / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hs_W1 : 4 * W * s ≤ 1 / 2 := by
    have h1 : s ≤ 1 / (8 * W) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hWpos : 0 < W := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * W by positivity)
    calc
      4 * W * s ≤ 4 * W * (1 / (8 * W)) := this
      _ = 1 / 2 := by field_simp [ne_of_gt hWpos]; ring
  have hs_Wε : 16 * W * s ≤ ε / 2 := by
    have h1 : s ≤ ε / (32 * W) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hWpos : 0 < W := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * W by positivity)
    calc
      16 * W * s ≤ 16 * W * (ε / (32 * W)) := this
      _ = ε / 2 := by field_simp [ne_of_gt hWpos]; ring
  let δ : ℝ := s ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hs_pos
  let F := combF m a θ δ
  have hcase1 := comb_case1 a θ hs_pos hs_W1
  have hcase2 := comb_case2 a θ hs_pos hs_dmin hd_min_le hs_W1
  -- Verify F 0 and F 1 have no common nonzero zero in C^2
  have hFnozero : ∀ s₀ t₀ : ℂ, (s₀, t₀) ≠ (0, 0) →
      MvPolynomial.eval ![s₀, t₀] (F 0) ≠ 0 ∨ MvPolynomial.eval ![s₀, t₀] (F 1) ≠ 0 := by
    intro s₀ t₀ hst
    by_cases hs0 : s₀ = 0
    · subst hs0
      have ht0 : t₀ ≠ 0 := fun h => hst (Prod.ext rfl h)
      right
      have h1 : MvPolynomial.eval ![0, t₀] (F 1) = t₀ ^ (m + 1) := by
        simp [F, combF, combD, map_prod, pow_succ']
      rw [h1]
      exact pow_ne_zero (m + 1) ht0
    · let t := t₀ / s₀
      have hscale : ∀ r : Fin 4, MvPolynomial.eval ![s₀, t₀] (F r) =
          s₀ ^ (m + 1) * MvPolynomial.eval ![1, t] (F r) := by
        intro r
        have hsmul : (![s₀, t₀] : Coordinates 1) = s₀ • ![1, t] := by
          funext i; fin_cases i
          · simp
          · simp [t, mul_div_cancel₀ _ hs0]
        rw [hsmul]
        exact isHomogeneous_eval_smul (combF_isHomogeneous hm_pos a θ δ r) s₀ ![1, t]
      suffices h1 : MvPolynomial.eval ![1, t] (F 0) ≠ 0 ∨ MvPolynomial.eval ![1, t] (F 1) ≠ 0 by
        rw [hscale 0, hscale 1]
        exact h1.imp (mul_ne_zero (pow_ne_zero _ hs0)) (mul_ne_zero (pow_ne_zero _ hs0))
      by_cases hex : ∃ k : Fin m, t = a k
      · obtain ⟨k, htk⟩ := hex
        rw [htk]
        right
        have hD0 : MvPolynomial.eval ![1, a k] (combD m a) = 0 := by
          simp only [combD, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
        have hDj0 : ∀ j : Fin m, j ≠ k → MvPolynomial.eval ![1, a k] (combDj m a j) = 0 := by
          intro j hjk
          simp only [combDj, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (sub_self _)
        have hDjk_ne : MvPolynomial.eval ![1, a k] (combDj m a k) ≠ 0 := by
          simp only [combDj, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          exact Finset.prod_ne_zero_iff.mpr fun i hi =>
            sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hi).1 (ha_inj h.symm)
        have hF1 : MvPolynomial.eval ![1, a k] (F 1) =
            (δ : ℂ) * MvPolynomial.eval ![1, a k] (combDj m a k) := by
          simp only [F, combF, map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_X,
            MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, mul_zero,
            zero_add, one_pow, mul_one]
          rw [Finset.sum_eq_single k (fun j _ hjk => hDj0 j hjk) (fun h => absurd (Finset.mem_univ k) h)]
        rw [hF1]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)) hDjk_ne
      · push Not at hex
        have hDne : (∏ j : Fin m, (t - a j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hex j)
        by_cases hnear : ∃ k : Fin m, ‖t - a k‖ < s
        · obtain ⟨k, hk⟩ := hnear
          have hnz := (hcase2 k t (hex k) hk).1
          exact hnz.imp (fun h => (div_ne_zero_iff.mp h).1) (fun h => (div_ne_zero_iff.mp h).1)
        · push Not at hnear
          have hnz := (hcase1 t hnear).1
          exact hnz.imp (fun h => (div_ne_zero_iff.mp h).1) (fun h => (div_ne_zero_iff.mp h).1)
  -- Obtain the algebraic curve ideal S from Section 3
  obtain ⟨S, hShom, hSprime, hSkrull, hSzero⟩ :=
    curve_ideal_of_hom_param (Nat.succ_pos m) F (combF_isHomogeneous hm_pos a θ δ) hFnozero
  refine ⟨S, hShom, hSprime, hSkrull, ?_⟩
  rw [hSzero]
  apply Metric.hausdorffEDist_le_of_mem_edist
  · -- Direction 1: every point of C is within ε of Set.range eMap
    rintro _ ⟨z, ⟨s₀, t₀, hst, rfl⟩, rfl⟩
    by_cases hs0 : s₀ = 0
    · subst hs0
      have ht0 : t₀ ≠ 0 := fun h => hst (Prod.ext rfl h)
      let w : Coordinates 3 := ![0, 1, 0, 1]
      have hw_mem : projection w ∈ Set.range eMap := by
        apply (mem_range_eMap_iff _).mpr
        refine ⟨w, by simp [w], fun h => by have := congrFun h 1; simp [w] at this, rfl⟩
      have heq : (fun r => MvPolynomial.eval ![0, t₀] (F r)) = fun r => t₀ ^ (m + 1) * w r := by
        funext r; fin_cases r <;> simp [F, combF, combD, w, map_prod, pow_succ']
      have hproj_eq : projection (fun r => MvPolynomial.eval ![0, t₀] (F r)) = projection w :=
        (projection_eq_iff_exists_smul
          (fun h => (hFnozero 0 t₀ hst).elim (fun h0 => h0 (congrFun h 0)) (fun h1 => h1 (congrFun h 1)))
          (fun h => by have := congrFun h 1; simp [w] at this)).mpr
          ⟨t₀ ^ (m + 1), pow_ne_zero _ ht0, heq⟩
      exact ⟨projection w, hw_mem, by rw [hproj_eq, edist_self]; exact zero_le⟩
    · let t := t₀ / s₀
      have hscale : ∀ r : Fin 4, MvPolynomial.eval ![s₀, t₀] (F r) =
          s₀ ^ (m + 1) * MvPolynomial.eval ![1, t] (F r) := by
        intro r
        have hsmul : (![s₀, t₀] : Coordinates 1) = s₀ • ![1, t] := by
          funext i; fin_cases i
          · simp
          · simp [t, mul_div_cancel₀ _ hs0]
        rw [hsmul]
        exact isHomogeneous_eval_smul (combF_isHomogeneous hm_pos a θ δ r) s₀ ![1, t]
      have hne_st : (fun r => MvPolynomial.eval ![s₀, t₀] (F r)) ≠ 0 :=
        fun h => (hFnozero s₀ t₀ hst).elim (fun h0 => h0 (congrFun h 0)) (fun h1 => h1 (congrFun h 1))
      have hne_1t : (fun r => MvPolynomial.eval ![1, t] (F r)) ≠ 0 :=
        fun h => (hFnozero 1 t (by simp)).elim (fun h0 => h0 (congrFun h 0)) (fun h1 => h1 (congrFun h 1))
      have hproj1 : projection (fun r => MvPolynomial.eval ![s₀, t₀] (F r)) =
          projection (fun r => MvPolynomial.eval ![1, t] (F r)) :=
        (projection_eq_iff_exists_smul hne_st hne_1t).mpr ⟨s₀ ^ (m + 1), pow_ne_zero _ hs0, funext hscale⟩
      rw [hproj1]
      by_cases hex : ∃ k : Fin m, t = a k
      · obtain ⟨k, htk⟩ := hex
        rw [htk] at hne_1t ⊢
        let w : Coordinates 3 := ![-star (a k), 1, Complex.exp (θ k * Complex.I) * (-star (a k)),
          Complex.exp (θ k * Complex.I)]
        have hw_ne : w ≠ 0 := fun h => by have := congrFun h 1; simp [w] at this
        have hw_mem : projection w ∈ Set.range eMap := by
          apply (mem_range_eMap_iff _).mpr
          refine ⟨w, ?_, hw_ne, rfl⟩
          have hexp : Complex.normSq (Complex.exp (θ k * Complex.I)) = 1 := by
            rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
          simp [w, hexp]
        have hD0 : MvPolynomial.eval ![1, a k] (combD m a) = 0 := by
          simp only [combD, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
        have hDj0 : ∀ j : Fin m, j ≠ k → MvPolynomial.eval ![1, a k] (combDj m a j) = 0 := by
          intro j hjk
          simp only [combDj, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (sub_self _)
        have hDjk_ne : MvPolynomial.eval ![1, a k] (combDj m a k) ≠ 0 := by
          simp only [combDj, map_prod, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          exact Finset.prod_ne_zero_iff.mpr fun i hi =>
            sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hi).1 (ha_inj h.symm)
        let lam : ℂ := (δ : ℂ) * MvPolynomial.eval ![1, a k] (combDj m a k)
        have hlam_ne : lam ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)) hDjk_ne
        have hfeq : (fun r => MvPolynomial.eval ![1, a k] (F r)) = fun r => lam * w r := by
          funext r
          fin_cases r
          · change MvPolynomial.eval ![1, a k] (F 0) = lam * (-star (a k))
            simp only [F, combF, lam, map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_X,
              MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, mul_zero,
              zero_add, one_pow, mul_one]
            rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hDj0 j hjk])
              (fun h => absurd (Finset.mem_univ k) h)]; ring
          · change MvPolynomial.eval ![1, a k] (F 1) = lam * 1
            simp only [F, combF, lam, map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_X,
              MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, mul_zero,
              zero_add, one_pow, mul_one]
            rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hDj0 j hjk])
              (fun h => absurd (Finset.mem_univ k) h)]
          · change MvPolynomial.eval ![1, a k] (F 2) = lam * (Complex.exp (θ k * Complex.I) * (-star (a k)))
            simp only [F, combF, lam, map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_X,
              MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, mul_zero,
              zero_add, one_pow, mul_one]
            rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hDj0 j hjk])
              (fun h => absurd (Finset.mem_univ k) h)]; ring
          · change MvPolynomial.eval ![1, a k] (F 3) = lam * Complex.exp (θ k * Complex.I)
            simp only [F, combF, lam, map_add, map_mul, map_pow, map_sum, MvPolynomial.eval_X,
              MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, mul_zero,
              zero_add, one_pow, mul_one]
            rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hDj0 j hjk])
              (fun h => absurd (Finset.mem_univ k) h)]; ring
        have hproj_eq : projection (fun r => MvPolynomial.eval ![1, a k] (F r)) = projection w :=
          (projection_eq_iff_exists_smul hne_1t hw_ne).mpr ⟨lam, hlam_ne, hfeq⟩
        exact ⟨projection w, hw_mem, by rw [hproj_eq, edist_self]; exact zero_le⟩
      · push Not at hex
        let Dval := ∏ j : Fin m, (t - a j)
        have hDne : Dval ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hex j)
        let z' : Coordinates 3 := fun r => MvPolynomial.eval ![1, t] (F r) / Dval
        have hz'_ne : z' ≠ 0 := fun h => hne_1t (funext fun r => by
          have := congrFun h r; exact (div_eq_zero_iff.mp this).resolve_right hDne)
        have hproj2 : projection (fun r => MvPolynomial.eval ![1, t] (F r)) = projection z' :=
          (projection_eq_iff_exists_smul hne_1t hz'_ne).mpr ⟨Dval, hDne, funext fun r => by
            simp [z', mul_div_cancel₀ _ hDne]⟩
        rw [hproj2]
        by_cases hnear : ∃ k : Fin m, ‖t - a k‖ < s
        · obtain ⟨k, hk⟩ := hnear
          have h2 := (hcase2 k t (hex k) hk).2
          refine ⟨projection (mParam (a k) ((δ : ℂ) / (t - a k)) (θ k)),
            projection_mParam_mem _ _ _, ?_⟩
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · push Not at hnear
          have h1 := (hcase1 t hnear).2
          refine ⟨projection (mParam t 0 0), projection_mParam_mem _ _ _, ?_⟩
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · -- Direction 2: every point of Set.range eMap is within ε of C
    intro A hA
    obtain ⟨k, hk_dist⟩ := hnet A hA
    by_cases hck : c k = 0
    · -- Pick t = a k + s
      let t : ℂ := a k + (s : ℂ)
      have hfar : ∀ j : Fin m, s ≤ ‖t - a j‖ := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have : t - a j = (s : ℂ) := by dsimp [t]; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
        · have hsep : d_min ≤ ‖a k - a j‖ := hd_min_le k j (Ne.symm hjk)
          have htri : ‖a k - a j‖ ≤ ‖t - a j‖ + ‖t - a k‖ := by
            have : a k - a j = (t - a j) - (t - a k) := by ring
            rw [this]; exact norm_sub_le _ _
          have htk : ‖t - a k‖ = s := by
            have : t - a k = (s : ℂ) := by dsimp [t]; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
          linarith
      have ht_ne : ∀ j : Fin m, t ≠ a j := fun j h => by
        have := hfar j; rw [h, sub_self, norm_zero] at this; linarith
      let Dval := ∏ j : Fin m, (t - a j)
      have hDne : Dval ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht_ne j)
      let z' : Coordinates 3 := fun r => MvPolynomial.eval ![1, t] (F r) / Dval
      have h1 := hcase1 t hfar
      have hz'_ne : z' ≠ 0 := fun h => h1.1.elim (fun h0 => h0 (congrFun h 0)) (fun h0 => h0 (congrFun h 1))
      have hFne : (fun r => MvPolynomial.eval ![1, t] (F r)) ≠ 0 :=
        fun h => hz'_ne (funext fun r => by simp [z', congrFun h r])
      have hproj_eq : projection (fun r => MvPolynomial.eval ![1, t] (F r)) = projection z' :=
        (projection_eq_iff_exists_smul hFne hz'_ne).mpr ⟨Dval, hDne, funext fun r => by
          simp [z', mul_div_cancel₀ _ hDne]⟩
      have hmem_C : projection z' ∈ projection '' {z : Coordinates 3 |
          ∃ s₀ t₀ : ℂ, (s₀, t₀) ≠ (0, 0) ∧ z = fun r => MvPolynomial.eval ![s₀, t₀] (F r)} :=
        ⟨fun r => MvPolynomial.eval ![1, t] (F r), ⟨1, t, by simp, rfl⟩, hproj_eq⟩
      -- Also bound dist (mParam t 0 0) (mParam (a k) 0 (θ k))
      have h0eq : mParam (a k) (c k) (θ k) = mParam (a k) 0 0 := by
        funext i; fin_cases i <;> simp [mParam, hck]
      have hstep : dist (projection (mParam t 0 0)) (projection (mParam (a k) 0 0)) ≤ 8 * s := by
        have hlip := dist_projection_le (mParam_ne_zero t 0 0) (mParam_ne_zero (a k) 0 0)
        have hge1 : 1 ≤ norm2 (mParam (a k) 0 0) := le_trans (by
          have h12 : (1 : ℝ) ≤ 2 := by norm_num
          simpa using Real.sqrt_le_sqrt h12) (norm2_mParam_ge (a k) 0 0)
        have hdiff : norm2 (mParam t 0 0 - mParam (a k) 0 0) ≤ 2 * s := by
          apply comb_norm2_of_coords _ s (le_of_lt hs_pos)
          intro i; fin_cases i <;>
            simp [mParam, t, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, le_of_lt hs_pos]
        calc
          dist _ _ ≤ 4 * norm2 (mParam t 0 0 - mParam (a k) 0 0) / norm2 (mParam (a k) 0 0) := hlip
          _ ≤ 4 * (2 * s) / 1 := by gcongr
          _ = 8 * s := by ring
      refine ⟨projection z', hmem_C, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [h0eq] at hk_dist
      have htri1 := dist_triangle A (projection (mParam (a k) 0 0)) (projection z')
      have htri2 := dist_triangle (projection (mParam (a k) 0 0)) (projection (mParam t 0 0)) (projection z')
      rw [dist_comm (projection (mParam (a k) 0 0)) (projection (mParam t 0 0))] at htri2
      rw [dist_comm (projection (mParam t 0 0)) (projection z')] at htri2
      have h1d : dist (projection z') (projection (mParam t 0 0)) ≤ 8 * W * s := h1.2
      nlinarith [hW_ge, hs_pos, hs_Wε]
    · -- c k ≠ 0: pick t = a k + δ / c k
      let t : ℂ := a k + (δ : ℂ) / c k
      have htk_ne : t ≠ a k := by
        intro h
        have h1 : (δ : ℂ) / c k = 0 := by linear_combination h
        exact div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)) hck h1
      have htk_lt : ‖t - a k‖ < s := by
        have hsub : t - a k = (δ : ℂ) / c k := by dsimp [t]; ring
        rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
        have hcge : c_min ≤ ‖c k‖ := hc_min_le k hck
        have hck_pos : 0 < ‖c k‖ := norm_pos_iff.mpr hck
        rw [div_lt_iff₀ hck_pos]
        dsimp only [δ]
        nlinarith [hs_cmin, hs_pos, hc_min_pos]
      have hother : ∀ j : Fin m, j ≠ k → s ≤ ‖t - a j‖ := by
        intro j hjk
        have hsep : d_min ≤ ‖a k - a j‖ := hd_min_le k j hjk.symm
        have htri : ‖a k - a j‖ ≤ ‖t - a j‖ + ‖t - a k‖ := by
          have : a k - a j = (t - a j) - (t - a k) := by ring
          rw [this]; exact norm_sub_le _ _
        linarith
      have ht_ne : ∀ j : Fin m, t ≠ a j := fun j h => by
        by_cases hjk : j = k
        · exact htk_ne (hjk ▸ h)
        · have := hother j hjk; rw [h, sub_self, norm_zero] at this; linarith
      let Dval := ∏ j : Fin m, (t - a j)
      have hDne : Dval ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht_ne j)
      let z' : Coordinates 3 := fun r => MvPolynomial.eval ![1, t] (F r) / Dval
      have h2 := hcase2 k t htk_ne htk_lt
      have hct_eq : (δ : ℂ) / (t - a k) = c k := by
        have hsub : t - a k = (δ : ℂ) / c k := by dsimp [t]; ring
        rw [hsub, div_div_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos))]
      have hz'_ne : z' ≠ 0 := fun h => h2.1.elim (fun h0 => h0 (congrFun h 0)) (fun h0 => h0 (congrFun h 1))
      have hFne : (fun r => MvPolynomial.eval ![1, t] (F r)) ≠ 0 :=
        fun h => hz'_ne (funext fun r => by simp [z', congrFun h r])
      have hproj_eq : projection (fun r => MvPolynomial.eval ![1, t] (F r)) = projection z' :=
        (projection_eq_iff_exists_smul hFne hz'_ne).mpr ⟨Dval, hDne, funext fun r => by
          simp [z', mul_div_cancel₀ _ hDne]⟩
      have hmem_C : projection z' ∈ projection '' {z : Coordinates 3 |
          ∃ s₀ t₀ : ℂ, (s₀, t₀) ≠ (0, 0) ∧ z = fun r => MvPolynomial.eval ![s₀, t₀] (F r)} :=
        ⟨fun r => MvPolynomial.eval ![1, t] (F r), ⟨1, t, by simp, rfl⟩, hproj_eq⟩
      refine ⟨projection z', hmem_C, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have h2d : dist (projection z') (projection (mParam (a k) (c k) (θ k))) ≤ 16 * W * s := by
        have h2' := h2.2
        change dist (projection z') (projection (mParam (a k) ((δ : ℂ) / (t - a k)) (θ k))) ≤ 16 * W * s at h2'
        rwa [hct_eq] at h2'
      have htri := dist_triangle A (projection (mParam (a k) (c k) (θ k))) (projection z')
      rw [dist_comm (projection (mParam (a k) (c k) (θ k))) (projection z')] at htri
      linarith

end Disproof_mo_177036

end

/-! ### Section 5: Final Disproof Theorem -/

open scoped Manifold ContDiff Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177036.main) := by
  intro hmain
  letI : ChartedSpace Disproof_mo_177036.E5 (ULift Disproof_mo_177036.M5) :=
    Disproof_mo_177036.chartedSpaceULiftM5
  haveI : IsManifold 𝓘(ℝ, Disproof_mo_177036.E5) ∞ (ULift Disproof_mo_177036.M5) :=
    Disproof_mo_177036.isManifoldULiftM5
  haveI : T2Space (ULift Disproof_mo_177036.M5) :=
    ⟨fun x y hxy => by
      obtain ⟨u, v, hu, hv, hxu, hyv, hdisj⟩ :=
        t2_separation (fun h => hxy (Homeomorph.ulift.injective h))
      exact ⟨Homeomorph.ulift ⁻¹' u, Homeomorph.ulift ⁻¹' v,
        hu.preimage Homeomorph.ulift.continuous, hv.preimage Homeomorph.ulift.continuous,
        hxu, hyv, hdisj.preimage _⟩⟩
  haveI : SecondCountableTopology (ULift Disproof_mo_177036.M5) :=
    Homeomorph.ulift.isInducing.secondCountableTopology
  haveI : CompactSpace (ULift Disproof_mo_177036.M5) :=
    ⟨by
      have hcomp : IsCompact (Set.range (Homeomorph.ulift.symm : Disproof_mo_177036.M5 →
          ULift Disproof_mo_177036.M5)) := isCompact_range Homeomorph.ulift.symm.continuous
      simpa [Homeomorph.range_coe] using hcomp⟩
  haveI : Nonempty (ULift Disproof_mo_177036.M5) := by
    let x0 : Disproof_mo_177036.S2 :=
      ⟨(EuclideanSpace.equiv (Fin (2 + 1)) ℝ).symm ![1, 0, 0], by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin (2 + 1)) ℝ).symm ![1, 0, 0]‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          change ∑ i : Fin 3, _ = 1
          rw [Fin.sum_univ_three]; simp
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (2 + 1)) ℝ).symm ![1, 0, 0])]⟩
    let y0 : Disproof_mo_177036.S3 :=
      ⟨(EuclideanSpace.equiv (Fin (3 + 1)) ℝ).symm ![1, 0, 0, 0], by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(EuclideanSpace.equiv (Fin (3 + 1)) ℝ).symm ![1, 0, 0, 0]‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          change ∑ i : Fin 4, _ = 1
          rw [Fin.sum_univ_four]; simp
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (3 + 1)) ℝ).symm ![1, 0, 0, 0])]⟩
    exact ⟨ULift.up (x0, y0)⟩
  have hex : ∀ k : ℕ, ∃ S : Set (OMA.S_mo_177036.Polynomial 3),
      (∀ p ∈ S, ∃ j : ℕ, p.IsHomogeneous j) ∧
      (Ideal.span S).IsPrime ∧
      ringKrullDim ((OMA.S_mo_177036.Polynomial 3) ⧸ Ideal.span S) = 2 ∧
      Metric.hausdorffEDist (OMA.S_mo_177036.zeroLocus S) (Set.range Disproof_mo_177036.eMap) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k => Disproof_mo_177036.exists_curve_hausdorff_close (by positivity)
  choose S hShom hSprime hSkrull hSdist using hex
  have htend : Filter.Tendsto
      (fun k => Metric.hausdorffEDist (OMA.S_mo_177036.zeroLocus (S k))
        (Set.range Disproof_mo_177036.eMapULift))
      Filter.atTop (nhds 0) := by
    rw [Disproof_mo_177036.range_eMapULift]
    have hzero : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)))
        Filter.atTop (nhds (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => zero_le) hSdist
  have hsub : Set.range Disproof_mo_177036.eMapULift ⊆
      OMA.S_mo_177036.projection '' {z : OMA.S_mo_177036.Coordinates 3 | z ≠ 0} := by
    rw [Disproof_mo_177036.range_eMapULift]
    exact Disproof_mo_177036.range_eMap_subset_projection
  have hres := hmain 3 5 (ULift Disproof_mo_177036.M5) Disproof_mo_177036.eMapULift
    Disproof_mo_177036.isImmersion_eMapULift
    hsub
    S hShom (fun k => ⟨hSprime k, hSkrull k⟩) htend
  rw [Disproof_mo_177036.range_eMapULift] at hres
  exact Disproof_mo_177036.not_algebraic_range_eMap hres
