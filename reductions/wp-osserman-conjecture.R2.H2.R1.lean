import OMAReductions.R_wp_osserman_conjecture_R2
import Mathlib

/-
The Chi-Nikolayevsky range (dimension n >= 3, n different from 16), split by parity.

Proved here, in every dimension, directly from the chart formulas:
* smoothness of the chart metric, its inverse and the Christoffel symbols;
* metric compatibility, the first Bianchi identity and the skew symmetries of the curvature;
* a curvature tensor of space-form type with a constant factor is parallel, and it is flat or of
  strict sectional sign;
* orthonormal frames move the Osserman condition to an algebraic curvature tensor on Euclidean
  space with the same Jacobi characteristic polynomial;
* dimension three: the trace of the Jacobi operator gives the Einstein condition, which forces
  constant curvature.

Remaining hypotheses:
* H1: odd n >= 5, a statement about one algebraic curvature tensor on Euclidean space, with no
  manifold in it (Chi 1988: an even-dimensional sphere has no proper tangent subbundle).
* H2: even n >= 4, n different from 16: a non-flat Osserman manifold has parallel curvature.
* H3: even n >= 4, n different from 16: with parallel curvature the sectional sign is strict.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1

open Manifold Bundle
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture

/-- In odd dimension at least five, an algebraic curvature tensor on Euclidean space whose Jacobi
operators have the same characteristic polynomial at all unit vectors has constant curvature. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
    ∃ K : ℝ, ∀ i j k l, R i j k l =
      K * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0))

/-- A non-flat Osserman manifold of even dimension different from 16 has parallel curvature. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    4 ≤ n → Even n → n ≠ 16 → ∀ g : SmoothMetric n M, IsOsserman g → ¬ IsFlat g →
      ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ a l i j k : Fin n,
        covariantCurvature (chartMetric g p) x a l i j k = 0

/-- A non-flat Osserman manifold of even dimension different from 16 with parallel curvature has
sectional curvature of one strict sign. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    4 ≤ n → Even n → n ≠ 16 → ∀ g : SmoothMetric n M, IsOsserman g → ¬ IsFlat g →
      (∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ a l i j k : Fin n,
        covariantCurvature (chartMetric g p) x a l i j k = 0) →
      SectionalSign g (fun s => 0 < s) ∨ SectionalSign g (fun s => s < 0)

section Smooth

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

lemma push_smooth (p : M) (v : Model n) {x : Model n} (hx : x ∈ (chartAt (Model n) p).target) :
    ContMDiffWithinAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y => (TotalSpace.mk' (Model n) ((chartAt (Model n) p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm y v) : TangentBundle (𝓡 n) M))
      (chartAt (Model n) p).target x := by
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (Model n) p).symm (chartAt (Model n) p).target :=
    contMDiffOn_chart_symm
  have ho := (chartAt (Model n) p).open_target
  have hT := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn
  have hsec : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun y : Model n => (TotalSpace.mk' (Model n) y v : TangentBundle (𝓡 n) (Model n))) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h1 := (hT.comp hsec.contMDiffOn (fun y hy => hy)) x hx
  refine h1.congr_of_mem (fun y hy => ?_) hx
  simp only [Function.comp, tangentMapWithin]
  rw [mfderivWithin_of_isOpen ho hy]

lemma chartMetric_smooth (g : SmoothMetric n M) (p : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => chartMetric g p x i j) (chartAt (Model n) p).target := by
  intro x hx
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (Model n) p).symm (chartAt (Model n) p).target :=
    contMDiffOn_chart_symm
  have hg := ContMDiffAt.comp_contMDiffWithinAt x g.contMDiff.contMDiffAt (hs x hx)
  have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model n) (F₂ := Model n) (F₃ := ℝ)
    (E₃ := Bundle.Trivial M ℝ) hg
    (push_smooth p (EuclideanSpace.single i 1) hx) (push_smooth p (EuclideanSpace.single j 1) hx)
  rw [contMDiffWithinAt_totalSpace] at h
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 h.2

lemma chartMetric_symm (g : SmoothMetric n M) (p : M) (x : Model n) (i j : Fin n) :
    chartMetric g p x i j = chartMetric g p x j i := g.symm _ _ _

lemma chartMetric_pos (g : SmoothMetric n M) (p : M) {x : Model n}
    (hx : x ∈ (chartAt (Model n) p).target) (c : Fin n → ℝ) (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * chartMetric g p x i j := by
  have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm x) :=
    (mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv_injective hx
  let D : Model n →L[ℝ] Model n := mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm x
  let B : Model n →L[ℝ] Model n →L[ℝ] ℝ := g.inner ((chartAt (Model n) p).symm x)
  let w : Model n := ∑ i, c i • EuclideanSpace.single i (1 : ℝ)
  have hwi : ∀ i, w i = c i := by
    intro i
    simp [w, Finset.sum_apply, Pi.single_apply]
  have hw : w ≠ 0 := by
    intro h
    apply hc
    funext i
    rw [← hwi i, h]
    rfl
  have hDw : D w ≠ 0 := by
    intro h
    exact hw (hinj (h.trans (map_zero D).symm))
  have hp : 0 < B (D w) (D w) := g.pos _ (D w) hDw
  have e : ∀ i j : Fin n, chartMetric g p x i j =
    B (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)) := fun _ _ => rfl
  have hDe : D w = ∑ i, c i • D (EuclideanSpace.single i 1) := by
    simp only [w, map_sum, map_smul]
  refine lt_of_lt_of_eq hp ?_
  rw [hDe]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Smooth

section Local

variable {n : ℕ} {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}

lemma cd_smooth (hU : IsOpen U) {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun y => coordinateDerivative i f y) U :=
  (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const

lemma cd_diff (hU : IsOpen U) {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Model n}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

lemma cd_congr (hU : IsOpen U) {f h : Model n → ℝ} (he : ∀ y ∈ U, f y = h y) {x : Model n}
    (hx : x ∈ U) (i : Fin n) : coordinateDerivative i f x = coordinateDerivative i h x := by
  unfold coordinateDerivative
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) he)]

lemma cd_comm (hU : IsOpen U) {f : Model n → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Model n}
    (hx : x ∈ U) (i l : Fin n) :
    coordinateDerivative l (fun y => coordinateDerivative i f y) x =
      coordinateDerivative i (fun y => coordinateDerivative l f y) x := by
  have hc := hf.contDiffAt (hU.mem_nhds hx)
  have hs : IsSymmSndFDerivAt ℝ f x := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : Fin n, coordinateDerivative a (fun y => coordinateDerivative b f y) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    unfold coordinateDerivative
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

lemma cd_add {a b : Model n → ℝ} {x : Model n} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (l : Fin n) :
    coordinateDerivative l (fun y => a y + b y) x =
      coordinateDerivative l a x + coordinateDerivative l b x := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => a y + b y) x = _ := (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv
  rw [h']
  simp

lemma cd_sum_mul {a b : Fin n → Model n → ℝ} {x : Model n}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hb : ∀ i, DifferentiableAt ℝ (b i) x) (l : Fin n) :
    coordinateDerivative l (fun y => ∑ i, a i y * b i y) x =
      ∑ i, (a i x * coordinateDerivative l (b i) x + coordinateDerivative l (a i) x * b i x) := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => ∑ i, a i y * b i y) x = _ :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (ha i).hasFDerivAt.mul (hb i).hasFDerivAt)).fderiv
  rw [h', ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

lemma det_smooth {F : Model n → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i j, ContDiffOn ℝ ∞ (fun x => F x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (F x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun s _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hF _ _)

lemma isUnit_of_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * A i j) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hA⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v hv
  have h2 : ∑ i, ∑ j, v i * v j * A i j = ∑ i, v i * (A.mulVec v) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, hA] at h1
  simp at h1

lemma loc_isUnit (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) : IsUnit (G x).det :=
  isUnit_of_pos (h.2.2.2 x hx)

lemma loc_inv_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun y => (G y)⁻¹ a b) U := by
  have hi : ContDiffOn ℝ ∞ (fun y => ((G y).det)⁻¹) U :=
    (det_smooth h.2.1).inv (fun y hy => (loc_isUnit h hy).ne_zero)
  have hadj : ContDiffOn ℝ ∞ (fun y => (G y).adjugate a b) U := by
    simp only [Matrix.adjugate_apply]
    refine det_smooth fun i j => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact h.2.1 i j
  refine (hi.mul hadj).congr (fun y _ => ?_)
  simp [Matrix.inv_def, Matrix.smul_apply]

lemma loc_chr_smooth (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (a i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => christoffel G y a i j) U := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum (fun b _ => (loc_inv_smooth h a b).mul ?_))
  exact ((cd_smooth h.1 (h.2.1 j b) i).add (cd_smooth h.1 (h.2.1 i b) j)).sub
    (cd_smooth h.1 (h.2.1 i j) b)

lemma loc_lower (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (k i j : Fin n) :
    ∑ a, G x a k * christoffel G x a i j = (1 / 2 : ℝ) *
      (coordinateDerivative i (fun y => G y j k) x + coordinateDerivative j (fun y => G y i k) x -
        coordinateDerivative k (fun y => G y i j) x) := by
  let w : Fin n → ℝ := fun b => coordinateDerivative i (fun y => G y j b) x +
    coordinateDerivative j (fun y => G y i b) x - coordinateDerivative b (fun y => G y i j) x
  have h1 : (G x).mulVec ((G x)⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (loc_isUnit h hx), Matrix.one_mulVec]
  have h2 := congrFun h1 k
  have h3 : ∀ a, christoffel G x a i j = (1 / 2 : ℝ) * (G x)⁻¹.mulVec w a := fun a => rfl
  simp only [h3, h.2.2.1 x _ k]
  change _ = (1 / 2 : ℝ) * w k
  rw [← h2]
  change _ = (1 / 2 : ℝ) * ∑ a, G x k a * (G x)⁻¹.mulVec w a
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

lemma loc_chr_symm (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (a i j : Fin n) :
    christoffel G x a i j = christoffel G x a j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [cd_congr h.1 (fun y _ => h.2.2.1 y i j) hx b]
  ring

/-- Metric compatibility. -/
lemma loc_compat (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (i j k : Fin n) :
    coordinateDerivative i (fun y => G y j k) x =
      ∑ a, G x a k * christoffel G x a i j + ∑ a, G x a j * christoffel G x a i k := by
  rw [loc_lower h hx k i j, loc_lower h hx j i k, cd_congr h.1 (fun y _ => h.2.2.1 y k j) hx i]
  ring

lemma loc_snd (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (l i j k : Fin n) :
    coordinateDerivative l (fun y => coordinateDerivative i (fun z => G z j k) y) x =
      ∑ a, (G x a k * coordinateDerivative l (fun y => christoffel G y a i j) x +
        coordinateDerivative l (fun y => G y a k) x * christoffel G x a i j) +
      ∑ a, (G x a j * coordinateDerivative l (fun y => christoffel G y a i k) x +
        coordinateDerivative l (fun y => G y a j) x * christoffel G x a i k) := by
  rw [cd_congr h.1 (fun y hy => loc_compat h hy i j k) hx l]
  have dG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x := fun a b => cd_diff h.1 (h.2.1 a b) hx
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff h.1 (loc_chr_smooth h a b c) hx
  have e := cd_add (a := fun y => ∑ a, G y a k * christoffel G y a i j)
    (b := fun y => ∑ a, G y a j * christoffel G y a i k)
    (DifferentiableAt.fun_sum fun a _ => (dG a k).fun_mul (dC a i j))
    (DifferentiableAt.fun_sum fun a _ => (dG a j).fun_mul (dC a i k)) l
  have e1 := cd_sum_mul (a := fun a y => G y a k) (b := fun a y => christoffel G y a i j)
    (fun a => dG a k) (fun a => dC a i j) l
  have e2 := cd_sum_mul (a := fun a y => G y a j) (b := fun a y => christoffel G y a i k)
    (fun a => dG a j) (fun a => dC a i k) l
  exact e.trans (congrArg₂ (· + ·) e1 e2)

lemma loc_cross (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (l i j k : Fin n) :
    ∑ a, coordinateDerivative l (fun y => G y a k) x * christoffel G x a i j =
      ∑ a, ∑ b, G x a k * (christoffel G x a l b * christoffel G x b i j) +
      ∑ a, ∑ b, G x a b * (christoffel G x a l k * christoffel G x b i j) := by
  simp only [loc_compat h hx, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma loc_cross_symm (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (x : Model n) (l i j k : Fin n) :
    ∑ a, ∑ b, G x a b * (christoffel G x a l k * christoffel G x b i j) =
      ∑ a, ∑ b, G x a b * (christoffel G x a i j * christoffel G x b l k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.2.2.1 x b a]
  ring

lemma lower_curv (x : Model n) (l i j k : Fin n) :
    ∑ a, G x a k * curvature G x a l i j =
      ∑ a, G x a k * coordinateDerivative l (fun y => christoffel G y a i j) x -
      ∑ a, G x a k * coordinateDerivative i (fun y => christoffel G y a l j) x +
      (∑ a, ∑ b, G x a k * (christoffel G x a l b * christoffel G x b i j) -
       ∑ a, ∑ b, G x a k * (christoffel G x a i b * christoffel G x b l j)) := by
  simp only [curvature, ← Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- The lowered curvature is skew in its last pair. -/
lemma loc_skew (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (l i j k : Fin n) :
    ∑ a, G x a k * curvature G x a l i j + ∑ a, G x a j * curvature G x a l i k = 0 := by
  have e := cd_comm h.1 (h.2.1 j k) hx i l
  rw [loc_snd h hx l i j k, loc_snd h hx i l j k] at e
  simp only [Finset.sum_add_distrib] at e
  rw [loc_cross h hx l i j k, loc_cross h hx l i k j, loc_cross h hx i l j k, loc_cross h hx i l k j] at e
  have s1 := loc_cross_symm h x l i j k
  have s2 := loc_cross_symm h x l i k j
  rw [lower_curv, lower_curv]
  linarith

lemma curv_anti (x : Model n) (a i j k : Fin n) :
    curvature G x a i j k = - curvature G x a j i k := by
  unfold curvature
  simp only [Finset.sum_sub_distrib]
  ring

lemma loc_bianchi (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} (hx : x ∈ U) (a i j k : Fin n) :
    curvature G x a i j k + curvature G x a j k i + curvature G x a k i j = 0 := by
  unfold curvature
  simp only [Finset.sum_sub_distrib]
  rw [cd_congr h.1 (fun y hy => loc_chr_symm h hy a k i) hx j,
    cd_congr h.1 (fun y hy => loc_chr_symm h hy a j i) hx k,
    cd_congr h.1 (fun y hy => loc_chr_symm h hy a k j) hx i]
  simp only [loc_chr_symm h hx _ k i, loc_chr_symm h hx _ j i, loc_chr_symm h hx _ k j]
  ring

lemma loc_trace {x : Model n} {K : ℝ} (hK : (∀ a i j k : Fin n, curvature G x a i j k =
      K * ((if a = i then 1 else 0) * G x j k - (if a = j then 1 else 0) * G x i k)))
    (u : Model n) (hu : (∑ i, ∑ j, u i * u j * G x i j) = 1) :
    (jacobi G x u).trace = K * (n - 1) := by
  have h1 : ∀ a, jacobi G x u a a = K * 1 - K * ∑ k, u a * u k * G x a k := by
    intro a
    rw [← hu]
    simp only [jacobi, hK a, Finset.mul_sum, if_true]
    have : ∀ j k : Fin n, u j * u k * (K * (1 * G x j k - (if a = j then 1 else 0) * G x a k)) =
        K * (u j * u k * G x j k) - (if a = j then K * (u j * u k * G x a k) else 0) := by
      intro j k
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp
  simp only [Matrix.trace, Matrix.diag, h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hu]
  simp
  ring

lemma exists_unit {A : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * A i j) :
    ∃ u : Model n, (∑ i, ∑ j, u i * u j * A i j) = 1 := by
  let c : Fin n → ℝ := fun _ => 1
  have hc : c ≠ 0 := fun h0 => one_ne_zero (congrFun h0 ⟨0, hn⟩)
  have h0 := h c hc
  set q := ∑ i, ∑ j, c i * c j * A i j with hq
  refine ⟨WithLp.toLp 2 (fun i => (Real.sqrt q)⁻¹ * c i), ?_⟩
  have : ∀ i j, (Real.sqrt q)⁻¹ * c i * ((Real.sqrt q)⁻¹ * c j) * A i j =
      ((Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹) * (c i * c j * A i j) := fun i j => by ring
  simp only [this, ← Finset.mul_sum]
  rw [← hq, ← mul_inv, Real.mul_self_sqrt h0.le]
  exact inv_mul_cancel₀ h0.ne'

/-- Curvature of space-form type with a constant factor is parallel. -/
lemma loc_parallel (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {K : ℝ} (hK : ∀ x ∈ U, (∀ a i j k : Fin n, curvature G x a i j k =
      K * ((if a = i then 1 else 0) * G x j k - (if a = j then 1 else 0) * G x i k)))
    {x : Model n} (hx : x ∈ U) (a l i j k : Fin n) : covariantCurvature G x a l i j k = 0 := by
  have dG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x := fun a b => cd_diff h.1 (h.2.1 a b) hx
  have hd : ∀ α β : ℝ, coordinateDerivative l (fun y => K * (α * G y j k - β * G y i k)) x =
      K * (α * coordinateDerivative l (fun y => G y j k) x -
        β * coordinateDerivative l (fun y => G y i k) x) := by
    intro α β
    have h' : fderiv ℝ (fun y => K * (α * G y j k - β * G y i k)) x = _ :=
      ((((dG j k).hasFDerivAt.const_mul α).sub ((dG i k).hasFDerivAt.const_mul β)).const_mul
        K).fderiv
    unfold coordinateDerivative
    rw [h']
    simp
  have t1 : ∑ b, christoffel G x a l b * curvature G x b i j k =
      K * (christoffel G x a l i * G x j k - christoffel G x a l j * G x i k) := by
    have : ∀ b, christoffel G x a l b * curvature G x b i j k =
        (if b = i then K * (christoffel G x a l b * G x j k) else 0) -
        (if b = j then K * (christoffel G x a l b * G x i k) else 0) := by
      intro b
      rw [hK x hx]
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have t2 : ∑ b, christoffel G x b l i * curvature G x a b j k =
      K * (christoffel G x a l i * G x j k -
        (if a = j then 1 else 0) * ∑ b, G x b k * christoffel G x b l i) := by
    have : ∀ b, christoffel G x b l i * curvature G x a b j k =
        (if a = b then K * (christoffel G x b l i * G x j k) else 0) -
        K * ((if a = j then 1 else 0) * (G x b k * christoffel G x b l i)) := by
      intro b
      rw [hK x hx]
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum]
    ring
  have t3 : ∑ b, christoffel G x b l j * curvature G x a i b k =
      K * ((if a = i then 1 else 0) * ∑ b, G x b k * christoffel G x b l j -
        christoffel G x a l j * G x i k) := by
    have : ∀ b, christoffel G x b l j * curvature G x a i b k =
        K * ((if a = i then 1 else 0) * (G x b k * christoffel G x b l j)) -
        (if a = b then K * (christoffel G x b l j * G x i k) else 0) := by
      intro b
      rw [hK x hx]
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum]
    ring
  have t4 : ∑ b, christoffel G x b l k * curvature G x a i j b =
      K * ((if a = i then 1 else 0) * ∑ b, G x b j * christoffel G x b l k -
        (if a = j then 1 else 0) * ∑ b, G x b i * christoffel G x b l k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hK x hx, h.2.2.1 x j b, h.2.2.1 x i b]
    ring
  unfold covariantCurvature
  rw [cd_congr h.1 (fun y hy => hK y hy a i j k) hx l, hd, loc_compat h hx l j k, loc_compat h hx l i k]
  simp only [Finset.sum_sub_distrib]
  rw [t1, t2, t3, t4]
  ring

lemma bil_comb {bil : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hb : ∀ A u v, bil A u v = ∑ i, ∑ j, u i * v j * A i j)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i) (u v : Fin n → ℝ)
    (α β : ℝ) : bil A (fun i => α * v i - β * u i) (fun i => α * v i - β * u i) =
      α * α * bil A v v - 2 * (α * β) * bil A u v + β * β * bil A u u := by
  have hs : bil A v u = bil A u v := by
    simp only [hb]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA j i]; ring
  have h2 : 2 * (α * β) * bil A u v = α * β * bil A u v + α * β * bil A v u := by rw [hs]; ring
  rw [h2]
  simp only [hb]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The strict Cauchy-Schwarz inequality for a positive matrix. -/
lemma gram_pos {bil : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hb : ∀ A u v, bil A u v = ∑ i, ∑ j, u i * v j * A i j)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * A i j) {u v : Model n}
    (huv : LinearIndependent ℝ (![u, v] : Fin 2 → Model n)) :
    0 < bil A u.ofLp u.ofLp * bil A v.ofLp v.ofLp - bil A u.ofLp v.ofLp * bil A u.ofLp v.ofLp := by
  rw [LinearIndependent.pair_iff] at huv
  have hu : u.ofLp ≠ 0 := by
    intro h0
    have h1 := huv 1 0 (by
      ext i
      have := congrFun h0 i
      simpa using this)
    exact one_ne_zero h1.1
  have h1 : 0 < bil A u.ofLp u.ofLp := by rw [hb]; exact h _ hu
  have hw : (fun i => bil A u.ofLp u.ofLp * v i - bil A u.ofLp v.ofLp * u i) ≠ 0 := by
    intro h0
    have h2 := huv (-bil A u.ofLp v.ofLp) (bil A u.ofLp u.ofLp) (by
      ext i
      have := congrFun h0 i
      simp only [Pi.zero_apply] at this
      simp
      linarith)
    exact h1.ne' h2.2
  have h3 : 0 < bil A (fun i => bil A u.ofLp u.ofLp * v i - bil A u.ofLp v.ofLp * u i)
      (fun i => bil A u.ofLp u.ofLp * v i - bil A u.ofLp v.ofLp * u i) := by
    rw [hb]
    exact h _ hw
  rw [bil_comb hb hA] at h3
  refine pos_of_mul_pos_right (a := bil A u.ofLp u.ofLp) ?_ h1.le
  linarith

lemma pull (K : ℝ) (f : Fin n → ℝ) (q : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, K * (f i * q j k) = K * ((∑ i, f i) * ∑ j, ∑ k, q j k) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

lemma loc_sect {bil : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hb : ∀ A u v, bil A u v = ∑ i, ∑ j, u i * v j * A i j)
    (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) {x : Model n} {K : ℝ} (hK : (∀ a i j k : Fin n, curvature G x a i j k =
      K * ((if a = i then 1 else 0) * G x j k - (if a = j then 1 else 0) * G x i k))) (u v : Model n) :
    sectionalNumerator G x u v =
      K * (bil (G x) u.ofLp u.ofLp * bil (G x) v.ofLp v.ofLp - bil (G x) u.ofLp v.ofLp * bil (G x) u.ofLp v.ofLp) := by
  have e1 : ∀ i j k, ∑ a, ∑ b, u i * v j * v k * u b * G x a b * curvature G x a i j k =
      K * ((u i * ∑ b, u b * G x i b) * (v j * v k * G x j k)) -
      K * ((v j * ∑ b, u b * G x j b) * (u i * v k * G x i k)) := by
    intro i j k
    rw [Finset.sum_comm]
    have : ∀ b a, u i * v j * v k * u b * G x a b * curvature G x a i j k =
        (if a = i then K * (u i * (u b * G x a b)) * (v j * v k * G x j k) else 0) -
        (if a = j then K * (v j * (u b * G x a b)) * (u i * v k * G x i k) else 0) := by
      intro b a
      rw [hK a]
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∀ w : Model n, ∑ i, (w i * ∑ b, u b * G x i b) = bil (G x) u.ofLp w.ofLp := by
    intro w
    simp only [hb]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.2.2.1 x j i]; ring
  have e3 : ∑ i, ∑ j, ∑ k, K * ((u i * ∑ b, u b * G x i b) * (v j * v k * G x j k)) =
      K * (bil (G x) u.ofLp u.ofLp * bil (G x) v.ofLp v.ofLp) := by
    refine (pull K (fun i => u i * ∑ b, u b * G x i b) (fun j k => v j * v k * G x j k)).trans ?_
    rw [← e2 u, hb (G x) v.ofLp v.ofLp]
  have e4 : ∑ i, ∑ j, ∑ k, K * ((v j * ∑ b, u b * G x j b) * (u i * v k * G x i k)) =
      K * (bil (G x) u.ofLp v.ofLp * bil (G x) u.ofLp v.ofLp) := by
    rw [Finset.sum_comm]
    refine (pull K (fun j => v j * ∑ b, u b * G x j b) (fun i k => u i * v k * G x i k)).trans ?_
    change K * ((∑ j, v j * ∑ b, u b * G x j b) * _) = _
    rw [e2 v, hb (G x) u.ofLp v.ofLp]
  unfold sectionalNumerator
  simp only [e1, Finset.sum_sub_distrib]
  rw [e3, e4]
  ring

end Local

section Algebra

variable {n : ℕ}

/-- An orthonormal frame for a symmetric positive matrix. -/
lemma exists_frame {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * A i j) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * A * E = 1 := by
  open scoped MatrixOrder in
  have hH : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hA j i]
  have hP : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hH (fun c hc => by
    refine lt_of_lt_of_eq (h c hc) ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  obtain ⟨X, hX, -, hXA⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hP.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hP.posSemidef.nonneg)
  have hXt : X.transpose = X := by
    have := hX.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hdet : IsUnit X.det := by
    have h1 : IsUnit A.det := isUnit_of_pos h
    have h2 : X * X = A := by simpa using hXA
    rw [← h2, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  refine ⟨X⁻¹, ?_⟩
  have h2 : X * X = A := by simpa using hXA
  rw [Matrix.transpose_nonsing_inv, hXt, ← h2, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]

lemma sum_rot (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ j, ∑ k, ∑ i, f i j k = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
    (s' := fun _ => Finset.univ) (by simp)]
  have : ∀ k, ∑ j, ∑ i, f i j k = ∑ i, ∑ j, f i j k := fun k => Finset.sum_comm
  simp only [this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma T4_skew1 {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    (E : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hX : ∀ i j k l, X i j k l = -X j i k l) (p q r s : Fin n) :
    T4 E X p q r s = -T4 E X q p r s := by
  simp only [hT]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hX j i]
  ring

lemma T4_skew2 {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    (E : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hX : ∀ i j k l, X i j k l = -X i j l k) (p q r s : Fin n) :
    T4 E X p q r s = -T4 E X p q s r := by
  simp only [hT]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hX i j b k]
  ring

lemma T4_bianchi {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    (E : Matrix (Fin n) (Fin n) ℝ) {X : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hX : ∀ i j k l, X i j k l + X j k i l + X k i j l = 0) (p q r s : Fin n) :
    T4 E X p q r s + T4 E X q r p s + T4 E X r p q s = 0 := by
  have h1 : T4 E X q r p s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X j k i b := by
    refine Eq.trans ?_ (sum_rot (fun i j k => ∑ b, E i p * E j q * E k r * E b s * X j k i b))
    rw [hT]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : T4 E X r p q s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X k i j b := by
    refine Eq.trans ?_ (sum_rot (fun k i j => ∑ b, E i p * E j q * E k r * E b s * X k i j b)).symm
    rw [hT]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, h2]
  simp only [hT]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
  linear_combination (E i p * E j q * E k r * E b s) * hX i j k b

lemma T4_nest {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    (E : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → Fin n → Fin n → Fin n → ℝ)
    (p q r s : Fin n) : T4 E X p q r s =
      ∑ i, E i p * ∑ j, E j q * ∑ k, E k r * ∑ b, E b s * X i j k b := by
  simp only [hT]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma contract_inj {E F : Matrix (Fin n) (Fin n) ℝ} (hEF : E * F = 1) {f : Fin n → ℝ}
    (h : ∀ p, ∑ i, E i p * f i = 0) (i : Fin n) : f i = 0 := by
  have h1 : Matrix.vecMul f E = 0 := by
    funext p
    rw [Pi.zero_apply, ← h p]
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : Matrix.vecMul (Matrix.vecMul f E) F = f := by
    rw [Matrix.vecMul_vecMul, hEF, Matrix.vecMul_one]
  rw [h1, Matrix.zero_vecMul] at h2
  exact (congrFun h2 i).symm

lemma T4_inj {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    {E F : Matrix (Fin n) (Fin n) ℝ} (hEF : E * F = 1)
    {X : Fin n → Fin n → Fin n → Fin n → ℝ} (h : ∀ p q r s, T4 E X p q r s = 0)
    (i j k b : Fin n) : X i j k b = 0 := by
  refine contract_inj hEF (f := fun b => X i j k b) (fun s => ?_) b
  refine contract_inj hEF (f := fun k => ∑ b, E b s * X i j k b) (fun r => ?_) k
  refine contract_inj hEF (f := fun j => ∑ k, E k r * ∑ b, E b s * X i j k b) (fun q => ?_) j
  refine contract_inj hEF
    (f := fun i => ∑ j, E j q * ∑ k, E k r * ∑ b, E b s * X i j k b) (fun p => ?_) i
  rw [← T4_nest hT]
  exact h p q r s

lemma sum_prod1 (f h : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ b, f i b * h j k = (∑ i, ∑ b, f i b) * ∑ j, ∑ k, h j k := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul_sum]

lemma T4_form {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    {A E : Matrix (Fin n) (Fin n) ℝ} (hE : E.transpose * A * E = 1) (K : ℝ)
    (p q r s : Fin n) :
    T4 E (fun i j k b => K * (A i b * A j k - A j b * A i k)) p q r s =
      K * ((if p = s then 1 else 0) * (if q = r then 1 else 0) -
        (if q = s then 1 else 0) * (if p = r then 1 else 0)) := by
  have o : ∀ p s, ∑ i, ∑ b, E i p * A i b * E b s = if p = s then 1 else 0 := by
    intro p s
    have := congrFun (congrFun hE p) s
    rw [Matrix.one_apply] at this
    rw [← this]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← o p s, ← o q r, ← o q s, ← o p r, ← sum_prod1, ← sum_prod1]
  rw [Finset.sum_comm (f := fun i j => ∑ k, ∑ b, E i q * A i b * E b s * (E j p * A j k * E k r))]
  simp only [hT]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma sum_out (f : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ q, ∑ i, ∑ j, ∑ k, ∑ b, f q i j k b = ∑ i, ∑ j, ∑ k, ∑ b, ∑ q, f q i j k b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

lemma sum_out3 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ q, ∑ i, ∑ j, ∑ k, f q i j k = ∑ i, ∑ j, ∑ k, ∑ q, f q i j k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The Jacobi operator in a frame is conjugate to the Jacobi operator in coordinates. -/
lemma jacobi_frame {T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b)
    {A E : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (C : Fin n → Fin n → Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    (Matrix.of fun s p => ∑ q, ∑ r, w q * w r *
      T4 E (fun i j k b => ∑ a, A a b * C a i j k) p q r s) =
    E.transpose * A * (Matrix.of fun a i => ∑ j, ∑ k, E.mulVec w j * E.mulVec w k * C a i j k)
      * E := by
  ext s p
  have e1 : ∀ X : Fin n → Fin n → Fin n → Fin n → ℝ, ∑ q, ∑ r, w q * w r * T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E.mulVec w j * E.mulVec w k * E b s * X i j k b := by
    intro X
    simp only [hT, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun q _ => sum_out _).trans ((sum_out _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    have : E i p * E.mulVec w j * E.mulVec w k * E b s * X i j k b =
        (E i p * E b s * X i j k b) * (E.mulVec w j * E.mulVec w k) := by ring
    rw [this]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [Matrix.of_apply, e1]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  generalize E.mulVec w = v
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : ∀ a, (∑ b, E b s * A b a) * (∑ j, ∑ k, v j * v k * C a i j k) =
      ∑ j, ∑ k, ∑ b, E b s * A b a * (v j * v k * C a i j k) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  have e3 : (∑ a, (∑ b, E b s * A b a) * (∑ j, ∑ k, v j * v k * C a i j k)) * E i p =
      ∑ a, ∑ j, ∑ k, ∑ b, E b s * A b a * (v j * v k * C a i j k) * E i p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [e2 a]
    simp only [Finset.sum_mul]
  rw [e3, sum_out3]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hA b a]
  ring

lemma frame_unit {A E : Matrix (Fin n) (Fin n) ℝ} (hE : E.transpose * A * E = 1)
    (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1) :
    ∑ i, ∑ j, E.mulVec w i * E.mulVec w j * A i j = 1 := by
  have h1 : ∑ i, ∑ j, E.mulVec w i * E.mulVec w j * A i j =
      dotProduct (E.mulVec w) (A.mulVec (E.mulVec w)) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show A.mulVec (E.mulVec w) i = ∑ j, A i j * E.mulVec w j from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : dotProduct (E.mulVec w) (A.mulVec (E.mulVec w)) =
      dotProduct w ((E.transpose * A * E).mulVec w) := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h2, hE, Matrix.one_mulVec]
  exact hw

/-- Pair symmetry of an algebraic curvature tensor. -/
lemma pair_symm {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin n) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

/-- Dimension three: the constant trace of the Jacobi operator forces constant curvature. -/
theorem dim_three (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (P : Polynomial ℝ)
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin 3 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) :
    ∃ K : ℝ, ∀ i j k l, R i j k l =
      K * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) := by
  have ps := pair_symm h1 h2 h3
  have z1 : ∀ i k l, R i i k l = 0 := fun i k l => by linarith [h1 i i k l]
  have z2 : ∀ i j k, R i j k k = 0 := fun i j k => by linarith [h2 i j k k]
  have tr : ∀ u : Fin 3 → ℝ, ∑ i, u i * u i = 1 →
      ∑ i, ∑ j, ∑ k, u j * u k * R i j k i = -P.coeff 2 := by
    intro u hu
    have ht := Matrix.trace_eq_neg_charpoly_coeff
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l)
    rw [hP u hu] at ht
    simpa [Matrix.trace] using ht
  have a10 : ∀ k l, R 1 0 k l = -R 0 1 k l := fun k l => h1 1 0 k l
  have a20 : ∀ k l, R 2 0 k l = -R 0 2 k l := fun k l => h1 2 0 k l
  have a21 : ∀ k l, R 2 1 k l = -R 1 2 k l := fun k l => h1 2 1 k l
  have b10 : ∀ k l, R k l 1 0 = -R k l 0 1 := fun k l => h2 k l 1 0
  have b20 : ∀ k l, R k l 2 0 = -R k l 0 2 := fun k l => h2 k l 2 0
  have b21 : ∀ k l, R k l 2 1 = -R k l 1 2 := fun k l => h2 k l 2 1
  have t0 := tr ![1, 0, 0] (by simp [Fin.sum_univ_three])
  have t1 := tr ![0, 1, 0] (by simp [Fin.sum_univ_three])
  have t2 := tr ![0, 0, 1] (by simp [Fin.sum_univ_three])
  have t01 := tr ![3/5, 4/5, 0] (by simp [Fin.sum_univ_three]; norm_num)
  have t02 := tr ![3/5, 0, 4/5] (by simp [Fin.sum_univ_three]; norm_num)
  have t12 := tr ![0, 3/5, 4/5] (by simp [Fin.sum_univ_three]; norm_num)
  simp [Fin.sum_univ_three, z1, z2, a10, a20, a21, b10, b20, b21] at t0 t1 t2 t01 t02 t12
  have p1 := ps 0 2 0 1
  have p2 := ps 1 2 0 1
  have p3 := ps 1 2 0 2
  set c := P.coeff 2 with hc
  have c1 : R 0 1 0 1 = c / 2 := by linarith
  have c2 : R 0 2 0 2 = c / 2 := by linarith
  have c3 : R 1 2 1 2 = c / 2 := by linarith
  have c4 : R 0 1 0 2 = 0 := by linarith
  have c5 : R 0 1 1 2 = 0 := by linarith
  have c6 : R 0 2 1 2 = 0 := by linarith
  have c7 : R 0 2 0 1 = 0 := by linarith
  have c8 : R 1 2 0 1 = 0 := by linarith
  have c9 : R 1 2 0 2 = 0 := by linarith
  refine ⟨-(c / 2), fun i j k l => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [z1, z2, a10, a20, a21, b10, b20, b21, c1, c2, c3, c4, c5, c6, c7, c8, c9]

end Algebra

section Glue

variable {n : ℕ} {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}

/-- The algebraic statement gives curvature of space-form type at each chart point. -/
lemma loc_form (h : (IsOpen (U) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (U)) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ (U), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)) (hAlg : (∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
      (∀ i j k l, R i j k l = -R j i k l) →
      (∀ i j k l, R i j k l = -R i j l k) →
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
      (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
      ∃ K : ℝ, ∀ i j k l, R i j k l =
        K * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)))) (P : Polynomial ℝ) {x : Model n} (hx : x ∈ U)
    (hP : ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 → (jacobi G x u).charpoly = P) :
    ∃ K : ℝ, (∀ a i j k : Fin n, curvature G x a i j k =
      K * ((if a = i then 1 else 0) * G x j k - (if a = j then 1 else 0) * G x i k)) := by
  obtain ⟨E, hE⟩ := exists_frame (h.2.2.1 x) (h.2.2.2 x hx)
  have hEF : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  obtain ⟨T4, hT⟩ : ∃ T4 : Matrix (Fin n) (Fin n) ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) →
      Fin n → Fin n → Fin n → Fin n → ℝ, ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b :=
    ⟨fun E X p q r s => ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b,
      fun _ _ _ _ _ _ => rfl⟩
  let X : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j k b => ∑ a, G x a b * curvature G x a i j k
  have x1 : ∀ i j k l, X i j k l = -X j i k l := by
    intro i j k l
    simp only [X, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [curv_anti x a i j k]; ring
  have x2 : ∀ i j k l, X i j k l = -X i j l k := by
    intro i j k l
    have := loc_skew h hx i j k l
    simp only [X]
    linarith
  have x3 : ∀ i j k l, X i j k l + X j k i l + X k i j l = 0 := by
    intro i j k l
    simp only [X, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ => by
      linear_combination G x a l * loc_bianchi h hx a i j k
  obtain ⟨K, hK⟩ := hAlg (T4 E X) P (T4_skew1 hT E x1) (T4_skew2 hT E x2) (T4_bianchi hT E x3) (by
    intro w hw
    rw [jacobi_frame hT (h.2.2.1 x) (curvature G x) w, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hEF, Matrix.one_mul]
    exact hP (WithLp.toLp 2 (E.mulVec w)) (frame_unit hE w hw))
  refine ⟨K, fun a i j k => ?_⟩
  have h0 : ∀ i j k b, X i j k b - K * (G x i b * G x j k - G x j b * G x i k) = 0 := by
    refine T4_inj hT hEF (X := fun i j k b => X i j k b -
      K * (G x i b * G x j k - G x j b * G x i k)) (fun p q r s => ?_)
    have e : T4 E (fun i j k b => X i j k b - K * (G x i b * G x j k - G x j b * G x i k))
        p q r s = T4 E X p q r s -
          T4 E (fun i j k b => K * (G x i b * G x j k - G x j b * G x i k)) p q r s := by
      simp only [hT]
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e, T4_form hT hE, hK, sub_self]
  let D : Fin n → ℝ := fun a => curvature G x a i j k -
    K * ((if a = i then 1 else 0) * G x j k - (if a = j then 1 else 0) * G x i k)
  have hD : ∀ b, ∑ a, G x a b * D a = 0 := by
    intro b
    rw [← h0 i j k b]
    have : ∀ a, G x a b * D a = G x a b * curvature G x a i j k -
        ((if a = i then K * (G x a b * G x j k) else 0) -
          (if a = j then K * (G x a b * G x i k) else 0)) := by
      intro a
      simp only [D]
      split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, X]
    ring
  have := contract_inj (Matrix.mul_nonsing_inv _ (loc_isUnit h hx)) hD a
  exact sub_eq_zero.1 this

lemma loc_chart {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (p : M) :
    (IsOpen ((chartAt (Model n) p).target) ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => chartMetric g p x i j) ((chartAt (Model n) p).target)) ∧
      (∀ x i j, chartMetric g p x i j = chartMetric g p x j i) ∧
      ∀ x ∈ ((chartAt (Model n) p).target), ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * chartMetric g p x i j) :=
  ⟨(chartAt (Model n) p).open_target, chartMetric_smooth g p, chartMetric_symm g p,
    fun _ hx => chartMetric_pos g p hx⟩

/-- The algebraic statement in dimension n gives the Osserman dichotomy in dimension n. -/
theorem of_alg (hn : 2 ≤ n) (hAlg : (∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ) (P : Polynomial ℝ),
      (∀ i j k l, R i j k l = -R j i k l) →
      (∀ i j k l, R i j k l = -R i j l k) →
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
      (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly = P) →
      ∃ K : ℝ, ∀ i j k l, R i j k l =
        K * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)))) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M)
    (hO : IsOsserman g) : IsFlat g ∨ LocallyRankOneSymmetric g := by
  obtain ⟨P, hP⟩ := hO
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨κ, key⟩ : ∃ κ : ℝ, ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target,
      (∀ a i j k : Fin n, curvature (chartMetric g p) x a i j k =
      κ * ((if a = i then 1 else 0) * (chartMetric g p) x j k - (if a = j then 1 else 0) * (chartMetric g p) x i k)) := by
    refine ⟨-P.coeff (n - 1) / (n - 1), fun p x hx => ?_⟩
    have L := loc_chart g p
    obtain ⟨K, hK⟩ := loc_form L hAlg P hx (hP p x hx)
    obtain ⟨u, hu⟩ := exists_unit (by omega) (L.2.2.2 x hx)
    have ht := loc_trace hK u hu
    rw [Matrix.trace_eq_neg_charpoly_coeff, hP p x hx u hu, Fintype.card_fin] at ht
    have : -P.coeff (n - 1) / (n - 1) = K := by
      rw [ht]
      field_simp
    rw [this]
    exact hK
  obtain ⟨bil, hb⟩ : ∃ bil : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      ∀ A u v, bil A u v = ∑ i, ∑ j, u i * v j * A i j :=
    ⟨fun A u v => ∑ i, ∑ j, u i * v j * A i j, fun _ _ _ => rfl⟩
  rcases lt_trichotomy κ 0 with hneg | h0 | hpos
  · refine Or.inr ⟨fun p x hx => loc_parallel (loc_chart g p) (key p) hx, Or.inr ?_⟩
    intro p x hx u v huv
    rw [loc_sect hb (loc_chart g p) (key p x hx)]
    exact mul_neg_of_neg_of_pos hneg
      (gram_pos hb ((loc_chart g p).2.2.1 x) ((loc_chart g p).2.2.2 x hx) huv)
  · refine Or.inl (fun p x hx a i j k => ?_)
    rw [key p x hx, h0, zero_mul]
  · refine Or.inr ⟨fun p x hx => loc_parallel (loc_chart g p) (key p) hx, Or.inl ?_⟩
    intro p x hx u v huv
    rw [loc_sect hb (loc_chart g p) (key p x hx)]
    exact mul_pos hpos (gram_pos hb ((loc_chart g p).2.2.1 x) ((loc_chart g p).2.2.2 x hx) huv)

end Glue

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2.H2 := by
  intro h1 h2 h3 n M _ _ _ _ _ _ hn hn16 g hO
  rcases Nat.even_or_odd n with he | ho
  · have hn4 : 4 ≤ n := by
      rcases he with ⟨m, hm⟩
      omega
    by_cases hf : IsFlat g
    · exact Or.inl hf
    · have hpar := h2 n M hn4 he hn16 g hO hf
      exact Or.inr ⟨hpar, h3 n M hn4 he hn16 g hO hf hpar⟩
  · by_cases h : n = 3
    · subst h
      exact of_alg (by norm_num) dim_three g hO
    · have hn5 : 5 ≤ n := by
        rcases ho with ⟨m, hm⟩
        omega
      exact of_alg (by omega) (h1 n hn5 ho) g hO

end OMA.R_wp_osserman_conjecture_R2_H2_R1
