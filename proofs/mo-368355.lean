import OMAStatements.S_mo_368355
import Mathlib

-- Problem: Continuity of embeddings and systole as you vary a metric
-- Upstream: formal-conjectures statements/mo-368355.lean:0 (declaration OMA.S_mo_368355.main)
-- Credit: @magician-blue
-- Sections M_*: Copyright (c) 2026 David Wiygul, released under Apache 2.0 license; changed (ported, pruned) here

-- Source: https://github.com/LeanPool/lean-pool/tree/HEAD/LeanPool/NashEmbedding (Apache 2.0, David Wiygul), ported and pruned

section M_Sobolev_Periodicity
open scoped BigOperators
open Real
noncomputable
section
namespace NashEmbedding.Sobolev
def periodicShift (n : ℕ) (k : Fin n → ℤ) : Fin n → ℝ :=
  fun i => 2 * Real.pi * (k i : ℝ)
def IsPeriodic2Pi {n : ℕ} {V : Type*} (f : (Fin n → ℝ) → V) : Prop :=
  ∀ (x : Fin n → ℝ) (k : Fin n → ℤ), f (x + periodicShift n k) = f x
end NashEmbedding.Sobolev
end
end M_Sobolev_Periodicity

section M_Torus_Basic
open scoped BigOperators ContDiff
open Matrix NashEmbedding.Sobolev
noncomputable
section
instance NashEmbedding.matrixNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (Matrix (Fin n)
    (Fin n) ℝ) :=
  fast_instance% Pi.normedAddCommGroup
instance NashEmbedding.matrixNormedSpace (n : ℕ) : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  fast_instance% Pi.normedSpace
namespace NashEmbedding
structure SmoothPeriodic {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin n → ℝ) → V) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : IsPeriodic2Pi f
structure IsSmoothMetric {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  smoothPeriodic : SmoothPeriodic g
  posSemidef : ∀ x, (g x).PosSemidef
structure IsPosDefSmoothMetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  smoothPeriodic : SmoothPeriodic g
  posDef : ∀ x, (g x).PosDef
def partialDeriv {n N : ℕ} (i : Fin n) (u : (Fin n → ℝ) → (Fin N → ℝ))
    (x : Fin n → ℝ) : Fin N → ℝ :=
  fderiv ℝ u x (Pi.single i 1)
def IsInjectiveMod2Pi {n N : ℕ} (u : (Fin n → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ (x y : Fin n → ℝ), u x = u y → ∃ k : Fin n → ℤ, x - y = periodicShift n k
def HasFullRankDeriv {n N : ℕ} (u : (Fin n → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ (x : Fin n → ℝ), LinearIndependent ℝ (fun i : Fin n => partialDeriv i u x)
structure IsInjectiveEmbedding {n N : ℕ}
    (u : (Fin n → ℝ) → (Fin N → ℝ)) : Prop where
  smoothPeriodic : SmoothPeriodic u
  injective : IsInjectiveMod2Pi u
  fullRank : HasFullRankDeriv u
end NashEmbedding
end
end M_Torus_Basic

section M_Torus_Perturbation_DualFrame
open scoped BigOperators ContDiff
open NashEmbedding.Sobolev Matrix
noncomputable
section
namespace NashEmbedding
variable {n N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma det_contDiff {M : (Fin n → ℝ) → Matrix ι ι ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) :
    ContDiff ℝ ∞ (fun x => (M x).det) := by
  simp only [det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM (σ i) i)
lemma adjugate_contDiff {M : (Fin n → ℝ) → Matrix ι ι ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => (M x).adjugate i j) := by
  simp only [adjugate_apply]
  refine det_contDiff fun a b => ?_
  by_cases hab : a = j
  · subst hab; simp only [updateRow_self]; exact contDiff_const
  · simp only [updateRow_ne hab]; exact hM a b
lemma inv_contDiff {M : (Fin n → ℝ) → Matrix ι ι ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) (hdet : ∀ x, (M x).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ (fun x => (M x)⁻¹ i j) := by
  have h : (fun x => (M x)⁻¹ i j) = fun x => ((M x).det)⁻¹ * (M x).adjugate i j := by
    funext x
    rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact ((det_contDiff hM).inv hdet).mul (adjugate_contDiff hM i j)
def gramMatrix (e : ι → (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) : Matrix ι ι ℝ :=
  fun i j => e i x ⬝ᵥ e j x
def IsPointwiseLinIndep (e : ι → (Fin n → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ x, LinearIndependent ℝ (fun i => e i x)
lemma gramMatrix_det_ne_zero {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (he : IsPointwiseLinIndep e) (x : Fin n → ℝ) : (gramMatrix e x).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  have hker : ∀ c : ι → ℝ, (gramMatrix e x).mulVec c = 0 → c = 0 := by
    intro c hc
    set w : Fin N → ℝ := ∑ i, c i • e i x with hw
    have hL : w ⬝ᵥ w = ∑ i, c i * ∑ j, (e i x ⬝ᵥ e j x) * c j := by
      simp only [hw, sum_dotProduct, smul_dotProduct, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_comm, mul_comm]
    have hR : c ⬝ᵥ (gramMatrix e x).mulVec c = ∑ i, c i * ∑ j, (e i x ⬝ᵥ e j x) * c j := by
      simp only [mulVec, dotProduct, gramMatrix]
    have hww : w ⬝ᵥ w = c ⬝ᵥ (gramMatrix e x).mulVec c := by rw [hL, hR]
    rw [hc, dotProduct_zero] at hww
    have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
    exact funext fun i => (Fintype.linearIndependent_iff.mp (he x)) c hw0 i
  intro c d hcd
  have : (gramMatrix e x).mulVec (c - d) = 0 := by rw [mulVec_sub, hcd, sub_self]
  exact sub_eq_zero.mp (hker _ this)
omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_contDiff {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (he : ∀ i, ContDiff ℝ ∞ (e i)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => gramMatrix e x i j) := by
  unfold gramMatrix dotProduct
  exact ContDiff.sum fun k _ =>
    ((contDiff_apply ℝ (ℝ) k).comp (he i)).mul
      ((contDiff_apply ℝ (ℝ) k).comp (he j))
omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_periodic {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (he : ∀ i, IsPeriodic2Pi (e i)) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    gramMatrix e (x + periodicShift n k) = gramMatrix e x := by
  funext i j
  simp only [gramMatrix, he i x k, he j x k]
def dualFrame (e : ι → (Fin n → ℝ) → (Fin N → ℝ)) (i : ι) (x : Fin n → ℝ) : Fin N → ℝ :=
  ∑ j, (gramMatrix e x)⁻¹ i j • e j x
theorem dualFrame_dotProduct {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (he : IsPointwiseLinIndep e) (i j : ι) (x : Fin n → ℝ) :
    dualFrame e i x ⬝ᵥ e j x = if i = j then 1 else 0 := by
  have hdet : IsUnit (gramMatrix e x).det := isUnit_iff_ne_zero.mpr (gramMatrix_det_ne_zero he x)
  have h1 : ((gramMatrix e x)⁻¹ * gramMatrix e x) i j = (1 : Matrix ι ι ℝ) i j := by
    rw [nonsing_inv_mul _ hdet]
  simp only [Matrix.one_apply, Matrix.mul_apply] at h1
  rw [← h1, dualFrame, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, gramMatrix]
theorem dualFrame_contDiff {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (he : IsPointwiseLinIndep e) (hs : ∀ i, ContDiff ℝ ∞ (e i)) (i : ι) :
    ContDiff ℝ ∞ (dualFrame e i) := by
  unfold dualFrame
  exact ContDiff.sum fun j _ =>
    (inv_contDiff (gramMatrix_contDiff hs) (gramMatrix_det_ne_zero he) i j).smul (hs j)
theorem dualFrame_periodic {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (hp : ∀ i, IsPeriodic2Pi (e i)) (i : ι) : IsPeriodic2Pi (dualFrame e i) := by
  intro x k
  simp only [dualFrame, gramMatrix_periodic hp x k, hp _ x k]
theorem dualFrame_smoothPeriodic {e : ι → (Fin n → ℝ) → (Fin N → ℝ)}
    (he : IsPointwiseLinIndep e) (hsp : ∀ i, SmoothPeriodic (e i)) (i : ι) :
    SmoothPeriodic (dualFrame e i) :=
  ⟨dualFrame_contDiff he (fun i => (hsp i).smooth) i,
    dualFrame_periodic (fun i => (hsp i).periodic) i⟩
end NashEmbedding
end
end M_Torus_Perturbation_DualFrame

section M_Torus_Perturbation_GuntherIdentity
open scoped BigOperators ContDiff Matrix
open Matrix
noncomputable
section
namespace NashEmbedding
variable {n : ℕ}
def pderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) : V :=
  fderiv ℝ f x (Pi.single i 1)
def sumSqDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin n → ℝ) → V) : (Fin n → ℝ) → V :=
  fun x => ∑ k : Fin n, pderiv k (pderiv k f) x
lemma pderiv_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (pderiv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma pderiv_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} (hf : ContDiff ℝ ∞ f) (i j : Fin n) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hgd : Differentiable ℝ (fderiv ℝ f) := hg.differentiable (by simp)
  have key : ∀ (w : Fin n → ℝ) (y : Fin n → ℝ),
      fderiv ℝ (fun z => fderiv ℝ f z w) y
        = (ContinuousLinearMap.apply ℝ V w).comp (fderiv ℝ (fderiv ℝ f) y) :=
    fun w y => ((ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp y (hgd y).hasFDerivAt).fderiv
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)
      = fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)
  rw [key, key]
  simpa using
    second_derivative_symmetric (f := f) (f' := fderiv ℝ f)
      (fun y => (hfd y).hasFDerivAt) (hgd x).hasFDerivAt (Pi.single i 1) (Pi.single j 1)
lemma pderiv_finset_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → V}
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pderiv i (f k) x := by
  change fderiv ℝ _ x _ = _
  rw [fderiv_fun_sum (fun k hk => ((hf k hk).differentiable (by simp)) x)]
  simp [pderiv]
lemma pderiv_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : (Fin n → ℝ) → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  change fderiv ℝ _ x _ = _
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [pderiv]
lemma contDiff_dotProduct {N : ℕ} {u v : (Fin n → ℝ) → (Fin N → ℝ)}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun y => u y ⬝ᵥ v y) := by
  have hcomp : ∀ {w : (Fin n → ℝ) → (Fin N → ℝ)}, ContDiff ℝ ∞ w →
      ∀ k : Fin N, ContDiff ℝ ∞ (fun y => w y k) :=
    fun hw k => ((ContinuousLinearMap.proj k : (Fin N → ℝ) →L[ℝ] ℝ).contDiff).comp hw
  simp only [dotProduct]
  exact ContDiff.sum (fun k _ => (hcomp hu k).mul (hcomp hv k))
lemma sumSqDeriv_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sumSqDeriv f) := by
  unfold sumSqDeriv
  exact ContDiff.sum (fun k _ => pderiv_contDiff (pderiv_contDiff hf k) k)
lemma pderiv_dotProduct {N : ℕ} {u v : (Fin n → ℝ) → (Fin N → ℝ)}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin n) (x : Fin n → ℝ) :
    pderiv i (fun y => u y ⬝ᵥ v y) x = pderiv i u x ⬝ᵥ v x + u x ⬝ᵥ pderiv i v x := by
  have hcomp : ∀ {w : (Fin n → ℝ) → (Fin N → ℝ)}, ContDiff ℝ ∞ w →
      ∀ k : Fin N, ContDiff ℝ ∞ (fun y => w y k) :=
    fun hw k => ((ContinuousLinearMap.proj k : (Fin N → ℝ) →L[ℝ] ℝ).contDiff).comp hw
  have hcoord : ∀ {w : (Fin n → ℝ) → (Fin N → ℝ)}, DifferentiableAt ℝ w x →
      ∀ (k : Fin N) (z : Fin n → ℝ), fderiv ℝ (fun y => w y k) x z = fderiv ℝ w x z k := by
    intro w hw k z
    have h : HasFDerivAt (fun y => w y k)
        ((ContinuousLinearMap.proj k : (Fin N → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ w x)) x :=
      ((ContinuousLinearMap.proj k : (Fin N → ℝ) →L[ℝ] ℝ).hasFDerivAt).comp x hw.hasFDerivAt
    rw [h.fderiv]
    rfl
  have hu' : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have hv' : DifferentiableAt ℝ v x := hv.differentiable (by simp) x
  have h1 : (fun y => u y ⬝ᵥ v y) = fun y => ∑ k : Fin N, u y k * v y k := rfl
  rw [h1, pderiv_finset_sum _ (fun k _ => (hcomp hu k).mul (hcomp hv k))]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change fderiv ℝ (fun y => u y k * v y k) x _ = _
  rw [fderiv_fun_mul ((hcomp hu k).differentiable (by simp) x)
    ((hcomp hv k).differentiable (by simp) x)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    hcoord hu' k, hcoord hv' k, pderiv]
  ring
theorem gunther_identity {N : ℕ} {v : (Fin n → ℝ) → (Fin N → ℝ)} (hv : ContDiff ℝ ∞ v)
    (i j : Fin n) (x : Fin n → ℝ) :
    sumSqDeriv (fun y => pderiv i v y ⬝ᵥ pderiv j v y) x =
      pderiv i (fun y => sumSqDeriv v y ⬝ᵥ pderiv j v y) x
      + pderiv j (fun y => sumSqDeriv v y ⬝ᵥ pderiv i v y) x
      - 2 * (sumSqDeriv v x ⬝ᵥ pderiv i (pderiv j v) x)
      + 2 * ∑ k : Fin n, pderiv i (pderiv k v) x ⬝ᵥ pderiv j (pderiv k v) x := by
  have hd : ∀ a, ContDiff ℝ ∞ (pderiv a v) := fun a => pderiv_contDiff hv a
  have hdd : ∀ a b, ContDiff ℝ ∞ (pderiv a (pderiv b v)) :=
    fun a b => pderiv_contDiff (hd b) a
  have hL : ContDiff ℝ ∞ (sumSqDeriv v) := sumSqDeriv_contDiff hv
  have h1 : ∀ k, pderiv k (fun y => pderiv i v y ⬝ᵥ pderiv j v y) =
      fun y => pderiv k (pderiv i v) y ⬝ᵥ pderiv j v y
        + pderiv i v y ⬝ᵥ pderiv k (pderiv j v) y :=
    fun k => funext (fun y => pderiv_dotProduct (hd i) (hd j) k y)
  have h2 : ∀ k, pderiv k (pderiv k (fun y => pderiv i v y ⬝ᵥ pderiv j v y)) x =
      pderiv k (pderiv k (pderiv i v)) x ⬝ᵥ pderiv j v x
      + 2 * (pderiv k (pderiv i v) x ⬝ᵥ pderiv k (pderiv j v) x)
      + pderiv i v x ⬝ᵥ pderiv k (pderiv k (pderiv j v)) x := by
    intro k
    rw [h1 k, pderiv_add (contDiff_dotProduct (hdd k i) (hd j))
      (contDiff_dotProduct (hd i) (hdd k j)),
      pderiv_dotProduct (hdd k i) (hd j), pderiv_dotProduct (hd i) (hdd k j)]
    ring
  have hc3 : ∀ k a, pderiv k (pderiv k (pderiv a v)) = pderiv a (pderiv k (pderiv k v)) := by
    intro k a
    rw [pderiv_comm hv k a, pderiv_comm (hd k) k a]
  have hLa : ∀ a, pderiv a (sumSqDeriv v) x = ∑ k : Fin n, pderiv k (pderiv k (pderiv a v)) x := by
    intro a
    unfold sumSqDeriv
    rw [pderiv_finset_sum _ (fun k _ => hdd k k)]
    exact Finset.sum_congr rfl (fun k _ => by rw [hc3 k a])
  rw [pderiv_dotProduct hL (hd j), pderiv_dotProduct hL (hd i), hLa i, hLa j,
    pderiv_comm hv j i]
  change ∑ k : Fin n, pderiv k (pderiv k (fun y => pderiv i v y ⬝ᵥ pderiv j v y)) x = _
  simp only [h2, Finset.sum_add_distrib, sum_dotProduct, ← Finset.mul_sum]
  simp only [sumSqDeriv]
  have hsym : ∀ k, pderiv k (pderiv i v) x ⬝ᵥ pderiv k (pderiv j v) x
      = pderiv i (pderiv k v) x ⬝ᵥ pderiv j (pderiv k v) x := by
    intro k; rw [pderiv_comm hv k i, pderiv_comm hv k j]
  simp only [hsym]
  have : ∀ k, pderiv k (pderiv k (pderiv j v)) x ⬝ᵥ pderiv i v x
      = pderiv i v x ⬝ᵥ pderiv k (pderiv k (pderiv j v)) x := fun k => dotProduct_comm _ _
  simp only [this]
  ring
end NashEmbedding
end
end M_Torus_Perturbation_GuntherIdentity

section M_Sobolev_Basic
open scoped BigOperators ComplexConjugate ContDiff
open Complex Real
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
def weight (n : ℕ) (s : ℝ) (m : Fin n → ℤ) : ℝ :=
  (1 + ∑ i : Fin n, ((m i : ℝ) ^ 2)) ^ s
lemma weight_pos (s : ℝ) (m : Fin n → ℤ) : 0 < weight n s m := by
  exact Real.rpow_pos_of_pos ( add_pos_of_pos_of_nonneg zero_lt_one ( Finset.sum_nonneg fun _ _
      => sq_nonneg _ ) ) _
lemma weight_nonneg (s : ℝ) (m : Fin n → ℤ) : 0 ≤ weight n s m :=
  le_of_lt (weight_pos s m)
lemma one_le_weight_base (m : Fin n → ℤ) :
    1 ≤ 1 + ∑ i : Fin n, ((m i : ℝ) ^ 2) := by
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma weight_zero (m : Fin n → ℤ) : weight n 0 m = 1 := by
  unfold weight; norm_num;
lemma weight_mul (s t : ℝ) (m : Fin n → ℤ) :
    weight n s m * weight n t m = weight n (s + t) m := by
  unfold weight;
  rw [ Real.rpow_add ( by exact add_pos_of_pos_of_nonneg zero_lt_one ( Finset.sum_nonneg fun _ _
      => sq_nonneg _ ) ) ]
lemma weight_mono {s t : ℝ} (hst : s ≤ t) (m : Fin n → ℤ) :
    weight n s m ≤ weight n t m := by
  exact Real.rpow_le_rpow_of_exponent_le ( one_le_weight_base m ) hst
def MemSobolev (n : ℕ) (s : ℝ) (a : (Fin n → ℤ) → ℂ) : Prop :=
  Summable (fun m => weight n s m * ‖a m‖ ^ 2)
def sobolevNormSq (n : ℕ) (s : ℝ) (a : (Fin n → ℤ) → ℂ) : ℝ :=
  ∑' m, weight n s m * ‖a m‖ ^ 2
lemma MemSobolev.mono {s t : ℝ} {a : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n t a) (hst : s ≤ t) : MemSobolev n s a := by
  exact .of_nonneg_of_le ( fun _ => by exact mul_nonneg ( weight_nonneg s _ ) ( sq_nonneg _ ) )
      ( fun m => by exact mul_le_mul_of_nonneg_right ( weight_mono hst m ) ( sq_nonneg _ ) ) ha
lemma sobolevNormSq_mono {s t : ℝ} {a : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n t a) (hst : s ≤ t) :
    sobolevNormSq n s a ≤ sobolevNormSq n t a := by
  exact Summable.tsum_le_tsum ( fun m => mul_le_mul_of_nonneg_right ( weight_mono hst m ) (
      sq_nonneg _ ) ) ( MemSobolev.mono ha hst ) ha
lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp
lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
lemma hasDerivAt_update_of_hasFDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin n → ℝ) → V} {F' : (Fin n → ℝ) →L[ℝ] V}
    {θ : Fin n → ℝ} (h : HasFDerivAt F F' θ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => F (Function.update θ j t)) (F' (Pi.single j 1)) (θ j) := by
  have h1 := hasDerivAt_update θ j (θ j)
  have h2 : HasFDerivAt F F' (Function.update θ j (θ j)) := by rwa [Function.update_eq_self]
  exact h2.comp_hasDerivAt (θ j) h1
def fourierExp (n : ℕ) (m : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(∑ j : Fin n, (m j : ℝ) * θ j))
lemma norm_fourierExp (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    ‖fourierExp n m θ‖ = 1 := by
  unfold fourierExp; norm_num [ Complex.norm_exp ] ;
lemma fourierExp_contDiff (c : Fin n → ℤ) : ContDiff ℝ ∞ (fourierExp n c) := by
  unfold fourierExp
  have h1 : ContDiff ℝ ∞ (fun θ : Fin n → ℝ => ∑ j, (c j : ℝ) * θ j) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun θ : Fin n → ℝ => ((∑ j, (c j : ℝ) * θ j : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h1
  exact Complex.contDiff_exp.comp (contDiff_const.mul h2)
end NashEmbedding.Sobolev
end
end M_Sobolev_Basic

section M_Sobolev_Summability
open scoped BigOperators
open NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
theorem summable_weight_neg {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s) :
    Summable (fun m : Fin n → ℤ => weight n (-s) m) := by
  have h_comparison : ∀ m : Fin n → ℤ, 0 < s → (1 + (∑ i : Fin n, ((m i) : ℝ) ^ 2)) ^ (-s) ≤ (∏
      i : Fin n, (1 + (m i : ℝ) ^ 2) ^ (-s / n)) := by
    intro m hs_pos
    have h_prod : (∏ i : Fin n, (1 + (m i : ℝ) ^ 2)) ^ (1 / n : ℝ) ≤ 1 + (∑ i : Fin n, ((m i) :
        ℝ) ^ 2) := by
      have := @Real.geom_mean_le_arith_mean;
      specialize this Finset.univ ( fun _i => 1 ) ( fun _i => ( 1 + ( m _i : ℝ ) ^ 2 ) );
          norm_num at *;
      refine (this hn (fun _ => by positivity)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      norm_num [Finset.sum_add_distrib]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsum0 : 0 ≤ ∑ i : Fin n, (m i : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    rw [ Real.finsetProd_rpow _ _ fun i _ => by positivity ];
    rw [neg_div, Real.rpow_neg (by positivity),
      Real.rpow_neg (Finset.prod_nonneg fun _ _ => by positivity)]
    apply inv_anti₀ (Real.rpow_pos_of_pos (Finset.prod_pos fun _ _ => by positivity) _)
    convert Real.rpow_le_rpow (by positivity) h_prod (le_of_lt hs_pos) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
    rw [← Real.rpow_mul (Finset.prod_nonneg fun _ _ => by positivity)]
    ring_nf
  have h_summable_one_dim : Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2) ^ (-s / n)) := by
    have h_summable_one_dim : Summable (fun m : ℕ => (1 + (m : ℝ) ^ 2) ^ (-s / n)) := by
      have h_summable_one_dim : Summable (fun m : ℕ => (m : ℝ) ^ (-2 * s / n)) := by
        exact Real.summable_nat_rpow.2 ( by rw [ div_lt_iff₀ ( by positivity ) ]; linarith );
      rw [ ← summable_nat_add_iff 1 ] at *;
      refine .of_nonneg_of_le ( fun m => Real.rpow_nonneg ( by positivity ) _ ) ( fun m => ?_ )
          h_summable_one_dim;
      rw [ show ( -2 * s / n : ℝ ) = -s / n + -s / n by ring, Real.rpow_add ] <;> norm_num <;>
          try positivity;
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have h_split : ∑' m : ℤ, (1 + (m : ℝ) ^ 2) ^ (-s / n) = ∑' m : ℕ, (1 + (m : ℝ) ^ 2) ^ (-s /
        n) + ∑' m : ℕ, (1 + ((-m - 1) : ℝ) ^ 2) ^ (-s / n) := by
      rw [ ← Equiv.tsum_eq ( Equiv.intEquivNat.symm ) ];
      rw [ ← tsum_even_add_odd ] <;> norm_num [ Equiv.intEquivNat ];
      · norm_num [ Equiv.intEquivNatSumNat ];
        exact tsum_congr fun m => by ring_nf;
      · convert h_summable_one_dim using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); rfl
      · convert h_summable_one_dim.comp_injective ( show Function.Injective ( fun k : ℕ => k + 1
          ) from fun a b h => by simpa using h ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
        ext; simp [Equiv.intEquivNatSumNat];
        congr 2; ring
    contrapose! h_split;
    rw [ tsum_eq_zero_of_not_summable h_split ];
    exact ne_of_lt ( add_pos_of_pos_of_nonneg ( lt_of_lt_of_le ( by positivity ) (
        Summable.le_tsum ( h_summable_one_dim ) 0 fun _ _ => by positivity ) ) ( tsum_nonneg fun
        _ => by positivity ) );
  refine .of_nonneg_of_le ( fun m => ?_ ) ( fun m => ?_ ) ( show Summable ( fun m : Fin n → ℤ =>
      ∏ i : Fin n, ( 1 + ( m i : ℝ ) ^ 2 ) ^ ( -s / n ) ) from ?_ );
  · exact Real.rpow_nonneg ( add_nonneg zero_le_one ( Finset.sum_nonneg fun _ _ => sq_nonneg _ )
      ) _;
  · exact h_comparison m ( by linarith [ show ( n : ℝ ) ≥ 1 by norm_cast ] );
  · have h_prod_summable : ∀ {k : ℕ}, Summable (fun m : Fin k → ℤ => ∏ i : Fin k, (1 + (m i : ℝ)
      ^ 2) ^ (-s / n)) := by
      intro k
      induction k with
      | zero => exact ⟨_, hasSum_fintype _⟩
      | succ k ih =>
        simp only [Fin.prod_univ_succ]
        have h_prod_summable : Summable (fun m : ℤ × (Fin k → ℤ) => (1 + (m.1 : ℝ) ^ 2) ^ (-s /
          n) * ∏ i : Fin k, (1 + (m.2 i : ℝ) ^ 2) ^ (-s / n)) := by
          exact .of_norm <| by simpa using Summable.mul_norm ( h_summable_one_dim.norm ) (
              ih.norm );
        convert h_prod_summable.comp_injective ( show Function.Injective ( fun m : Fin ( k + 1 )
            → ℤ => ( m 0, fun i => m ( Fin.succ i ) ) ) from fun m m' h => by simpa [
            funext_iff, Fin.forall_fin_succ ] using h ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
        rfl
    exact h_prod_summable
theorem summable_norm_of_memSobolev {s : ℝ} (hn : 0 < n)
    (hs : (n : ℝ) < 2 * s)
    {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) :
    Summable (fun m : Fin n → ℤ => ‖a m‖) := by
  have h_cauchy_schwarz : Summable (fun m : (Fin n → ℤ) => (Real.sqrt (weight n (-s) m)) *
      (Real.sqrt (weight n s m * ‖a m‖ ^ 2))) := by
    refine .of_nonneg_of_le ( fun m => mul_nonneg ( Real.sqrt_nonneg _ ) ( Real.sqrt_nonneg _ )
        ) ( fun m => ?_ ) ( ( show Summable fun m : Fin n → ℤ => weight n ( -s ) m + weight n s m
        * ‖a m‖ ^ 2 from ?_ ) );
    · nlinarith only [sq_nonneg (Real.sqrt (weight n (-s) m) -
          Real.sqrt (weight n s m * ‖a m‖ ^ 2)),
        Real.mul_self_sqrt (le_of_lt (weight_pos (-s) m)),
        Real.mul_self_sqrt (mul_nonneg (le_of_lt (weight_pos s m)) (sq_nonneg ‖a m‖))]
    · exact Summable.add ( summable_weight_neg hn hs ) ha;
  convert h_cauchy_schwarz using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
  unfold weight; norm_num [ mul_assoc, mul_comm, mul_left_comm, Real.sqrt_mul, Real.sqrt_sq,
      le_of_lt ( weight_pos _ _ ) ];
  rw [ ← Real.sqrt_mul ( by positivity ), ← Real.rpow_add ( by positivity ), add_neg_cancel,
      Real.rpow_zero, Real.sqrt_one, mul_one ]
theorem tsum_norm_sq_le {s : ℝ} (hn : 0 < n)
    (hs : (n : ℝ) < 2 * s)
    {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) :
    (∑' m : Fin n → ℤ, ‖a m‖) ^ 2 ≤
      (∑' m : Fin n → ℤ, weight n (-s) m) * sobolevNormSq n s a := by
  have h_cauchy_schwarz : ∀ (u v : (Fin n → ℤ) → ℝ), (Summable (fun m => u m ^ 2)) → (Summable
      (fun m => v m ^ 2)) → (∑' m, u m * v m) ^ 2 ≤ (∑' m, u m ^ 2) * (∑' m, v m ^ 2) := by
    intros u v hu hv
    have h_cauchy_schwarz : ∀ (N : Finset (Fin n → ℤ)), (∑ m ∈ N, u m * v m) ^ 2 ≤ (∑ m ∈ N, u m
        ^ 2) * (∑ m ∈ N, v m ^ 2) := by
      exact fun N => Finset.sum_mul_sq_le_sq_mul_sq N u v;
    have h_cauchy_schwarz : Filter.Tendsto (fun N : Finset (Fin n → ℤ) => (∑ m ∈ N, u m * v m) ^
        2) Filter.atTop (nhds ((∑' m, u m * v m) ^ 2)) := by
      refine Filter.Tendsto.pow ?_ _;
      refine Summable.hasSum ?_;
      refine .of_norm ?_;
      refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) ?_ (hu.add hv)
      intro m
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith only [sq_nonneg (|u m| - |v m|),
        abs_mul_abs_self (u m), abs_mul_abs_self (v m)]
    exact le_of_tendsto_of_tendsto' h_cauchy_schwarz ( Filter.Tendsto.mul ( hu.hasSum ) (
        hv.hasSum ) ) fun N => by aesop;
  convert h_cauchy_schwarz ( fun m => Real.sqrt ( weight n ( -s ) m ) ) ( fun m => Real.sqrt (
      weight n s m ) * ‖a m‖ ) _ _ using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
  · norm_num [ ← mul_assoc, ← Real.sqrt_mul ( weight_nonneg _ _ ), weight_mul ];
    norm_num [ weight_zero ];
  · simp +decide only [sobolevNormSq, Real.sq_sqrt (weight_nonneg _ _), mul_pow];
  · simpa only [ Real.sq_sqrt ( weight_nonneg _ _ ) ] using summable_weight_neg hn hs;
  · simpa only [ MemSobolev, mul_pow, Real.sq_sqrt ( weight_nonneg _ _ ) ] using ha
end NashEmbedding.Sobolev
end
end M_Sobolev_Summability

section M_Sobolev_Differentiation
open scoped BigOperators
open NashEmbedding.Sobolev Complex
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
def partialCoeff (j : Fin n) (b : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) : ℂ :=
  Complex.I * (m j : ℂ) * b m
lemma norm_partialCoeff (j : Fin n) (b : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) :
    ‖partialCoeff j b m‖ = |(m j : ℝ)| * ‖b m‖ := by
  unfold partialCoeff; norm_num;
end NashEmbedding.Sobolev
end
end M_Sobolev_Differentiation

section M_Sobolev_Limits
open scoped BigOperators
open Filter Topology
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
lemma sobolevNormSq_nonneg (s : ℝ) (a : (Fin n → ℤ) → ℂ) : 0 ≤ sobolevNormSq n s a :=
  tsum_nonneg fun m => mul_nonneg (weight_nonneg s m) (sq_nonneg _)
lemma memSobolev_zero (s : ℝ) : MemSobolev n s (fun _ => (0 : ℂ)) := by
  simp [MemSobolev, summable_zero]
lemma sobolevNormSq_zero (s : ℝ) : sobolevNormSq n s (fun _ => (0 : ℂ)) = 0 := by
  simp [sobolevNormSq]
lemma weight_mul_norm_sq_le_sobolevNormSq {s : ℝ} {a : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (m : Fin n → ℤ) :
    weight n s m * ‖a m‖ ^ 2 ≤ sobolevNormSq n s a :=
  ha.le_tsum m fun _ _ => mul_nonneg (weight_nonneg s _) (sq_nonneg _)
lemma MemSobolev.smul {s : ℝ} {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) (c : ℂ) :
    MemSobolev n s (fun m => c * a m) := by
  have h := ha.mul_left (‖c‖ ^ 2)
  refine h.congr fun m => ?_
  rw [norm_mul, mul_pow]
  ring
lemma sobolevNormSq_smul (s : ℝ) (c : ℂ) (a : (Fin n → ℤ) → ℂ) :
    sobolevNormSq n s (fun m => c * a m) = ‖c‖ ^ 2 * sobolevNormSq n s a := by
  unfold sobolevNormSq
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [norm_mul, mul_pow]
  ring
lemma MemSobolev.neg {s : ℝ} {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) :
    MemSobolev n s (fun m => -a m) := by
  simpa [MemSobolev] using ha
lemma sobolevNormSq_neg (s : ℝ) (a : (Fin n → ℤ) → ℂ) :
    sobolevNormSq n s (fun m => -a m) = sobolevNormSq n s a := by
  simp [sobolevNormSq]
lemma MemSobolev.add {s : ℝ} {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb : MemSobolev n s b) :
    MemSobolev n s (fun m => a m + b m) := by
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (weight_nonneg s m) (sq_nonneg _)) (fun m => ?_)
    ((ha.mul_left 2).add (hb.mul_left 2))
  have h1 : ‖a m + b m‖ ^ 2 ≤ 2 * ‖a m‖ ^ 2 + 2 * ‖b m‖ ^ 2 := by
    have h2 : ‖a m + b m‖ ^ 2 ≤ (‖a m‖ + ‖b m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a m) (b m)) 2
    nlinarith [sq_nonneg (‖a m‖ - ‖b m‖)]
  calc weight n s m * ‖a m + b m‖ ^ 2
      ≤ weight n s m * (2 * ‖a m‖ ^ 2 + 2 * ‖b m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (weight_nonneg s m)
    _ = 2 * (weight n s m * ‖a m‖ ^ 2) + 2 * (weight n s m * ‖b m‖ ^ 2) := by ring
lemma MemSobolev.sub {s : ℝ} {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb : MemSobolev n s b) :
    MemSobolev n s (fun m => a m - b m) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg
lemma sobolevNormSq_add_le {s : ℝ} {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb : MemSobolev n s b) :
    sobolevNormSq n s (fun m => a m + b m) ≤ 2 * sobolevNormSq n s a + 2 * sobolevNormSq n s b := by
  have hstep : ∀ m, weight n s m * ‖a m + b m‖ ^ 2
      ≤ 2 * (weight n s m * ‖a m‖ ^ 2) + 2 * (weight n s m * ‖b m‖ ^ 2) := by
    intro m
    have h1 : ‖a m + b m‖ ^ 2 ≤ 2 * ‖a m‖ ^ 2 + 2 * ‖b m‖ ^ 2 := by
      have h2 : ‖a m + b m‖ ^ 2 ≤ (‖a m‖ + ‖b m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a m) (b m)) 2
      nlinarith [sq_nonneg (‖a m‖ - ‖b m‖)]
    calc weight n s m * ‖a m + b m‖ ^ 2
        ≤ weight n s m * (2 * ‖a m‖ ^ 2 + 2 * ‖b m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (weight_nonneg s m)
      _ = 2 * (weight n s m * ‖a m‖ ^ 2) + 2 * (weight n s m * ‖b m‖ ^ 2) := by ring
  calc sobolevNormSq n s (fun m => a m + b m)
      ≤ ∑' m, (2 * (weight n s m * ‖a m‖ ^ 2) + 2 * (weight n s m * ‖b m‖ ^ 2)) :=
        Summable.tsum_le_tsum hstep (ha.add hb) ((ha.mul_left 2).add (hb.mul_left 2))
    _ = 2 * sobolevNormSq n s a + 2 * sobolevNormSq n s b := by
        rw [Summable.tsum_add (ha.mul_left 2) (hb.mul_left 2), tsum_mul_left, tsum_mul_left]
        rfl
lemma MemSobolev.finset_sum {ι : Type*} {s : ℝ} (S : Finset ι) {a : ι → (Fin n → ℤ) → ℂ}
    (ha : ∀ i ∈ S, MemSobolev n s (a i)) :
    MemSobolev n s (fun m => ∑ i ∈ S, a i m) := by
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (weight_nonneg s m) (sq_nonneg _)) (fun m => ?_)
    (((summable_sum (f := fun i m => weight n s m * ‖a i m‖ ^ 2) ha)).mul_left (S.card : ℝ))
  have h1 : ‖∑ i ∈ S, a i m‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i m‖ ^ 2 := by
    calc ‖∑ i ∈ S, a i m‖ ^ 2 ≤ (∑ i ∈ S, ‖a i m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => a i m)) 2
      _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i m‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  calc weight n s m * ‖∑ i ∈ S, a i m‖ ^ 2
      ≤ weight n s m * ((S.card : ℝ) * ∑ i ∈ S, ‖a i m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (weight_nonneg s m)
    _ = (S.card : ℝ) * ∑ i ∈ S, weight n s m * ‖a i m‖ ^ 2 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
lemma sobolevNormSq_finset_sum_le {ι : Type*} {s : ℝ} (S : Finset ι) {a : ι → (Fin n → ℤ) → ℂ}
    (ha : ∀ i ∈ S, MemSobolev n s (a i)) :
    sobolevNormSq n s (fun m => ∑ i ∈ S, a i m) ≤ S.card * ∑ i ∈ S, sobolevNormSq n s (a i) := by
  have hsummable := (summable_sum (f := fun i m => weight n s m * ‖a i m‖ ^ 2) ha).mul_left
      (S.card : ℝ)
  have hstep : ∀ m, weight n s m * ‖∑ i ∈ S, a i m‖ ^ 2
      ≤ (S.card : ℝ) * ∑ i ∈ S, weight n s m * ‖a i m‖ ^ 2 := by
    intro m
    have h1 : ‖∑ i ∈ S, a i m‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i m‖ ^ 2 := by
      calc ‖∑ i ∈ S, a i m‖ ^ 2 ≤ (∑ i ∈ S, ‖a i m‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => a i m)) 2
        _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i m‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    calc weight n s m * ‖∑ i ∈ S, a i m‖ ^ 2
        ≤ weight n s m * ((S.card : ℝ) * ∑ i ∈ S, ‖a i m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (weight_nonneg s m)
      _ = (S.card : ℝ) * ∑ i ∈ S, weight n s m * ‖a i m‖ ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  calc sobolevNormSq n s (fun m => ∑ i ∈ S, a i m)
      ≤ ∑' m, (S.card : ℝ) * ∑ i ∈ S, weight n s m * ‖a i m‖ ^ 2 :=
        Summable.tsum_le_tsum hstep (MemSobolev.finset_sum S ha) hsummable
    _ = S.card * ∑ i ∈ S, sobolevNormSq n s (a i) := by
        rw [tsum_mul_left, Summable.tsum_finsetSum ha]
        rfl
lemma weight_norm_partialCoeff_sq_le (s : ℝ) (j : Fin n) (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) :
    weight n s m * ‖partialCoeff j a m‖ ^ 2 ≤ weight n (s + 1) m * ‖a m‖ ^ 2 := by
  have h1 : ((m j : ℝ)) ^ 2 ≤ 1 + ∑ i, ((m i : ℝ)) ^ 2 := by
    have h2 : ((m j : ℝ)) ^ 2 ≤ ∑ i, ((m i : ℝ)) ^ 2 :=
      Finset.single_le_sum (f := fun i => ((m i : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    linarith
  have h3 : weight n (s + 1) m = weight n s m * (1 + ∑ i, ((m i : ℝ)) ^ 2) := by
    rw [← weight_mul s 1 m]
    simp [weight, Real.rpow_one]
  rw [norm_partialCoeff, mul_pow, sq_abs, h3]
  calc weight n s m * ((m j : ℝ) ^ 2 * ‖a m‖ ^ 2)
      ≤ weight n s m * ((1 + ∑ i, ((m i : ℝ)) ^ 2) * ‖a m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
          (weight_nonneg s m)
    _ = weight n s m * (1 + ∑ i, ((m i : ℝ)) ^ 2) * ‖a m‖ ^ 2 := by ring
lemma memSobolev_partialCoeff {s : ℝ} {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n (s + 1) a)
    (j : Fin n) : MemSobolev n s (partialCoeff j a) := by
  exact Summable.of_nonneg_of_le (fun m => mul_nonneg (weight_nonneg s m) (sq_nonneg _))
    (fun m => weight_norm_partialCoeff_sq_le s j a m) ha
lemma sobolevNormSq_partialCoeff_le {s : ℝ} {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n (s + 1) a)
    (j : Fin n) : sobolevNormSq n s (partialCoeff j a) ≤ sobolevNormSq n (s + 1) a := by
  exact Summable.tsum_le_tsum (fun m => weight_norm_partialCoeff_sq_le s j a m)
    (memSobolev_partialCoeff ha j) ha
theorem memSobolev_of_tendsto_coeff {s : ℝ} {v : ℕ → (Fin n → ℤ) → ℂ} {a : (Fin n → ℤ) → ℂ}
    {M : ℝ} (hv : ∀ p, MemSobolev n s (v p)) (hM : ∀ p, sobolevNormSq n s (v p) ≤ M)
    (hlim : ∀ m, Tendsto (fun p => v p m) atTop (𝓝 (a m))) :
    MemSobolev n s a ∧ sobolevNormSq n s a ≤ M := by
  have hnn : 0 ≤ fun m => weight n s m * ‖a m‖ ^ 2 := fun m =>
    mul_nonneg (weight_nonneg s m) (sq_nonneg _)
  have key : ∀ T : Finset (Fin n → ℤ), ∑ m ∈ T, weight n s m * ‖a m‖ ^ 2 ≤ M := by
    intro T
    have hT : Tendsto (fun p => ∑ m ∈ T, weight n s m * ‖v p m‖ ^ 2) atTop
        (𝓝 (∑ m ∈ T, weight n s m * ‖a m‖ ^ 2)) := by
      exact tendsto_finsetSum _ fun m _ => (((hlim m).norm).pow 2).const_mul _
    refine le_of_tendsto hT ?_
    filter_upwards with p
    calc ∑ m ∈ T, weight n s m * ‖v p m‖ ^ 2 ≤ sobolevNormSq n s (v p) :=
          Summable.sum_le_tsum T
            (fun i _ => mul_nonneg (weight_nonneg s i) (sq_nonneg _)) (hv p)
      _ ≤ M := hM p
  exact ⟨summable_of_sum_le hnn key, Real.tsum_le_of_sum_le hnn key⟩
theorem exists_limit_of_cauchy {s : ℝ} {v : ℕ → (Fin n → ℤ) → ℂ}
    (hv : ∀ p, MemSobolev n s (v p))
    (hc : ∀ ε > 0, ∃ P, ∀ p ≥ P, ∀ q ≥ P, sobolevNormSq n s (fun m => v p m - v q m) ≤ ε) :
    ∃ a : (Fin n → ℤ) → ℂ, MemSobolev n s a ∧
      (∀ m, Tendsto (fun p => v p m) atTop (𝓝 (a m))) ∧
      Tendsto (fun p => sobolevNormSq n s (fun m => v p m - a m)) atTop (𝓝 0) := by
  have hcauchy : ∀ m, CauchySeq (fun p => v p m) := by
    intro m
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨P, hP⟩ := hc (weight n s m * (ε / 2) ^ 2)
      (mul_pos (weight_pos s m) (by positivity))
    refine ⟨P, fun p hp q hq => ?_⟩
    have h1 := hP p hp q hq
    have h2 : weight n s m * ‖v p m - v q m‖ ^ 2 ≤ weight n s m * (ε / 2) ^ 2 :=
      le_trans (weight_mul_norm_sq_le_sobolevNormSq ((hv p).sub (hv q)) m) h1
    have h3 : ‖v p m - v q m‖ ^ 2 ≤ (ε / 2) ^ 2 := le_of_mul_le_mul_left h2 (weight_pos s m)
    have h4 : ‖v p m - v q m‖ ≤ ε / 2 := by
      nlinarith [norm_nonneg (v p m - v q m)]
    calc dist (v p m) (v q m) = ‖v p m - v q m‖ := dist_eq_norm _ _
      _ ≤ ε / 2 := h4
      _ < ε := by linarith
  choose a ha using fun m => cauchySeq_tendsto_of_complete (hcauchy m)
  have key : ∀ ε > 0, ∃ P, ∀ p ≥ P, MemSobolev n s (fun m => v p m - a m) ∧
      sobolevNormSq n s (fun m => v p m - a m) ≤ ε := by
    intro ε hε
    obtain ⟨P, hP⟩ := hc ε hε
    refine ⟨P, fun p hp => ?_⟩
    refine memSobolev_of_tendsto_coeff (v := fun q m => v p m - v (q + P) m) (M := ε)
      (fun q => (hv p).sub (hv (q + P))) (fun q => hP p hp (q + P) (by omega)) (fun m => ?_)
    exact tendsto_const_nhds.sub ((ha m).comp (tendsto_add_atTop_nat P))
  obtain ⟨P₀, hP₀⟩ := key 1 one_pos
  have hmemA : MemSobolev n s a := by
    have h1 := (hP₀ P₀ le_rfl).1
    simpa using (hv P₀).sub h1
  refine ⟨a, hmemA, ha, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP⟩ := key (ε / 2) (by positivity)
  refine ⟨P, fun p hp => ?_⟩
  have h1 := (hP p hp).2
  have h2 := sobolevNormSq_nonneg s (fun m => v p m - a m)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
  linarith
end NashEmbedding.Sobolev
end
end M_Sobolev_Limits

section M_Torus_Perturbation_SeqVector
open scoped BigOperators
open Filter Topology NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding
abbrev VecSeq (n N : ℕ) := Fin N → (Fin n → ℤ) → ℂ
variable {n N : ℕ}
def VMem (n N : ℕ) (s : ℝ) (v : VecSeq n N) : Prop := ∀ α, MemSobolev n s (v α)
def vecNormSq (n N : ℕ) (s : ℝ) (v : VecSeq n N) : ℝ := ∑ α, sobolevNormSq n s (v α)
lemma vecNormSq_nonneg (s : ℝ) (v : VecSeq n N) : 0 ≤ vecNormSq n N s v :=
  Finset.sum_nonneg fun α _ => sobolevNormSq_nonneg s (v α)
lemma sobolevNormSq_le_vecNormSq (s : ℝ) (v : VecSeq n N) (α : Fin N) :
    sobolevNormSq n s (v α) ≤ vecNormSq n N s v :=
  Finset.single_le_sum (fun β _ => sobolevNormSq_nonneg s (v β)) (Finset.mem_univ α)
lemma VMem.mono {s t : ℝ} {v : VecSeq n N} (hv : VMem n N t v) (hst : s ≤ t) : VMem n N s v :=
  fun α => (hv α).mono hst
lemma vecNormSq_mono {s t : ℝ} {v : VecSeq n N} (hv : VMem n N t v) (hst : s ≤ t) :
    vecNormSq n N s v ≤ vecNormSq n N t v :=
  Finset.sum_le_sum fun α _ => sobolevNormSq_mono (hv α) hst
lemma vmem_zero (s : ℝ) : VMem n N s (0 : VecSeq n N) := fun _ => memSobolev_zero s
lemma vecNormSq_zero (s : ℝ) : vecNormSq n N s (0 : VecSeq n N) = 0 := by
  unfold vecNormSq
  exact Finset.sum_eq_zero fun α _ => sobolevNormSq_zero s
lemma VMem.add {s : ℝ} {v w : VecSeq n N} (hv : VMem n N s v) (hw : VMem n N s w) :
    VMem n N s (v + w) :=
  fun α => (hv α).add (hw α)
lemma VMem.sub {s : ℝ} {v w : VecSeq n N} (hv : VMem n N s v) (hw : VMem n N s w) :
    VMem n N s (v - w) :=
  fun α => (hv α).sub (hw α)
lemma VMem.neg {s : ℝ} {v : VecSeq n N} (hv : VMem n N s v) : VMem n N s (-v) :=
  fun α => (hv α).neg
lemma VMem.finset_sum {ι : Type*} {s : ℝ} (S : Finset ι) {v : ι → VecSeq n N}
    (hv : ∀ i ∈ S, VMem n N s (v i)) : VMem n N s (∑ i ∈ S, v i) := by
  intro α
  have := MemSobolev.finset_sum (n := n) (s := s) S (a := fun i => v i α) (fun i hi => hv i hi α)
  have h : ((∑ i ∈ S, v i) α) = fun m => ∑ i ∈ S, v i α m := by
    funext m; simp [Finset.sum_apply]
  rw [h]; exact this
lemma vecNormSq_add_le {s : ℝ} {v w : VecSeq n N} (hv : VMem n N s v) (hw : VMem n N s w) :
    vecNormSq n N s (v + w) ≤ 2 * vecNormSq n N s v + 2 * vecNormSq n N s w := by
  unfold vecNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun α _ => sobolevNormSq_add_le (hv α) (hw α)
lemma vecNormSq_neg (s : ℝ) (v : VecSeq n N) : vecNormSq n N s (-v) = vecNormSq n N s v := by
  unfold vecNormSq
  exact Finset.sum_congr rfl fun α _ => sobolevNormSq_neg s (v α)
lemma vecNormSq_finset_sum_le {ι : Type*} {s : ℝ} (S : Finset ι) {v : ι → VecSeq n N}
    (hv : ∀ i ∈ S, VMem n N s (v i)) :
    vecNormSq n N s (∑ i ∈ S, v i) ≤ S.card * ∑ i ∈ S, vecNormSq n N s (v i) := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun α _ => ?_
  have := sobolevNormSq_finset_sum_le (n := n) (s := s) S (a := fun i => v i α)
    (fun i hi => hv i hi α)
  rw [Finset.mul_sum] at this
  have h : ((∑ i ∈ S, v i) α) = fun m => ∑ i ∈ S, v i α m := by
    funext m; simp [Finset.sum_apply]
  rw [h]; exact this
lemma tendsto_coeff_of_tendsto_vecNormSq {s : ℝ} {u : ℕ → VecSeq n N} {a : VecSeq n N}
    (hu : ∀ p, VMem n N s (u p)) (ha : VMem n N s a)
    (h : Tendsto (fun p => vecNormSq n N s (u p - a)) atTop (𝓝 0)) (α : Fin N) (m : Fin n → ℤ) :
    Tendsto (fun p => u p α m) atTop (𝓝 (a α m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw := weight_pos (n := n) s m
  have hle : ∀ p, ‖u p α m - a α m‖ ^ 2 ≤ vecNormSq n N s (u p - a) / weight n s m := by
    intro p
    rw [le_div_iff₀ hw, mul_comm]
    exact le_trans (weight_mul_norm_sq_le_sobolevNormSq ((hu p α).sub (ha α)) m)
      (sobolevNormSq_le_vecNormSq s (u p - a) α)
  have h2 : Tendsto (fun p => ‖u p α m - a α m‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun p => sq_nonneg _) hle ?_
    simpa using h.div_const (weight n s m)
  have h3 : Tendsto (fun p => Real.sqrt (‖u p α m - a α m‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Real.sqrt_sq (norm_nonneg _)] using h3
theorem vmem_of_tendsto_coeff {s : ℝ} {u : ℕ → VecSeq n N} {a : VecSeq n N} {M : ℝ}
    (hu : ∀ p, VMem n N s (u p)) (hM : ∀ p, vecNormSq n N s (u p) ≤ M)
    (hlim : ∀ α m, Tendsto (fun p => u p α m) atTop (𝓝 (a α m))) :
    VMem n N s a ∧ vecNormSq n N s a ≤ M := by
  have hα : ∀ α, MemSobolev n s (a α) ∧ sobolevNormSq n s (a α) ≤ M := fun α =>
    memSobolev_of_tendsto_coeff (fun p => hu p α)
      (fun p => le_trans (sobolevNormSq_le_vecNormSq s (u p) α) (hM p)) (hlim α)
  refine ⟨fun α => (hα α).1, ?_⟩
  set g : (Fin n → ℤ) → ℝ := fun m => ∑ α, weight n s m * ‖a α m‖ ^ 2 with hg
  have hg0 : 0 ≤ g := fun m => Finset.sum_nonneg fun α _ =>
    mul_nonneg (weight_nonneg s m) (sq_nonneg _)
  have hsum : ∀ F : Finset (Fin n → ℤ), ∑ m ∈ F, g m ≤ M := by
    intro F
    have hpt : Tendsto (fun p => ∑ m ∈ F, ∑ α, weight n s m * ‖u p α m‖ ^ 2) atTop
        (𝓝 (∑ m ∈ F, g m)) := by
      refine tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun α _ => ?_
      exact ((hlim α m).norm.pow 2).const_mul _
    refine le_of_tendsto hpt (Filter.Eventually.of_forall fun p => ?_)
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (hM p)
    exact (hu p α).sum_le_tsum F (fun m _ => mul_nonneg (weight_nonneg s m) (sq_nonneg _))
  have hgs : Summable g := summable_of_sum_le hg0 hsum
  have : vecNormSq n N s a = ∑' m, g m := by
    unfold vecNormSq sobolevNormSq
    rw [hg, Summable.tsum_finsetSum fun α _ => (hα α).1]
  rw [this]
  exact hgs.tsum_le_of_sum_le hsum
theorem exists_limit_of_cauchy_vec {s : ℝ} {u : ℕ → VecSeq n N}
    (hu : ∀ p, VMem n N s (u p))
    (hc : ∀ ε > 0, ∃ P, ∀ p ≥ P, ∀ q ≥ P, vecNormSq n N s (u p - u q) ≤ ε) :
    ∃ a : VecSeq n N, VMem n N s a ∧
      (∀ α m, Tendsto (fun p => u p α m) atTop (𝓝 (a α m))) ∧
      Tendsto (fun p => vecNormSq n N s (u p - a)) atTop (𝓝 0) := by
  have hα : ∀ α, ∃ b : (Fin n → ℤ) → ℂ, MemSobolev n s b ∧
      (∀ m, Tendsto (fun p => u p α m) atTop (𝓝 (b m))) ∧
      Tendsto (fun p => sobolevNormSq n s (fun m => u p α m - b m)) atTop (𝓝 0) := by
    intro α
    refine exists_limit_of_cauchy (fun p => hu p α) fun ε hε => ?_
    obtain ⟨P, hP⟩ := hc ε hε
    exact ⟨P, fun p hp q hq => le_trans (sobolevNormSq_le_vecNormSq s (u p - u q) α) (hP p hp q hq)⟩
  choose b hb using hα
  refine ⟨b, fun α => (hb α).1, fun α => (hb α).2.1, ?_⟩
  unfold vecNormSq
  have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun α _ => (hb α).2.2
  simpa [← Pi.sub_apply] using this
end NashEmbedding
end
end M_Torus_Perturbation_SeqVector

section M_Torus_Perturbation_GuntherIteration
open scoped BigOperators
open Filter Topology NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding
variable {n N : ℕ}
structure IterHyp (n N : ℕ) (r : ℕ) (c : VecSeq n N)
    (B : VecSeq n N → VecSeq n N → VecSeq n N) (A A' : ℝ) (Bk : ℕ → ℝ) : Prop where
  A_nonneg : 0 ≤ A
  A'_nonneg : 0 ≤ A'
  Bk_nonneg : ∀ k, 0 ≤ Bk k
  c_mem : ∀ k : ℕ, VMem n N k c
  B_mem : ∀ k : ℕ, r ≤ k → ∀ v w, VMem n N k v → VMem n N k w → VMem n N k (B v w)
  E1 : ∀ v w, VMem n N r v → VMem n N r w →
    vecNormSq n N r (B v w) ≤ A * vecNormSq n N r v * vecNormSq n N r w
  E2 : ∀ k : ℕ, r < k → ∀ v w, VMem n N k v → VMem n N k w →
    vecNormSq n N k (B v w) ≤
      A' * (vecNormSq n N k v * vecNormSq n N r w + vecNormSq n N r v * vecNormSq n N k w)
      + Bk k * (vecNormSq n N ((k - 1 : ℕ) : ℝ) v * vecNormSq n N r w
                + vecNormSq n N r v * vecNormSq n N ((k - 1 : ℕ) : ℝ) w
                + vecNormSq n N r v * vecNormSq n N r w)
  polar : ∀ v w, VMem n N r v → VMem n N r w → B v v - B w w = B (v - w) v + B w (v - w)
def iter (c : VecSeq n N) (B : VecSeq n N → VecSeq n N → VecSeq n N) : ℕ → VecSeq n N
  | 0 => 0
  | p + 1 => c + B (iter c B p) (iter c B p)
section
variable {r : ℕ} {c : VecSeq n N} {B : VecSeq n N → VecSeq n N → VecSeq n N} {A A' : ℝ}
  {Bk : ℕ → ℝ} (h : IterHyp n N r c B A A' Bk)
include h
lemma iter_mem (k : ℕ) (hk : r ≤ k) : ∀ p, VMem n N k (iter c B p)
  | 0 => vmem_zero _
  | p + 1 => (h.c_mem k).add (h.B_mem k hk _ _ (iter_mem k hk p) (iter_mem k hk p))
variable {ρ : ℝ} (hρ : 0 < ρ) (hA : 4 * A * ρ ≤ 1 / 4) (hA' : 4 * A' * ρ ≤ 1 / 2)
  (hc : 4 * vecNormSq n N r c ≤ ρ)
include hρ hA hc
lemma iter_ball : ∀ p, vecNormSq n N r (iter c B p) ≤ ρ
  | 0 => by rw [iter, vecNormSq_zero]; exact hρ.le
  | p + 1 => by
    have hm := iter_mem h r le_rfl p
    have hprev := iter_ball p
    have hBm := h.B_mem r le_rfl _ _ hm hm
    have h1 := vecNormSq_add_le (h.c_mem r) hBm
    have h2 := h.E1 _ _ hm hm
    have h0 := vecNormSq_nonneg (r : ℝ) (iter c B p)
    have h3 : A * vecNormSq n N r (iter c B p) * vecNormSq n N r (iter c B p) ≤ A * ρ * ρ := by
      have := mul_le_mul hprev hprev h0 hρ.le
      nlinarith [h.A_nonneg]
    rw [iter]
    nlinarith
omit hρ hc in
lemma iter_contract_step (p q : ℕ)
    (hp : vecNormSq n N r (iter c B p) ≤ ρ) (hq : vecNormSq n N r (iter c B q) ≤ ρ) :
    vecNormSq n N r (iter c B (p + 1) - iter c B (q + 1)) ≤
      (1 / 4) * vecNormSq n N r (iter c B p - iter c B q) := by
  have hmp := iter_mem h r le_rfl p
  have hmq := iter_mem h r le_rfl q
  have hd := hmp.sub hmq
  have heq : iter c B (p + 1) - iter c B (q + 1)
      = B (iter c B p - iter c B q) (iter c B p) + B (iter c B q) (iter c B p - iter c B q) := by
    simp only [iter]
    rw [add_sub_add_left_eq_sub]
    exact h.polar _ _ hmp hmq
  rw [heq]
  have hB1 := h.B_mem r le_rfl _ _ hd hmp
  have hB2 := h.B_mem r le_rfl _ _ hmq hd
  have h1 := vecNormSq_add_le hB1 hB2
  have h2 := h.E1 _ _ hd hmp
  have h3 := h.E1 _ _ hmq hd
  have hd0 := vecNormSq_nonneg (r : ℝ) (iter c B p - iter c B q)
  have h4 : A * vecNormSq n N r (iter c B p - iter c B q) * vecNormSq n N r (iter c B p)
      ≤ A * ρ * vecNormSq n N r (iter c B p - iter c B q) := by
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg h.A_nonneg hd0)
    linarith [this]
  have h5 : A * vecNormSq n N r (iter c B q) * vecNormSq n N r (iter c B p - iter c B q)
      ≤ A * ρ * vecNormSq n N r (iter c B p - iter c B q) := by
    have := mul_le_mul_of_nonneg_left hq h.A_nonneg
    exact mul_le_mul_of_nonneg_right this hd0
  nlinarith
lemma iter_contract (p q : ℕ) : ∀ j : ℕ,
    vecNormSq n N r (iter c B (p + j) - iter c B (q + j)) ≤
      (1 / 4) ^ j * vecNormSq n N r (iter c B p - iter c B q)
  | 0 => by simp
  | j + 1 => by
    have hstep := iter_contract_step h hA (p + j) (q + j)
      (iter_ball h hρ hA hc _) (iter_ball h hρ hA hc _)
    have ih := iter_contract p q j
    calc vecNormSq n N r (iter c B (p + (j + 1)) - iter c B (q + (j + 1)))
        = vecNormSq n N r (iter c B (p + j + 1) - iter c B (q + j + 1)) := by
          rw [add_assoc, add_assoc]
      _ ≤ (1 / 4) * vecNormSq n N r (iter c B (p + j) - iter c B (q + j)) := hstep
      _ ≤ (1 / 4) * ((1 / 4) ^ j * vecNormSq n N r (iter c B p - iter c B q)) := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 4) ^ (j + 1) * vecNormSq n N r (iter c B p - iter c B q) := by ring
lemma iter_cauchy_bound (P p q : ℕ) (hp : P ≤ p) (hq : P ≤ q) :
    vecNormSq n N r (iter c B p - iter c B q) ≤ (1 / 4) ^ P * ρ := by
  have key : ∀ p q : ℕ, P ≤ p → p ≤ q →
      vecNormSq n N r (iter c B p - iter c B q) ≤ (1 / 4) ^ P * ρ := by
    intro p q hp hpq
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpq
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
    have h1 := iter_contract h hρ hA hc 0 j (P + i)
    rw [zero_add, add_comm j (P + i)] at h1
    have h2 : vecNormSq n N r (iter c B 0 - iter c B j) ≤ ρ := by
      rw [iter, zero_sub, vecNormSq_neg]; exact iter_ball h hρ hA hc j
    have h3 : ((1 : ℝ) / 4) ^ (P + i) ≤ (1 / 4) ^ P :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right P i)
    calc vecNormSq n N r (iter c B (P + i) - iter c B (P + i + j))
        ≤ (1 / 4) ^ (P + i) * vecNormSq n N r (iter c B 0 - iter c B j) := h1
      _ ≤ (1 / 4) ^ P * ρ := mul_le_mul h3 h2 (vecNormSq_nonneg _ _) (by positivity)
  rcases le_total p q with hpq | hqp
  · exact key p q hp hpq
  · have := key q p hq hqp
    rwa [← vecNormSq_neg, neg_sub] at this
lemma iter_cauchy (ε : ℝ) (hε : 0 < ε) :
    ∃ P, ∀ p ≥ P, ∀ q ≥ P, vecNormSq n N r (iter c B p - iter c B q) ≤ ε := by
  obtain ⟨P, hP⟩ := exists_pow_lt_of_lt_one (div_pos hε hρ) (by norm_num : (1 : ℝ) / 4 < 1)
  refine ⟨P, fun p hp q hq => ?_⟩
  calc vecNormSq n N r (iter c B p - iter c B q) ≤ (1 / 4) ^ P * ρ :=
        iter_cauchy_bound h hρ hA hc P p q hp hq
    _ ≤ (ε / ρ) * ρ := mul_le_mul_of_nonneg_right hP.le hρ.le
    _ = ε := div_mul_cancel₀ ε hρ.ne'
include hA' in
lemma iter_bounded (k : ℕ) (hk : r ≤ k) : ∃ M : ℝ, ∀ p, vecNormSq n N k (iter c B p) ≤ M := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨ρ, iter_ball h hρ hA hc⟩
  | succ k hrk ih =>
    obtain ⟨M, hM⟩ := ih
    have hM0 : 0 ≤ M := le_trans (vecNormSq_nonneg _ _) (hM 0)
    have hlt : r < k + 1 := Nat.lt_succ_of_le hrk
    set D : ℝ := 2 * vecNormSq n N (k + 1 : ℕ) c + 4 * Bk (k + 1) * ρ * M
      + 2 * Bk (k + 1) * ρ * ρ with hD
    have hD0 : 0 ≤ D := by
      have := vecNormSq_nonneg ((k + 1 : ℕ) : ℝ) c
      have := h.Bk_nonneg (k + 1)
      positivity
    refine ⟨2 * D, ?_⟩
    intro p
    induction p with
    | zero => rw [iter, vecNormSq_zero]; linarith
    | succ p ih =>
      have hm := iter_mem h (k + 1) hlt.le p
      have hBm := h.B_mem (k + 1) hlt.le _ _ hm hm
      have h1 := vecNormSq_add_le (h.c_mem (k + 1)) hBm
      have h2 := h.E2 (k + 1) hlt _ _ hm hm
      rw [Nat.add_sub_cancel] at h2
      have hball := iter_ball h hρ hA hc p
      have hMk := hM p
      have hx0 := vecNormSq_nonneg ((k + 1 : ℕ) : ℝ) (iter c B p)
      have hk0 := vecNormSq_nonneg (k : ℝ) (iter c B p)
      have hr0 := vecNormSq_nonneg (r : ℝ) (iter c B p)
      have htop : A' * (vecNormSq n N (k + 1 : ℕ) (iter c B p) * vecNormSq n N r (iter c B p)
          + vecNormSq n N r (iter c B p) * vecNormSq n N (k + 1 : ℕ) (iter c B p))
          ≤ 2 * A' * ρ * vecNormSq n N (k + 1 : ℕ) (iter c B p) := by
        have := mul_le_mul_of_nonneg_left hball (mul_nonneg h.A'_nonneg hx0)
        nlinarith
      have hlow : Bk (k + 1) * (vecNormSq n N k (iter c B p) * vecNormSq n N r (iter c B p)
          + vecNormSq n N r (iter c B p) * vecNormSq n N k (iter c B p)
          + vecNormSq n N r (iter c B p) * vecNormSq n N r (iter c B p))
          ≤ 2 * Bk (k + 1) * ρ * M + Bk (k + 1) * ρ * ρ := by
        have hBk := h.Bk_nonneg (k + 1)
        have h6 := mul_le_mul hMk hball hr0 hM0
        have h7 := mul_le_mul hball hball hr0 hρ.le
        nlinarith
      rw [iter]
      nlinarith
end
theorem exists_fixed_point {r : ℕ} {c : VecSeq n N} {B : VecSeq n N → VecSeq n N → VecSeq n N}
    {A A' : ℝ} {Bk : ℕ → ℝ} (h : IterHyp n N r c B A A' Bk)
    {ρ : ℝ} (hρ : 0 < ρ) (hA : 4 * A * ρ ≤ 1 / 4) (hA' : 4 * A' * ρ ≤ 1 / 2)
    (hc : 4 * vecNormSq n N r c ≤ ρ)
    (P : VecSeq n N → Prop) (hP0 : P 0) (hPT : ∀ v, P v → P (c + B v v))
    (hPlim : ∀ (u : ℕ → VecSeq n N) (a : VecSeq n N), (∀ p, P (u p)) →
      (∀ α m, Tendsto (fun p => u p α m) atTop (𝓝 (a α m))) → P a) :
    ∃ v : VecSeq n N, (∀ k : ℕ, VMem n N k v) ∧ v = c + B v v ∧ vecNormSq n N r v ≤ ρ ∧ P v := by
  obtain ⟨v, hvmem, hvlim, hvconv⟩ := exists_limit_of_cauchy_vec (iter_mem h r le_rfl)
    (iter_cauchy h hρ hA hc)
  have hball : vecNormSq n N r v ≤ ρ :=
    (vmem_of_tendsto_coeff (iter_mem h r le_rfl) (iter_ball h hρ hA hc) hvlim).2
  refine ⟨v, ?_, ?_, hball, ?_⟩
  ·
    intro k
    rcases le_or_gt r k with hk | hk
    · obtain ⟨M, hM⟩ := iter_bounded h hρ hA hA' hc k hk
      exact (vmem_of_tendsto_coeff (iter_mem h k hk) hM hvlim).1
    · exact hvmem.mono (by exact_mod_cast hk.le)
  ·
    have hTmem : VMem n N r (c + B v v) := (h.c_mem r).add (h.B_mem r le_rfl _ _ hvmem hvmem)
    have hTconv : Tendsto (fun p => vecNormSq n N r (iter c B (p + 1) - (c + B v v))) atTop (𝓝
        0) := by
      have hbnd : ∀ p, vecNormSq n N r (iter c B (p + 1) - (c + B v v))
          ≤ 4 * A * ρ * vecNormSq n N r (iter c B p - v) := by
        intro p
        have hmp := iter_mem h r le_rfl p
        have hd := hmp.sub hvmem
        have heq : iter c B (p + 1) - (c + B v v)
            = B (iter c B p - v) (iter c B p) + B v (iter c B p - v) := by
          simp only [iter]
          rw [add_sub_add_left_eq_sub]
          exact h.polar _ _ hmp hvmem
        rw [heq]
        have h1 := vecNormSq_add_le (h.B_mem r le_rfl _ _ hd hmp) (h.B_mem r le_rfl _ _ hvmem hd)
        have h2 := h.E1 _ _ hd hmp
        have h3 := h.E1 _ _ hvmem hd
        have hd0 := vecNormSq_nonneg (r : ℝ) (iter c B p - v)
        have hp := iter_ball h hρ hA hc p
        have h4 : A * vecNormSq n N r (iter c B p - v) * vecNormSq n N r (iter c B p)
            ≤ A * ρ * vecNormSq n N r (iter c B p - v) := by
          have := mul_le_mul_of_nonneg_left hp (mul_nonneg h.A_nonneg hd0)
          linarith [this]
        have h5 : A * vecNormSq n N r v * vecNormSq n N r (iter c B p - v)
            ≤ A * ρ * vecNormSq n N r (iter c B p - v) := by
          have := mul_le_mul_of_nonneg_left hball h.A_nonneg
          exact mul_le_mul_of_nonneg_right this hd0
        nlinarith
      refine squeeze_zero (fun p => vecNormSq_nonneg _ _) hbnd ?_
      simpa using hvconv.const_mul (4 * A * ρ)
    funext α m
    have hcoef : Tendsto (fun p => iter c B (p + 1) α m) atTop (𝓝 ((c + B v v) α m)) :=
      tendsto_coeff_of_tendsto_vecNormSq (fun p => iter_mem h r le_rfl (p + 1)) hTmem hTconv α m
    have hcoef' : Tendsto (fun p => iter c B (p + 1) α m) atTop (𝓝 (v α m)) :=
      (hvlim α m).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hcoef' hcoef
  ·
    have hPiter : ∀ p, P (iter c B p) := by
      intro p
      induction p with
      | zero => exact hP0
      | succ p ih => exact hPT _ ih
    exact hPlim _ v hPiter hvlim
end NashEmbedding
end
end M_Torus_Perturbation_GuntherIteration

section M_Sobolev_FourierSynthesis
open scoped BigOperators Real
open NashEmbedding.Sobolev Complex
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
def fourierSynthesis (n : ℕ) (a : (Fin n → ℤ) → ℂ) (θ : Fin n → ℝ) : ℂ :=
  ∑' m : Fin n → ℤ, a m * fourierExp n m θ
lemma fourierExp_inner_eq (m m₀ : Fin n → ℤ) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)),
      fourierExp n m θ * starRingEnd ℂ (fourierExp n m₀ θ) =
    if m = m₀ then ((2 * π) ^ n : ℝ) else 0 := by
  split_ifs with h;
  · simp +decide only [Algebra.mul_smul_comm, mul_one, fourierExp, ofReal_sum, ofReal_mul,
    ofReal_intCast, ← h, ofReal_pow, ofReal_ofNat];
    norm_num [ Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp ];
    erw [ MeasureTheory.measureReal_def ];
    erw [ Real.volume_Icc_pi ]; norm_num [ mul_comm ];
    rw [ ENNReal.toReal_ofReal ( by positivity ) ]; norm_num;
  ·
    obtain ⟨j, hj⟩ : ∃ j : Fin n, m j ≠ m₀ j := by
      exact Function.ne_iff.mp h;
    have h_prod : ∫ θ : Fin n → ℝ in Set.Icc (0 : Fin n → ℝ) (2 * Real.pi • 1), Complex.exp
        (Complex.I * ∑ i : Fin n, ((m i - m₀ i) : ℂ) * θ i) = ∏ i : Fin n, ∫ θ : ℝ in Set.Icc 0
        (2 * Real.pi), Complex.exp (Complex.I * ((m i - m₀ i) : ℂ) * θ) := by
      have h_prod : ∫ θ : Fin n → ℝ in Set.Icc (0 : Fin n → ℝ) (2 * Real.pi • 1), Complex.exp
          (Complex.I * ∑ i : Fin n, ((m i - m₀ i) : ℂ) * θ i) = ∫ θ : Fin n → ℝ, (∏ i : Fin n,
          (if 0 ≤ θ i ∧ θ i ≤ 2 * Real.pi then Complex.exp (Complex.I * ((m i - m₀ i) : ℂ) * θ
          i) else 0)) := by
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator, Pi.le_def,
            forall_and ];
        congr with x; split_ifs <;> simp_all +decide only [ne_eq, mul_comm, and_self,
          ↓reduceIte, mul_left_comm, not_and, not_forall, not_le, Finset.prod_ite,
          Finset.prod_const, zero_eq_mul, pow_eq_zero_iff', Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_univ,  not_lt, forall_const, true_and];
        · rw [ ← Complex.exp_sum, Finset.mul_sum _ _ _ ];
        · grind;
      have h_prod : ∀ (f : Fin n → ℝ → ℂ), (∫ θ : Fin n → ℝ, ∏ i : Fin n, f i (θ i)) = ∏ i : Fin
          n, ∫ θ : ℝ, f i θ := by
        exact fun f => MeasureTheory.integral_fin_nat_prod_volume_eq_prod f;
      convert h_prod ( fun i θ => if 0 ≤ θ ∧ θ ≤ 2 * Real.pi then Complex.exp ( Complex.I * ( m
          i - m₀ i ) * θ ) else 0 ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
      exact Finset.prod_congr rfl fun _ _ => by rw [ ← MeasureTheory.integral_indicator ] <;>
          norm_num [ Set.indicator ];
    have h_integral_zero : ∀ j : Fin n, m j ≠ m₀ j → ∫ θ : ℝ in Set.Icc 0 (2 * Real.pi),
        Complex.exp (Complex.I * ((m j - m₀ j) : ℂ) * θ) = 0 := by
      intro j hj; rw [ MeasureTheory.integral_Icc_eq_integral_Ioc, ←
          intervalIntegral.integral_of_le Real.two_pi_pos.le ];
      have := @integral_exp_mul_complex 0 ( 2 * Real.pi );
      convert this ( show ( I * ( m j - m₀ j : ℂ ) ) ≠ 0 from mul_ne_zero Complex.I_ne_zero <|
          sub_ne_zero_of_ne <| mod_cast hj ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); norm_num;
      exact Eq.symm ( div_eq_zero_iff.mpr <| Or.inl <| sub_eq_zero.mpr <|
          Complex.exp_eq_one_iff.mpr ⟨ m j - m₀ j, by push_cast; ring ⟩ );
    convert h_prod using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    · unfold fourierExp; norm_num [ Complex.exp_add, Complex.exp_neg, mul_sub, sub_mul,
        Finset.sum_sub_distrib ];
      norm_num [ Complex.exp_sub, Complex.exp_neg, Complex.exp_conj ];
      norm_num [ div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.norm_exp ];
    · rw [ Finset.prod_eq_zero ( Finset.mem_univ j ) ( h_integral_zero j hj ) ]; norm_num
lemma fourierSynthesis_inner
    {a : (Fin n → ℤ) → ℂ} (ha : Summable (fun m => ‖a m‖))
    (m₀ : Fin n → ℤ) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)),
      fourierSynthesis n a θ * starRingEnd ℂ (fourierExp n m₀ θ) =
    ((2 * π) ^ n : ℝ) * a m₀ := by
  have h_expand : ∫ θ in Set.Icc (0 : Fin n → ℝ) (2 * Real.pi • (1 : Fin n → ℝ)),
      fourierSynthesis n a θ * (starRingEnd ℂ) (fourierExp n m₀ θ) = ∑' m : Fin n → ℤ, a m * ∫ θ
      in Set.Icc (0 : Fin n → ℝ) (2 * Real.pi • (1 : Fin n → ℝ)), fourierExp n m θ *
      (starRingEnd ℂ) (fourierExp n m₀ θ) := by
    simp +decide only [fourierSynthesis, ← MeasureTheory.integral_const_mul];
    rw [ ← MeasureTheory.integral_tsum ];
    · simp +decide only [← tsum_mul_right, ← mul_assoc];
    · intro m; apply_rules [ Continuous.aestronglyMeasurable, Continuous.mul, continuous_const ];
      · exact Complex.continuous_exp.comp <| Continuous.mul continuous_const <| by continuity;
      · exact Complex.continuous_conj.comp ( Complex.continuous_exp.comp <| by continuity );
    · refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum
          (g := fun m => ENNReal.ofReal (‖a m‖ * (2 * Real.pi) ^ n)) (fun m => ?_)) ?_)
      · refine le_trans (MeasureTheory.lintegral_mono
            (g := fun _ => ENNReal.ofReal ‖a m‖) (fun x => ?_)) ?_
        · rw [ ENNReal.le_ofReal_iff_toReal_le ] <;> norm_num [ norm_fourierExp ];
          finiteness;
        · simp +decide only [Algebra.mul_smul_comm, mul_one, ofReal_norm,
          MeasureTheory.lintegral_const, MeasurableSet.univ,
          MeasureTheory.Measure.restrict_apply, Set.univ_inter, Real.volume_Icc_pi, Pi.smul_apply,
          Pi.ofNat_apply, smul_eq_mul,  sub_zero, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, mul_pow, norm_nonneg, ENNReal.ofReal_mul,
          Nat.ofNat_nonneg, pow_nonneg, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat];
          rw [ ENNReal.ofReal_mul ( by positivity ), ENNReal.ofReal_pow ( by positivity ) ];
              ring_nf; norm_num;
      · rw [ ← ENNReal.ofReal_tsum_of_nonneg ] <;> norm_num;
        · exact fun m => mul_nonneg ( norm_nonneg _ ) ( pow_nonneg ( by positivity ) _ );
        · exact ha.mul_right _;
  rw [ h_expand, tsum_eq_single m₀ ];
  · rw [ mul_comm, fourierExp_inner_eq ]; norm_num;
  · intro m hm; rw [ fourierExp_inner_eq m m₀ ] ; aesop;
end NashEmbedding.Sobolev
end
end M_Sobolev_FourierSynthesis

section M_Sobolev_CompactInclusion
open scoped BigOperators
open NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
end NashEmbedding.Sobolev
end
end M_Sobolev_CompactInclusion

section M_Sobolev_Distribution
open scoped BigOperators ComplexConjugate
open Complex Real NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
lemma starRingEnd_fourierExp (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    starRingEnd ℂ (fourierExp n m θ) = fourierExp n (-m) θ := by
  unfold fourierExp;
  norm_num [ Complex.ext_iff, Complex.exp_re, Complex.exp_im ]
def stdFourierCoeff (n : ℕ) (f : (Fin n → ℝ) → ℂ) (m : Fin n → ℤ) : ℂ :=
  (((2 * π : ℝ) ^ n : ℝ) : ℂ)⁻¹ *
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)),
      f θ * fourierExp n (-m) θ
theorem stdFourierCoeff_fourierSynthesis
    {a : (Fin n → ℤ) → ℂ} (ha : Summable (fun m => ‖a m‖))
    (m : Fin n → ℤ) :
    stdFourierCoeff n (fourierSynthesis n a) m = a m := by
  convert congr_arg ( fun x : ℂ => ( ( 2 * Real.pi ) ^ n : ℂ ) ⁻¹ * x ) ( fourierSynthesis_inner
      ha m ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
  · simp +decide [ stdFourierCoeff, starRingEnd_fourierExp ];
  · norm_num [ ← mul_assoc, Real.pi_ne_zero ]
end NashEmbedding.Sobolev
end
end M_Sobolev_Distribution

section M_Sobolev_Multiplication
open scoped BigOperators ComplexConjugate
open Complex Real NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
lemma weight_neg (t : ℝ) (m : Fin n → ℤ) : weight n t (-m) = weight n t m := by
  unfold weight; norm_num;
lemma conv_abs_summable
    {f g : (Fin n → ℤ) → ℝ}
    (hf_nn : ∀ m, 0 ≤ f m) (hg_nn : ∀ m, 0 ≤ g m)
    (hf : Summable f) (hg_sq : Summable (fun m => g m ^ 2))
    (m : Fin n → ℤ) :
    Summable (fun i => f i * g (m - i)) := by
  refine .of_nonneg_of_le ( fun i => mul_nonneg ( hf_nn i ) ( hg_nn _ ) ) ( fun i => ?_ ) (
      hf.mul_right ( Real.sqrt ( ∑' m, g m ^ 2 ) ) );
  exact mul_le_mul_of_nonneg_left ( Real.le_sqrt_of_sq_le ( Summable.le_tsum ( hg_sq ) ( m - i )
      ( fun _ _ => sq_nonneg _ ) ) ) ( hf_nn i )
lemma young_joint_summable (f g : (Fin n → ℤ) → ℝ)
    (hf : Summable f) (hg_sq : Summable (fun m => g m ^ 2)) :
    Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) => f p.2 * g (p.1 - p.2) ^ 2) := by
  have hprod : Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      f p.1 * g p.2 ^ 2) := by
    exact .of_norm <| by simpa using Summable.mul_norm hf.norm hg_sq.norm
  exact hprod.comp_injective
    (show Function.Injective (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      (p.2, p.1 - p.2)) from fun p q h => by
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      have hb : b = d := congrArg Prod.fst h
      have ha : a - b = c - d := congrArg Prod.snd h
      simp only [hb, sub_left_inj] at ha
      exact Prod.ext ha hb)
lemma young_fubini (f g : (Fin n → ℤ) → ℝ)
    (hf : Summable f) (hg_sq : Summable (fun m => g m ^ 2)) :
    ∑' m, ∑' i, f i * g (m - i) ^ 2 = ∑' i, f i * ∑' m, g (m - i) ^ 2 := by
  calc
    _ = ∑' i, ∑' m, f i * g (m - i) ^ 2 :=
      (Summable.tsum_comm (f := fun m i => f i * g (m - i) ^ 2)
        (young_joint_summable f g hf hg_sq)).symm
    _ = _ := tsum_congr fun i => tsum_mul_left
theorem young_conv_sq_bound
    {f g : (Fin n → ℤ) → ℝ}
    (hf_nn : ∀ m, 0 ≤ f m) (hg_nn : ∀ m, 0 ≤ g m)
    (hf : Summable f) (hg_sq : Summable (fun m => g m ^ 2)) :
    Summable (fun m => (∑' i, f i * g (m - i)) ^ 2) ∧
    ∑' m, (∑' i, f i * g (m - i)) ^ 2 ≤
      (∑' i, f i) ^ 2 * ∑' m, g m ^ 2 := by
  have h_conv_abs_summable : ∀ m, Summable (fun i => f i * g (m - i)) := by
    intro m
    apply conv_abs_summable hf_nn hg_nn hf hg_sq m;
  have h_cauchy_schwarz : ∀ m, (∑' i, f i * g (m - i)) ^ 2 ≤ (∑' i, f i) * (∑' i, f i * g (m -
      i) ^ 2) := by
    intro m;
    have h_cauchy_schwarz : ∀ (u v : (Fin n → ℤ) → ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
        Summable (fun i => u i) → Summable (fun i => u i * v i ^ 2) → (∑' i, u i * v i) ^ 2 ≤
        (∑' i, u i) * (∑' i, u i * v i ^ 2) := by
      intros u v hu hv hu_sum hv_sum
      have h_cauchy_schwarz : ∀ (N : Finset (Fin n → ℤ)), (∑ i ∈ N, u i * v i) ^ 2 ≤ (∑ i ∈ N, u
          i) * (∑ i ∈ N, u i * v i ^ 2) := by
        intro N;
        have h_cauchy_schwarz : ∀ (u v : (Fin n → ℤ) → ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∑
            i ∈ N, u i * v i) ^ 2 ≤ (∑ i ∈ N, u i) * (∑ i ∈ N, u i * v i ^ 2) := by
          intros u v hu hv
          have h_cauchy_schwarz : ∀ (i j : Fin n → ℤ), u i * v i * u j * v j ≤ (u i * u j * v i
              ^ 2 + u i * u j * v j ^ 2) / 2 := by
            intro i j
            nlinarith only [sq_nonneg (v i - v j), mul_nonneg (hu i) (hu j),
              mul_nonneg (hu i) (hv j), mul_nonneg (hv i) (hu j), mul_nonneg (hv i) (hv j)]
          have h_cauchy_schwarz : ∑ i ∈ N, ∑ j ∈ N, u i * v i * u j * v j ≤ ∑ i ∈ N, ∑ j ∈ N, (u
              i * u j * v i ^ 2 + u i * u j * v j ^ 2) / 2 := by
            exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h_cauchy_schwarz i j;
          convert h_cauchy_schwarz using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip) <;> norm_num [ Finset.sum_add_distrib, ←
              Finset.mul_sum _ _ _, ← Finset.sum_div ];
          · ring_nf
            simp +decide only [sq, Finset.mul_sum _ _ _, mul_comm, mul_left_comm];
          · simp +decide [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul, mul_assoc, mul_comm ]; ring_nf;
            simp +decide [ mul_assoc, Finset.mul_sum _ _ _ ]; ring;
        exact h_cauchy_schwarz u v hu hv;
      have h_cauchy_schwarz : Filter.Tendsto (fun N : Finset (Fin n → ℤ) => (∑ i ∈ N, u i * v i)
          ^ 2) Filter.atTop (nhds ((∑' i, u i * v i) ^ 2)) := by
        refine Filter.Tendsto.pow ?_ _;
        refine Summable.hasSum ?_;
        have h_cauchy_schwarz : Summable (fun i => u i * v i) := by
          have h_cauchy_schwarz : ∀ i, u i * v i ≤ u i + u i * v i ^ 2 := by
            exact fun i => by nlinarith only [ hu i, hv i, sq_nonneg ( v i - 1 ) ];
          exact Summable.of_nonneg_of_le ( fun i => mul_nonneg ( hu i ) ( hv i ) )
              h_cauchy_schwarz ( hu_sum.add hv_sum );
        exact h_cauchy_schwarz;
      exact le_of_tendsto_of_tendsto' h_cauchy_schwarz ( Filter.Tendsto.mul ( hu_sum.hasSum ) (
          hv_sum.hasSum ) ) fun N => by aesop;
    apply h_cauchy_schwarz f (fun i => g (m - i)) hf_nn (fun i => hg_nn (m - i)) hf;
    refine .of_nonneg_of_le ( fun i => mul_nonneg ( hf_nn i ) ( sq_nonneg _ ) ) ( fun i =>
        mul_le_mul_of_nonneg_left ( show g ( m - i ) ^ 2 ≤ ∑' j, g j ^ 2 from ?_ ) ( hf_nn i ) )
        ( hf.mul_right _ );
    exact Summable.le_tsum ( hg_sq ) ( m - i ) ( fun _ _ => sq_nonneg _ );
  have hjoint := young_joint_summable f g hf hg_sq
  have h_fubini := young_fubini f g hf hg_sq
  have hmajor : Summable (fun m => (∑' i, f i) * ∑' i, f i * g (m - i) ^ 2) :=
    hjoint.prod.mul_left _
  have hconv : Summable (fun m => (∑' i, f i * g (m - i)) ^ 2) :=
    Summable.of_nonneg_of_le (fun m => sq_nonneg _) h_cauchy_schwarz hmajor
  have h_translation_invariance : ∀ i, ∑' m, g (m - i) ^ 2 = ∑' m, g m ^ 2 := by
    exact fun i => Equiv.tsum_eq ( Equiv.subRight i ) fun m => g m ^ 2;
  refine ⟨hconv, (hconv.tsum_le_tsum h_cauchy_schwarz hmajor).trans_eq ?_⟩
  rw [tsum_mul_left, h_fubini]
  simp only [h_translation_invariance, tsum_mul_right]
  ring
end NashEmbedding.Sobolev
end
end M_Sobolev_Multiplication

section M_Sobolev_MultiplicationSharp
open scoped BigOperators ComplexConjugate
open Complex Real NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
noncomputable def seqConv
    (a b : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) : ℂ :=
  ∑' i, a i * b (m - i)
noncomputable def sobolevEmbedConstSq (n : ℕ) (s : ℝ) : ℝ :=
  ∑' (j : Fin n → ℤ), weight n (-s) j
noncomputable def mt2Const (n : ℕ) (s : ℝ) : ℝ :=
  4 * (2 : ℝ) ^ (2 * s) * sobolevEmbedConstSq n s
lemma half_power_weight_ineq {s : ℝ} (hs : 0 ≤ s) (i j : Fin n → ℤ) :
    weight n (s / 2) (i + j) ≤
      (2 : ℝ) ^ s * (weight n (s / 2) i + weight n (s / 2) j) := by
  unfold weight;
  have h_ineq : ∀ k : Fin n, ((i k + j k) : ℝ) ^ 2 ≤ 2 * ((i k : ℝ) ^ 2 + (j k : ℝ) ^ 2) := by
    exact fun k => by linarith [ sq_nonneg ( i k - j k : ℝ ) ];
  have h_sum_ineq : (1 + ∑ k, ((i k + j k) : ℝ) ^ 2) ≤ 2 * (1 + ∑ k, (i k : ℝ) ^ 2) + 2 * (1 + ∑
      k, (j k : ℝ) ^ 2) := by
    have := Finset.sum_le_sum fun k ( _ : k ∈ Finset.univ ) => h_ineq k; norm_num [
        Finset.sum_add_distrib, two_mul, add_assoc ] at this ⊢; linarith;
  have h_sum_ineq_pow : (2 * (1 + ∑ k, (i k : ℝ) ^ 2) + 2 * (1 + ∑ k, (j k : ℝ) ^ 2)) ^ (s / 2)
      ≤ 2 ^ (s / 2) * ((1 + ∑ k, (i k : ℝ) ^ 2) ^ (s / 2) + (1 + ∑ k, (j k : ℝ) ^ 2) ^ (s / 2))
      * 2 ^ (s / 2) := by
    have h_sum_ineq_pow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (s / 2) ≤ 2 ^ (s / 2) * (a ^ (s /
        2) + b ^ (s / 2)) := by
      intros a b ha hb
      have h_ineq : (a + b) ^ (s / 2) ≤ (2 * max a b) ^ (s / 2) := by
        exact Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left a b, le_max_right a b]) (by positivity)
      rw [ Real.mul_rpow ( by positivity ) ( by positivity ) ] at h_ineq;
      exact h_ineq.trans (mul_le_mul_of_nonneg_left (by
        rw [max_def_lt]
        split_ifs <;> linarith [Real.rpow_nonneg ha (s / 2), Real.rpow_nonneg hb (s / 2)])
        (by positivity))
    convert h_sum_ineq_pow ( 2 * ( 1 + ∑ k, ( i k : ℝ ) ^ 2 ) ) ( 2 * ( 1 + ∑ k, ( j k : ℝ ) ^ 2
        ) ) ( by positivity ) ( by positivity ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
    first
      | (ring; done)
      | (rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity),
          Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity)]; ring)
  convert le_trans _ h_sum_ineq_pow using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  all_goals (first
    | (rw [ mul_right_comm, ← Real.rpow_add ] <;> norm_num)
    | (exact Real.rpow_le_rpow ( add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ =>
        sq_nonneg _ ) (by exact_mod_cast h_sum_ineq) ( by positivity )))
lemma weight_half_mul (s : ℝ) (m : Fin n → ℤ) :
    weight n s m = weight n (s / 2) m * weight n (s / 2) m := by
  rw [weight_mul]
  congr 1
  ring
lemma seqConv_summable {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s)
    {a b : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) (hb : MemSobolev n s b)
    (m : Fin n → ℤ) : Summable (fun i => a i * b (m - i)) := by
  have ha_norm := summable_norm_of_memSobolev hn hs ha
  have hb_norm := summable_norm_of_memSobolev hn hs hb
  apply Summable.of_norm
  simpa only [norm_mul] using Summable.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left
      (hb_norm.le_tsum (m - i) (fun _ _ => norm_nonneg _)) (norm_nonneg _))
    (ha_norm.mul_right _)
lemma sobolevNormSq_half_weight (s : ℝ) (a : (Fin n → ℤ) → ℂ) :
    sobolevNormSq n s a = ∑' m, (weight n (s / 2) m * ‖a m‖) ^ 2 := by
  exact tsum_congr fun m => by rw [ mul_pow, weight_half_mul ]; ring;
lemma summable_alpha_abs_b {s : ℝ}
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb_l1 : Summable (fun m => ‖b m‖))
    (m : Fin n → ℤ) :
    Summable (fun i => (weight n (s / 2) i * ‖a i‖) * ‖b (m - i)‖) := by
  have h_conv : Summable (fun j => ‖b j‖ * (weight n (s / 2) (m - j) * ‖a (m - j)‖)) := by
    have h_f : Summable (fun j => ‖b j‖) := hb_l1
    have h_g : Summable (fun j => (weight n (s / 2) j * ‖a j‖) ^ 2) := by
      convert ha using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); ring_nf;
      unfold MemSobolev; norm_num [ weight ] ; ring_nf;
      exact iff_of_eq (by
        congr
        ext
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        ring_nf)
    have h_conv : Summable (fun j => ‖b j‖ * (weight n (s / 2) (m - j) * ‖a (m - j)‖)) := by
      have h_conv : Summable (fun j => ‖b j‖ ^ 2) := by
        exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
          have hbound := h_f.le_tsum j (fun _ _ => norm_nonneg _)
          nlinarith only [norm_nonneg (b j), hbound]) (h_f.mul_left _)
      have h_conv : Summable (fun j => (weight n (s / 2) (m - j) * ‖a (m - j)‖) ^ 2) := by
        exact h_g.comp_injective ( sub_right_injective )
      exact Summable.of_nonneg_of_le
        (fun j => mul_nonneg (norm_nonneg _) (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
        (fun j => by
          nlinarith only [sq_nonneg (‖b j‖ - weight n (s / 2) (m - j) * ‖a (m - j)‖),
            norm_nonneg (b j),
            mul_nonneg (weight_nonneg (s / 2) (m - j)) (norm_nonneg (a (m - j)))])
        (Summable.add ‹Summable fun j => ‖b j‖ ^ 2› h_conv)
    convert h_conv using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  convert h_conv.comp_injective ( show Function.Injective ( fun i => m - i ) from fun x y hxy =>
      by simpa using hxy ) using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  simp +decide [ mul_assoc, mul_comm ]
lemma summable_abs_a_beta {s : ℝ}
    {a b : (Fin n → ℤ) → ℂ}
    (ha_l1 : Summable (fun m => ‖a m‖)) (hb : MemSobolev n s b)
    (m : Fin n → ℤ) :
    Summable (fun i => ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m - i)‖)) := by
  convert conv_abs_summable _ _ _ _ m using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
  rotate_left;
  · exact fun m => ‖a m‖
  · exact fun m => weight n ( s / 2 ) m * ‖b m‖
  · grind +splitImp;
  · exact fun m => mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ );
  · exact ha_l1;
  · convert hb using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); ring_nf;
    unfold MemSobolev; norm_num [ weight ] ; ring_nf;
    exact iff_of_eq (by
      congr
      ext
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf)
  · rfl
lemma seqConv_unsquared_bound {s : ℝ} (hs : 0 ≤ s)
    {a b : (Fin n → ℤ) → ℂ}
    (ha_l1 : Summable (fun m => ‖a m‖))
    (hb_l1 : Summable (fun m => ‖b m‖))
    (ha : MemSobolev n s a) (hb : MemSobolev n s b)
    (m : Fin n → ℤ) :
    weight n (s / 2) m * ‖seqConv a b m‖ ≤
      (2 : ℝ) ^ s *
        (∑' i, (weight n (s / 2) i * ‖a i‖) * ‖b (m - i)‖ +
         ∑' i, ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m - i)‖)) := by
  refine le_trans ( mul_le_mul_of_nonneg_left ( norm_tsum_le_tsum_norm ?_ ) ( weight_nonneg _ _
      ) ) ?_;
  · simp +zetaDelta only [Complex.norm_mul] at *;
    exact .of_nonneg_of_le ( fun i => mul_nonneg ( norm_nonneg _ ) ( norm_nonneg _ ) ) ( fun i
        => mul_le_mul_of_nonneg_left ( show ‖b ( m - i )‖ ≤ ∑' j, ‖b j‖ from Summable.le_tsum (
        hb_l1 ) ( m - i ) ( fun _ _ => norm_nonneg _ ) ) ( norm_nonneg _ ) ) ( ha_l1.mul_right _ );
  · rw [ ← Summable.tsum_add ];
    · rw [ ← tsum_mul_left, ← tsum_mul_left ];
      refine Summable.tsum_le_tsum ?_ ?_ ?_;
      · intro i
        have h_ineq : weight n (s / 2) m ≤ 2 ^ s * (weight n (s / 2) i + weight n (s / 2) (m -
            i)) := by
          convert half_power_weight_ineq hs i ( m - i ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); ring_nf;
        convert mul_le_mul_of_nonneg_right h_ineq ( mul_nonneg ( norm_nonneg ( a i ) ) (
            norm_nonneg ( b ( m - i ) ) ) ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
        · ring_nf
          rw [ norm_mul, mul_assoc ];
        · ring;
      · exact Summable.mul_left _ ( Summable.of_nonneg_of_le ( fun _ => by positivity ) ( fun _
          => by simpa [ mul_assoc ] using mul_le_mul_of_nonneg_left ( Summable.le_tsum ( hb_l1 )
          ( m - ‹_› ) ( by norm_num ) ) ( norm_nonneg ( a ‹_› ) ) ) ( ha_l1.mul_right _ ) );
      · refine Summable.mul_left _ ?_;
        refine Summable.add ?_ ?_;
        · convert summable_alpha_abs_b ha hb_l1 m using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
        · convert summable_abs_a_beta ha_l1 hb m using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    · have := summable_alpha_abs_b ha hb_l1 m;
      convert this using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    · convert summable_abs_a_beta ha_l1 hb m using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
lemma seqConv_pointwise_bound {s : ℝ} (hs : 0 ≤ s)
    {a b : (Fin n → ℤ) → ℂ}
    (ha_l1 : Summable (fun m => ‖a m‖))
    (hb_l1 : Summable (fun m => ‖b m‖))
    (ha : MemSobolev n s a) (hb : MemSobolev n s b)
    (m : Fin n → ℤ) :
    weight n s m * ‖seqConv a b m‖ ^ 2 ≤
      2 * (2 : ℝ) ^ (2 * s) *
        ((∑' i, (weight n (s / 2) i * ‖a i‖) * ‖b (m - i)‖) ^ 2 +
         (∑' i, ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m - i)‖)) ^ 2) := by
  have h_sq : (weight n (s / 2) m * ‖seqConv a b m‖) ^ 2 ≤ (2 : ℝ) ^ (2 * s) * ((∑' i, (weight n
      (s / 2) i * ‖a i‖) * ‖b (m - i)‖) + (∑' i, ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m -
      i)‖))) ^ 2 := by
    have h_sq : (weight n (s / 2) m * ‖seqConv a b m‖) ^ 2 ≤ ((2 : ℝ) ^ s * (∑' i, (weight n (s
        / 2) i * ‖a i‖) * ‖b (m - i)‖ + ∑' i, ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m - i)‖)))
        ^ 2 := by
      exact pow_le_pow_left₀ (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
        (seqConv_unsquared_bound hs ha_l1 hb_l1 ha hb m) _
    convert h_sq using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); rw [ mul_pow, two_mul, Real.rpow_add ] <;> norm_num;
    exact Or.inl <| by ring;
  rw [ weight_half_mul ];
  nlinarith [ sq_nonneg ( ∑' i, weight n ( s / 2 ) i * ‖a i‖ * ‖b ( m - i )‖ - ∑' i, ‖a i‖ * (
      weight n ( s / 2 ) ( m - i ) * ‖b ( m - i )‖ ) ), Real.rpow_pos_of_pos zero_lt_two ( 2 * s ) ]
lemma young_alpha_b_bound {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s)
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb : MemSobolev n s b) :
    Summable (fun m => (∑' i, (weight n (s / 2) i * ‖a i‖) * ‖b (m - i)‖) ^ 2) ∧
    ∑' m, (∑' i, (weight n (s / 2) i * ‖a i‖) * ‖b (m - i)‖) ^ 2 ≤
      sobolevEmbedConstSq n s * sobolevNormSq n s b * sobolevNormSq n s a := by
  have := @young_conv_sq_bound;
  have h_comm : ∀ m, ∑' i, weight n (s / 2) i * ‖a i‖ * ‖b (m - i)‖ = ∑' j, ‖b j‖ * (weight n (s
      / 2) (m - j) * ‖a (m - j)‖) := by
    intro m; rw [ ← Equiv.tsum_eq ( Equiv.subLeft m ) ] ; simp +decide [  mul_comm ];
  have := @this n ( fun m => ‖b m‖ ) ( fun m => weight n ( s / 2 ) m * ‖a m‖ ) ?_ ?_ ?_ ?_ <;>
      simp_all +decide only [mul_comm, mul_assoc, mul_pow, mul_left_comm, true_and, ge_iff_le,
        norm_nonneg, implies_true];
  · have h_summable : (∑' i, ‖b i‖) ^ 2 ≤ sobolevEmbedConstSq n s * sobolevNormSq n s b := by
      convert tsum_norm_sq_le hn ( by linarith : ( n : ℝ ) < 2 * s ) hb using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
      unfold sobolevEmbedConstSq
      rfl
    convert this.2.trans ( mul_le_mul_of_nonneg_right h_summable <| tsum_nonneg fun _ => by
        positivity ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
    first
      | (ring; done)
      | (rw [ show sobolevNormSq n s a = ∑' m, ‖a m‖ ^ 2 * weight n ( s * ( 1 / 2 ) ) m ^ 2 by
            convert sobolevNormSq_half_weight s a using 3 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
            ring_nf ]; ring_nf)
  · exact fun m => mul_nonneg ( norm_nonneg _ ) ( weight_nonneg _ _ );
  · exact summable_norm_of_memSobolev hn ( by linarith ) hb;
  · have := ha;
    convert this using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); ring_nf;
    unfold MemSobolev; ring_nf;
    rw [ show weight n s = fun m => weight n ( s * ( 1 / 2 ) ) m * weight n ( s * ( 1 / 2 ) ) m
        by ext m; rw [ weight_half_mul ] ; ring_nf ] ; norm_num [ mul_assoc, mul_comm,
        mul_left_comm, sq ]
lemma young_a_beta_bound {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s)
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb : MemSobolev n s b) :
    Summable (fun m => (∑' i, ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m - i)‖)) ^ 2) ∧
    ∑' m, (∑' i, ‖a i‖ * (weight n (s / 2) (m - i) * ‖b (m - i)‖)) ^ 2 ≤
      sobolevEmbedConstSq n s * sobolevNormSq n s a * sobolevNormSq n s b := by
  have := summable_norm_of_memSobolev hn hs ha;
  have h_summable_b : Summable (fun m => (weight n (s / 2) m * ‖b m‖) ^ 2) := by
    convert hb using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); ring_nf;
    unfold MemSobolev; norm_num [ sq, mul_assoc, mul_comm, mul_left_comm, weight ] ;
    exact iff_of_eq (by
      congr
      ext m
      rw [← Real.rpow_add (add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))]
      ring_nf)
  have := @young_conv_sq_bound n ( fun m => ‖a m‖ ) ( fun m => weight n ( s / 2 ) m * ‖b m‖ ) ?_
      ?_ ?_ ?_ <;> norm_num at *;
  · have := tsum_norm_sq_le hn hs ha;
    refine ⟨by tauto, ?_⟩
    have hnonneg : 0 ≤ ∑' m : Fin n → ℤ, (weight n (s / 2) m * ‖b m‖) ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    have hnorm : (∑' m : Fin n → ℤ, (weight n (s / 2) m * ‖b m‖) ^ 2) =
        sobolevNormSq n s b := by rw [sobolevNormSq_half_weight]
    nlinarith!
  · exact fun m => mul_nonneg ( Real.rpow_nonneg ( add_nonneg zero_le_one ( Finset.sum_nonneg
      fun _ _ => sq_nonneg _ ) ) _ ) ( norm_nonneg _ );
  · exact this;
  · convert h_summable_b using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
theorem second_multiplication_theorem_seq
    {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s)
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n s a) (hb : MemSobolev n s b) :
    And (MemSobolev n s (seqConv a b))
        (sobolevNormSq n s (seqConv a b)
           ≤ mt2Const n s * sobolevNormSq n s a * sobolevNormSq n s b) := by
  have h_summable : Summable (fun m => weight n s m * ‖seqConv a b m‖ ^ 2) := by
    have hs_nonneg : 0 ≤ s := by
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine .of_nonneg_of_le (fun m => mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
      (fun m => seqConv_pointwise_bound hs_nonneg
        (summable_norm_of_memSobolev hn hs ha) (summable_norm_of_memSobolev hn hs hb) ha hb m) ?_
    exact Summable.mul_left _ (Summable.add (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using (young_alpha_b_bound hn hs ha hb).1)
      (by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          (young_a_beta_bound hn hs ha hb).1))
  refine And.intro ?_ ?_;
  · exact h_summable;
  · have := @seqConv_pointwise_bound n s;
    specialize this ( by linarith [ show ( n : ℝ ) ≥ 1 by norm_cast ] ) (
        summable_norm_of_memSobolev hn hs ha ) ( summable_norm_of_memSobolev hn hs hb ) ha hb;
    refine le_trans ( Summable.tsum_le_tsum this ?_ ?_ ) ?_;
    · exact h_summable;
    · exact Summable.mul_left _ ( Summable.add ( young_alpha_b_bound hn hs ha hb |>.1 ) (
        young_a_beta_bound hn hs ha hb |>.1 ) );
    · rw [ tsum_mul_left, Summable.tsum_add ];
      · unfold mt2Const;
        have := young_alpha_b_bound hn hs ha hb; have := young_a_beta_bound hn hs ha hb;
            nlinarith [ Real.rpow_pos_of_pos zero_lt_two ( 2 * s ) ];
      · exact young_alpha_b_bound hn hs ha hb |>.1;
      · exact young_a_beta_bound hn hs ha hb |>.1
end NashEmbedding.Sobolev
end
end M_Sobolev_MultiplicationSharp

section M_Sobolev_Resolvent
open scoped BigOperators
open NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
def laplacianCoeff (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) : ℂ :=
  ((∑ i : Fin n, ((m i : ℝ) ^ 2) : ℝ) : ℂ) * a m
def resolventCoeff (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) : ℂ :=
  a m / ((1 + ∑ i : Fin n, ((m i : ℝ) ^ 2) : ℝ) : ℂ)
lemma weight_one (m : Fin n → ℤ) : weight n 1 m = 1 + ∑ i : Fin n, ((m i : ℝ) ^ 2) := by
  unfold weight; simp
lemma one_add_sum_sq_pos (m : Fin n → ℤ) : 0 < 1 + ∑ i : Fin n, ((m i : ℝ) ^ 2) := by
  positivity
lemma norm_resolventCoeff (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) :
    ‖resolventCoeff a m‖ = ‖a m‖ / weight n 1 m := by
  unfold resolventCoeff
  rw [norm_div, weight_one, Complex.norm_real, Real.norm_of_nonneg (one_add_sum_sq_pos m).le]
lemma weight_norm_resolventCoeff_sq (s : ℝ) (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) :
    weight n (s + 2) m * ‖resolventCoeff a m‖ ^ 2 = weight n s m * ‖a m‖ ^ 2 := by
  rw [norm_resolventCoeff, div_pow, show (s + 2 : ℝ) = s + 1 + 1 by ring,
    ← weight_mul, ← weight_mul]
  have h := (weight_pos (n := n) 1 m).ne'
  field_simp
lemma memSobolev_resolventCoeff {s : ℝ} {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) :
    MemSobolev n (s + 2) (resolventCoeff a) := by
  unfold MemSobolev at *
  simpa only [weight_norm_resolventCoeff_sq] using ha
lemma sobolevNormSq_resolventCoeff (s : ℝ) (a : (Fin n → ℤ) → ℂ) :
    sobolevNormSq n (s + 2) (resolventCoeff a) = sobolevNormSq n s a := by
  unfold sobolevNormSq
  simp only [weight_norm_resolventCoeff_sq]
lemma weight_norm_laplacianCoeff_sq_le (s : ℝ) (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) :
    weight n s m * ‖laplacianCoeff a m‖ ^ 2 ≤ weight n (s + 2) m * ‖a m‖ ^ 2 := by
  unfold laplacianCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    show (s + 2 : ℝ) = s + 1 + 1 by ring, ← weight_mul, ← weight_mul, weight_one]
  have hw := weight_nonneg (n := n) s m
  have hS : 0 ≤ ∑ i : Fin n, ((m i : ℝ) ^ 2) := by positivity
  have h1 : (∑ i : Fin n, ((m i : ℝ) ^ 2)) ^ 2 ≤ (1 + ∑ i : Fin n, ((m i : ℝ) ^ 2)) *
      (1 + ∑ i : Fin n, ((m i : ℝ) ^ 2)) := by nlinarith
  have hn2 := sq_nonneg ‖a m‖
  calc weight n s m * ((∑ i : Fin n, ((m i : ℝ) ^ 2)) ^ 2 * ‖a m‖ ^ 2)
      ≤ weight n s m * ((1 + ∑ i : Fin n, ((m i : ℝ) ^ 2)) *
          (1 + ∑ i : Fin n, ((m i : ℝ) ^ 2)) * ‖a m‖ ^ 2) := by gcongr
    _ = _ := by ring
lemma memSobolev_laplacianCoeff {s : ℝ} {a : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n (s + 2) a) : MemSobolev n s (laplacianCoeff a) := by
  unfold MemSobolev at *
  exact Summable.of_nonneg_of_le (fun m => mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
    (fun m => weight_norm_laplacianCoeff_sq_le s a m) ha
lemma sobolevNormSq_laplacianCoeff_le {s : ℝ} {a : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n (s + 2) a) :
    sobolevNormSq n s (laplacianCoeff a) ≤ sobolevNormSq n (s + 2) a := by
  unfold sobolevNormSq
  exact Summable.tsum_le_tsum (fun m => weight_norm_laplacianCoeff_sq_le s a m)
    (memSobolev_laplacianCoeff ha) ha
end NashEmbedding.Sobolev
end
end M_Sobolev_Resolvent

section M_Sobolev_ConvolutionAlgebra
open scoped BigOperators ComplexConjugate
open Complex
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
lemma seqConv_comm (a b : (Fin n → ℤ) → ℂ) : seqConv a b = seqConv b a := by
  funext m
  unfold seqConv
  rw [← (Equiv.subLeft m).tsum_eq (fun i => b i * a (m - i))]
  refine tsum_congr fun i => ?_
  simp [Equiv.subLeft_apply, mul_comm]
lemma seqConv_sub_left {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s)
    {a a' b : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) (ha' : MemSobolev n s a')
    (hb : MemSobolev n s b) :
    seqConv (fun m => a m - a' m) b = fun m => seqConv a b m - seqConv a' b m := by
  funext m
  simp only [seqConv, sub_mul]
  exact (seqConv_summable hn hs ha hb m).tsum_sub (seqConv_summable hn hs ha' hb m)
lemma seqConv_sub_right {s : ℝ} (hn : 0 < n) (hs : (n : ℝ) < 2 * s)
    {a b b' : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) (hb : MemSobolev n s b)
    (hb' : MemSobolev n s b') :
    seqConv a (fun m => b m - b' m) = fun m => seqConv a b m - seqConv a b' m := by
  funext m
  simp only [seqConv, mul_sub]
  exact (seqConv_summable hn hs ha hb m).tsum_sub (seqConv_summable hn hs ha hb' m)
def conjReflect (a : (Fin n → ℤ) → ℂ) (m : Fin n → ℤ) : ℂ := conj (a (-m))
lemma MemSobolev.conjReflect {s : ℝ} {a : (Fin n → ℤ) → ℂ} (ha : MemSobolev n s a) :
    MemSobolev n s (NashEmbedding.Sobolev.conjReflect a) := by
  have h : (fun m : Fin n → ℤ => weight n s m * ‖NashEmbedding.Sobolev.conjReflect a m‖ ^ 2)
      = (fun m : Fin n → ℤ => weight n s m * ‖a m‖ ^ 2) ∘ (Equiv.neg (Fin n → ℤ)) := by
    funext m
    simp [NashEmbedding.Sobolev.conjReflect, weight_neg]
  unfold MemSobolev
  rw [h]
  exact (Equiv.neg (Fin n → ℤ)).summable_iff.mpr ha
lemma conjReflect_add (a b : (Fin n → ℤ) → ℂ) :
    conjReflect (fun m => a m + b m) = fun m => conjReflect a m + conjReflect b m := by
  funext m; simp [conjReflect]
lemma conjReflect_sub (a b : (Fin n → ℤ) → ℂ) :
    conjReflect (fun m => a m - b m) = fun m => conjReflect a m - conjReflect b m := by
  funext m; simp [conjReflect]
lemma conjReflect_finset_sum {ι : Type*} (S : Finset ι) (a : ι → (Fin n → ℤ) → ℂ) :
    conjReflect (fun m => ∑ i ∈ S, a i m) = fun m => ∑ i ∈ S, conjReflect (a i) m := by
  funext m; simp [conjReflect, map_sum]
lemma conjReflect_seqConv (a b : (Fin n → ℤ) → ℂ) :
    conjReflect (seqConv a b) = seqConv (conjReflect a) (conjReflect b) := by
  funext m
  simp only [conjReflect, seqConv]
  rw [Complex.conj_tsum]
  rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq (fun i => conj (a i * b (-m - i)))]
  refine tsum_congr fun i => ?_
  simp only [Equiv.neg_apply, map_mul, neg_sub_neg, neg_sub]
lemma conjReflect_partialCoeff (j : Fin n) (a : (Fin n → ℤ) → ℂ) :
    conjReflect (partialCoeff j a) = partialCoeff j (conjReflect a) := by
  funext m
  simp [conjReflect, partialCoeff, Complex.conj_I]
lemma conjReflect_resolventCoeff (a : (Fin n → ℤ) → ℂ) :
    conjReflect (resolventCoeff a) = resolventCoeff (conjReflect a) := by
  funext m
  simp [conjReflect, resolventCoeff, map_div₀]
lemma conjReflect_laplacianCoeff (a : (Fin n → ℤ) → ℂ) :
    conjReflect (laplacianCoeff a) = laplacianCoeff (conjReflect a) := by
  funext m
  simp [conjReflect, laplacianCoeff]
theorem fourierSynthesis_im_eq_zero {a : (Fin n → ℤ) → ℂ}
    (hfix : conjReflect a = a) (θ : Fin n → ℝ) : (fourierSynthesis n a θ).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  unfold fourierSynthesis
  rw [Complex.conj_tsum]
  rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq (fun m => a m * fourierExp n m θ)]
  refine tsum_congr fun m => ?_
  have hm : conj (a m) = a (-m) := by
    have := congrFun hfix (-m)
    simpa [conjReflect] using this
  have he : conj (fourierExp n m θ) = fourierExp n (-m) θ := by
    unfold fourierExp
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Finset.sum_neg_distrib]
  simp only [Equiv.neg_apply, map_mul, hm, he]
end NashEmbedding.Sobolev
end
end M_Sobolev_ConvolutionAlgebra

section M_Sobolev_MultiplicationBootstrap
open scoped BigOperators ComplexConjugate
open Complex Real NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
noncomputable def mt3KSq (n : Nat) (r : Real) : Real :=
  tsum (fun (j : Fin n → Int) => weight n (-r) j)
noncomputable def mt3LSq (n : Nat) (r : Real) : Real :=
  tsum (fun (j : Fin n → Int) => weight n (1 - r) j)
noncomputable def mt3BStar (k : Nat) : Real :=
  64 * (k : Real) ^ 2 * ((2 : Real) ^ (2 * (k : Real) - 1) - 2)
noncomputable def mt3AConstSq (n : Nat) (r : Real) : Real :=
  8 * mt3KSq n r
noncomputable def mt3BConstSq (n : Nat) (k : Nat) (r : Real) : Real :=
  4 * mt3BStar k * mt3LSq n r
lemma mt3BStar_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ mt3BStar k :=
  mul_nonneg ( mul_nonneg ( by
    norm_num ) ( sq_nonneg _ ) ) ( sub_nonneg.mpr ( by
    exact le_trans ( by
      norm_num ) ( Real.rpow_le_rpow_of_exponent_le ( by
      norm_num ) ( show ( 2 * k - 1 : ℝ ) ≥ 1 by
      linarith [ show ( k : ℝ ) ≥ 1 by
        norm_cast ] ) ) ) )
lemma one_add_pow_le_two {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ}
    (hρ : |ρ| ≤ 1 / (2 * (k : ℝ))) :
    (1 + ρ) ^ k ≤ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
  have hbound : (1 : ℝ) / (2 * k) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hk1]
  have hbase : 0 ≤ 1 + ρ := by linarith only [(abs_le.mp hρ).1, hbound]
  have hproduct : (k : ℝ) * ρ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * k by positivity)).mp (le_of_abs_le hρ)
    linarith only [h]
  calc
    (1 + ρ) ^ k ≤ (Real.exp ρ) ^ k :=
      pow_le_pow_left₀ hbase (by simpa only [add_comm] using Real.add_one_le_exp ρ) k
    _ = Real.exp (k * ρ) := (Real.exp_nat_mul ρ k).symm
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hproduct
    _ ≤ 2 := by
      apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
      rw [Real.log_exp]
      linarith only [Real.log_two_gt_d9]
lemma refined_weight_case_b {k : ℕ} (hk : 1 ≤ k) (i j : Fin n → ℤ)
    (hsmall : ∑ l, (j l : ℝ) ^ 2 ≤ ∑ l, (i l : ℝ) ^ 2 / (64 * (k : ℝ) ^ 2)) :
    weight n (k : ℝ) (i + j) ≤ 2 * weight n (k : ℝ) i := by
  have hi : 0 ≤ ∑ l, (i l : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : 0 ≤ ∑ l, (j l : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
  have hsmall' : 64 * (k : ℝ) ^ 2 * (∑ l, (j l : ℝ) ^ 2) ≤ ∑ l, (i l : ℝ) ^ 2 := by
    rw [← Finset.sum_div] at hsmall
    simpa only [mul_comm] using (le_div_iff₀ (by positivity)).mp hsmall
  have hcross : 4 * (k : ℝ) * |2 * ∑ l, (i l : ℝ) * (j l : ℝ)| ≤
      (∑ l, (i l : ℝ) ^ 2) + 16 * (k : ℝ) ^ 2 * (∑ l, (j l : ℝ) ^ 2) := by
    calc
      _ = |∑ l, 2 * (i l : ℝ) * ((j l : ℝ) * (4 * (k : ℝ)))| := by
        have heq : (∑ l, 2 * (i l : ℝ) * ((j l : ℝ) * (4 * (k : ℝ)))) =
            8 * (k : ℝ) * ∑ l, (i l : ℝ) * (j l : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [heq]
        norm_num [abs_mul, abs_of_pos hkpos]
        ring
      _ ≤ ∑ l, |2 * (i l : ℝ) * ((j l : ℝ) * (4 * (k : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, ((i l : ℝ) ^ 2 + ((j l : ℝ) * (4 * (k : ℝ))) ^ 2) := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul, abs_mul, abs_two]
        simpa only [sq_abs] using
          two_mul_le_add_sq |(i l : ℝ)| |(j l : ℝ) * (4 * (k : ℝ))|
      _ = _ := by
        norm_num [mul_pow, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
  have hkb : (k : ℝ) * (∑ l, (j l : ℝ) ^ 2) ≤
      (k : ℝ) ^ 2 * (∑ l, (j l : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hk1]) hj
  have h_rho : (1 + (2 * (∑ l, (i l : ℝ) * (j l : ℝ)) + (∑ l, ((j l : ℝ) ^ 2))) /
      (1 + (∑ l, ((i l : ℝ) ^ 2)))) ^ k ≤ 2 := by
    apply one_add_pow_le_two hk
    rw [abs_div, abs_of_pos (show 0 < 1 + ∑ l, (i l : ℝ) ^ 2 from
      add_pos_of_pos_of_nonneg zero_lt_one hi),
      div_le_div_iff₀ (by positivity) (show (0 : ℝ) < 2 * k by positivity)]
    have htriangle := mul_le_mul_of_nonneg_right
      (abs_add_le (2 * ∑ l, (i l : ℝ) * (j l : ℝ)) (∑ l, (j l : ℝ) ^ 2))
      (show (0 : ℝ) ≤ 2 * k by positivity)
    rw [abs_of_nonneg hj] at htriangle
    nlinarith only [htriangle, hcross, hsmall', hkb, hi]
  simp only [weight, Pi.add_apply, Int.cast_add, rpow_natCast, ge_iff_le];
  convert mul_le_mul_of_nonneg_right h_rho ( pow_nonneg ( show 0 ≤ 1 + ∑ l : Fin n, ( i l : ℝ )
    ^ 2 by
    exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) k ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  rw [ ← mul_pow, add_mul, div_mul_cancel₀ _ ( by
      exact ne_of_gt <| add_pos_of_pos_of_nonneg zero_lt_one <| Finset.sum_nonneg fun _ _ =>
        sq_nonneg _ ) ]; norm_num [ add_sq, Finset.sum_add_distrib, Finset.mul_sum _ _ _,
        Finset.sum_mul _ _ _, mul_assoc, mul_comm, mul_left_comm ]; ring
lemma refined_weight_ineq {k : ℕ} (hk : 1 ≤ k) (i j : Fin n → ℤ) :
    weight n (k : ℝ) (i + j) ≤
      2 * (weight n (k : ℝ) i + weight n (k : ℝ) j) +
      mt3BStar k * (weight n ((k : ℝ) - 1) i * weight n 1 j +
                     weight n 1 i * weight n ((k : ℝ) - 1) j) := by
  have hrest : 0 ≤ mt3BStar k * (weight n ((k : ℝ) - 1) i * weight n 1 j +
      weight n 1 i * weight n ((k : ℝ) - 1) j) :=
    mul_nonneg (mt3BStar_nonneg hk)
      (add_nonneg (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
        (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)))
  by_cases hB : ∑ l, (j l : ℝ) ^ 2 ≤ ∑ l, (i l : ℝ) ^ 2 / (64 * (k : ℝ) ^ 2)
  · exact le_add_of_le_of_nonneg
      ((refined_weight_case_b hk i j hB).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (weight_nonneg _ _)) zero_le_two))
      hrest
  by_cases hA : ∑ l, (i l : ℝ) ^ 2 ≤ ∑ l, (j l : ℝ) ^ 2 / (64 * (k : ℝ) ^ 2)
  · rw [add_comm i j]
    exact le_add_of_le_of_nonneg
      ((refined_weight_case_b hk j i hA).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (weight_nonneg _ _)) zero_le_two))
      hrest
  rw [← Finset.sum_div] at hB hA
  let X : ℝ := 1 + ∑ l, (i l : ℝ) ^ 2
  let Y : ℝ := 1 + ∑ l, (j l : ℝ) ^ 2
  have hX0 : 0 ≤ X := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY0 : 0 ≤ Y := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : (1 : ℝ) ≤ 64 * (k : ℝ) ^ 2 := by nlinarith only [hk1, sq_nonneg (k : ℝ)]
  have hDpos : 0 < 64 * (k : ℝ) ^ 2 := lt_of_lt_of_le zero_lt_one hD
  have hX : X ≤ 64 * (k : ℝ) ^ 2 * Y := by
    have h := (div_lt_iff₀ hDpos).mp
      (show (∑ l, (i l : ℝ) ^ 2) / (64 * (k : ℝ) ^ 2) < ∑ l, (j l : ℝ) ^ 2
        from lt_of_not_ge hB)
    dsimp [X, Y]
    nlinarith only [h, hD]
  have hY : Y ≤ 64 * (k : ℝ) ^ 2 * X := by
    have h := (div_lt_iff₀ hDpos).mp
      (show (∑ l, (j l : ℝ) ^ 2) / (64 * (k : ℝ) ^ 2) < ∑ l, (i l : ℝ) ^ 2
        from lt_of_not_ge hA)
    dsimp [X, Y]
    nlinarith only [h, hD]
  have hsum : 1 + ∑ l, ((i l + j l) : ℝ) ^ 2 ≤ 2 * (X + Y) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
      (show ((i l + j l) : ℝ) ^ 2 ≤ 2 * ((i l : ℝ) ^ 2 + (j l : ℝ) ^ 2) by
        nlinarith only [sq_nonneg ((i l : ℝ) - j l)])
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    dsimp [X, Y]
    linarith only [h]
  have hpower : (1 + ∑ l, ((i l + j l) : ℝ) ^ 2) ^ k ≤
      2 ^ (2 * k - 1) * (X ^ k + Y ^ k) := by
    calc
      _ ≤ (2 * (X + Y)) ^ k := pow_le_pow_left₀ (by positivity) hsum k
      _ = 2 ^ k * (X + Y) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (2 ^ (k - 1) * (X ^ k + Y ^ k)) :=
        mul_le_mul_of_nonneg_left (add_pow_le hX0 hY0 k) (by positivity)
      _ = _ := by
        rw [show 2 * k - 1 = k - 1 + k by omega]
        ring
  have hcross : X ^ k + Y ^ k ≤ 64 * (k : ℝ) ^ 2 *
      (X ^ (k - 1) * Y + X * Y ^ (k - 1)) := by
    have hXi := mul_le_mul_of_nonneg_left hX (pow_nonneg hX0 (k - 1))
    have hYi := mul_le_mul_of_nonneg_left hY (pow_nonneg hY0 (k - 1))
    rw [← pow_succ, Nat.sub_add_cancel hk] at hXi hYi
    nlinarith only [hXi, hYi]
  have hk2 : 2 ≤ 2 * k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hk
  have hexponent : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub ((Nat.le_succ 1).trans hk2)]
    norm_num
  have hcoefficient : 0 ≤ (2 : ℝ) ^ (2 * k - 1) - 2 := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 ≤ 2 * k - 1 from Nat.sub_le_sub_right hk2 1)
    apply sub_nonneg.mpr
    simpa only [pow_one] using h
  have hscaled := mul_le_mul_of_nonneg_left hcross hcoefficient
  have hcast : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk]; norm_num
  simp only [weight, mt3BStar, Pi.add_apply, Int.cast_add, hcast, ← hexponent,
    Real.rpow_natCast, Real.rpow_one]
  change (1 + ∑ l, ((i l + j l) : ℝ) ^ 2) ^ k ≤
    2 * (X ^ k + Y ^ k) + 64 * (k : ℝ) ^ 2 * (2 ^ (2 * k - 1) - 2) *
      (X ^ (k - 1) * Y + X * Y ^ (k - 1))
  nlinarith only [hpower, hscaled]
lemma refined_weight_half {k : ℕ} (hk : 1 ≤ k) (i j : Fin n → ℤ) :
    weight n ((k : ℝ) / 2) (i + j) ≤
      Real.sqrt 2 * (weight n ((k : ℝ) / 2) i + weight n ((k : ℝ) / 2) j) +
      Real.sqrt (mt3BStar k) *
        (weight n (((k : ℝ) - 1) / 2) i * weight n (1 / 2 : ℝ) j +
         weight n (1 / 2 : ℝ) i * weight n (((k : ℝ) - 1) / 2) j) := by
  have h_sqrt : (weight n (k / 2 : ℝ) (i + j)) ^ 2 ≤ 2 * ((weight n (k / 2 : ℝ) i) ^ 2 + (weight
      n (k / 2 : ℝ) j) ^ 2) + mt3BStar k * ((weight n ((k - 1) / 2 : ℝ) i * weight n (1 / 2 : ℝ)
      j) ^ 2 + (weight n (1 / 2 : ℝ) i * weight n ((k - 1) / 2 : ℝ) j) ^ 2) := by
    convert refined_weight_ineq hk i j using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    · convert weight_half_mul ( k : ℝ ) ( i + j ) |> Eq.symm using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); ring;
    · norm_num [ weight_mul ]; ring_nf;
      norm_num [ sq, weight_mul ]; ring_nf;
  have h_sqrt : (weight n (k / 2 : ℝ) (i + j)) ≤ Real.sqrt (2 * ((weight n (k / 2 : ℝ) i) ^ 2 +
      (weight n (k / 2 : ℝ) j) ^ 2)) + Real.sqrt (mt3BStar k * ((weight n ((k - 1) / 2 : ℝ) i *
      weight n (1 / 2 : ℝ) j) ^ 2 + (weight n (1 / 2 : ℝ) i * weight n ((k - 1) / 2 : ℝ) j) ^
      2)) := by
    have h_sqrt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
      exact fun x y hx hy => Real.sqrt_le_iff.mpr ⟨ by
        positivity, by
        nlinarith only [ Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.mul_self_sqrt hx,
          Real.mul_self_sqrt hy ] ⟩;
    exact le_trans ( Real.le_sqrt_of_sq_le ‹_› ) ( h_sqrt _ _ ( by
      positivity ) ( by
      exact mul_nonneg ( mt3BStar_nonneg hk ) ( by
        positivity ) ) );
  refine le_trans h_sqrt ?_;
  gcongr;
  · rw [ Real.sqrt_mul ( by positivity ) ];
    exact mul_le_mul_of_nonneg_left ( Real.sqrt_le_iff.mpr ⟨ by
      exact add_nonneg ( weight_nonneg _ _ ) ( weight_nonneg _ _ ), by
      nlinarith only [ weight_nonneg ( k / 2 : ℝ ) i, weight_nonneg ( k / 2 : ℝ ) j ] ⟩ ) (
        Real.sqrt_nonneg _ );
  · rw [ Real.sqrt_mul ( by exact le_trans ( by norm_num ) ( mt3BStar_nonneg hk ) ) ];
    gcongr;
    rw [ Real.sqrt_le_left ] <;> nlinarith only [ show 0 ≤ weight n ( ( k - 1 ) / 2 ) i * weight
      n ( 1 / 2 ) j by
      exact mul_nonneg ( weight_nonneg _ _ ) ( weight_nonneg _ _ ), show 0 ≤ weight n ( 1 / 2 )
        i * weight n ( ( k - 1 ) / 2 ) j by
      exact mul_nonneg ( weight_nonneg _ _ ) ( weight_nonneg _ _ ) ]
lemma summable_weighted_norm {r : ℝ} (hn : 0 < n) (hr : 1 + (n : ℝ) / 2 < r)
    {b : (Fin n → ℤ) → ℂ} (hb : MemSobolev n r b) :
    Summable (fun j => weight n (1 / 2 : ℝ) j * ‖b j‖) := by
  have := @summable_norm_of_memSobolev n ( r - 1 );
  specialize this hn ( by
    linarith ) ( show MemSobolev n ( r - 1 ) ( fun m => weight n ( 1 / 2 ) m * b m ) from ?_ );
  · refine .of_nonneg_of_le ( fun m => ?_ ) ( fun m => ?_ ) hb;
    · exact mul_nonneg ( le_of_lt ( weight_pos _ _ ) ) ( sq_nonneg _ );
    · norm_num [ weight ];
      rw [ abs_of_nonneg ( by
        positivity ), mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ( by
        positivity ) ]; ring_nf; norm_num;
      rw [ ← Real.rpow_add_one ( by
        exact ne_of_gt ( add_pos_of_pos_of_nonneg zero_lt_one ( Finset.sum_nonneg fun _ _ =>
          sq_nonneg _ ) ) ) ]; ring_nf; norm_num;
  · convert this using 2 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip); norm_num [ abs_of_nonneg, weight_nonneg ]
lemma tsum_weighted_norm_sq_le {r : ℝ} (hn : 0 < n) (hr : 1 + (n : ℝ) / 2 < r)
    {b : (Fin n → ℤ) → ℂ} (hb : MemSobolev n r b) :
    (∑' j, weight n (1 / 2 : ℝ) j * ‖b j‖) ^ 2 ≤
      mt3LSq n r * sobolevNormSq n r b := by
  have h_sobolev_eq : sobolevNormSq n r b
                    = ∑' (j : Fin n → ℤ), ‖b j‖ ^ 2 * (weight n (r - 1) j * weight n 2⁻¹ j ^ 2)
                        := by
    unfold sobolevNormSq
    refine tsum_congr fun j => ?_
    have hp : (0 : ℝ) < 1 + ∑ i, (j i : ℝ)^2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold weight
    have h_pow_sq : ((1 + ∑ i, (j i : ℝ)^2) ^ (2⁻¹ : ℝ)) ^ 2
                  = (1 + ∑ i, (j i : ℝ)^2) := by
      rw [sq, ← Real.rpow_add hp]; norm_num
    have h_r_id : (1 + ∑ i, (j i : ℝ)^2) ^ r
                = (1 + ∑ i, (j i : ℝ)^2) ^ (r - 1) * ((1 + ∑ i, (j i : ℝ)^2) ^ (2⁻¹ : ℝ)) ^ 2 := by
      rw [h_pow_sq, ← Real.rpow_add_one (ne_of_gt hp) (r - 1)]
      congr 1; ring
    rw [h_r_id]; ring
  have h_apply_tsum_norm_sq_le : (∑' j : Fin n → ℤ, ‖(weight n (1 / 2) j : ℂ) * b j‖) ^ 2 ≤
    (∑' j : Fin n → ℤ, weight n (1 - r) j) * (∑' j : Fin n → ℤ, weight n (r - 1) j * ‖(weight n
        (1 / 2) j : ℂ) * b j‖ ^ 2) := by
      have := @tsum_norm_sq_le;
      convert @this n ( r - 1 ) hn ( by
        linarith ) ( fun j => ( weight n ( 1 / 2 ) j : ℂ ) * b j ) _ using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
      all_goals (first
        | (unfold sobolevNormSq; norm_num [ mul_pow ])
        | (refine .of_nonneg_of_le ( fun m => ?_ ) ( fun m => ?_ ) hb
           · exact mul_nonneg ( Real.rpow_nonneg ( add_nonneg zero_le_one ( Finset.sum_nonneg
               fun _ _ => sq_nonneg _ ) ) _ ) ( sq_nonneg _ )
           · norm_num [ weight ]
             rw [ abs_of_nonneg ( by
               positivity ), mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ( by
               positivity ), mul_comm ]; norm_num
             rw [ show ( 1 + ∑ i : Fin n, ( m i : ℝ ) ^ 2 ) ^ r = ( 1 + ∑ i : Fin n, ( m i : ℝ )
               ^ 2 ) ^ ( r - 1 ) * ( 1 + ∑ i : Fin n, ( m i : ℝ ) ^ 2 ) by
               rw [ ← Real.rpow_add_one ( by
                 exact ne_of_gt <| add_pos_of_pos_of_nonneg zero_lt_one <| Finset.sum_nonneg fun
                   _ _ => sq_nonneg _ ) ]; ring_nf ]; linarith))
  simp_all +decide only [one_div, mul_comm, Complex.norm_mul, norm_real, norm_eq_abs, mul_pow,
    sq_abs, mul_left_comm, ge_iff_le];
  convert h_apply_tsum_norm_sq_le using 3 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  all_goals (first
    | rfl
    | (exact funext fun _ => by rw [ abs_of_nonneg ( weight_nonneg _ _ ) ]))
lemma mt3_young_S1
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 + (n : ℝ) / 2 < r)
    {k : ℕ}
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n (k : ℝ) a) (hb : MemSobolev n r b) :
    Summable (fun m => (∑' i, weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖) ^ 2) ∧
    ∑' m, (∑' i, weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖) ^ 2 ≤
      mt3KSq n r * sobolevNormSq n r b * sobolevNormSq n (k : ℝ) a := by
  have h_summable : Summable (fun m => (weight n (k / 2) m * ‖a m‖) ^ 2) := by
    convert ha using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    unfold MemSobolev; norm_num [ mul_pow, weight ] ;
    exact iff_of_eq ( by
      congr; ext m; rw [ ← Real.rpow_natCast _ 2, ← Real.rpow_mul ( by
        exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ]; norm_num );
  have h_summable_b : Summable (fun m => ‖b m‖) := by
    have := summable_norm_of_memSobolev hn ( show ( n : ℝ ) < 2 * r by linarith ) hb; aesop;
  have := @young_conv_sq_bound n;
  have := @this ( fun m => ‖b m‖ ) ( fun m => weight n ( k / 2 ) m * ‖a m‖ ) ?_ ?_ ?_ ?_ <;>
      norm_num at *;
  · refine ⟨ ?_, ?_ ⟩;
    · convert this.1 using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
      ext m
      rw [ ← Equiv.tsum_eq ( Equiv.subLeft m ) ]
      norm_num [mul_assoc, mul_comm, mul_left_comm]
    · have hlhs : (∑' m : Fin n → ℤ, (∑' i, weight n (↑k / 2) i * ‖a i‖ * ‖b (m - i)‖) ^ 2)
                = (∑' m : Fin n → ℤ, (∑' i, ‖b i‖ * (weight n (↑k / 2) (m - i) * ‖a (m - i)‖)) ^
                    2) := by
        refine tsum_congr fun m => ?_
        rw [ ← Equiv.tsum_eq ( Equiv.subLeft m ) ]; norm_num [ mul_assoc, mul_comm, mul_left_comm ]
      have hb_bound : (∑' i : Fin n → ℤ, ‖b i‖) ^ 2 ≤ mt3KSq n r * sobolevNormSq n r b :=
        tsum_norm_sq_le hn (by linarith : (n : ℝ) < 2 * r) hb
      have ha_eq : (∑' m : Fin n → ℤ, (weight n (↑k / 2) m * ‖a m‖) ^ 2) = sobolevNormSq n (↑k) a :=
        (sobolevNormSq_half_weight (↑k) a).symm
      have hmid : (∑' i : Fin n → ℤ, ‖b i‖) ^ 2 * (∑' m : Fin n → ℤ, (weight n (↑k / 2) m * ‖a
          m‖) ^ 2)
                ≤ mt3KSq n r * sobolevNormSq n r b * sobolevNormSq n (↑k) a := by
        rw [ha_eq]
        exact mul_le_mul_of_nonneg_right hb_bound
          (by
            unfold sobolevNormSq
            exact tsum_nonneg fun _ => mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
      calc (∑' m : Fin n → ℤ, (∑' i, weight n (↑k / 2) i * ‖a i‖ * ‖b (m - i)‖) ^ 2)
          = (∑' m : Fin n → ℤ, (∑' i, ‖b i‖ * (weight n (↑k / 2) (m - i) * ‖a (m - i)‖)) ^ 2) :=
              hlhs
        _ ≤ (∑' i : Fin n → ℤ, ‖b i‖) ^ 2 * (∑' m : Fin n → ℤ, (weight n (↑k / 2) m * ‖a m‖) ^
            2) := this.2
        _ ≤ mt3KSq n r * sobolevNormSq n r b * sobolevNormSq n (↑k) a := hmid
  · exact fun m => mul_nonneg ( Real.rpow_nonneg ( add_nonneg zero_le_one ( Finset.sum_nonneg
      fun _ _ => sq_nonneg _ ) ) _ ) ( norm_nonneg _ );
  · assumption;
  · convert h_summable using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
lemma mt3_young_S2
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 + (n : ℝ) / 2 < r)
    {k : ℕ}
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n r a) (hb : MemSobolev n (k : ℝ) b) :
    Summable (fun m => (∑' i, ‖a i‖ * (weight n ((k : ℝ) / 2) (m - i) * ‖b (m - i)‖)) ^ 2) ∧
    ∑' m, (∑' i, ‖a i‖ * (weight n ((k : ℝ) / 2) (m - i) * ‖b (m - i)‖)) ^ 2 ≤
      mt3KSq n r * sobolevNormSq n r a * sobolevNormSq n (k : ℝ) b := by
  have := @young_conv_sq_bound n;
  have := @this ( fun i => ‖a i‖ ) ( fun i => weight n ( k / 2 ) i * ‖b i‖ ) ?_ ?_ ?_ ?_ <;>
      norm_num at *;
  · refine ⟨ this.1, this.2.trans ?_ ⟩;
    refine mul_le_mul ?_ ?_ ?_ ?_;
    · convert tsum_norm_sq_le hn ( by linarith : ( n : ℝ ) < 2 * r ) ha using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
      rfl
    · rw [ sobolevNormSq_half_weight ];
    · exact tsum_nonneg fun _ => sq_nonneg _;
    · exact mul_nonneg ( tsum_nonneg fun _ => by
      exact Real.rpow_nonneg ( by
        exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) _ ) (
          tsum_nonneg fun _ => by
      exact mul_nonneg ( by
        exact Real.rpow_nonneg ( by
          exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) _ ) <|
            sq_nonneg _ );
  · exact fun m => mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ );
  · exact summable_norm_of_memSobolev hn ( by linarith ) ha;
  · convert hb using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    unfold MemSobolev; ring_nf;
    unfold weight; ring_nf;
    exact iff_of_eq ( by
      congr; ext m; rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by
        positivity ) ]; ring_nf )
lemma mt3_young_S3
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 + (n : ℝ) / 2 < r)
    {k : ℕ}
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n ((k : ℝ) - 1) a) (hb : MemSobolev n r b) :
    Summable (fun m => (∑' i, weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ *
        (weight n (1 / 2 : ℝ) (m - i) * ‖b (m - i)‖)) ^ 2) ∧
    ∑' m, (∑' i, weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ *
        (weight n (1 / 2 : ℝ) (m - i) * ‖b (m - i)‖)) ^ 2 ≤
      mt3LSq n r * sobolevNormSq n r b * sobolevNormSq n ((k : ℝ) - 1) a := by
  let f := fun m => weight n (1 / 2 : ℝ) m * ‖b m‖
  let g := fun m => weight n (((k : ℝ) - 1) / 2) m * ‖a m‖
  have hf : Summable f := summable_weighted_norm hn hr hb
  have hg : Summable (fun m => g m ^ 2) := by
    apply ha.congr
    intro m
    dsimp [g]
    rw [weight_half_mul ((k : ℝ) - 1) m]
    ring
  have hbound := young_conv_sq_bound
    (f := f) (g := g)
    (fun m => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    (fun m => mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) hf hg
  have hcomm : (fun m => (∑' i, g i * f (m - i)) ^ 2) =
      (fun m => (∑' i, f i * g (m - i)) ^ 2) := by
    funext m
    congr 1
    rw [← Equiv.tsum_eq (Equiv.subLeft m)]
    apply tsum_congr
    intro i
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
  change Summable (fun m => (∑' i, g i * f (m - i)) ^ 2) ∧ _
  refine ⟨hcomm.symm ▸ hbound.1, ?_⟩
  change (∑' m, (∑' i, g i * f (m - i)) ^ 2) ≤ _
  rw [hcomm]
  apply hbound.2.trans
  change (∑' i, f i) ^ 2 * (∑' m, g m ^ 2) ≤ _
  rw [← sobolevNormSq_half_weight ((k : ℝ) - 1) a]
  exact mul_le_mul_of_nonneg_right (tsum_weighted_norm_sq_le hn hr hb)
    (tsum_nonneg fun m => mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
lemma mt3_young_S4
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 + (n : ℝ) / 2 < r)
    {k : ℕ}
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n r a) (hb : MemSobolev n ((k : ℝ) - 1) b) :
    Summable (fun m => (∑' i, weight n (1 / 2 : ℝ) i * ‖a i‖ *
        (weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖)) ^ 2) ∧
    ∑' m, (∑' i, weight n (1 / 2 : ℝ) i * ‖a i‖ *
        (weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖)) ^ 2 ≤
      mt3LSq n r * sobolevNormSq n r a * sobolevNormSq n ((k : ℝ) - 1) b := by
  have := @young_conv_sq_bound;
  specialize @this n ( fun i => weight n ( 1 / 2 ) i * ‖a i‖ ) ( fun i => weight n ( ( k - 1 ) /
      2 ) i * ‖b i‖ ); norm_num at *;
  refine this ( fun m => mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ ) ) ( fun m =>
      mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ ) ) ?_ ?_ |> fun h => ⟨ h.1, h.2.trans ?_ ⟩;
  · convert summable_weighted_norm hn ( show 1 + ( n : ℝ ) / 2 < r by linarith ) ha using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
  · convert hb using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    unfold MemSobolev; norm_num [ mul_pow, weight ] ;
    exact iff_of_eq ( by
      congr; ext; rw [ ← Real.rpow_natCast, ← Real.rpow_mul ( by
        exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ]; ring_nf );
  · refine mul_le_mul ?_ ?_ ?_ ?_;
    · convert tsum_weighted_norm_sq_le hn hr ha using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    · rw [ show sobolevNormSq n ( k - 1 ) b = ∑' m : Fin n → ℤ, ( weight n ( ( k - 1 ) / 2 ) m *
        ‖b m‖ ) ^ 2 from ?_ ];
      exact sobolevNormSq_half_weight (↑k - 1) b;
    · exact tsum_nonneg fun _ => sq_nonneg _;
    · exact mul_nonneg ( tsum_nonneg fun _ => weight_nonneg _ _ ) ( tsum_nonneg fun _ =>
        mul_nonneg ( weight_nonneg _ _ ) ( sq_nonneg _ ) )
lemma mt3_unsquared_bound {k : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) {r : ℝ} (hr : 1 + (n : ℝ) / 2 < r) (hkr : r ≤ (k : ℝ))
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n (k : ℝ) a) (hb : MemSobolev n (k : ℝ) b)
    (m : Fin n → ℤ) :
    weight n ((k : ℝ) / 2) m * ‖seqConv a b m‖ ≤
      Real.sqrt 2 *
        (∑' i, weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖ +
         ∑' i, ‖a i‖ * (weight n ((k : ℝ) / 2) (m - i) * ‖b (m - i)‖)) +
      Real.sqrt (mt3BStar k) *
        (∑' i, weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ *
            (weight n (1/2 : ℝ) (m - i) * ‖b (m - i)‖) +
         ∑' i, weight n (1/2 : ℝ) i * ‖a i‖ *
            (weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖)) := by
  have h_bound : ∀ i : Fin n → ℤ, weight n ((k : ℝ) / 2) m * ‖a i * b (m - i)‖ ≤
    Real.sqrt 2 * (weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖ + ‖a i‖ * weight n ((k : ℝ) /
        2) (m - i) * ‖b (m - i)‖) +
    Real.sqrt (mt3BStar k) * (weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ * weight n (1 / 2 : ℝ) (m -
        i) * ‖b (m - i)‖ + weight n (1 / 2 : ℝ) i * ‖a i‖ * weight n (((k : ℝ) - 1) / 2) (m - i)
        * ‖b (m - i)‖) := by
      intro i
      have h_bound : weight n ((k : ℝ) / 2) m ≤
        Real.sqrt 2 * (weight n ((k : ℝ) / 2) i + weight n ((k : ℝ) / 2) (m - i)) +
        Real.sqrt (mt3BStar k) * (weight n (((k : ℝ) - 1) / 2) i * weight n (1 / 2 : ℝ) (m - i) +
                                   weight n (1 / 2 : ℝ) i * weight n (((k : ℝ) - 1) / 2) (m -
                                       i)) := by
        convert refined_weight_half hk i ( m - i ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
        norm_num
      convert mul_le_mul_of_nonneg_right h_bound ( norm_nonneg ( a i * b ( m - i ) ) ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
      norm_num
      ring
  have h_summable : Summable (fun i : Fin n → ℤ => weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m -
      i)‖) ∧ Summable (fun i : Fin n → ℤ => ‖a i‖ * weight n ((k : ℝ) / 2) (m - i) * ‖b (m -
      i)‖) ∧ Summable (fun i : Fin n → ℤ => weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ * weight n (1
      / 2 : ℝ) (m - i) * ‖b (m - i)‖) ∧ Summable (fun i : Fin n → ℤ => weight n (1 / 2 : ℝ) i *
      ‖a i‖ * weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖) := by
    refine ⟨ ?_, ?_, ?_, ?_ ⟩;
    · convert summable_alpha_abs_b ha ( summable_norm_of_memSobolev hn ( by
      linarith ) hb ) m using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
    · convert summable_abs_a_beta ( show Summable fun m => ‖a m‖ from ?_ ) ( show MemSobolev n (
      k : ℝ ) b from hb ) m using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
      · ac_rfl;
      · exact summable_norm_of_memSobolev hn ( by linarith [ show ( k : ℝ ) ≥ 1 by norm_cast ] ) ha;
    · have h_summable : Summable (fun i : Fin n → ℤ => weight n ((k : ℝ) - 1) i * ‖a i‖ ^ 2) ∧
        Summable (fun i : Fin n → ℤ => weight n 1 i * ‖b i‖ ^ 2) := by
        constructor;
        · refine Summable.of_nonneg_of_le ( fun i => mul_nonneg ( weight_nonneg _ _ ) (
          sq_nonneg _ ) ) ( fun i => mul_le_mul_of_nonneg_right ( weight_mono ( by
          linarith ) _ ) ( sq_nonneg _ ) ) ha;
        · refine hb.of_nonneg_of_le ( fun i => mul_nonneg ( weight_nonneg _ _ ) ( sq_nonneg _ )
          ) ( fun i => mul_le_mul_of_nonneg_right ( weight_mono ( show ( 1 : ℝ ) ≤ k by
          norm_cast ) _ ) ( sq_nonneg _ ) );
      have h_summable : Summable (fun i : Fin n → ℤ => weight n ((k : ℝ) - 1) i * ‖a i‖ ^ 2 +
          weight n 1 (m - i) * ‖b (m - i)‖ ^ 2) := by
        exact Summable.add h_summable.1 ( h_summable.2.comp_injective ( sub_right_injective ) );
      refine .of_nonneg_of_le ( fun i => ?_ ) ( fun i => ?_ ) h_summable;
      · exact mul_nonneg ( mul_nonneg ( mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ ) ) (
          weight_nonneg _ _ ) ) ( norm_nonneg _ );
      · have h_weight_prod : weight n ((k : ℝ) - 1) i = weight n ((k - 1) / 2) i * weight n ((k
          - 1) / 2) i ∧ weight n 1 (m - i) = weight n (1 / 2) (m - i) * weight n (1 / 2) (m - i)
          := by
          unfold weight; ring_nf; norm_num;
          exact ⟨ by
            rw [ ← Real.rpow_natCast _ 2, ← Real.rpow_mul ( by
              exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ];
                ring_nf, by
            rw [ ← Real.rpow_natCast _ 2, ← Real.rpow_mul ( by
              exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ];
                norm_num ⟩;
        rw [ h_weight_prod.1, h_weight_prod.2 ];
        nlinarith only [ sq_nonneg ( weight n ( ( k - 1 ) / 2 ) i * ‖a i‖ - weight n ( 1 / 2 ) (
            m - i ) * ‖b ( m - i )‖ ) ];
    · have h_summable : Summable (fun i : Fin n → ℤ => weight n (1 / 2 : ℝ) i * ‖a i‖) := by
        have h_summable_a : Summable (fun i : Fin n → ℤ => ‖a i‖ * weight n (1 / 2) i) := by
          have := summable_weighted_norm hn (by linarith : 1 + (n : ℝ) / 2 < k) (by
          exact ha : MemSobolev n k a)
          simpa only [ mul_comm ] using this;
        simpa only [ mul_comm ] using h_summable_a;
      have h_summable : Summable (fun i : Fin n → ℤ => weight n (1 / 2 : ℝ) i * ‖a i‖ * (weight
          n ((k - 1) / 2 : ℝ) (m - i) * ‖b (m - i)‖)) := by
        have h_bounded : ∃ C, ∀ i : Fin n → ℤ, weight n ((k - 1) / 2 : ℝ) (m - i) * ‖b (m - i)‖
            ≤ C := by
          have h_bounded : ∃ C, ∀ i : Fin n → ℤ, weight n ((k - 1) / 2 : ℝ) i * ‖b i‖ ≤ C := by
            have h_summable : Summable (fun i : Fin n → ℤ => weight n (k : ℝ) i * ‖b i‖ ^ 2) := by
              exact hb
            have h_bounded : ∃ C, ∀ i : Fin n → ℤ, weight n (k : ℝ) i * ‖b i‖ ^ 2 ≤ C := by
              exact ⟨ _, fun i => Summable.le_tsum h_summable i <| fun _ _ => mul_nonneg (
                  weight_nonneg _ _ ) ( sq_nonneg _ ) ⟩;
            obtain ⟨ C, hC ⟩ := h_bounded;
            use Real.sqrt C;
            intro i
            have h_weight : weight n ((k - 1) / 2 : ℝ) i ^ 2 ≤ weight n (k : ℝ) i := by
              rw [ show ( k : ℝ ) = ( k - 1 ) / 2 + ( k - 1 ) / 2 + 1 by
                ring ]; norm_num [ weight ]; ring_nf; norm_num;
              rw [ ← Real.rpow_natCast _ 2, ← Real.rpow_mul ( by
                exact add_nonneg zero_le_one <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ];
                  ring_nf;
              exact_mod_cast Real.rpow_le_rpow_of_exponent_le ( show 1 + ∑ x : Fin n, ( i x : ℝ
                ) ^ 2 ≥ 1 by
                exact le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ) (
                  show ( -1 + k : ℝ ) ≤ k by
                linarith );
            exact Real.le_sqrt_of_sq_le ( by
              nlinarith [ hC i, show 0 ≤ weight n ( ( k - 1 ) / 2 : ℝ ) i from weight_nonneg _ _
                ] );
          exact ⟨ h_bounded.choose, fun i => h_bounded.choose_spec _ ⟩
        exact Summable.of_nonneg_of_le ( fun i => mul_nonneg ( mul_nonneg ( weight_nonneg _ _ )
            ( norm_nonneg _ ) ) ( mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ ) ) ) ( fun i
            => mul_le_mul_of_nonneg_left ( h_bounded.choose_spec i ) ( mul_nonneg (
            weight_nonneg _ _ ) ( norm_nonneg _ ) ) ) ( h_summable.mul_right _ );
      simpa only [ mul_assoc ] using h_summable;
  have h_summable : Summable (fun i : Fin n → ℤ => a i * b (m - i)) := by
    have h_summable : Summable (fun i : Fin n → ℤ => ‖a i‖ * ‖b (m - i)‖) := by
      have h_summable : Summable (fun i : Fin n → ℤ => ‖a i‖) ∧ Summable (fun i : Fin n → ℤ =>
          ‖b i‖) := by
        exact ⟨ summable_norm_of_memSobolev hn ( by
          linarith ) ha, summable_norm_of_memSobolev hn ( by
          linarith ) hb ⟩;
      exact Summable.of_nonneg_of_le ( fun i => mul_nonneg ( norm_nonneg _ ) ( norm_nonneg _ ) )
        ( fun i => mul_le_mul_of_nonneg_left ( Summable.le_tsum ( h_summable.2 ) ( m - i ) ( by
        norm_num ) ) ( norm_nonneg _ ) ) ( h_summable.1.mul_right _ );
    exact .of_norm <| by simpa using h_summable;
  have h_summable : weight n ((k : ℝ) / 2) m * ‖∑' i : Fin n → ℤ, a i * b (m - i)‖ ≤ ∑' i : Fin
      n → ℤ, weight n ((k : ℝ) / 2) m * ‖a i * b (m - i)‖ := by
    rw [ tsum_mul_left ];
    exact mul_le_mul_of_nonneg_left ( norm_tsum_le_tsum_norm ( by
      simpa using h_summable.norm ) ) ( weight_nonneg _ _ );
  refine le_trans h_summable <| le_trans ( Summable.tsum_le_tsum h_bound ?_ ?_ ) ?_;
  · exact Summable.mul_left _ ( by
    simpa [ norm_mul ] using Summable.norm ‹Summable fun i : Fin n → ℤ => a i * b ( m - i ) › );
  · exact Summable.add ( Summable.mul_left _ ( Summable.add ( by
    tauto ) ( by
    tauto ) ) ) ( Summable.mul_left _ ( Summable.add ( by
    tauto ) ( by
    tauto ) ) );
  · rw [ Summable.tsum_add, Summable.tsum_mul_left, Summable.tsum_mul_left ];
    · simp_all +decide [ mul_assoc, Summable.tsum_add ];
    · exact Summable.add ( by tauto ) ( by tauto );
    · exact Summable.add ( by tauto ) ( by tauto );
    · exact Summable.mul_left _ ( Summable.add ( by tauto ) ( by tauto ) );
    · exact Summable.mul_left _ ( Summable.add ( by tauto ) ( by tauto ) )
lemma mt3_pointwise_sq_bound {k : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) {r : ℝ} (hr : 1 + (n : ℝ) / 2 < r) (hkr : r ≤ (k : ℝ))
    {a b : (Fin n → ℤ) → ℂ}
    (ha : MemSobolev n (k : ℝ) a) (hb : MemSobolev n (k : ℝ) b)
    (m : Fin n → ℤ) :
    weight n (k : ℝ) m * ‖seqConv a b m‖ ^ 2 ≤
      8 * ((∑' i, weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖) ^ 2 +
           (∑' i, ‖a i‖ * (weight n ((k : ℝ) / 2) (m - i) * ‖b (m - i)‖)) ^ 2) +
      4 * mt3BStar k *
        ((∑' i, weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ *
            (weight n (1/2 : ℝ) (m - i) * ‖b (m - i)‖)) ^ 2 +
         (∑' i, weight n (1/2 : ℝ) i * ‖a i‖ *
            (weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖)) ^ 2) := by
  have h_sq : (weight n ((k : ℝ) / 2) m * ‖seqConv a b m‖)^2 ≤ (Real.sqrt 2 * ( (∑' i, weight n
      ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖) + (∑' i, ‖a i‖ * (weight n ((k : ℝ) / 2) (m - i) *
      ‖b (m - i)‖)) ) + Real.sqrt (mt3BStar k) * ( (∑' i, weight n (((k : ℝ) - 1) / 2) i * ‖a i‖
      * (weight n (1/2 : ℝ) (m - i) * ‖b (m - i)‖)) + (∑' i, weight n (1/2 : ℝ) i * ‖a i‖ *
      (weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖)) ))^2 := by
    apply_rules [ pow_le_pow_left₀, mt3_unsquared_bound ]
    exact mul_nonneg ( weight_nonneg _ _ ) ( norm_nonneg _ )
  refine le_trans ?_ ( h_sq.trans ?_ )
  · rw [ weight_half_mul ]; ring_nf; norm_num
  · have h_sq : ∀ x y : ℝ, (Real.sqrt 2 * x + Real.sqrt (mt3BStar k) * y)^2 ≤ 2 * 2 * x^2 + 2 *
      mt3BStar k * y^2 := by
      intro x y; nlinarith only [ sq_nonneg ( Real.sqrt 2 * x - Real.sqrt ( mt3BStar k ) * y ),
        Real.mul_self_sqrt ( show 0 ≤ 2 by
        norm_num ), Real.mul_self_sqrt ( show 0 ≤ mt3BStar k by
        exact mt3BStar_nonneg hk ) ]
    refine le_trans ( h_sq _ _ ) ?_
    nlinarith only [ sq_nonneg ( ( ∑' i : Fin n → ℤ, weight n ( k / 2 ) i * ‖a i‖ * ‖b ( m - i
        )‖ ) - ( ∑' i : Fin n → ℤ, ‖a i‖ * ( weight n ( k / 2 ) ( m - i ) * ‖b ( m - i )‖ ) ) ),
        sq_nonneg ( ( ∑' i : Fin n → ℤ, weight n ( ( k - 1 ) / 2 ) i * ‖a i‖ * ( weight n ( 1 /
        2 ) ( m - i ) * ‖b ( m - i )‖ ) ) - ( ∑' i : Fin n → ℤ, weight n ( 1 / 2 ) i * ‖a i‖ * (
        weight n ( ( k - 1 ) / 2 ) ( m - i ) * ‖b ( m - i )‖ ) ) ), show 0 ≤ mt3BStar k from
        mt3BStar_nonneg hk ]
theorem third_multiplication_theorem_seq
    {n : Nat} (hn : 0 < n) {r : Real} (hr : 1 + (n : Real) / 2 < r)
    {k : Nat} (hkr : r ≤ (k : Real))
    {a b : (Fin n → Int) → Complex}
    (ha : MemSobolev n k a) (hb : MemSobolev n k b) :
    And (MemSobolev n k (seqConv a b))
        (sobolevNormSq n k (seqConv a b)
           ≤ mt3AConstSq n r
              * (sobolevNormSq n k a * sobolevNormSq n r b
                 + sobolevNormSq n r a * sobolevNormSq n k b)
             + mt3BConstSq n k r
              * (sobolevNormSq n ((k : Real) - 1) a * sobolevNormSq n r b
                 + sobolevNormSq n r a * sobolevNormSq n ((k : Real) - 1) b)) := by
  have h_mem : MemSobolev n (k : ℝ) (seqConv a b) := by
    exact second_multiplication_theorem_seq hn ( by linarith ) ha hb |>.1;
  refine ⟨ h_mem, ?_ ⟩;
  have h_sum : ∀ m : Fin n → ℤ, weight n (k : ℝ) m * ‖seqConv a b m‖ ^ 2 ≤
    8 * ((∑' i, weight n ((k : ℝ) / 2) i * ‖a i‖ * ‖b (m - i)‖) ^ 2 +
         (∑' i, ‖a i‖ * (weight n ((k : ℝ) / 2) (m - i) * ‖b (m - i)‖)) ^ 2) +
    4 * mt3BStar k *
      ((∑' i, weight n (((k : ℝ) - 1) / 2) i * ‖a i‖ *
          (weight n (1/2 : ℝ) (m - i) * ‖b (m - i)‖)) ^ 2 +
       (∑' i, weight n (1/2 : ℝ) i * ‖a i‖ *
          (weight n (((k : ℝ) - 1) / 2) (m - i) * ‖b (m - i)‖)) ^ 2) := by
            apply mt3_pointwise_sq_bound;
            exacts [ Nat.one_le_iff_ne_zero.mpr ( by
              rintro rfl; norm_num at *; linarith [ show ( n : ℝ ) ≥ 1 by
                norm_cast ] ), hn, hr, hkr, ha, hb ];
  refine le_trans ( Summable.tsum_le_tsum h_sum ?_ ?_ ) ?_;
  · convert h_mem using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
    rfl
  · refine Summable.add ?_ ?_;
    · have := mt3_young_S1 hn hr ha ( show MemSobolev n r b from ?_ );
      · have := mt3_young_S2 hn hr ( show MemSobolev n r a from ?_ ) hb;
        · exact Summable.mul_left _ ( Summable.add ( by tauto ) ( by tauto ) );
        · exact ha.mono ( by linarith );
      · exact hb.mono ( by linarith );
    · refine Summable.mul_left _ ?_;
      refine Summable.add ?_ ?_;
      · convert mt3_young_S3 hn hr _ _ |>.1 using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
        · exact ha.mono ( by linarith );
        · exact hb.mono ( by linarith );
      · convert mt3_young_S4 hn hr _ _ |>.1 using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
        · exact ha.mono ( by linarith );
        · exact MemSobolev.mono hb ( by linarith );
  · rw [ Summable.tsum_add ];
    · refine add_le_add ?_ ?_;
      · rw [ tsum_mul_left, Summable.tsum_add ];
        · have := mt3_young_S1 hn hr ha ( show MemSobolev n r b from ?_ );
          · have := mt3_young_S2 hn hr ( show MemSobolev n r a from ?_ ) hb;
            · unfold mt3AConstSq; nlinarith;
            · exact ha.mono ( by linarith );
          · exact hb.mono ( by linarith );
        · have := mt3_young_S1 hn hr ha ( show MemSobolev n r b from ?_ );
          · exact this.1;
          · exact hb.mono ( by linarith );
        · convert mt3_young_S2 hn hr ( show MemSobolev n r a from ?_ ) ( show MemSobolev n (
            k : ℝ ) b from ?_ ) |>.1 using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
          · exact ha.mono ( by linarith );
          · exact hb;
      · rw [ tsum_mul_left, Summable.tsum_add ];
        · unfold mt3BConstSq;
          rw [ mul_assoc ];
          rw [ mul_assoc, mul_assoc ];
          gcongr;
          · exact mt3BStar_nonneg ( Nat.one_le_iff_ne_zero.mpr ( by
            rintro rfl; norm_num at *; linarith [ show ( n : ℝ ) ≥ 1 by
              norm_cast ] ) );
          · convert add_le_add ( mt3_young_S3 hn hr ( show MemSobolev n ( ( k : ℝ ) - 1 ) a
              from ?_ ) ( show MemSobolev n r b from ?_ ) |>.2 ) ( mt3_young_S4 hn hr ( show
              MemSobolev n r a from ?_ ) ( show MemSobolev n ( ( k : ℝ ) - 1 ) b from ?_ ) |>.2
              ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
            · ring;
            · exact MemSobolev.mono ha ( by linarith );
            · exact MemSobolev.mono hb ( by linarith );
            · exact ha.mono ( by linarith );
            · exact MemSobolev.mono hb ( by linarith );
        · convert mt3_young_S3 hn hr _ _ |>.1 using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
          · exact ha.mono ( by linarith );
          · exact hb.mono ( by linarith );
        · convert mt3_young_S4 hn hr _ _ |>.1 using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip);
          · exact ha.mono ( by linarith );
          · exact MemSobolev.mono hb ( by linarith );
    · refine Summable.mul_left _ ?_;
      refine Summable.add ?_ ?_;
      · have := mt3_young_S1 hn (by linarith) ha hb;
        exact this.1;
      · apply (mt3_young_S2 hn hr (by
        exact ha.mono ( by linarith )) (by
        exact hb)).left;
    · have := mt3_young_S3 hn hr ( show MemSobolev n ( ( k : ℝ ) - 1 ) a from ?_ ) ( show
        MemSobolev n r b from ?_ );
      · have := mt3_young_S4 hn hr ( show MemSobolev n r a from ?_ ) ( show MemSobolev n ( (
          k : ℝ ) - 1 ) b from ?_ );
        · exact Summable.mul_left _ ( Summable.add ( by tauto ) ( by tauto ) );
        · exact ha.mono ( by linarith );
        · exact MemSobolev.mono hb ( by linarith );
      · exact ha.mono ( by linarith );
      · exact hb.mono hkr
end NashEmbedding.Sobolev
end
end M_Sobolev_MultiplicationBootstrap

section M_Torus_Perturbation_GuntherOperator
open scoped BigOperators
open Filter Topology NashEmbedding.Sobolev
noncomputable
section
namespace NashEmbedding
variable {n N : ℕ}
abbrev Seq (n : ℕ) := (Fin n → ℤ) → ℂ
def vpartial (i : Fin n) (v : VecSeq n N) : VecSeq n N := fun α => partialCoeff i (v α)
def vlap (v : VecSeq n N) : VecSeq n N := fun α m => -(laplacianCoeff (v α) m)
def dotConv (v w : VecSeq n N) : Seq n := fun m => ∑ α, seqConv (v α) (w α) m
def smulSeq (f : Seq n) (a : VecSeq n N) : VecSeq n N := fun α => seqConv f (a α)
def lower (n N : ℕ) (r k : ℕ) (v w : VecSeq n N) : ℝ :=
  vecNormSq n N ((k - 1 : ℕ) : ℝ) v * vecNormSq n N r w
    + vecNormSq n N r v * vecNormSq n N ((k - 1 : ℕ) : ℝ) w
    + vecNormSq n N r v * vecNormSq n N r w
def top (n N : ℕ) (r k : ℕ) (v w : VecSeq n N) : ℝ :=
  vecNormSq n N k v * vecNormSq n N r w + vecNormSq n N r v * vecNormSq n N k w
lemma lower_nonneg (r k : ℕ) (v w : VecSeq n N) : 0 ≤ lower n N r k v w := by
  unfold lower
  have h := vecNormSq_nonneg (n := n) (N := N)
  exact add_nonneg (add_nonneg (mul_nonneg (h _ _) (h _ _)) (mul_nonneg (h _ _) (h _ _)))
    (mul_nonneg (h _ _) (h _ _))
lemma top_nonneg (r k : ℕ) (v w : VecSeq n N) : 0 ≤ top n N r k v w := by
  unfold top
  have h := vecNormSq_nonneg (n := n) (N := N)
  exact add_nonneg (mul_nonneg (h _ _) (h _ _)) (mul_nonneg (h _ _) (h _ _))
lemma lower_mono {r k : ℕ} {v w : VecSeq n N}
    (hv : VMem n N (k + 1 : ℕ) v) (hw : VMem n N (k + 1 : ℕ) w) :
    lower n N r k v w ≤ lower n N r (k + 1) v w := by
  unfold lower
  simp only [Nat.add_sub_cancel]
  have hkk : ((k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hvk : VMem n N ((k : ℕ) : ℝ) v := hv.mono hkk
  have hwk : VMem n N ((k : ℕ) : ℝ) w := hw.mono hkk
  have hsub : ((k - 1 : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hv1 : vecNormSq n N ((k - 1 : ℕ) : ℝ) v ≤ vecNormSq n N ((k : ℕ) : ℝ) v :=
    vecNormSq_mono hvk hsub
  have hw1 : vecNormSq n N ((k - 1 : ℕ) : ℝ) w ≤ vecNormSq n N ((k : ℕ) : ℝ) w :=
    vecNormSq_mono hwk hsub
  have hv0 : 0 ≤ vecNormSq n N ((r : ℕ) : ℝ) v := vecNormSq_nonneg _ _
  have hw0 : 0 ≤ vecNormSq n N ((r : ℕ) : ℝ) w := vecNormSq_nonneg _ _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hv1 hw0)
    (mul_le_mul_of_nonneg_left hw1 hv0)) le_rfl
lemma top_le_lower_succ (r k : ℕ) (v w : VecSeq n N) :
    top n N r k v w ≤ lower n N r (k + 1) v w := by
  unfold top lower
  simp only [Nat.add_sub_cancel]
  exact le_add_of_nonneg_right (mul_nonneg (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _))
structure IsDerivOp (D : VecSeq n N → VecSeq n N) (d : ℕ) : Prop where
  sub : ∀ v w, D (v - w) = D v - D w
  mem : ∀ (s : ℝ) (v : VecSeq n N), VMem n N (s + d) v → VMem n N s (D v)
  bound : ∀ (s : ℝ) (v : VecSeq n N), VMem n N (s + d) v →
    vecNormSq n N s (D v) ≤ vecNormSq n N (s + d) v
lemma isDerivOp_vpartial (i : Fin n) : IsDerivOp (vpartial (N := N) i) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    funext α m
    simp only [vpartial, partialCoeff, Pi.sub_apply]
    ring
  · intro s v hv α
    have h : MemSobolev n (s + 1) (v α) := by simpa using hv α
    exact memSobolev_partialCoeff h i
  · intro s v hv
    unfold vecNormSq
    refine Finset.sum_le_sum fun α _ => ?_
    have h : MemSobolev n (s + 1) (v α) := by simpa using hv α
    have := sobolevNormSq_partialCoeff_le h i
    simpa [vpartial] using this
lemma isDerivOp_vlap : IsDerivOp (vlap (n := n) (N := N)) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    funext α m
    simp only [vlap, laplacianCoeff, Pi.sub_apply]
    ring
  · intro s v hv α
    have h : MemSobolev n (s + 2) (v α) := by simpa using hv α
    exact (memSobolev_laplacianCoeff h).neg
  · intro s v hv
    unfold vecNormSq
    refine Finset.sum_le_sum fun α _ => ?_
    have h : MemSobolev n (s + 2) (v α) := by simpa using hv α
    have hb := sobolevNormSq_laplacianCoeff_le h
    have he : sobolevNormSq n s (vlap v α) = sobolevNormSq n s (laplacianCoeff (v α)) :=
      sobolevNormSq_neg s (laplacianCoeff (v α))
    rw [he]
    simpa using hb
lemma IsDerivOp.comp {D₁ D₂ : VecSeq n N → VecSeq n N} {d₁ d₂ : ℕ}
    (h₁ : IsDerivOp D₁ d₁) (h₂ : IsDerivOp D₂ d₂) : IsDerivOp (fun v => D₁ (D₂ v)) (d₁ + d₂) := by
  have hcast : ∀ s : ℝ, s + ((d₁ + d₂ : ℕ) : ℝ) = (s + (d₂ : ℝ)) + (d₁ : ℝ) := by
    intro s; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    rw [h₂.sub, h₁.sub]
  · intro s v hv
    rw [hcast s] at hv
    exact h₁.mem s _ (h₂.mem (s + (d₁ : ℝ)) v (by rw [add_right_comm]; exact hv))
  · intro s v hv
    rw [hcast s] at hv ⊢
    have h2 : VMem n N (s + (d₁ : ℝ)) (D₂ v) :=
      h₂.mem (s + (d₁ : ℝ)) v (by rw [add_right_comm]; exact hv)
    calc vecNormSq n N s (D₁ (D₂ v)) ≤ vecNormSq n N (s + (d₁ : ℝ)) (D₂ v) :=
          h₁.bound s _ h2
      _ ≤ vecNormSq n N ((s + (d₁ : ℝ)) + (d₂ : ℝ)) v :=
          h₂.bound (s + (d₁ : ℝ)) v (by rw [add_right_comm]; exact hv)
      _ = vecNormSq n N ((s + (d₂ : ℝ)) + (d₁ : ℝ)) v := by rw [add_right_comm]
lemma isDerivOp_vpartial_vpartial (i j : Fin n) :
    IsDerivOp (fun v : VecSeq n N => vpartial i (vpartial j v)) 2 :=
  (isDerivOp_vpartial i).comp (isDerivOp_vpartial j)
structure ScalarTame (n N r : ℕ) (Q : VecSeq n N → VecSeq n N → Seq n) (A' : ℝ) (Bk : ℕ → ℝ) :
    Prop where
  A'_nonneg : 0 ≤ A'
  Bk_nonneg : ∀ k, 0 ≤ Bk k
  mem : ∀ k : ℕ, r ≤ k → ∀ v w, VMem n N k v → VMem n N k w → MemSobolev n k (Q v w)
  bound : ∀ k : ℕ, r ≤ k → ∀ v w, VMem n N k v → VMem n N k w →
    sobolevNormSq n k (Q v w) ≤ A' * top n N r k v w + Bk k * lower n N r k v w
  sub_left : ∀ v v' w, VMem n N r v → VMem n N r v' → VMem n N r w →
    Q (v - v') w = fun m => Q v w m - Q v' w m
  sub_right : ∀ v w w', VMem n N r v → VMem n N r w → VMem n N r w' →
    Q v (w - w') = fun m => Q v w m - Q v w' m
structure VecTame (n N r : ℕ) (Q : VecSeq n N → VecSeq n N → VecSeq n N) (A' : ℝ) (Bk : ℕ → ℝ) :
    Prop where
  A'_nonneg : 0 ≤ A'
  Bk_nonneg : ∀ k, 0 ≤ Bk k
  mem : ∀ k : ℕ, r ≤ k → ∀ v w, VMem n N k v → VMem n N k w → VMem n N k (Q v w)
  bound : ∀ k : ℕ, r ≤ k → ∀ v w, VMem n N k v → VMem n N k w →
    vecNormSq n N k (Q v w) ≤ A' * top n N r k v w + Bk k * lower n N r k v w
  sub_left : ∀ v v' w, VMem n N r v → VMem n N r v' → VMem n N r w →
    Q (v - v') w = Q v w - Q v' w
  sub_right : ∀ v w w', VMem n N r v → VMem n N r w → VMem n N r w' →
    Q v (w - w') = Q v w - Q v w'
lemma ScalarTame.add {r : ℕ} {Q₁ Q₂ : VecSeq n N → VecSeq n N → Seq n} {A₁ A₂ : ℝ} {B₁ B₂ : ℕ → ℝ}
    (h₁ : ScalarTame n N r Q₁ A₁ B₁) (h₂ : ScalarTame n N r Q₂ A₂ B₂) :
    ScalarTame n N r (fun v w m => Q₁ v w m + Q₂ v w m) (2 * (A₁ + A₂)) (fun k => 2 * (B₁ k + B₂
        k)) := by
  refine ⟨by linarith [h₁.A'_nonneg, h₂.A'_nonneg], fun k => by
    linarith [h₁.Bk_nonneg k, h₂.Bk_nonneg k], ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact (h₁.mem k hk v w hv hw).add (h₂.mem k hk v w hv hw)
  · intro k hk v w hv hw
    have hb₁ := h₁.bound k hk v w hv hw
    have hb₂ := h₂.bound k hk v w hv hw
    have hadd := sobolevNormSq_add_le (h₁.mem k hk v w hv hw) (h₂.mem k hk v w hv hw)
    linarith
  · intro v v' w hv hv' hw
    have e₁ : ∀ m, Q₁ (v - v') w m = Q₁ v w m - Q₁ v' w m :=
      fun m => congrFun (h₁.sub_left v v' w hv hv' hw) m
    have e₂ : ∀ m, Q₂ (v - v') w m = Q₂ v w m - Q₂ v' w m :=
      fun m => congrFun (h₂.sub_left v v' w hv hv' hw) m
    funext m
    rw [e₁ m, e₂ m]
    ring
  · intro v w w' hv hw hw'
    have e₁ : ∀ m, Q₁ v (w - w') m = Q₁ v w m - Q₁ v w' m :=
      fun m => congrFun (h₁.sub_right v w w' hv hw hw') m
    have e₂ : ∀ m, Q₂ v (w - w') m = Q₂ v w m - Q₂ v w' m :=
      fun m => congrFun (h₂.sub_right v w w' hv hw hw') m
    funext m
    rw [e₁ m, e₂ m]
    ring
lemma ScalarTame.const_mul {r : ℕ} {Q : VecSeq n N → VecSeq n N → Seq n} {A' : ℝ} {Bk : ℕ → ℝ}
    (h : ScalarTame n N r Q A' Bk) (c : ℝ) :
    ScalarTame n N r (fun v w m => (c : ℂ) * Q v w m) (c ^ 2 * A') (fun k => c ^ 2 * Bk k) := by
  have hc2 : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
  have hnorm : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨mul_nonneg hc2 h.A'_nonneg, fun k => mul_nonneg hc2 (h.Bk_nonneg k), ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact (h.mem k hk v w hv hw).smul (c : ℂ)
  · intro k hk v w hv hw
    have hb := h.bound k hk v w hv hw
    have heq : sobolevNormSq n k (fun m => (c : ℂ) * Q v w m) = c ^ 2 * sobolevNormSq n k (Q v
        w) := by
      rw [sobolevNormSq_smul, hnorm]
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hb hc2]
  · intro v v' w hv hv' hw
    have e : ∀ m, Q (v - v') w m = Q v w m - Q v' w m :=
      fun m => congrFun (h.sub_left v v' w hv hv' hw) m
    funext m
    rw [e m]
    ring
  · intro v w w' hv hw hw'
    have e : ∀ m, Q v (w - w') m = Q v w m - Q v w' m :=
      fun m => congrFun (h.sub_right v w w' hv hw hw') m
    funext m
    rw [e m]
    ring
lemma ScalarTame.neg {r : ℕ} {Q : VecSeq n N → VecSeq n N → Seq n} {A' : ℝ} {Bk : ℕ → ℝ}
    (h : ScalarTame n N r Q A' Bk) : ScalarTame n N r (fun v w m => -Q v w m) A' Bk := by
  refine ⟨h.A'_nonneg, h.Bk_nonneg, ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact (h.mem k hk v w hv hw).neg
  · intro k hk v w hv hw
    rw [sobolevNormSq_neg]
    exact h.bound k hk v w hv hw
  · intro v v' w hv hv' hw
    have e : ∀ m, Q (v - v') w m = Q v w m - Q v' w m :=
      fun m => congrFun (h.sub_left v v' w hv hv' hw) m
    funext m
    rw [e m]
    ring
  · intro v w w' hv hw hw'
    have e : ∀ m, Q v (w - w') m = Q v w m - Q v w' m :=
      fun m => congrFun (h.sub_right v w w' hv hw hw') m
    funext m
    rw [e m]
    ring
lemma ScalarTame.finset_sum {ι : Type*} {r : ℕ} (S : Finset ι)
    {Q : ι → VecSeq n N → VecSeq n N → Seq n} {A' : ι → ℝ} {Bk : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, ScalarTame n N r (Q i) (A' i) (Bk i)) :
    ScalarTame n N r (fun v w m => ∑ i ∈ S, Q i v w m) (S.card * ∑ i ∈ S, A' i)
      (fun k => S.card * ∑ i ∈ S, Bk i k) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i hi => (h i hi).A'_nonneg),
    fun k => mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i hi => (h i hi).Bk_nonneg k), ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact MemSobolev.finset_sum S fun i hi => (h i hi).mem k hk v w hv hw
  · intro k hk v w hv hw
    calc sobolevNormSq n k (fun m => ∑ i ∈ S, Q i v w m)
        ≤ S.card * ∑ i ∈ S, sobolevNormSq n k (Q i v w) :=
          sobolevNormSq_finset_sum_le S fun i hi => (h i hi).mem k hk v w hv hw
      _ ≤ S.card * ∑ i ∈ S, (A' i * top n N r k v w + Bk i k * lower n N r k v w) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun i hi => (h i hi).bound k hk v w hv hw
      _ = (S.card * ∑ i ∈ S, A' i) * top n N r k v w
            + (S.card * ∑ i ∈ S, Bk i k) * lower n N r k v w := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
  · intro v v' w hv hv' hw
    funext m
    have e : ∀ i ∈ S, Q i (v - v') w m = Q i v w m - Q i v' w m :=
      fun i hi => congrFun ((h i hi).sub_left v v' w hv hv' hw) m
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl e
  · intro v w w' hv hw hw'
    funext m
    have e : ∀ i ∈ S, Q i v (w - w') m = Q i v w m - Q i v w' m :=
      fun i hi => congrFun ((h i hi).sub_right v w w' hv hw hw') m
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl e
lemma VecTame.add {r : ℕ} {Q₁ Q₂ : VecSeq n N → VecSeq n N → VecSeq n N} {A₁ A₂ : ℝ} {B₁ B₂ : ℕ → ℝ}
    (h₁ : VecTame n N r Q₁ A₁ B₁) (h₂ : VecTame n N r Q₂ A₂ B₂) :
    VecTame n N r (fun v w => Q₁ v w + Q₂ v w) (2 * (A₁ + A₂)) (fun k => 2 * (B₁ k + B₂ k)) := by
  refine ⟨by linarith [h₁.A'_nonneg, h₂.A'_nonneg], fun k => by
    linarith [h₁.Bk_nonneg k, h₂.Bk_nonneg k], ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact (h₁.mem k hk v w hv hw).add (h₂.mem k hk v w hv hw)
  · intro k hk v w hv hw
    have hb₁ := h₁.bound k hk v w hv hw
    have hb₂ := h₂.bound k hk v w hv hw
    have hadd := vecNormSq_add_le (h₁.mem k hk v w hv hw) (h₂.mem k hk v w hv hw)
    linarith
  · intro v v' w hv hv' hw
    rw [h₁.sub_left v v' w hv hv' hw, h₂.sub_left v v' w hv hv' hw]
    abel
  · intro v w w' hv hw hw'
    rw [h₁.sub_right v w w' hv hw hw', h₂.sub_right v w w' hv hw hw']
    abel
lemma VecTame.neg {r : ℕ} {Q : VecSeq n N → VecSeq n N → VecSeq n N} {A' : ℝ} {Bk : ℕ → ℝ}
    (h : VecTame n N r Q A' Bk) : VecTame n N r (fun v w => -Q v w) A' Bk := by
  refine ⟨h.A'_nonneg, h.Bk_nonneg, ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact (h.mem k hk v w hv hw).neg
  · intro k hk v w hv hw
    rw [vecNormSq_neg]
    exact h.bound k hk v w hv hw
  · intro v v' w hv hv' hw
    rw [h.sub_left v v' w hv hv' hw]
    abel
  · intro v w w' hv hw hw'
    rw [h.sub_right v w w' hv hw hw']
    abel
lemma VecTame.finset_sum {ι : Type*} {r : ℕ} (S : Finset ι)
    {Q : ι → VecSeq n N → VecSeq n N → VecSeq n N} {A' : ι → ℝ} {Bk : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, VecTame n N r (Q i) (A' i) (Bk i)) :
    VecTame n N r (fun v w => ∑ i ∈ S, Q i v w) (S.card * ∑ i ∈ S, A' i)
      (fun k => S.card * ∑ i ∈ S, Bk i k) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i hi => (h i hi).A'_nonneg),
    fun k => mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun i hi => (h i hi).Bk_nonneg k), ?_, ?_, ?_, ?_⟩
  · intro k hk v w hv hw
    exact VMem.finset_sum S fun i hi => (h i hi).mem k hk v w hv hw
  · intro k hk v w hv hw
    calc vecNormSq n N k (∑ i ∈ S, Q i v w)
        ≤ S.card * ∑ i ∈ S, vecNormSq n N k (Q i v w) :=
          vecNormSq_finset_sum_le S fun i hi => (h i hi).mem k hk v w hv hw
      _ ≤ S.card * ∑ i ∈ S, (A' i * top n N r k v w + Bk i k * lower n N r k v w) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun i hi => (h i hi).bound k hk v w hv hw
      _ = (S.card * ∑ i ∈ S, A' i) * top n N r k v w
            + (S.card * ∑ i ∈ S, Bk i k) * lower n N r k v w := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
  · intro v v' w hv hv' hw
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).sub_left v v' w hv hv' hw
  · intro v w w' hv hw hw'
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).sub_right v w w' hv hw hw'
def smulTopConst (n N r : ℕ) (a : VecSeq n N) (A' : ℝ) : ℝ :=
  mt3AConstSq n r * vecNormSq n N r a * A'
def smulLowConst (n N r : ℕ) (a : VecSeq n N) (A' : ℝ) (Bk : ℕ → ℝ) (k : ℕ) : ℝ :=
  (mt3AConstSq n r + mt3BConstSq n k r)
    * (vecNormSq n N r a + vecNormSq n N k a + vecNormSq n N ((k - 1 : ℕ) : ℝ) a)
    * (Bk k + Bk (k - 1) + 3 * A' + 3 * Bk r + 1)
theorem ScalarTame.smulSeq (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < r)
    {Q : VecSeq n N → VecSeq n N → Seq n} {A' : ℝ} {Bk : ℕ → ℝ}
    (h : ScalarTame n N r Q A' Bk) (a : VecSeq n N) (ha : ∀ k : ℕ, VMem n N k a) :
    VecTame n N r (fun v w => smulSeq (Q v w) a) (smulTopConst n N r a A')
      (smulLowConst n N r a A' Bk) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) < (r : ℝ) := by linarith only [hr, hn1]
  have h2r : (n : ℝ) < 2 * (r : ℝ) := by linarith only [hr]
  have hA3 : 0 ≤ mt3AConstSq n (r : ℝ) := by
    have h0 : (0 : ℝ) ≤ mt3KSq n (r : ℝ) := by
      unfold mt3KSq; exact tsum_nonneg fun j => weight_nonneg _ _
    unfold mt3AConstSq
    linarith only [h0]
  have hB3 : ∀ j : ℕ, 0 ≤ mt3BConstSq n j (r : ℝ) := by
    intro j
    have hL : (0 : ℝ) ≤ mt3LSq n (r : ℝ) := by
      unfold mt3LSq; exact tsum_nonneg fun i => weight_nonneg _ _
    have hS : 0 ≤ mt3BStar j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num [mt3BStar]
      · exact mt3BStar_nonneg hj
    unfold mt3BConstSq
    exact mul_nonneg (mul_nonneg (by norm_num) hS) hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold smulTopConst
    exact mul_nonneg (mul_nonneg hA3 (vecNormSq_nonneg _ _)) h.A'_nonneg
  · intro k
    unfold smulLowConst
    refine mul_nonneg (mul_nonneg (add_nonneg hA3 (hB3 k)) ?_) ?_
    · exact add_nonneg (add_nonneg (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _))
        (vecNormSq_nonneg _ _)
    · linarith only [h.Bk_nonneg k, h.Bk_nonneg (k - 1), h.Bk_nonneg r, h.A'_nonneg]
  · intro k hk v w hv hw α
    exact (third_multiplication_theorem_seq hn hr (by exact_mod_cast hk)
      (h.mem k hk v w hv hw) (ha k α)).1
  · intro k hk v w hv hw
    have hk1 : 1 ≤ k := le_trans (by exact_mod_cast hr1.le) hk
    have hcast : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1]; norm_num
    have hkR : ((r : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hvr : VMem n N (r : ℝ) v := hv.mono hkR
    have hwr : VMem n N (r : ℝ) w := hw.mono hkR
    have hQm : MemSobolev n (k : ℝ) (Q v w) := h.mem k hk v w hv hw
    have hQmr : MemSobolev n (r : ℝ) (Q v w) := h.mem r le_rfl v w hvr hwr
    have hlow0 : 0 ≤ lower n N r k v w := lower_nonneg r k v w
    have htop0 : 0 ≤ top n N r k v w := top_nonneg r k v w
    have hA'0 := h.A'_nonneg
    have hBkk := h.Bk_nonneg k
    have hBk1 := h.Bk_nonneg (k - 1)
    have hBr := h.Bk_nonneg r
    have hXlow : vecNormSq n N (r : ℝ) v * vecNormSq n N (r : ℝ) w ≤ lower n N r k v w := by
      have p1 : 0 ≤ vecNormSq n N ((k - 1 : ℕ) : ℝ) v * vecNormSq n N (r : ℝ) w :=
        mul_nonneg (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _)
      have p2 : 0 ≤ vecNormSq n N (r : ℝ) v * vecNormSq n N ((k - 1 : ℕ) : ℝ) w :=
        mul_nonneg (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _)
      unfold lower
      exact le_add_of_nonneg_left (add_nonneg p1 p2)
    have hQr : sobolevNormSq n (r : ℝ) (Q v w)
        ≤ (2 * A' + 3 * Bk r) * lower n N r k v w := by
      have hbr := h.bound r le_rfl v w hvr hwr
      have htr : top n N r r v w = 2 * (vecNormSq n N (r : ℝ) v * vecNormSq n N (r : ℝ) w) := by
        unfold top; ring
      have hlr : lower n N r r v w
          ≤ 3 * (vecNormSq n N (r : ℝ) v * vecNormSq n N (r : ℝ) w) := by
        have e1 : vecNormSq n N ((r - 1 : ℕ) : ℝ) v ≤ vecNormSq n N (r : ℝ) v :=
          vecNormSq_mono hvr (by exact_mod_cast Nat.sub_le r 1)
        have e2 : vecNormSq n N ((r - 1 : ℕ) : ℝ) w ≤ vecNormSq n N (r : ℝ) w :=
          vecNormSq_mono hwr (by exact_mod_cast Nat.sub_le r 1)
        have p1 := vecNormSq_nonneg (n := n) (N := N) (r : ℝ) v
        have p2 := vecNormSq_nonneg (n := n) (N := N) (r : ℝ) w
        unfold lower
        linarith only [mul_le_mul_of_nonneg_right e1 p2,
          mul_le_mul_of_nonneg_left e2 p1]
      rw [htr] at hbr
      have hstep : sobolevNormSq n (r : ℝ) (Q v w)
          ≤ (2 * A' + 3 * Bk r) * (vecNormSq n N (r : ℝ) v * vecNormSq n N (r : ℝ) w) := by
        linarith only [hbr, mul_le_mul_of_nonneg_left hlr hBr]
      exact hstep.trans (mul_le_mul_of_nonneg_left hXlow (by linarith only [hA'0, hBr]))
    have hQk1 : sobolevNormSq n ((k - 1 : ℕ) : ℝ) (Q v w)
        ≤ (Bk (k - 1) + 3 * A' + 3 * Bk r) * lower n N r k v w := by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hmono : sobolevNormSq n ((k - 1 : ℕ) : ℝ) (Q v w)
            ≤ sobolevNormSq n (r : ℝ) (Q v w) := by
          refine sobolevNormSq_mono hQmr ?_
          have : (k - 1 : ℕ) ≤ r := by omega
          exact_mod_cast this
        have hextra : 0 ≤ (Bk (k - 1) + A') * lower n N r k v w :=
          mul_nonneg (by linarith only [hBk1, hA'0]) hlow0
        linarith only [hmono, hQr, hextra]
      · have hkr1 : r ≤ k - 1 := by omega
        have hsucc : k - 1 + 1 = k := by omega
        have hvk1 : VMem n N ((k - 1 : ℕ) : ℝ) v :=
          hv.mono (by exact_mod_cast Nat.sub_le k 1)
        have hwk1 : VMem n N ((k - 1 : ℕ) : ℝ) w :=
          hw.mono (by exact_mod_cast Nat.sub_le k 1)
        have hb1 := h.bound (k - 1) hkr1 v w hvk1 hwk1
        have htl : top n N r (k - 1) v w ≤ lower n N r k v w := by
          have ht := top_le_lower_succ (n := n) (N := N) r (k - 1) v w
          rwa [hsucc] at ht
        have hll : lower n N r (k - 1) v w ≤ lower n N r k v w := by
          have hv' : VMem n N ((k - 1 + 1 : ℕ) : ℝ) v := by rw [hsucc]; exact hv
          have hw' : VMem n N ((k - 1 + 1 : ℕ) : ℝ) w := by rw [hsucc]; exact hw
          have hl := lower_mono (n := n) (N := N) (r := r) hv' hw'
          rwa [hsucc] at hl
        linarith only [hb1, mul_le_mul_of_nonneg_left htl hA'0,
          mul_le_mul_of_nonneg_left hll hBk1,
          mul_nonneg (show (0 : ℝ) ≤ 2 * A' + 3 * Bk r by
            linarith only [hA'0, hBr]) hlow0]
    have hper : ∀ α : Fin N, sobolevNormSq n (k : ℝ) (seqConv (Q v w) (a α)) ≤
        mt3AConstSq n (r : ℝ) * (sobolevNormSq n (k : ℝ) (Q v w) * sobolevNormSq n (r : ℝ) (a α)
          + sobolevNormSq n (r : ℝ) (Q v w) * sobolevNormSq n (k : ℝ) (a α))
        + mt3BConstSq n k (r : ℝ) * (sobolevNormSq n ((k - 1 : ℕ) : ℝ) (Q v w)
            * sobolevNormSq n (r : ℝ) (a α)
          + sobolevNormSq n (r : ℝ) (Q v w) * sobolevNormSq n ((k - 1 : ℕ) : ℝ) (a α)) := by
      intro α
      have hmt := (third_multiplication_theorem_seq hn hr (by exact_mod_cast hk) hQm (ha k α)).2
      rw [hcast] at hmt
      exact hmt
    have hsum : vecNormSq n N (k : ℝ) (NashEmbedding.smulSeq (Q v w) a) ≤
        (mt3AConstSq n (r : ℝ) * sobolevNormSq n (k : ℝ) (Q v w)
          + mt3BConstSq n k (r : ℝ) * sobolevNormSq n ((k - 1 : ℕ) : ℝ) (Q v w))
            * vecNormSq n N (r : ℝ) a
        + (mt3AConstSq n (r : ℝ) * sobolevNormSq n (r : ℝ) (Q v w)) * vecNormSq n N (k : ℝ) a
        + (mt3BConstSq n k (r : ℝ) * sobolevNormSq n (r : ℝ) (Q v w))
            * vecNormSq n N ((k - 1 : ℕ) : ℝ) a := by
      have h1 : vecNormSq n N (k : ℝ) (NashEmbedding.smulSeq (Q v w) a)
          = ∑ α, sobolevNormSq n (k : ℝ) (seqConv (Q v w) (a α)) := rfl
      rw [h1]
      refine le_trans (Finset.sum_le_sum fun α _ => hper α) ?_
      simp only [vecNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun α _ => le_of_eq (by ring)
    have har := vecNormSq_nonneg (n := n) (N := N) (r : ℝ) a
    have hak := vecNormSq_nonneg (n := n) (N := N) (k : ℝ) a
    have hak1 := vecNormSq_nonneg (n := n) (N := N) ((k - 1 : ℕ) : ℝ) a
    have hB3k := hB3 k
    have hbk := h.bound k hk v w hv hw
    have e1 : mt3AConstSq n (r : ℝ) * vecNormSq n N (r : ℝ) a * sobolevNormSq n (k : ℝ) (Q v w)
        ≤ mt3AConstSq n (r : ℝ) * vecNormSq n N (r : ℝ) a
            * (A' * top n N r k v w + Bk k * lower n N r k v w) :=
      mul_le_mul_of_nonneg_left hbk (mul_nonneg hA3 har)
    have e2 : mt3BConstSq n k (r : ℝ) * vecNormSq n N (r : ℝ) a
          * sobolevNormSq n ((k - 1 : ℕ) : ℝ) (Q v w)
        ≤ mt3BConstSq n k (r : ℝ) * vecNormSq n N (r : ℝ) a
            * ((Bk (k - 1) + 3 * A' + 3 * Bk r) * lower n N r k v w) :=
      mul_le_mul_of_nonneg_left hQk1 (mul_nonneg hB3k har)
    have e3 : mt3AConstSq n (r : ℝ) * vecNormSq n N (k : ℝ) a * sobolevNormSq n (r : ℝ) (Q v w)
        ≤ mt3AConstSq n (r : ℝ) * vecNormSq n N (k : ℝ) a
            * ((2 * A' + 3 * Bk r) * lower n N r k v w) :=
      mul_le_mul_of_nonneg_left hQr (mul_nonneg hA3 hak)
    have e4 : mt3BConstSq n k (r : ℝ) * vecNormSq n N ((k - 1 : ℕ) : ℝ) a
          * sobolevNormSq n (r : ℝ) (Q v w)
        ≤ mt3BConstSq n k (r : ℝ) * vecNormSq n N ((k - 1 : ℕ) : ℝ) a
            * ((2 * A' + 3 * Bk r) * lower n N r k v w) :=
      mul_le_mul_of_nonneg_left hQr (mul_nonneg hB3k hak1)
    have hF1 : (0 : ℝ) ≤ (Bk k + Bk (k - 1) + 3 * A' + 3 * Bk r + 1) - Bk k := by
      linarith only [hBk1, hA'0, hBr]
    have hF2 : (0 : ℝ) ≤ (Bk k + Bk (k - 1) + 3 * A' + 3 * Bk r + 1)
        - (Bk (k - 1) + 3 * A' + 3 * Bk r) := by linarith only [hBkk]
    have hF3 : (0 : ℝ) ≤ (Bk k + Bk (k - 1) + 3 * A' + 3 * Bk r + 1)
        - (2 * A' + 3 * Bk r) := by linarith only [hBkk, hBk1, hA'0]
    have hF0 : (0 : ℝ) ≤ Bk k + Bk (k - 1) + 3 * A' + 3 * Bk r + 1 := by
      linarith only [hBkk, hBk1, hA'0, hBr]
    have hP : 0 ≤ mt3AConstSq n (r : ℝ) * vecNormSq n N (r : ℝ) a := mul_nonneg hA3 har
    have hR : 0 ≤ mt3BConstSq n k (r : ℝ) * vecNormSq n N (r : ℝ) a := mul_nonneg hB3k har
    have hS : 0 ≤ mt3AConstSq n (r : ℝ) * vecNormSq n N (k : ℝ) a := mul_nonneg hA3 hak
    have hT : 0 ≤ mt3BConstSq n k (r : ℝ) * vecNormSq n N ((k - 1 : ℕ) : ℝ) a :=
      mul_nonneg hB3k hak1
    have hU : 0 ≤ mt3AConstSq n (r : ℝ) * vecNormSq n N ((k - 1 : ℕ) : ℝ) a :=
      mul_nonneg hA3 hak1
    have hV : 0 ≤ mt3BConstSq n k (r : ℝ) * vecNormSq n N (k : ℝ) a := mul_nonneg hB3k hak
    have hbracket :
        (mt3AConstSq n (r : ℝ) * vecNormSq n N (r : ℝ) a) * Bk k
          + (mt3BConstSq n k (r : ℝ) * vecNormSq n N (r : ℝ) a)
              * (Bk (k - 1) + 3 * A' + 3 * Bk r)
          + (mt3AConstSq n (r : ℝ) * vecNormSq n N (k : ℝ) a) * (2 * A' + 3 * Bk r)
          + (mt3BConstSq n k (r : ℝ) * vecNormSq n N ((k - 1 : ℕ) : ℝ) a)
              * (2 * A' + 3 * Bk r)
        ≤ smulLowConst n N r a A' Bk k := by
      unfold smulLowConst
      linarith only [mul_nonneg hP hF1, mul_nonneg hR hF2, mul_nonneg hS hF3, mul_nonneg hT hF3,
        mul_nonneg hU hF0, mul_nonneg hV hF0]
    have hfinal := mul_le_mul_of_nonneg_right hbracket hlow0
    change vecNormSq n N (k : ℝ) (NashEmbedding.smulSeq (Q v w) a) ≤ _
    unfold smulTopConst
    linarith only [hsum, e1, e2, e3, e4, hfinal]
  · intro v v' w hv hv' hw
    have hQ := h.sub_left v v' w hv hv' hw
    funext α
    change seqConv (Q (v - v') w) (a α) = _
    rw [hQ, seqConv_sub_left (s := (r : ℝ)) hn h2r (h.mem r le_rfl v w hv hw)
      (h.mem r le_rfl v' w hv' hw) (ha r α)]
    rfl
  · intro v w w' hv hw hw'
    have hQ := h.sub_right v w w' hv hw hw'
    funext α
    change seqConv (Q v (w - w')) (a α) = _
    rw [hQ, seqConv_sub_left (s := (r : ℝ)) hn h2r (h.mem r le_rfl v w hv hw)
      (h.mem r le_rfl v w' hv hw') (ha r α)]
    rfl
def baseTopConst (n N r : ℕ) : ℝ := N * mt3AConstSq n ((r : ℝ) - 2)
def baseLowConst (n N r : ℕ) (k : ℕ) : ℝ := N * mt3BConstSq n (k - 2) ((r : ℝ) - 2)
theorem resolvent_dotConv_estimate (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < (r : ℝ) - 2)
    {D₁ D₂ : VecSeq n N → VecSeq n N} {d₁ d₂ : ℕ} (h₁ : IsDerivOp D₁ d₁) (h₂ : IsDerivOp D₂ d₂)
    (hd₁ : d₁ ≤ 2) (hd₂ : d₂ ≤ 2) :
    ∀ k : ℕ, r ≤ k → ∀ v w : VecSeq n N, VMem n N k v → VMem n N k w →
      MemSobolev n (k : ℝ) (resolventCoeff (dotConv (D₁ v) (D₂ w)))
      ∧ sobolevNormSq n (k : ℝ) (resolventCoeff (dotConv (D₁ v) (D₂ w)))
          ≤ baseTopConst n N r * top n N r k v w
            + baseLowConst n N r k * lower n N r k v w := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrR : (3 : ℝ) < (r : ℝ) := by linarith only [hr, hn1]
  have hr4 : 4 ≤ r := by
    have h3 : 3 < r := by exact_mod_cast hrR
    omega
  have hd1R : (d₁ : ℝ) ≤ 2 := by exact_mod_cast hd₁
  have hd2R : (d₂ : ℝ) ≤ 2 := by exact_mod_cast hd₂
  have hA3 : 0 ≤ mt3AConstSq n ((r : ℝ) - 2) := by
    have h0 : (0 : ℝ) ≤ mt3KSq n ((r : ℝ) - 2) := by
      unfold mt3KSq; exact tsum_nonneg fun j => weight_nonneg _ _
    unfold mt3AConstSq; linarith only [h0]
  have hB3 : ∀ j : ℕ, 0 ≤ mt3BConstSq n j ((r : ℝ) - 2) := by
    intro j
    have hL : (0 : ℝ) ≤ mt3LSq n ((r : ℝ) - 2) := by
      unfold mt3LSq; exact tsum_nonneg fun i => weight_nonneg _ _
    have hS : 0 ≤ mt3BStar j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num [mt3BStar]
      · exact mt3BStar_nonneg hj
    unfold mt3BConstSq
    exact mul_nonneg (mul_nonneg (by norm_num) hS) hL
  have hprod : ∀ f g : Fin N → ℝ, (∀ α, 0 ≤ f α) → (∀ α, 0 ≤ g α) →
      ∑ α, f α * g α ≤ (∑ α, f α) * (∑ α, g α) := by
    intro f g hf hg
    rw [Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      Finset.single_le_sum (f := fun β => f α * g β)
        (fun β _ => mul_nonneg (hf α) (hg β)) (Finset.mem_univ α)
  intro k hk v w hv hw
  have hk4 : 4 ≤ k := le_trans hr4 hk
  have hkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    have h2 : (2 : ℕ) ≤ k := by omega
    rw [Nat.cast_sub h2]; norm_num
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have h1 : (1 : ℕ) ≤ k := by omega
    rw [Nat.cast_sub h1]; norm_num
  have hvk1 : VMem n N ((k - 1 : ℕ) : ℝ) v := hv.mono (by rw [hkm1]; linarith only [])
  have hwk1 : VMem n N ((k - 1 : ℕ) : ℝ) w := hw.mono (by rw [hkm1]; linarith only [])
  have hvr : VMem n N (r : ℝ) v := hv.mono hkR
  have hwr : VMem n N (r : ℝ) w := hw.mono hkR
  have hv_j : VMem n N (((k - 2 : ℕ) : ℝ) + (d₁ : ℝ)) v :=
    hv.mono (by rw [hs]; linarith only [hd1R])
  have hw_j : VMem n N (((k - 2 : ℕ) : ℝ) + (d₂ : ℝ)) w :=
    hw.mono (by rw [hs]; linarith only [hd2R])
  have hD1j : VMem n N ((k - 2 : ℕ) : ℝ) (D₁ v) := h₁.mem _ v hv_j
  have hD2j : VMem n N ((k - 2 : ℕ) : ℝ) (D₂ w) := h₂.mem _ w hw_j
  have nD1j : vecNormSq n N ((k - 2 : ℕ) : ℝ) (D₁ v) ≤ vecNormSq n N (k : ℝ) v :=
    le_trans (h₁.bound _ v hv_j) (vecNormSq_mono hv (by rw [hs]; linarith only [hd1R]))
  have nD2j : vecNormSq n N ((k - 2 : ℕ) : ℝ) (D₂ w) ≤ vecNormSq n N (k : ℝ) w :=
    le_trans (h₂.bound _ w hw_j) (vecNormSq_mono hw (by rw [hs]; linarith only [hd2R]))
  have hv_r2 : VMem n N (((r : ℝ) - 2) + (d₁ : ℝ)) v := hv.mono (by linarith only [hd1R, hkR])
  have hw_r2 : VMem n N (((r : ℝ) - 2) + (d₂ : ℝ)) w := hw.mono (by linarith only [hd2R, hkR])
  have nD1r2 : vecNormSq n N ((r : ℝ) - 2) (D₁ v) ≤ vecNormSq n N (r : ℝ) v :=
    le_trans (h₁.bound _ v hv_r2) (vecNormSq_mono hvr (by linarith only [hd1R]))
  have nD2r2 : vecNormSq n N ((r : ℝ) - 2) (D₂ w) ≤ vecNormSq n N (r : ℝ) w :=
    le_trans (h₂.bound _ w hw_r2) (vecNormSq_mono hwr (by linarith only [hd2R]))
  have hv_s1 : VMem n N ((((k - 2 : ℕ) : ℝ) - 1) + (d₁ : ℝ)) v :=
    hv.mono (by rw [hs]; linarith only [hd1R])
  have hw_s1 : VMem n N ((((k - 2 : ℕ) : ℝ) - 1) + (d₂ : ℝ)) w :=
    hw.mono (by rw [hs]; linarith only [hd2R])
  have nD1s1 : vecNormSq n N (((k - 2 : ℕ) : ℝ) - 1) (D₁ v)
      ≤ vecNormSq n N ((k - 1 : ℕ) : ℝ) v :=
    le_trans (h₁.bound _ v hv_s1) (vecNormSq_mono hvk1 (by rw [hs, hkm1]; linarith only [hd1R]))
  have nD2s1 : vecNormSq n N (((k - 2 : ℕ) : ℝ) - 1) (D₂ w)
      ≤ vecNormSq n N ((k - 1 : ℕ) : ℝ) w :=
    le_trans (h₂.bound _ w hw_s1) (vecNormSq_mono hwk1 (by rw [hs, hkm1]; linarith only [hd2R]))
  have hkr2 : (r : ℝ) - 2 ≤ ((k - 2 : ℕ) : ℝ) := by rw [hs]; linarith only [hkR]
  have mt : ∀ α : Fin N,
      MemSobolev n ((k - 2 : ℕ) : ℝ) (seqConv (D₁ v α) (D₂ w α))
      ∧ sobolevNormSq n ((k - 2 : ℕ) : ℝ) (seqConv (D₁ v α) (D₂ w α))
          ≤ mt3AConstSq n ((r : ℝ) - 2)
              * (sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α)
                + sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₂ w α))
            + mt3BConstSq n (k - 2) ((r : ℝ) - 2)
              * (sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α)
                + sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₂ w α)) := fun α =>
    third_multiplication_theorem_seq hn hr hkr2 (hD1j α) (hD2j α)
  have hdot_mem : MemSobolev n ((k - 2 : ℕ) : ℝ) (dotConv (D₁ v) (D₂ w)) :=
    MemSobolev.finset_sum (n := n) (s := ((k - 2 : ℕ) : ℝ)) (Finset.univ : Finset (Fin N))
      (a := fun α => seqConv (D₁ v α) (D₂ w α)) (fun α _ => (mt α).1)
  have hj2 : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by rw [hs]; ring
  have hres_mem : MemSobolev n (k : ℝ) (resolventCoeff (dotConv (D₁ v) (D₂ w))) := by
    have hm := memSobolev_resolventCoeff hdot_mem
    rwa [hj2] at hm
  refine ⟨hres_mem, ?_⟩
  have hres_norm : sobolevNormSq n (k : ℝ) (resolventCoeff (dotConv (D₁ v) (D₂ w)))
      = sobolevNormSq n ((k - 2 : ℕ) : ℝ) (dotConv (D₁ v) (D₂ w)) := by
    rw [← hj2]
    exact sobolevNormSq_resolventCoeff _ _
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
  have hsum1 : sobolevNormSq n ((k - 2 : ℕ) : ℝ) (dotConv (D₁ v) (D₂ w))
      ≤ (N : ℝ) * ∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (seqConv (D₁ v α) (D₂ w α)) := by
    have hle := sobolevNormSq_finset_sum_le (n := n) (s := ((k - 2 : ℕ) : ℝ))
      (Finset.univ : Finset (Fin N)) (a := fun α => seqConv (D₁ v α) (D₂ w α))
      (fun α _ => (mt α).1)
    rwa [hcard] at hle
  have hsum2 : ∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (seqConv (D₁ v α) (D₂ w α))
      ≤ mt3AConstSq n ((r : ℝ) - 2) * top n N r k v w
        + mt3BConstSq n (k - 2) ((r : ℝ) - 2) * lower n N r k v w := by
    have step1 : ∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (seqConv (D₁ v α) (D₂ w α))
        ≤ ∑ α, (mt3AConstSq n ((r : ℝ) - 2)
              * (sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α)
                + sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₂ w α))
            + mt3BConstSq n (k - 2) ((r : ℝ) - 2)
              * (sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α)
                + sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₂ w α))) :=
      Finset.sum_le_sum fun α _ => (mt α).2
    have step2 : ∑ α, (mt3AConstSq n ((r : ℝ) - 2)
              * (sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α)
                + sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₂ w α))
            + mt3BConstSq n (k - 2) ((r : ℝ) - 2)
              * (sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α)
                + sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₂ w α)))
        = mt3AConstSq n ((r : ℝ) - 2)
            * ((∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α))
              + ∑ α, sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₂ w α))
          + mt3BConstSq n (k - 2) ((r : ℝ) - 2)
            * ((∑ α, sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₁ v α)
                  * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α))
              + ∑ α, sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                  * sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₂ w α)) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have p12 : (∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₁ v α)
          * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α))
        ≤ vecNormSq n N (k : ℝ) v * vecNormSq n N (r : ℝ) w :=
      le_trans (hprod _ _ (fun α => sobolevNormSq_nonneg _ _) (fun α => sobolevNormSq_nonneg _ _))
        (mul_le_mul nD1j nD2r2 (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _))
    have p34 : (∑ α, sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
          * sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₂ w α))
        ≤ vecNormSq n N (r : ℝ) v * vecNormSq n N (k : ℝ) w :=
      le_trans (hprod _ _ (fun α => sobolevNormSq_nonneg _ _) (fun α => sobolevNormSq_nonneg _ _))
        (mul_le_mul nD1r2 nD2j (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _))
    have p52 : (∑ α, sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₁ v α)
          * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α))
        ≤ vecNormSq n N ((k - 1 : ℕ) : ℝ) v * vecNormSq n N (r : ℝ) w :=
      le_trans (hprod _ _ (fun α => sobolevNormSq_nonneg _ _) (fun α => sobolevNormSq_nonneg _ _))
        (mul_le_mul nD1s1 nD2r2 (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _))
    have p36 : (∑ α, sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
          * sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₂ w α))
        ≤ vecNormSq n N (r : ℝ) v * vecNormSq n N ((k - 1 : ℕ) : ℝ) w :=
      le_trans (hprod _ _ (fun α => sobolevNormSq_nonneg _ _) (fun α => sobolevNormSq_nonneg _ _))
        (mul_le_mul nD1r2 nD2s1 (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _))
    have hA : mt3AConstSq n ((r : ℝ) - 2)
          * ((∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₁ v α)
                * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α))
            + ∑ α, sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                * sobolevNormSq n ((k - 2 : ℕ) : ℝ) (D₂ w α))
        ≤ mt3AConstSq n ((r : ℝ) - 2) * top n N r k v w := by
      refine mul_le_mul_of_nonneg_left ?_ hA3
      unfold top
      exact add_le_add p12 p34
    have hBb : mt3BConstSq n (k - 2) ((r : ℝ) - 2)
          * ((∑ α, sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₁ v α)
                * sobolevNormSq n ((r : ℝ) - 2) (D₂ w α))
            + ∑ α, sobolevNormSq n ((r : ℝ) - 2) (D₁ v α)
                * sobolevNormSq n (((k - 2 : ℕ) : ℝ) - 1) (D₂ w α))
        ≤ mt3BConstSq n (k - 2) ((r : ℝ) - 2) * lower n N r k v w := by
      refine mul_le_mul_of_nonneg_left ?_ (hB3 (k - 2))
      have hnn : 0 ≤ vecNormSq n N (r : ℝ) v * vecNormSq n N (r : ℝ) w :=
        mul_nonneg (vecNormSq_nonneg _ _) (vecNormSq_nonneg _ _)
      unfold lower
      exact (add_le_add p52 p36).trans (le_add_of_nonneg_right hnn)
    linarith only [step1, step2.le, step2.ge, hA, hBb]
  calc sobolevNormSq n (k : ℝ) (resolventCoeff (dotConv (D₁ v) (D₂ w)))
      = sobolevNormSq n ((k - 2 : ℕ) : ℝ) (dotConv (D₁ v) (D₂ w)) := hres_norm
    _ ≤ (N : ℝ) * ∑ α, sobolevNormSq n ((k - 2 : ℕ) : ℝ) (seqConv (D₁ v α) (D₂ w α)) := hsum1
    _ ≤ (N : ℝ) * (mt3AConstSq n ((r : ℝ) - 2) * top n N r k v w
          + mt3BConstSq n (k - 2) ((r : ℝ) - 2) * lower n N r k v w) :=
        mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg N)
    _ = baseTopConst n N r * top n N r k v w + baseLowConst n N r k * lower n N r k v w := by
        unfold baseTopConst baseLowConst; ring
theorem scalarTame_resolvent_dotConv (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < (r : ℝ) - 2)
    {D₁ D₂ : VecSeq n N → VecSeq n N} {d₁ d₂ : ℕ} (h₁ : IsDerivOp D₁ d₁) (h₂ : IsDerivOp D₂ d₂)
    (hd₁ : d₁ ≤ 2) (hd₂ : d₂ ≤ 2) :
    ScalarTame n N r (fun v w => resolventCoeff (dotConv (D₁ v) (D₂ w)))
      (baseTopConst n N r) (baseLowConst n N r) := by
  have hd1R : (d₁ : ℝ) ≤ 2 := by exact_mod_cast hd₁
  have hd2R : (d₂ : ℝ) ≤ 2 := by exact_mod_cast hd₂
  have hs2r : (n : ℝ) < 2 * ((r : ℝ) - 2) := by linarith
  have hA3 : 0 ≤ mt3AConstSq n ((r : ℝ) - 2) := by
    have h0 : (0 : ℝ) ≤ mt3KSq n ((r : ℝ) - 2) := by
      unfold mt3KSq; exact tsum_nonneg fun j => weight_nonneg _ _
    unfold mt3AConstSq; linarith
  have hB3 : ∀ j : ℕ, 0 ≤ mt3BConstSq n j ((r : ℝ) - 2) := by
    intro j
    have hL : (0 : ℝ) ≤ mt3LSq n ((r : ℝ) - 2) := by
      unfold mt3LSq; exact tsum_nonneg fun i => weight_nonneg _ _
    have hS : 0 ≤ mt3BStar j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num [mt3BStar]
      · exact mt3BStar_nonneg hj
    unfold mt3BConstSq
    exact mul_nonneg (mul_nonneg (by norm_num) hS) hL
  have key := resolvent_dotConv_estimate hn hr h₁ h₂ hd₁ hd₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold baseTopConst
    exact mul_nonneg (Nat.cast_nonneg N) hA3
  · intro k
    unfold baseLowConst
    exact mul_nonneg (Nat.cast_nonneg N) (hB3 (k - 2))
  · intro k hk v w hv hw
    exact (key k hk v w hv hw).1
  · intro k hk v w hv hw
    exact (key k hk v w hv hw).2
  · intro v v' w hv hv' hw
    have hD : D₁ (v - v') = D₁ v - D₁ v' := h₁.sub v v'
    have hm1 : VMem n N ((r : ℝ) - 2) (D₁ v) := h₁.mem _ v (hv.mono (by linarith))
    have hm1' : VMem n N ((r : ℝ) - 2) (D₁ v') := h₁.mem _ v' (hv'.mono (by linarith))
    have hm2 : VMem n N ((r : ℝ) - 2) (D₂ w) := h₂.mem _ w (hw.mono (by linarith))
    have hdot : dotConv (D₁ (v - v')) (D₂ w)
        = fun m => dotConv (D₁ v) (D₂ w) m - dotConv (D₁ v') (D₂ w) m := by
      funext m
      change ∑ α, seqConv ((D₁ (v - v')) α) (D₂ w α) m = _
      rw [hD]
      have hcv : ∀ α : Fin N, seqConv ((D₁ v - D₁ v') α) (D₂ w α)
          = fun m => seqConv (D₁ v α) (D₂ w α) m - seqConv (D₁ v' α) (D₂ w α) m := fun α =>
        seqConv_sub_left hn hs2r (hm1 α) (hm1' α) (hm2 α)
      simp only [hcv]
      rw [Finset.sum_sub_distrib]
      rfl
    funext m
    show resolventCoeff (dotConv (D₁ (v - v')) (D₂ w)) m = _
    rw [hdot]
    simp only [resolventCoeff, sub_div]
  · intro v w w' hv hw hw'
    have hD : D₂ (w - w') = D₂ w - D₂ w' := h₂.sub w w'
    have hm1 : VMem n N ((r : ℝ) - 2) (D₁ v) := h₁.mem _ v (hv.mono (by linarith))
    have hm2 : VMem n N ((r : ℝ) - 2) (D₂ w) := h₂.mem _ w (hw.mono (by linarith))
    have hm2' : VMem n N ((r : ℝ) - 2) (D₂ w') := h₂.mem _ w' (hw'.mono (by linarith))
    have hdot : dotConv (D₁ v) (D₂ (w - w'))
        = fun m => dotConv (D₁ v) (D₂ w) m - dotConv (D₁ v) (D₂ w') m := by
      funext m
      change ∑ α, seqConv (D₁ v α) ((D₂ (w - w')) α) m = _
      rw [hD]
      have hcv : ∀ α : Fin N, seqConv (D₁ v α) ((D₂ w - D₂ w') α)
          = fun m => seqConv (D₁ v α) (D₂ w α) m - seqConv (D₁ v α) (D₂ w' α) m := fun α =>
        seqConv_sub_right hn hs2r (hm1 α) (hm2 α) (hm2' α)
      simp only [hcv]
      rw [Finset.sum_sub_distrib]
      rfl
    funext m
    show resolventCoeff (dotConv (D₁ v) (D₂ (w - w'))) m = _
    rw [hdot]
    simp only [resolventCoeff, sub_div]
def Fb (i : Fin n) (v w : VecSeq n N) : Seq n :=
  fun m => -(resolventCoeff (dotConv (vlap v) (vpartial i w)) m)
def Ub (i j : Fin n) (v w : VecSeq n N) : Seq n :=
  fun m => resolventCoeff (dotConv (vpartial i v) (vpartial j w)) m
    + (2 : ℂ) * resolventCoeff (dotConv (vlap v) (vpartial i (vpartial j w))) m
    - (2 : ℂ) * ∑ k, resolventCoeff (dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k
        w))) m
def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun pq => pq.1 ≤ pq.2
structure GuntherData (n N : ℕ) where
  a : Fin n → VecSeq n N
  b : Fin n → Fin n → VecSeq n N
  h : Fin n → Fin n → Seq n
def gB (d : GuntherData n N) (v w : VecSeq n N) : VecSeq n N :=
  -(∑ i, smulSeq (Fb i v w) (d.a i))
    + ∑ pq ∈ pairs n, smulSeq (fun m => (1 / 2 : ℂ) * Ub pq.1 pq.2 v w m) (d.b pq.1 pq.2)
def gC (d : GuntherData n N) : VecSeq n N :=
  -(∑ pq ∈ pairs n, smulSeq (fun m => (1 / 2 : ℂ) * d.h pq.1 pq.2 m) (d.b pq.1 pq.2))
structure GuntherData.Smooth (d : GuntherData n N) : Prop where
  a_mem : ∀ i, ∀ k : ℕ, VMem n N k (d.a i)
  b_mem : ∀ p q, ∀ k : ℕ, VMem n N k (d.b p q)
  h_mem : ∀ p q, ∀ k : ℕ, MemSobolev n k (d.h p q)
def FbTop (n N r : ℕ) : ℝ := baseTopConst n N r
def FbLow (n N r : ℕ) (k : ℕ) : ℝ := baseLowConst n N r k
theorem scalarTame_Fb (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < (r : ℝ) - 2) (i : Fin n) :
    ScalarTame n N r (Fb i) (FbTop n N r) (FbLow n N r) := by
  exact (scalarTame_resolvent_dotConv (N := N) hn hr isDerivOp_vlap (isDerivOp_vpartial i)
    le_rfl (by norm_num)).neg
def UbTop (n N r : ℕ) : ℝ := 2 * (2 * (baseTopConst n N r + 4 * baseTopConst n N r)
  + 4 * (n * (n * baseTopConst n N r)))
def UbLow (n N r : ℕ) (k : ℕ) : ℝ := 2 * (2 * (baseLowConst n N r k + 4 * baseLowConst n N r k)
  + 4 * (n * (n * baseLowConst n N r k)))
theorem scalarTame_Ub (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < (r : ℝ) - 2) (i j : Fin n) :
    ScalarTame n N r (Ub i j) (UbTop n N r) (UbLow n N r) := by
  have h1 := scalarTame_resolvent_dotConv (N := N) hn hr (isDerivOp_vpartial i)
    (isDerivOp_vpartial j) (by norm_num) (by norm_num)
  have h2 := (scalarTame_resolvent_dotConv (N := N) hn hr isDerivOp_vlap
    (isDerivOp_vpartial_vpartial i j) le_rfl le_rfl).const_mul (2 : ℝ)
  have h3 := (ScalarTame.finset_sum (n := n) (N := N) (r := r) (Finset.univ : Finset (Fin n))
      (Q := fun p v w => resolventCoeff (dotConv (vpartial i (vpartial p v))
        (vpartial j (vpartial p w))))
      (A' := fun _ => baseTopConst n N r) (Bk := fun _ => baseLowConst n N r)
      (fun p _ => scalarTame_resolvent_dotConv hn hr (isDerivOp_vpartial_vpartial i p)
        (isDerivOp_vpartial_vpartial j p) le_rfl le_rfl)).const_mul (-2 : ℝ)
  have h := (h1.add h2).add h3
  have hfun : Ub i j = fun (v w : VecSeq n N) (m : Fin n → ℤ) =>
      (resolventCoeff (dotConv (vpartial i v) (vpartial j w)) m
        + ((2 : ℝ) : ℂ) * resolventCoeff (dotConv (vlap v) (vpartial i (vpartial j w))) m)
      + ((-2 : ℝ) : ℂ) * ∑ p, resolventCoeff (dotConv (vpartial i (vpartial p v))
          (vpartial j (vpartial p w))) m := by
    funext v w m
    unfold Ub
    push_cast
    ring
  have htop : UbTop n N r = 2 * (2 * (baseTopConst n N r + (2 : ℝ) ^ 2 * baseTopConst n N r)
      + (-2 : ℝ) ^ 2 * (((Finset.univ : Finset (Fin n)).card : ℝ)
        * ∑ _p : Fin n, baseTopConst n N r)) := by
    unfold UbTop
    simp [Finset.card_univ]
    ring
  have hlow : UbLow n N r = fun k =>
      2 * (2 * (baseLowConst n N r k + (2 : ℝ) ^ 2 * baseLowConst n N r k)
        + (-2 : ℝ) ^ 2 * (((Finset.univ : Finset (Fin n)).card : ℝ)
          * ∑ _p : Fin n, baseLowConst n N r k)) := by
    funext k
    unfold UbLow
    simp [Finset.card_univ]
    ring
  rw [hfun, htop, hlow]
  exact h
def gBTop (n N r : ℕ) (d : GuntherData n N) : ℝ :=
  2 * (n * ∑ i, smulTopConst n N r (d.a i) (FbTop n N r)
    + (pairs n).card * ∑ pq ∈ pairs n, smulTopConst n N r (d.b pq.1 pq.2) ((1 / 2) ^ 2 * UbTop n
        N r))
def gBLow (n N r : ℕ) (d : GuntherData n N) (k : ℕ) : ℝ :=
  2 * (n * ∑ i, smulLowConst n N r (d.a i) (FbTop n N r) (FbLow n N r) k
    + (pairs n).card * ∑ pq ∈ pairs n,
        smulLowConst n N r (d.b pq.1 pq.2) ((1 / 2) ^ 2 * UbTop n N r) (fun k => (1 / 2) ^ 2 *
            UbLow n N r k) k)
theorem vecTame_gB (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < (r : ℝ) - 2)
    (d : GuntherData n N) (hd : d.Smooth) :
    VecTame n N r (gB d) (gBTop n N r d) (gBLow n N r d) := by
  have hr' : 1 + (n : ℝ) / 2 < r := by linarith
  have h1 := (VecTame.finset_sum (Finset.univ : Finset (Fin n))
    (Q := fun i v w => smulSeq (Fb i v w) (d.a i))
    (A' := fun i => smulTopConst n N r (d.a i) (FbTop n N r))
    (Bk := fun i => smulLowConst n N r (d.a i) (FbTop n N r) (FbLow n N r))
    (fun i _ => (scalarTame_Fb hn hr i).smulSeq hn hr' (d.a i) (hd.a_mem i))).neg
  have h2 := VecTame.finset_sum (pairs n)
    (Q := fun pq v w => smulSeq (fun m => ((1 / 2 : ℝ) : ℂ) * Ub pq.1 pq.2 v w m)
      (d.b pq.1 pq.2))
    (A' := fun pq => smulTopConst n N r (d.b pq.1 pq.2) ((1 / 2 : ℝ) ^ 2 * UbTop n N r))
    (Bk := fun pq => smulLowConst n N r (d.b pq.1 pq.2) ((1 / 2 : ℝ) ^ 2 * UbTop n N r)
      (fun k => (1 / 2 : ℝ) ^ 2 * UbLow n N r k))
    (fun pq _ => ((scalarTame_Ub hn hr pq.1 pq.2).const_mul (1 / 2 : ℝ)).smulSeq hn hr'
      (d.b pq.1 pq.2) (hd.b_mem pq.1 pq.2))
  have h := h1.add h2
  have hfun : gB d = fun (v w : VecSeq n N) =>
      -(∑ i, smulSeq (Fb i v w) (d.a i))
      + ∑ pq ∈ pairs n, smulSeq (fun m => ((1 / 2 : ℝ) : ℂ) * Ub pq.1 pq.2 v w m)
          (d.b pq.1 pq.2) := by
    funext v w
    unfold gB
    norm_num
  have htop : gBTop n N r d = 2 * (((Finset.univ : Finset (Fin n)).card : ℝ)
      * ∑ i, smulTopConst n N r (d.a i) (FbTop n N r)
      + ((pairs n).card : ℝ) * ∑ pq ∈ pairs n,
          smulTopConst n N r (d.b pq.1 pq.2) ((1 / 2 : ℝ) ^ 2 * UbTop n N r)) := by
    unfold gBTop
    simp
  have hlow : gBLow n N r d = fun k => 2 * (((Finset.univ : Finset (Fin n)).card : ℝ)
      * ∑ i, smulLowConst n N r (d.a i) (FbTop n N r) (FbLow n N r) k
      + ((pairs n).card : ℝ) * ∑ pq ∈ pairs n,
          smulLowConst n N r (d.b pq.1 pq.2) ((1 / 2 : ℝ) ^ 2 * UbTop n N r)
            (fun k => (1 / 2 : ℝ) ^ 2 * UbLow n N r k) k) := by
    funext k
    unfold gBLow
    simp
  rw [hfun, htop, hlow]
  exact h
lemma gC_mem (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < r) (d : GuntherData n N) (hd : d.Smooth) :
    ∀ k : ℕ, VMem n N k (gC d) := by
  intro k
  refine VMem.neg (VMem.finset_sum _ ?_)
  intro pq _ α
  have hkr : ((k : ℝ)) ≤ ((max k r : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_left k r
  have hrs : ((r : ℝ)) ≤ ((max k r : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right k r
  have hs : (n : ℝ) < 2 * ((max k r : ℕ) : ℝ) := by linarith
  have hf : MemSobolev n ((max k r : ℕ) : ℝ) (fun m => (1 / 2 : ℂ) * d.h pq.1 pq.2 m) :=
    (hd.h_mem pq.1 pq.2 (max k r)).smul _
  have hb : MemSobolev n ((max k r : ℕ) : ℝ) (d.b pq.1 pq.2 α) := hd.b_mem pq.1 pq.2 (max k r) α
  exact ((second_multiplication_theorem_seq hn hs hf hb).1).mono hkr
def gA (n N r : ℕ) (d : GuntherData n N) : ℝ := 2 * gBTop n N r d + 3 * gBLow n N r d r
theorem gunther_iterHyp (hn : 0 < n) {r : ℕ} (hr : 1 + (n : ℝ) / 2 < (r : ℝ) - 2)
    (d : GuntherData n N) (hd : d.Smooth) :
    IterHyp n N r (gC d) (gB d) (gA n N r d) (gBTop n N r d) (gBLow n N r d) := by
  have hB := vecTame_gB hn hr d hd
  have hr' : 1 + (n : ℝ) / 2 < r := by linarith
  refine
    { A_nonneg := ?_
      A'_nonneg := hB.A'_nonneg
      Bk_nonneg := hB.Bk_nonneg
      c_mem := gC_mem hn hr' d hd
      B_mem := hB.mem
      E1 := ?_
      E2 := ?_
      polar := ?_ }
  · have h1 := hB.A'_nonneg
    have h2 := hB.Bk_nonneg r
    unfold gA
    linarith
  · intro v w hv hw
    have hb := hB.bound r le_rfl v w hv hw
    have hBk := hB.Bk_nonneg r
    have hA' := hB.A'_nonneg
    have hvn := vecNormSq_nonneg (n := n) (N := N) (r : ℝ) v
    have hwn := vecNormSq_nonneg (n := n) (N := N) (r : ℝ) w
    have htop : top n N r r v w = 2 * (vecNormSq n N r v * vecNormSq n N r w) := by
      unfold top; ring
    have hlow : lower n N r r v w ≤ 3 * (vecNormSq n N r v * vecNormSq n N r w) := by
      have h1 : vecNormSq n N ((r - 1 : ℕ) : ℝ) v ≤ vecNormSq n N r v :=
        vecNormSq_mono hv (by exact_mod_cast Nat.sub_le r 1)
      have h2 : vecNormSq n N ((r - 1 : ℕ) : ℝ) w ≤ vecNormSq n N r w :=
        vecNormSq_mono hw (by exact_mod_cast Nat.sub_le r 1)
      unfold lower
      nlinarith
    have hlow' := mul_le_mul_of_nonneg_left hlow hBk
    rw [htop] at hb
    unfold gA
    nlinarith
  · intro k hk v w hv hw
    have hb := hB.bound k hk.le v w hv hw
    unfold top lower at hb
    exact hb
  · intro v w hv hw
    have h1 := hB.sub_left v w v hv hw hv
    have h2 := hB.sub_right w v w hw hv hw
    rw [h1, h2]
    abel
end NashEmbedding
end
end M_Torus_Perturbation_GuntherOperator

section M_Sobolev_Periodization
open scoped BigOperators ContDiff
open Complex Real MeasureTheory
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
def periodicExtension (n : ℕ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑' k : Fin n → ℤ, φ (x + periodicShift n k)
lemma periodicExtension_isPeriodic2Pi (φ : (Fin n → ℝ) → ℂ) :
    IsPeriodic2Pi (periodicExtension n φ) := by
  unfold periodicExtension; intro x k; symm; simp +decide only ;
  rw [ ← Equiv.tsum_eq ( Equiv.addLeft k ) ]; simp +decide only [Equiv.coe_addLeft]; ring_nf;
  unfold periodicShift; congr; ext; simp +decide only [Pi.add_apply, Int.cast_add, add_assoc] ;
  exact congr_arg _ ( by ext; simp +decide [ mul_add ] )
lemma periodicExtension_contDiff {φ : (Fin n → ℝ) → ℂ}
    (hsmooth : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ContDiff ℝ ∞ (periodicExtension n φ) := by
  have h_compact_support : ∃ R : ℝ, ∀ x : Fin n → ℝ, ‖x‖ ≥ R → φ x = 0 := by
    obtain ⟨ R, hR ⟩ := hsupp.exists_pos_le_norm;
    exact ⟨ R, hR.2 ⟩;
  have h_locally_finite : ∀ x : Fin n → ℝ, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ Set.Finite
      {k : Fin n → ℤ | ∃ y ∈ U, φ (y + periodicShift n k) ≠ 0} := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : Fin n → ℝ, ‖x‖ ≥ R → φ x = 0 := h_compact_support
    use Metric.ball x 1;
    refine ⟨ Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, ?_ ⟩;
    have h_bound : ∀ k : Fin n → ℤ, (∃ y ∈ Metric.ball x 1, φ (y + periodicShift n k) ≠ 0) → ∀ i
        : Fin n, |(k i : ℝ)| ≤ (R + ‖x‖ + 1) / (2 * Real.pi) := by
      intros k hk i
      obtain ⟨y, hy_ball, hy_nonzero⟩ := hk
      have h_bound : ‖y + periodicShift n k‖ < R := by
        exact lt_of_not_ge fun h => hy_nonzero <| hR _ h;
      have h_bound : |(y i + 2 * Real.pi * (k i : ℝ))| ≤ R := by
        exact le_trans ( by simpa [Pi.add_apply, periodicShift] using norm_le_pi_norm ( y +
            periodicShift n k ) i ) h_bound.le;
      have h_bound : |y i| ≤ ‖x‖ + 1 := by
        have h_bound : |y i - x i| ≤ ‖y - x‖ := by
          exact norm_le_pi_norm ( y - x ) i;
        have hdist : ‖y - x‖ < 1 := by
          rw [← dist_eq_norm]
          exact hy_ball
        have hx := abs_le.mp (norm_le_pi_norm x i)
        exact abs_le.mpr ⟨by linarith [(abs_le.mp h_bound).1],
          by linarith [(abs_le.mp h_bound).2]⟩
      rw [ le_div_iff₀ ] <;> cases abs_cases ( k i : ℝ ) <;> cases abs_cases ( y i + 2 * Real.pi
          * ( k i : ℝ ) ) <;> cases abs_cases ( y i ) <;> nlinarith [ Real.pi_gt_three ];
    have h_finite_k : Set.Finite {k : Fin n → ℤ | ∀ i : Fin n, |(k i : ℝ)| ≤ (R + ‖x‖ + 1) / (2
        * Real.pi)} := by
      have h_finite_k : ∀ i : Fin n, Set.Finite {k : ℤ | |(k : ℝ)| ≤ (R + ‖x‖ + 1) / (2 *
          Real.pi)} := by
        intro i
        apply (Set.finite_Icc (-⌈(R + ‖x‖ + 1) / (2 * Real.pi)⌉)
          ⌈(R + ‖x‖ + 1) / (2 * Real.pi)⌉).subset
        intro k hk
        have hkceil : |k| ≤ ⌈(R + ‖x‖ + 1) / (2 * Real.pi)⌉ := by
          exact_mod_cast hk.out.trans (Int.le_ceil _)
        exact ⟨neg_le_of_abs_le hkceil, le_of_abs_le hkceil⟩
      exact Set.Finite.subset ( Set.Finite.pi fun i => h_finite_k i ) fun k hk => by simpa using hk;
    exact h_finite_k.subset fun k hk => h_bound k hk;
  have h_locally_finite_sum : ∀ x : Fin n → ℝ, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ ∃ S :
      Finset (Fin n → ℤ), ∀ y ∈ U, ∑' k : Fin n → ℤ, φ (y + periodicShift n k) = ∑ k ∈ S, φ (y +
      periodicShift n k) := by
    intro x
    obtain ⟨U, hU_open, hxU, hU_finite⟩ := h_locally_finite x
    use U, hU_open, hxU
    use hU_finite.toFinset
    intro y hy
    have h_sum_eq : ∑' k : Fin n → ℤ, φ (y + periodicShift n k) = ∑ k ∈ hU_finite.toFinset, φ (y
        + periodicShift n k) := by
      rw [ tsum_eq_sum ];
      simp +contextual only [ne_eq, hU_finite.mem_toFinset, Set.mem_ofPred_eq, not_exists,
        not_and, Decidable.not_not];
      exact fun k hk => hk y hy
    exact h_sum_eq;
  refine contDiff_iff_contDiffAt.mpr ?_;
  intro x
  obtain ⟨U, hU_open, hxU, S, hS⟩ := h_locally_finite_sum x
  have h_cont_diff : ContDiffOn ℝ ∞ (fun y => ∑ k ∈ S, φ (y + periodicShift n k)) U := by
    exact ContDiffOn.sum fun k hk => hsmooth.comp_contDiffOn ( contDiffOn_id.add contDiffOn_const );
  exact h_cont_diff.contDiffAt ( hU_open.mem_nhds hxU ) |> fun h => h.congr_of_eventuallyEq (
      Filter.eventuallyEq_of_mem ( hU_open.mem_nhds hxU ) fun y hy => hS y hy ▸ rfl )
def partialDeriv (j : Fin n) (g : (Fin n → ℝ) → ℂ) (θ : Fin n → ℝ) : ℂ :=
  fderiv ℝ g θ (Pi.single j 1)
lemma partialDeriv_contDiff {g : (Fin n → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) (j : Fin n) :
    ContDiff ℝ ∞ (partialDeriv j g) :=
  (hg.fderiv_right infty_add_one_le).clm_apply contDiff_const
lemma partialDeriv_isPeriodic2Pi {g : (Fin n → ℝ) → ℂ} (hper : IsPeriodic2Pi g) (j : Fin n) :
    IsPeriodic2Pi (partialDeriv j g) := by
  intro x k
  unfold partialDeriv
  have h : (fun y => g (y + periodicShift n k)) = g := funext fun y => hper y k
  rw [← fderiv_comp_add_right (periodicShift n k), h]
lemma hasDerivAt_fourierExp_update (c : Fin n → ℤ) (θ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => fourierExp n c (Function.update θ j t))
      (Complex.I * (c j : ℂ) * fourierExp n c θ) (θ j) := by
  unfold fourierExp
  simp +decide only [Function.update_apply, mul_ite, Finset.sum_ite, Finset.filter_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_singleton, Finset.filter_ne', Finset.sum_erase_eq_sub,
    ofReal_add, ofReal_mul, ofReal_intCast, ofReal_sub, ofReal_sum]
  convert HasDerivAt.comp ( θ j ) ( Complex.hasDerivAt_exp _ ) ( HasDerivAt.const_mul Complex.I
      <| HasDerivAt.add ( HasDerivAt.const_mul ( c j : ℂ ) <| hasDerivAt_id _ |>
      HasDerivAt.ofReal_comp ) <| hasDerivAt_const _ ((∑ x, ((c x : ℂ) * (θ x : ℂ))) - (c j : ℂ)
      * (θ j : ℂ)) ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  all_goals (first
    | rfl
    | (simp only [Pi.add_apply, id_eq]; push_cast; ring_nf))
lemma fderiv_fourierExp_single (c : Fin n → ℤ) (θ : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (fourierExp n c) θ (Pi.single j 1) = Complex.I * (c j : ℂ) * fourierExp n c θ := by
  have hd : HasFDerivAt (fourierExp n c) (fderiv ℝ (fourierExp n c) θ) θ :=
    ((fourierExp_contDiff c).differentiable infty_ne_zero θ).hasFDerivAt
  exact (hasDerivAt_update_of_hasFDerivAt hd j).unique (hasDerivAt_fourierExp_update c θ j)
lemma fourierExp_isPeriodic2Pi (c : Fin n → ℤ) : IsPeriodic2Pi (fourierExp n c) := by
  intro x k
  unfold fourierExp periodicShift
  have h : (∑ i, (c i : ℝ) * (x i + 2 * π * (k i : ℝ)))
      = (∑ i, (c i : ℝ) * x i) + ((∑ i, c i * k i : ℤ) : ℝ) * (2 * π) := by
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply]
  rw [h]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h2 : Complex.exp (Complex.I * ((∑ i, (c i : ℂ) * (k i : ℂ)) * (2 * π))) = 1 := by
    rw [show Complex.I * ((∑ i, (c i : ℂ) * (k i : ℂ)) * (2 * π))
        = ((∑ i, c i * k i : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h2, mul_one]
lemma fderiv_mul_fourierExp_single {g : (Fin n → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g)
    (c : Fin n → ℤ) (θ : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (fun θ => g θ * fourierExp n c θ) θ (Pi.single j 1)
      = partialDeriv j g θ * fourierExp n c θ
        + g θ * (Complex.I * (c j : ℂ) * fourierExp n c θ) := by
  have hF : HasFDerivAt (fun θ => g θ * fourierExp n c θ)
      (g θ • fderiv ℝ (fourierExp n c) θ + fourierExp n c θ • fderiv ℝ g θ) θ :=
    (hg.differentiable infty_ne_zero θ).hasFDerivAt.mul
      ((fourierExp_contDiff c).differentiable infty_ne_zero θ).hasFDerivAt
  rw [hF.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_fourierExp_single, partialDeriv]
  ring
lemma insertNth_two_pi_eq {k : ℕ} (j : Fin (k + 1)) (x : Fin k → ℝ) :
    (j.insertNth (2 * π) x : Fin (k + 1) → ℝ)
      = j.insertNth 0 x + periodicShift (k + 1) (Pi.single j 1) := by
  funext i
  refine Fin.succAboveCases j ?_ ?_ i
  · simp [periodicShift]
  · intro i'
    simp [periodicShift, Fin.succAbove_ne j i']
theorem integral_partialDeriv_mul_fourierExp {k : ℕ} {g : (Fin (k + 1) → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : IsPeriodic2Pi g) (c : Fin (k + 1) → ℤ) (j : Fin (k + 1)) :
    ∫ θ in Set.Icc (0 : Fin (k + 1) → ℝ) (2 * π • (1 : Fin (k + 1) → ℝ)),
        partialDeriv j g θ * fourierExp (k + 1) c θ
      = -(Complex.I * (c j : ℂ)) *
        ∫ θ in Set.Icc (0 : Fin (k + 1) → ℝ) (2 * π • (1 : Fin (k + 1) → ℝ)),
          g θ * fourierExp (k + 1) c θ := by
  set P : (Fin (k + 1) → ℝ) → ℂ := fun θ => g θ * fourierExp (k + 1) c θ with hP
  have hPsmooth : ContDiff ℝ ∞ P := hg.mul (fourierExp_contDiff c)
  have hPper : IsPeriodic2Pi P := fun x l => by
    simp only [hP, hper x l, fourierExp_isPeriodic2Pi c x l]
  set F : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℂ) :=
    fun θ => ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) => ℂ) j (P θ) with hF
  set F' : (Fin (k + 1) → ℝ) → ((Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℂ)) :=
    fun θ => (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) => ℂ) j).comp (fderiv ℝ P θ)
    with hF'
  have hFc : Continuous F :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) => ℂ) j).continuous.comp hPsmooth.continuous
  have hFd : ∀ θ, HasFDerivAt F (F' θ) θ := by
    intro θ
    have h1 : HasFDerivAt P (fderiv ℝ P θ) θ :=
      (hPsmooth.differentiable infty_ne_zero θ).hasFDerivAt
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin (k + 1) => ℂ) j).hasFDerivAt.comp θ h1
  have hdiv : ∀ θ, ∑ i, F' θ (Pi.single i 1) i
      = partialDeriv j g θ * fourierExp (k + 1) c θ
        + g θ * (Complex.I * (c j : ℂ) * fourierExp (k + 1) c θ) := by
    intro θ
    rw [← fderiv_mul_fourierExp_single hg c θ j]
    simp only [hF', ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
    rw [Finset.sum_eq_single j]
    · simp [hP]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  have hle : (0 : Fin (k + 1) → ℝ) ≤ 2 * π • (1 : Fin (k + 1) → ℝ) := by
    intro i
    simp only [ Pi.mul_apply, Pi.ofNat_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, Nat.ofNat_pos, mul_nonneg_iff_of_pos_left]
    positivity
  have hAc : Continuous (fun θ => partialDeriv j g θ * fourierExp (k + 1) c θ) :=
    (partialDeriv_contDiff hg j).continuous.mul (fourierExp_contDiff c).continuous
  have hBc : Continuous (fun θ => g θ * (Complex.I * (c j : ℂ) * fourierExp (k + 1) c θ)) :=
    hg.continuous.mul (continuous_const.mul (fourierExp_contDiff c).continuous)
  have hint : IntegrableOn (fun θ => ∑ i, F' θ (Pi.single i 1) i)
      (Set.Icc (0 : Fin (k + 1) → ℝ) (2 * π • (1 : Fin (k + 1) → ℝ))) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    refine Continuous.continuousOn ?_
    rw [show (fun θ => ∑ i, F' θ (Pi.single i 1) i)
        = fun θ => partialDeriv j g θ * fourierExp (k + 1) c θ
          + g θ * (Complex.I * (c j : ℂ) * fourierExp (k + 1) c θ) from funext hdiv]
    exact hAc.add hBc
  have key := integral_divergence_of_hasFDerivAt_off_countable (0 : Fin (k + 1) → ℝ)
    (2 * π • (1 : Fin (k + 1) → ℝ)) hle F F' ∅ Set.countable_empty hFc.continuousOn
    (fun θ _ => hFd θ) hint
  have hface : ∀ i : Fin (k + 1), ∀ x : Fin k → ℝ,
      F (i.insertNth ((2 * π • (1 : Fin (k + 1) → ℝ)) i) x) i
        = F (i.insertNth ((0 : Fin (k + 1) → ℝ) i) x) i := by
    intro i x
    have h2 : ((2 : Fin (k + 1) → ℝ) * π • (1 : Fin (k + 1) → ℝ)) i = 2 * π := by simp
    simp only [hF, ContinuousLinearMap.single_apply, h2, Pi.zero_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same]
      rw [insertNth_two_pi_eq, hPper]
    · simp [Pi.single_eq_of_ne hij]
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [sub_eq_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall (hface i)))] at key
  simp only [hdiv] at key
  rw [integral_add (hAc.continuousOn.integrableOn_compact isCompact_Icc)
    (hBc.continuousOn.integrableOn_compact isCompact_Icc)] at key
  have hB' : ∫ θ in Set.Icc (0 : Fin (k + 1) → ℝ) (2 * π • (1 : Fin (k + 1) → ℝ)),
        g θ * (Complex.I * (c j : ℂ) * fourierExp (k + 1) c θ)
      = (Complex.I * (c j : ℂ)) *
        ∫ θ in Set.Icc (0 : Fin (k + 1) → ℝ) (2 * π • (1 : Fin (k + 1) → ℝ)),
          g θ * fourierExp (k + 1) c θ := by
    rw [← integral_const_mul]
    congr 1
    funext θ
    ring
  rw [hB'] at key
  linear_combination key
theorem stdFourierCoeff_partialDeriv (hn : 0 < n) {g : (Fin n → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : IsPeriodic2Pi g) (j : Fin n) (m : Fin n → ℤ) :
    stdFourierCoeff n (partialDeriv j g) m = Complex.I * (m j : ℂ) * stdFourierCoeff n g m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold stdFourierCoeff
  rw [integral_partialDeriv_mul_fourierExp hg hper (-m) j]
  simp only [Pi.neg_apply, Int.cast_neg]
  ring
def laplacian (g : (Fin n → ℝ) → ℂ) : (Fin n → ℝ) → ℂ :=
  fun θ => ∑ j, partialDeriv j (partialDeriv j g) θ
lemma laplacian_contDiff {g : (Fin n → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (laplacian g) := by
  unfold laplacian
  exact ContDiff.sum fun j _ => partialDeriv_contDiff (partialDeriv_contDiff hg j) j
lemma laplacian_isPeriodic2Pi {g : (Fin n → ℝ) → ℂ} (hper : IsPeriodic2Pi g) :
    IsPeriodic2Pi (laplacian g) := by
  intro x k
  unfold laplacian
  exact Finset.sum_congr rfl fun j _ =>
    partialDeriv_isPeriodic2Pi (partialDeriv_isPeriodic2Pi hper j) j x k
lemma laplacian_iterate_contDiff {g : (Fin n → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) (N : ℕ) :
    ContDiff ℝ ∞ (laplacian^[N] g) := by
  induction N with
  | zero => simpa
  | succ N ih => rw [Function.iterate_succ_apply']; exact laplacian_contDiff ih
lemma laplacian_iterate_isPeriodic2Pi {g : (Fin n → ℝ) → ℂ} (hper : IsPeriodic2Pi g) (N : ℕ) :
    IsPeriodic2Pi (laplacian^[N] g) := by
  induction N with
  | zero => simpa
  | succ N ih => rw [Function.iterate_succ_apply']; exact laplacian_isPeriodic2Pi ih
lemma stdFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → (Fin n → ℝ) → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) (m : Fin n → ℤ) :
    stdFourierCoeff n (fun θ => ∑ i ∈ s, g i θ) m = ∑ i ∈ s, stdFourierCoeff n (g i) m := by
  unfold stdFourierCoeff
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s (f := fun i θ => g i θ * fourierExp n (-m) θ) (fun i hi =>
    ((hg i hi).mul (fourierExp_contDiff _).continuous).continuousOn.integrableOn_compact
      isCompact_Icc), Finset.mul_sum]
theorem stdFourierCoeff_laplacian (hn : 0 < n) {g : (Fin n → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : IsPeriodic2Pi g) (m : Fin n → ℤ) :
    stdFourierCoeff n (laplacian g) m
      = -(∑ j, ((m j : ℂ)) ^ 2) * stdFourierCoeff n g m := by
  unfold laplacian
  rw [stdFourierCoeff_finset_sum Finset.univ _
    (fun j _ => (partialDeriv_contDiff (partialDeriv_contDiff hg j) j).continuous)]
  simp_rw [stdFourierCoeff_partialDeriv hn (partialDeriv_contDiff hg _)
    (partialDeriv_isPeriodic2Pi hper _), stdFourierCoeff_partialDeriv hn hg hper]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((m j : ℂ) ^ 2 * stdFourierCoeff n g m) * Complex.I_sq
theorem stdFourierCoeff_laplacian_iterate (hn : 0 < n) {g : (Fin n → ℝ) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : IsPeriodic2Pi g) (N : ℕ) (m : Fin n → ℤ) :
    stdFourierCoeff n (laplacian^[N] g) m
      = (-(∑ j, ((m j : ℂ)) ^ 2)) ^ N * stdFourierCoeff n g m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', stdFourierCoeff_laplacian hn
      (laplacian_iterate_contDiff hg N) (laplacian_iterate_isPeriodic2Pi hper N), ih, pow_succ]
    ring
lemma volume_real_periodCube :
    volume.real (Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ))) = (2 * π) ^ n := by
  rw [measureReal_def, Real.volume_Icc_pi]
  have h : ∀ i : Fin n, ((2 : Fin n → ℝ) * π • (1 : Fin n → ℝ)) i - (0 : Fin n → ℝ) i = 2 * π := by
    intro i; simp
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
lemma norm_stdFourierCoeff_le {g : (Fin n → ℝ) → ℂ} {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)), ‖g θ‖ ≤ M)
    (m : Fin n → ℤ) : ‖stdFourierCoeff n g m‖ ≤ M := by
  unfold stdFourierCoeff
  have hb : ‖∫ θ in Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)),
      g θ * fourierExp n (-m) θ‖ ≤ M * (2 * π) ^ n := by
    rw [← volume_real_periodCube]
    apply norm_setIntegral_le_of_norm_le_const
    · exact isCompact_Icc.measure_lt_top
    · intro θ hθ
      rw [norm_mul, norm_fourierExp, mul_one]
      exact hM θ hθ
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ((2 * π) ^ n)⁻¹ * ‖∫ θ in Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)),
        g θ * fourierExp n (-m) θ‖
      ≤ ((2 * π) ^ n)⁻¹ * (M * (2 * π) ^ n) := by gcongr
    _ = M := by field_simp
lemma stdFourierCoeff_rapid_decay (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hsmooth : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi f) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Fin n → ℤ,
      ‖stdFourierCoeff n f m‖ ≤ C * weight n (-(N / 2 : ℝ)) m := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsmooth.continuous.continuousOn (s := Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ))))
  obtain ⟨MN, hMN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((laplacian_iterate_contDiff hsmooth N).continuous.continuousOn
      (s := Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ))))
  refine ⟨2 ^ N * (|M0| + |MN|) + 1, by positivity, fun m => ?_⟩
  set S : ℝ := ∑ j, ((m j : ℝ)) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h0 : ‖stdFourierCoeff n f m‖ ≤ |M0| :=
    norm_stdFourierCoeff_le (fun θ hθ => (hM0 θ hθ).trans (le_abs_self _)) m
  have hN : S ^ N * ‖stdFourierCoeff n f m‖ ≤ |MN| := by
    have h := norm_stdFourierCoeff_le (fun θ hθ => (hMN θ hθ).trans (le_abs_self _)) m
    rw [stdFourierCoeff_laplacian_iterate hn hsmooth hper N m, norm_mul, norm_pow, norm_neg] at h
    have hcast : ‖∑ j, ((m j : ℂ)) ^ 2‖ = S := by
      have : (∑ j, ((m j : ℂ)) ^ 2) = ((S : ℝ) : ℂ) := by simp [hS]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
    rwa [hcast] at h
  have hw : weight n (N / 2 : ℝ) m ≤ 2 ^ N * (1 + S ^ N) := by
    calc weight n (N / 2 : ℝ) m ≤ weight n (N : ℝ) m :=
          weight_mono (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) m
      _ = (1 + S) ^ N := by unfold weight; rw [Real.rpow_natCast]
      _ ≤ (2 * max 1 S) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 S, le_max_right 1 S]) N
      _ = 2 ^ N * (max 1 S) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + S ^ N) := by
          gcongr
          rcases le_total 1 S with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hS0 N]
  have hkey : ‖stdFourierCoeff n f m‖ * weight n (N / 2 : ℝ) m ≤ 2 ^ N * (|M0| + |MN|) := by
    calc ‖stdFourierCoeff n f m‖ * weight n (N / 2 : ℝ) m
        ≤ ‖stdFourierCoeff n f m‖ * (2 ^ N * (1 + S ^ N)) := by gcongr
      _ = 2 ^ N * (‖stdFourierCoeff n f m‖ + S ^ N * ‖stdFourierCoeff n f m‖) := by ring
      _ ≤ 2 ^ N * (|M0| + |MN|) := by gcongr
  have hwinv : weight n (-(N / 2 : ℝ)) m = (weight n (N / 2 : ℝ) m)⁻¹ := by
    have h := weight_mul (-(N / 2 : ℝ)) (N / 2 : ℝ) m
    rw [neg_add_cancel, weight_zero] at h
    exact eq_inv_of_mul_eq_one_left h
  rw [hwinv, ← div_eq_mul_inv, le_div_iff₀ (weight_pos _ _)]
  linarith [hkey]
lemma memSobolev_of_rapid_decay (hn : 0 < n) {a : (Fin n → ℤ) → ℂ}
    (h : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m, ‖a m‖ ≤ C * weight n (-(N / 2 : ℝ)) m)
    (s : ℝ) : MemSobolev n s a := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N / 2 > s + n / 2 := by
    exact ⟨ ⌊s * 2 + n⌋₊ + 1, by push_cast; linarith [ Nat.lt_floor_add_one ( s * 2 + n ) ] ⟩;
  obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ m : Fin n → ℤ, ‖a m‖ ≤ C * weight n (-(N / 2 : ℝ))
      m := by
    exact h N;
  have h_bound : ∀ m : Fin n → ℤ, weight n s m * ‖a m‖^2 ≤ C^2 * weight n (s - N) m := by
    intro m
    have h_bound_step : weight n s m * ‖a m‖^2 ≤ C^2 * weight n s m * weight n (-(N / 2 : ℝ))
        m^2 := by
      convert mul_le_mul_of_nonneg_left ( pow_le_pow_left₀ ( norm_nonneg _ ) ( hC m ) 2 ) ( show
          0 ≤ weight n s m by exact le_of_lt ( weight_pos s m ) ) using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
      ring
    have hXp : (0 : ℝ) < 1 + ∑ i : Fin n, ((m i : ℝ) ^ 2) :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h_weight_split : weight n (s - ↑N) m = weight n s m * weight n (-(↑N / 2 : ℝ)) m ^ 2 := by
      unfold weight
      rw [pow_two, ← Real.rpow_add hXp, ← Real.rpow_add hXp]
      congr 1; ring
    calc weight n s m * ‖a m‖^2
        ≤ C^2 * weight n s m * weight n (-(↑N / 2 : ℝ)) m ^ 2 := h_bound_step
      _ = C^2 * weight n (s - ↑N) m := by rw [h_weight_split]; ring
  refine Summable.of_nonneg_of_le ( fun m => mul_nonneg ( weight_nonneg _ _ ) ( sq_nonneg _ ) )
      ( fun m => h_bound m ) ?_;
  refine Summable.mul_left _ ?_;
  have h_pos : (n : ℝ) < 2 * ((↑N : ℝ) - s) := by linarith
  have h_sum := summable_weight_neg (s := (↑N : ℝ) - s) hn h_pos
  convert h_sum using 1 <;> (first | exact (rfl : (_ : LE ℝ) = _) | exact (rfl : (_ : LT ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | skip)
  funext m
  simp only [weight]
  congr 1
  ring
def toUnitTorus (n : ℕ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i => ((x i : ℝ) : AddCircle (1 : ℝ))
lemma toUnitTorus_isOpenQuotientMap : IsOpenQuotientMap (toUnitTorus n) :=
  IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
lemma continuous_toUnitTorus : Continuous (toUnitTorus n) :=
  toUnitTorus_isOpenQuotientMap.continuous
lemma exists_out_toUnitTorus_eq (x : Fin n → ℝ) :
    ∃ k : Fin n → ℤ, ∀ i, Quotient.out (toUnitTorus n x i) = x i - k i := by
  have h : ∀ i, ∃ k : ℤ, Quotient.out (toUnitTorus n x i) = x i - k := by
    intro i
    have h1 : ((Quotient.out (toUnitTorus n x i) : ℝ) : AddCircle (1 : ℝ)) = ((x i : ℝ) :
        AddCircle (1:ℝ)) :=
      QuotientAddGroup.out_eq' _
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using h
  exact ⟨k, hk⟩
lemma mFourier_toUnitTorus (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    UnitAddTorus.mFourier m (toUnitTorus n ((2 * π)⁻¹ • θ)) = fourierExp n m θ := by
  change ∏ i, fourier (m i) (((((2 * π)⁻¹ • θ) i : ℝ)) : AddCircle (1:ℝ)) = _
  simp only [fourier_coe_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.exp_sum]
  unfold fourierExp
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
def toUnitTorusFun (n : ℕ) (f : (Fin n → ℝ) → ℂ) (z : UnitAddTorus (Fin n)) : ℂ :=
  f (fun i => 2 * π * Quotient.out (z i))
lemma toUnitTorusFun_toUnitTorus {f : (Fin n → ℝ) → ℂ} (hper : IsPeriodic2Pi f)
    (x : Fin n → ℝ) :
    toUnitTorusFun n f (toUnitTorus n x) = f ((2 * π) • x) := by
  obtain ⟨k, hk⟩ := exists_out_toUnitTorus_eq x
  unfold toUnitTorusFun
  have h : (fun i => 2 * π * Quotient.out (toUnitTorus n x i))
      = (2 * π) • x + periodicShift n (-k) := by
    funext i
    simp only [hk i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicShift, Pi.neg_apply,
      Int.cast_neg]
    ring
  rw [h, hper]
lemma continuous_toUnitTorusFun {f : (Fin n → ℝ) → ℂ} (hf : Continuous f)
    (hper : IsPeriodic2Pi f) : Continuous (toUnitTorusFun n f) := by
  rw [toUnitTorus_isOpenQuotientMap.isQuotientMap.continuous_iff]
  have h : toUnitTorusFun n f ∘ toUnitTorus n = fun x => f ((2 * π) • x) :=
    funext fun x => toUnitTorusFun_toUnitTorus hper x
  rw [h]
  exact hf.comp (continuous_const_smul (2 * π))
def toUnitTorusCM (n : ℕ) (f : (Fin n → ℝ) → ℂ) (hf : Continuous f) (hper : IsPeriodic2Pi f) :
    C(UnitAddTorus (Fin n), ℂ) :=
  ⟨toUnitTorusFun n f, continuous_toUnitTorusFun hf hper⟩
lemma measurePreserving_toUnitTorus :
    MeasurePreserving (toUnitTorus n)
      (volume.restrict (Set.pi Set.univ fun _ : Fin n => Set.Ioc (0 : ℝ) 1))
      (Measure.pi fun _ : Fin n => AddCircle.haarAddCircle) := by
  have h1 : ∀ _ : Fin n, MeasurePreserving (fun x : ℝ => (x : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) AddCircle.haarAddCircle := by
    intro i
    have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add] at h
    have hv : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
    rwa [hv] at h
  have h2 := measurePreserving_pi (fun _ : Fin n => volume.restrict (Set.Ioc (0 : ℝ) 1))
    (fun _ : Fin n => AddCircle.haarAddCircle) h1
  rw [← Measure.restrict_pi_pi, ← volume_pi] at h2
  exact h2
lemma integral_toUnitTorus (G : UnitAddTorus (Fin n) → ℂ) (hG : Continuous G) :
    ∫ z, G z ∂(Measure.pi fun _ : Fin n => AddCircle.haarAddCircle)
      = ∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1), G (toUnitTorus n x) := by
  rw [← measurePreserving_toUnitTorus.map_eq,
    integral_map continuous_toUnitTorus.aemeasurable hG.aestronglyMeasurable]
lemma integral_cube_scale (h : (Fin n → ℝ) → ℂ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1), h ((2 * π) • x)
      = ((2 * π) ^ n)⁻¹ • ∫ y in Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) (2 * π)), h y
          := by
  have hS : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hS' : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) (2 * π))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [← integral_indicator hS, ← integral_indicator hS']
  have hind : ∀ x, (Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1)).indicator
        (fun x => h ((2 * π) • x)) x
      = (Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) (2 * π))).indicator h ((2 * π) • x) := by
    intro x
    have hmem : x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1)
        ↔ (2 * π) • x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) (2 * π)) := by
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, Pi.smul_apply, smul_eq_mul]
      constructor <;> intro hx i <;> obtain ⟨h1, h2⟩ := hx i <;> constructor <;>
        nlinarith [Real.pi_pos]
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (hmem.mpr h'))]
  simp_rw [hind]
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) _ (2 * π) (hR := by positivity),
    Module.finrank_fin_fun]
lemma integral_Ioc_cube_eq_Icc (h : (Fin n → ℝ) → ℂ) :
    ∫ y in Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) (2 * π)), h y
      = ∫ y in Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ)), h y := by
  apply setIntegral_congr_set
  have h1 : (Set.pi Set.univ (fun _ : Fin n => Set.Ioc (0 : ℝ) (2 * π)))
      = Set.pi Set.univ (fun i => Set.Ioc ((0 : Fin n → ℝ) i) ((2 * π • (1 : Fin n → ℝ)) i)) := by
    congr; funext i; simp
  have h2 : Set.Icc (0 : Fin n → ℝ) (2 * π • (1 : Fin n → ℝ))
      = Set.pi Set.univ (fun i => Set.Icc ((0 : Fin n → ℝ) i) ((2 * π • (1 : Fin n → ℝ)) i)) :=
    (Set.pi_univ_Icc _ _).symm
  rw [h1, h2, volume_pi]
  exact Measure.pi_Ioc_ae_eq_pi_Icc
lemma mFourierCoeff_toUnitTorusCM {f : (Fin n → ℝ) → ℂ} (hf : Continuous f)
    (hper : IsPeriodic2Pi f) (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(toUnitTorusCM n f hf hper)) m = stdFourierCoeff n f m := by
  change ∫ z, UnitAddTorus.mFourier (-m) z • toUnitTorusFun n f z
      ∂(Measure.pi fun _ : Fin n => AddCircle.haarAddCircle) = _
  rw [integral_toUnitTorus (fun z => UnitAddTorus.mFourier (-m) z • toUnitTorusFun n f z)
    (by
      have hc := (UnitAddTorus.mFourier (-m)).continuous.smul
        (continuous_toUnitTorusFun hf hper)
      exact hc)]
  have hpt : ∀ x, UnitAddTorus.mFourier (-m) (toUnitTorus n x) • toUnitTorusFun n f (toUnitTorus
      n x)
      = (fun y => f y * fourierExp n (-m) y) ((2 * π) • x) := by
    intro x
    rw [toUnitTorusFun_toUnitTorus hper, smul_eq_mul, mul_comm]
    congr 1
    have h := mFourier_toUnitTorus (-m) ((2 * π) • x)
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h
    exact h
  simp_rw [hpt]
  have hsc := integral_cube_scale (n := n) (fun y => f y * fourierExp n (-m) y)
  rw [hsc, integral_Ioc_cube_eq_Icc]
  unfold stdFourierCoeff
  rw [Complex.real_smul]
  push_cast
  rfl
lemma summable_stdFourierCoeff_of_smoothPeriodic (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hsmooth : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi f) :
    Summable (stdFourierCoeff n f) := by
  obtain ⟨C, _, hbound⟩ := stdFourierCoeff_rapid_decay hn hsmooth hper (n + 1)
  refine Summable.of_norm_bounded (g := fun m => C * weight n (-(((n + 1 : ℕ) : ℝ) / 2)) m) ?_
      hbound
  refine Summable.mul_left C ?_
  apply summable_weight_neg hn
  push_cast
  linarith
lemma fourierSynthesis_stdFourierCoeff_of_smoothPeriodic
    (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hsmooth : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi f) :
    ∀ y, fourierSynthesis n (stdFourierCoeff n f) y = f y := by
  intro y
  have hf := hsmooth.continuous
  have heq : UnitAddTorus.mFourierCoeff (⇑(toUnitTorusCM n f hf hper)) = stdFourierCoeff n f :=
    funext (mFourierCoeff_toUnitTorusCM hf hper)
  have hsum : Summable (UnitAddTorus.mFourierCoeff (⇑(toUnitTorusCM n f hf hper))) := by
    rw [heq]; exact summable_stdFourierCoeff_of_smoothPeriodic hn hsmooth hper
  have hx := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    (toUnitTorus n ((2 * π)⁻¹ • y))
  rw [heq] at hx
  have hval : (toUnitTorusCM n f hf hper) (toUnitTorus n ((2 * π)⁻¹ • y)) = f y := by
    change toUnitTorusFun n f (toUnitTorus n ((2 * π)⁻¹ • y)) = f y
    rw [toUnitTorusFun_toUnitTorus hper, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [hval] at hx
  simp_rw [mFourier_toUnitTorus, smul_eq_mul] at hx
  unfold fourierSynthesis
  exact hx.tsum_eq
end NashEmbedding.Sobolev
end
end M_Sobolev_Periodization

section M_Sobolev_SynthesisRegularity
open scoped BigOperators ContDiff
open NashEmbedding.Sobolev Complex
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
def IsRapidDecay (n : ℕ) (a : (Fin n → ℤ) → ℂ) : Prop :=
  ∀ s : ℝ, MemSobolev n s a
lemma IsRapidDecay.summable_norm (hn : 0 < n) {a : (Fin n → ℤ) → ℂ}
    (ha : IsRapidDecay n a) : Summable (fun m => ‖a m‖) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  exact summable_norm_of_memSobolev hn (by linarith : (n : ℝ) < 2 * (n : ℝ)) (ha n)
lemma IsRapidDecay.partialCoeff {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a)
    (j : Fin n) : IsRapidDecay n (partialCoeff j a) := by
  intro s
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (weight_nonneg _ _) (sq_nonneg _)) (fun m => ?_) (ha (s + 1))
  rw [norm_partialCoeff, mul_pow]
  have h1 : |(m j : ℝ)| ^ 2 ≤ 1 + ∑ i : Fin n, ((m i : ℝ)) ^ 2 := by
    have hle := Finset.single_le_sum (f := fun i : Fin n => ((m i : ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    rw [sq_abs]; linarith
  have h2 : weight n s m * |(m j : ℝ)| ^ 2 ≤ weight n (s + 1) m := by
    rw [← weight_mul s 1 m]
    have hw : weight n 1 m = 1 + ∑ i : Fin n, ((m i : ℝ)) ^ 2 := by
      simp [weight, Real.rpow_one]
    rw [hw]
    exact mul_le_mul_of_nonneg_left h1 (weight_nonneg _ _)
  calc weight n s m * (|(m j : ℝ)| ^ 2 * ‖a m‖ ^ 2)
      = (weight n s m * |(m j : ℝ)| ^ 2) * ‖a m‖ ^ 2 := by ring
    _ ≤ weight n (s + 1) m * ‖a m‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
def freqCLM (n : ℕ) (m : Fin n → ℤ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, (m j : ℝ) • (ContinuousLinearMap.proj j)
lemma freqCLM_apply (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    freqCLM n m θ = ∑ j, (m j : ℝ) * θ j := by
  simp [freqCLM, _root_.sum_apply]
lemma norm_freqCLM_le (m : Fin n → ℤ) : ‖freqCLM n m‖ ≤ ∑ j, |(m j : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun θ => ?_
  rw [freqCLM_apply, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have hj : |θ j| ≤ ‖θ‖ := by simpa using norm_le_pi_norm θ j
  exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
lemma iteratedDeriv_expI (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) t
      = Complex.I ^ k * Complex.exp (Complex.I * (t : ℂ)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have he : deriv (iteratedDeriv k fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) t
          = deriv (fun t : ℝ => Complex.I ^ k * Complex.exp (Complex.I * (t : ℂ))) t :=
        Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall ih)
      rw [he]
      have h1 : HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ))) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      rw [((h1.cexp).const_mul (Complex.I ^ k)).deriv]
      ring
lemma contDiff_expI : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
lemma norm_iteratedFDeriv_expI (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expI]
  simp [Complex.norm_exp]
lemma norm_iteratedFDeriv_fourierExp_le (m : Fin n → ℤ) (k : ℕ) (θ : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (fourierExp n m) θ‖ ≤ (∑ j, |(m j : ℝ)|) ^ k := by
  have hcomp : fourierExp n m
      = (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) ∘ (freqCLM n m) := by
    funext θ; simp [fourierExp, Function.comp, freqCLM_apply]
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right _ contDiff_expI θ hk]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_expI]
  simp only [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_freqCLM_le m) k
lemma sum_abs_le_weight (m : Fin n → ℤ) :
    ∑ j, |(m j : ℝ)| ≤ (n : ℝ) * weight n (1 / 2 : ℝ) m := by
  have hb : ∀ j : Fin n, |(m j : ℝ)| ≤ weight n (1 / 2 : ℝ) m := by
    intro j
    have hle := Finset.single_le_sum (f := fun i : Fin n => ((m i : ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hw : weight n (1 / 2 : ℝ) m = Real.sqrt (1 + ∑ i : Fin n, ((m i : ℝ)) ^ 2) := by
      rw [weight, Real.sqrt_eq_rpow]
    have hle' : (m j : ℝ) ^ 2 ≤ ∑ i : Fin n, ((m i : ℝ)) ^ 2 := hle
    rw [hw]
    exact Real.abs_le_sqrt (by linarith)
  calc ∑ j, |(m j : ℝ)| ≤ ∑ _j : Fin n, weight n (1 / 2 : ℝ) m :=
        Finset.sum_le_sum fun j _ => hb j
    _ = (n : ℝ) * weight n (1 / 2 : ℝ) m := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
lemma weight_half_pow (k : ℕ) (m : Fin n → ℤ) :
    weight n (1 / 2 : ℝ) m ^ k = weight n (k / 2 : ℝ) m := by
  rw [weight, weight, ← Real.rpow_natCast (((1 : ℝ) + ∑ i : Fin n, ((m i : ℝ)) ^ 2) ^ (1 / 2 :
      ℝ)) k,
    ← Real.rpow_mul (le_trans zero_le_one (one_le_weight_base m))]
  ring_nf
lemma summable_weight_mul_norm (hn : 0 < n) {a : (Fin n → ℤ) → ℂ}
    (ha : IsRapidDecay n a) (t : ℝ) : Summable (fun m => weight n t m * ‖a m‖) := by
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∀ m : Fin n → ℤ,
      weight n ((n : ℝ) + 2 * t) m = weight n n m * (weight n t m * weight n t m) := by
    intro m; rw [weight_mul, weight_mul]; congr 1; ring
  have hnorm : ∀ m : Fin n → ℤ, ‖(weight n t m : ℂ) * a m‖ = weight n t m * ‖a m‖ := by
    intro m
    simp [abs_of_nonneg (weight_nonneg t m)]
  have hmem : MemSobolev n n (fun m => (weight n t m : ℂ) * a m) := by
    refine (ha ((n : ℝ) + 2 * t)).congr fun m => ?_
    rw [hnorm, mul_pow, hw m]; ring
  have hs := summable_norm_of_memSobolev hn (by linarith : (n : ℝ) < 2 * (n : ℝ)) hmem
  exact hs.congr hnorm
theorem fourierSynthesis_contDiff (hn : 0 < n) {a : (Fin n → ℤ) → ℂ}
    (ha : IsRapidDecay n a) :
    ContDiff ℝ ∞ (fourierSynthesis n a) := by
  have hfun : fourierSynthesis n a
      = fun θ => ∑' m : Fin n → ℤ, (fun m θ => a m * fourierExp n m θ) m θ := rfl
  rw [hfun]
  refine contDiff_tsum (N := (⊤ : ℕ∞))
    (v := fun k m => (n : ℝ) ^ k * (weight n (k / 2 : ℝ) m * ‖a m‖)) ?_ ?_ ?_
  · exact fun m => contDiff_const.mul (fourierExp_contDiff m)
  · exact fun k _ => (summable_weight_mul_norm hn ha (k / 2 : ℝ)).mul_left _
  · intro k m θ _
    have hsmul : (fun θ => a m * fourierExp n m θ) = a m • fourierExp n m := by
      funext θ; simp [smul_eq_mul]
    have hcd : ContDiffAt ℝ (k : WithTop ℕ∞) (fourierExp n m) θ :=
      ((fourierExp_contDiff m).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [hsmul, iteratedFDeriv_const_smul_apply hcd, norm_smul]
    have h1 : ‖iteratedFDeriv ℝ k (fourierExp n m) θ‖ ≤ ((n : ℝ) * weight n (1 / 2 : ℝ) m) ^ k :=
      (norm_iteratedFDeriv_fourierExp_le m k θ).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_le_weight m) k)
    have h2 : ((n : ℝ) * weight n (1 / 2 : ℝ) m) ^ k = (n : ℝ) ^ k * weight n (k / 2 : ℝ) m := by
      rw [mul_pow, weight_half_pow]
    rw [h2] at h1
    calc ‖a m‖ * ‖iteratedFDeriv ℝ k (fourierExp n m) θ‖
        ≤ ‖a m‖ * ((n : ℝ) ^ k * weight n (k / 2 : ℝ) m) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (n : ℝ) ^ k * (weight n (k / 2 : ℝ) m * ‖a m‖) := by ring
theorem fourierSynthesis_isPeriodic2Pi {a : (Fin n → ℤ) → ℂ} :
    IsPeriodic2Pi (fourierSynthesis n a) := by
  intro x k
  refine tsum_congr fun m => ?_
  rw [fourierExp_isPeriodic2Pi m x k]
theorem stdFourierCoeff_fourierSynthesis_of_rapidDecay (hn : 0 < n)
    {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) (m : Fin n → ℤ) :
    stdFourierCoeff n (fourierSynthesis n a) m = a m :=
  stdFourierCoeff_fourierSynthesis (ha.summable_norm hn) m
lemma fourierExp_add (m₁ m₂ : Fin n → ℤ) (θ : Fin n → ℝ) :
    fourierExp n (m₁ + m₂) θ = fourierExp n m₁ θ * fourierExp n m₂ θ := by
  have hsum : (∑ j : Fin n, (((m₁ + m₂) j : ℤ) : ℝ) * θ j)
      = (∑ j : Fin n, (m₁ j : ℝ) * θ j) + (∑ j : Fin n, (m₂ j : ℝ) * θ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only [fourierExp, hsum]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
def shearEquiv (n : ℕ) :
    ((Fin n → ℤ) × (Fin n → ℤ)) ≃ ((Fin n → ℤ) × (Fin n → ℤ)) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by simp
  right_inv q := by simp
lemma summable_norm_prod_shear {a b : (Fin n → ℤ) → ℂ}
    (ha : Summable (fun m => ‖a m‖)) (hb : Summable (fun m => ‖b m‖)) :
    Summable (fun q : (Fin n → ℤ) × (Fin n → ℤ) => ‖a q.2‖ * ‖b (q.1 - q.2)‖) := by
  have hmul : Summable (fun p : (Fin n → ℤ) × (Fin n → ℤ) => ‖a p.1‖ * ‖b p.2‖) :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact ((shearEquiv n).symm.summable_iff).mpr hmul
theorem fourierSynthesis_seqConv {a b : (Fin n → ℤ) → ℂ}
    (ha : Summable (fun m => ‖a m‖)) (hb : Summable (fun m => ‖b m‖))
    (θ : Fin n → ℝ) :
    fourierSynthesis n (seqConv a b) θ =
      fourierSynthesis n a θ * fourierSynthesis n b θ := by
  have hf : Summable (fun i : Fin n → ℤ => ‖a i * fourierExp n i θ‖) := by
    simpa [norm_fourierExp] using ha
  have hg : Summable (fun i : Fin n → ℤ => ‖b i * fourierExp n i θ‖) := by
    simpa [norm_fourierExp] using hb
  have key := tsum_mul_tsum_of_summable_norm hf hg
  have hP : Summable (fun q : (Fin n → ℤ) × (Fin n → ℤ) => ‖a q.2‖ * ‖b (q.1 - q.2)‖) :=
    summable_norm_prod_shear ha hb
  have hH : Summable (fun q : (Fin n → ℤ) × (Fin n → ℤ) =>
      a q.2 * b (q.1 - q.2) * fourierExp n q.1 θ) := by
    refine Summable.of_norm (hP.congr fun q => ?_)
    rw [norm_mul, norm_mul, norm_fourierExp, mul_one]
  have hreindex : (∑' p : (Fin n → ℤ) × (Fin n → ℤ),
      (a p.1 * fourierExp n p.1 θ) * (b p.2 * fourierExp n p.2 θ))
      = ∑' q : (Fin n → ℤ) × (Fin n → ℤ), a q.2 * b (q.1 - q.2) * fourierExp n q.1 θ := by
    rw [← (shearEquiv n).tsum_eq
      (fun q : (Fin n → ℤ) × (Fin n → ℤ) => a q.2 * b (q.1 - q.2) * fourierExp n q.1 θ)]
    refine tsum_congr fun p => ?_
    simp only [shearEquiv, Equiv.coe_fn_mk, add_sub_cancel_left]
    rw [fourierExp_add]
    ring
  have hprod : fourierSynthesis n a θ * fourierSynthesis n b θ
      = ∑' q : (Fin n → ℤ) × (Fin n → ℤ), a q.2 * b (q.1 - q.2) * fourierExp n q.1 θ := by
    rw [fourierSynthesis, fourierSynthesis, key, hreindex]
  rw [hprod, hH.tsum_prod, fourierSynthesis]
  refine tsum_congr fun m => ?_
  rw [seqConv, ← tsum_mul_right]
lemma summable_norm_seqConv {a b : (Fin n → ℤ) → ℂ}
    (ha : Summable (fun m => ‖a m‖)) (hb : Summable (fun m => ‖b m‖)) :
    Summable (fun m => ‖seqConv a b m‖) := by
  have hP : Summable (fun q : (Fin n → ℤ) × (Fin n → ℤ) => ‖a q.2‖ * ‖b (q.1 - q.2)‖) :=
    summable_norm_prod_shear ha hb
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hP.prod
  rw [seqConv]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun i => by rw [norm_mul])
  refine (hP.prod_factor m).congr fun i => ?_
  rw [norm_mul]
end NashEmbedding.Sobolev
end
end M_Sobolev_SynthesisRegularity

section M_Sobolev_CoeffTransport
open scoped BigOperators ComplexConjugate ContDiff
open Complex
noncomputable
section
namespace NashEmbedding.Sobolev
variable {n : ℕ}
theorem isRapidDecay_stdFourierCoeff (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hsmooth : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi f) :
    IsRapidDecay n (stdFourierCoeff n f) := fun s =>
  memSobolev_of_rapid_decay hn (fun N => stdFourierCoeff_rapid_decay hn hsmooth hper N) s
lemma integrableOn_mul_fourierExp {f : (Fin n → ℝ) → ℂ} (hf : Continuous f)
    (m : Fin n → ℤ) :
    MeasureTheory.IntegrableOn (fun θ : Fin n → ℝ => f θ * fourierExp n (-m) θ)
      (Set.Icc (0 : Fin n → ℝ) (2 * Real.pi • (1 : Fin n → ℝ))) MeasureTheory.volume :=
  (hf.mul ((fourierExp_contDiff (-m)).continuous)).continuousOn.integrableOn_compact isCompact_Icc
lemma stdFourierCoeff_add {f g : (Fin n → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    stdFourierCoeff n (fun x => f x + g x) = fun m => stdFourierCoeff n f m + stdFourierCoeff n
        g m := by
  funext m
  unfold stdFourierCoeff
  simp only [add_mul]
  rw [MeasureTheory.integral_add (integrableOn_mul_fourierExp hf m)
    (integrableOn_mul_fourierExp hg m), mul_add]
lemma stdFourierCoeff_sub {f g : (Fin n → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    stdFourierCoeff n (fun x => f x - g x) = fun m => stdFourierCoeff n f m - stdFourierCoeff n
        g m := by
  funext m
  unfold stdFourierCoeff
  simp only [sub_mul]
  rw [MeasureTheory.integral_sub (integrableOn_mul_fourierExp hf m)
    (integrableOn_mul_fourierExp hg m), mul_sub]
lemma stdFourierCoeff_const_mul (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    stdFourierCoeff n (fun x => c * f x) = fun m => c * stdFourierCoeff n f m := by
  funext m
  unfold stdFourierCoeff
  simp_rw [mul_assoc]
  rw [MeasureTheory.integral_const_mul]
  ring
lemma stdFourierCoeff_neg (f : (Fin n → ℝ) → ℂ) :
    stdFourierCoeff n (fun x => -f x) = fun m => -stdFourierCoeff n f m := by
  funext m
  unfold stdFourierCoeff
  rw [show (fun θ => -f θ * fourierExp n (-m) θ) = fun θ => -(f θ * fourierExp n (-m) θ) from
    funext fun θ => by ring, MeasureTheory.integral_neg]
  ring
lemma stdFourierCoeff_finset_sum' {ι : Type*} (S : Finset ι) {f : ι → (Fin n → ℝ) → ℂ}
    (hf : ∀ i ∈ S, Continuous (f i)) :
    stdFourierCoeff n (fun x => ∑ i ∈ S, f i x) = fun m => ∑ i ∈ S, stdFourierCoeff n (f i) m := by
  funext m
  exact stdFourierCoeff_finset_sum S f hf m
theorem stdFourierCoeff_mul (hn : 0 < n) {f g : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfp : IsPeriodic2Pi f) (hg : ContDiff ℝ ∞ g) (hgp : IsPeriodic2Pi g) :
    stdFourierCoeff n (fun x => f x * g x) = seqConv (stdFourierCoeff n f) (stdFourierCoeff n g)
        := by
  have hsa : Summable (fun m => ‖stdFourierCoeff n f m‖) :=
    (isRapidDecay_stdFourierCoeff hn hf hfp).summable_norm hn
  have hsb : Summable (fun m => ‖stdFourierCoeff n g m‖) :=
    (isRapidDecay_stdFourierCoeff hn hg hgp).summable_norm hn
  have hfun : (fun x => f x * g x)
      = fourierSynthesis n (seqConv (stdFourierCoeff n f) (stdFourierCoeff n g)) := by
    funext x
    rw [fourierSynthesis_seqConv hsa hsb x,
      fourierSynthesis_stdFourierCoeff_of_smoothPeriodic hn hf hfp x,
      fourierSynthesis_stdFourierCoeff_of_smoothPeriodic hn hg hgp x]
  funext m
  rw [hfun]
  exact stdFourierCoeff_fourierSynthesis (summable_norm_seqConv hsa hsb) m
theorem stdFourierCoeff_partialDeriv' (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi f) (j : Fin n) :
    stdFourierCoeff n (partialDeriv j f) = partialCoeff j (stdFourierCoeff n f) := by
  funext m
  exact stdFourierCoeff_partialDeriv hn hf hper j m
theorem stdFourierCoeff_sumSqDeriv (hn : 0 < n) {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hper : IsPeriodic2Pi f) :
    stdFourierCoeff n (fun x => ∑ k, partialDeriv k (partialDeriv k f) x)
      = fun m => -laplacianCoeff (stdFourierCoeff n f) m := by
  funext m
  have h : stdFourierCoeff n (fun x => ∑ k, partialDeriv k (partialDeriv k f) x) m
      = stdFourierCoeff n (laplacian f) m := rfl
  rw [h, stdFourierCoeff_laplacian hn hf hper m, laplacianCoeff]
  push_cast
  ring
theorem conjReflect_stdFourierCoeff_of_real {f : (Fin n → ℝ) → ℂ}
    (hreal : ∀ x, (f x).im = 0) : conjReflect (stdFourierCoeff n f) = stdFourierCoeff n f := by
  funext m
  have hc : ∀ θ : Fin n → ℝ, (starRingEnd ℂ) (f θ * fourierExp n m θ)
      = f θ * fourierExp n (-m) θ := by
    intro θ
    rw [map_mul, starRingEnd_fourierExp, Complex.conj_eq_iff_im.2 (hreal θ)]
  simp only [conjReflect, stdFourierCoeff, neg_neg]
  rw [map_mul, ← integral_conj]
  simp_rw [hc]
  congr 1
  simp [map_inv₀, map_ofNat]
theorem eq_of_stdFourierCoeff_eq (hn : 0 < n) {f g : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfp : IsPeriodic2Pi f) (hg : ContDiff ℝ ∞ g) (hgp : IsPeriodic2Pi g)
    (h : stdFourierCoeff n f = stdFourierCoeff n g) : f = g := by
  funext x
  rw [← fourierSynthesis_stdFourierCoeff_of_smoothPeriodic hn hf hfp x,
    ← fourierSynthesis_stdFourierCoeff_of_smoothPeriodic hn hg hgp x, h]
lemma fourierSynthesis_sub {a b : (Fin n → ℤ) → ℂ}
    (ha : Summable (fun m => ‖a m‖)) (hb : Summable (fun m => ‖b m‖)) :
    fourierSynthesis n (fun m => a m - b m) = fun θ => fourierSynthesis n a θ - fourierSynthesis
        n b θ := by
  funext θ
  unfold fourierSynthesis
  rw [← Summable.tsum_sub]
  · exact tsum_congr fun m => sub_mul _ _ _
  · exact .of_norm <| by simpa [norm_fourierExp] using ha
  · exact .of_norm <| by simpa [norm_fourierExp] using hb
lemma IsRapidDecay.add {a b : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) (hb : IsRapidDecay n b) :
    IsRapidDecay n (fun m => a m + b m) := fun s => (ha s).add (hb s)
lemma IsRapidDecay.sub {a b : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) (hb : IsRapidDecay n b) :
    IsRapidDecay n (fun m => a m - b m) := fun s => (ha s).sub (hb s)
lemma IsRapidDecay.neg {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) :
    IsRapidDecay n (fun m => -a m) := fun s => (ha s).neg
lemma IsRapidDecay.const_mul {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) (c : ℂ) :
    IsRapidDecay n (fun m => c * a m) := fun s => (ha s).smul c
lemma IsRapidDecay.finset_sum {ι : Type*} (S : Finset ι) {a : ι → (Fin n → ℤ) → ℂ}
    (ha : ∀ i ∈ S, IsRapidDecay n (a i)) : IsRapidDecay n (fun m => ∑ i ∈ S, a i m) :=
  fun s => MemSobolev.finset_sum S fun i hi => ha i hi s
lemma IsRapidDecay.resolventCoeff {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) :
    IsRapidDecay n (resolventCoeff a) := by
  intro s
  have := memSobolev_resolventCoeff (ha (s - 2))
  simpa using this
lemma IsRapidDecay.laplacianCoeff {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) :
    IsRapidDecay n (laplacianCoeff a) := fun s => memSobolev_laplacianCoeff (ha (s + 2))
lemma IsRapidDecay.seqConv (hn : 0 < n) {a b : (Fin n → ℤ) → ℂ}
    (ha : IsRapidDecay n a) (hb : IsRapidDecay n b) : IsRapidDecay n (seqConv a b) := by
  intro s
  set t : ℝ := max s (n : ℝ) + 1 with ht
  have hst : s ≤ t := by
    have := le_max_left s (n : ℝ)
    simp only [ht]; linarith
  have hnt : (n : ℝ) < 2 * t := by
    have := le_max_right s (n : ℝ)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [ht]; linarith
  exact ((second_multiplication_theorem_seq hn hnt (ha t) (hb t)).1).mono hst
end NashEmbedding.Sobolev
end
end M_Sobolev_CoeffTransport

section M_Torus_Perturbation_GuntherIdentitySeq
open scoped BigOperators ContDiff
open NashEmbedding.Sobolev Matrix
noncomputable
section
namespace NashEmbedding
variable {n N : ℕ}
def VRapid (n N : ℕ) (v : VecSeq n N) : Prop := ∀ α, IsRapidDecay n (v α)
def VReal (v : VecSeq n N) : Prop := ∀ α, conjReflect (v α) = v α
def vcoeff (n : ℕ) (u : (Fin n → ℝ) → (Fin N → ℝ)) : VecSeq n N :=
  fun α => stdFourierCoeff n (fun x => ((u x α : ℝ) : ℂ))
def vsynth (n : ℕ) (v : VecSeq n N) : (Fin n → ℝ) → (Fin N → ℝ) :=
  fun x α => (fourierSynthesis n (v α) x).re
lemma VRapid.vmem {v : VecSeq n N} (hv : VRapid n N v) (s : ℝ) : VMem n N s v :=
  fun α => hv α s
lemma vrapid_of_vmem {v : VecSeq n N} (hv : ∀ k : ℕ, VMem n N k v) : VRapid n N v := by
  intro α s
  exact (hv ⌈s⌉₊ α).mono (Nat.le_ceil s)
lemma isPeriodic2Pi_pderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} (hf : IsPeriodic2Pi f) (i : Fin n) : IsPeriodic2Pi (pderiv i f) := by
  intro x k
  have h : (fun y => f (y + periodicShift n k)) = f := funext fun y => hf y k
  change fderiv ℝ f (x + periodicShift n k) (Pi.single i 1) = fderiv ℝ f x (Pi.single i 1)
  rw [← fderiv_comp_add_right (f := f) (x := x) (periodicShift n k), h]
lemma SmoothPeriodic.pderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} (hf : SmoothPeriodic f) (i : Fin n) : SmoothPeriodic (pderiv i f) :=
  ⟨pderiv_contDiff hf.smooth i, isPeriodic2Pi_pderiv hf.periodic i⟩
lemma SmoothPeriodic.sumSqDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} (hf : SmoothPeriodic f) : SmoothPeriodic (sumSqDeriv f) := by
  refine ⟨sumSqDeriv_contDiff hf.smooth, ?_⟩
  intro x k
  change (∑ a, NashEmbedding.pderiv a (NashEmbedding.pderiv a f) (x + periodicShift n k))
      = ∑ a, NashEmbedding.pderiv a (NashEmbedding.pderiv a f) x
  exact Finset.sum_congr rfl fun a _ =>
    isPeriodic2Pi_pderiv (isPeriodic2Pi_pderiv hf.periodic a) a x k
lemma SmoothPeriodic.dotProduct {u w : (Fin n → ℝ) → (Fin N → ℝ)}
    (hu : SmoothPeriodic u) (hw : SmoothPeriodic w) :
    SmoothPeriodic (fun x => u x ⬝ᵥ w x) := by
  refine ⟨contDiff_dotProduct hu.smooth hw.smooth, ?_⟩
  intro x k
  simp only [hu.periodic x k, hw.periodic x k]
lemma smoothPeriodic_ofReal_comp {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u)
    (α : Fin N) : ContDiff ℝ ∞ (fun x => ((u x α : ℝ) : ℂ)) ∧
      IsPeriodic2Pi (fun x => ((u x α : ℝ) : ℂ)) := by
  constructor
  · exact Complex.ofRealCLM.contDiff.comp
      (((ContinuousLinearMap.proj α : (Fin N → ℝ) →L[ℝ] ℝ).contDiff).comp hu.smooth)
  · intro x k
    simp only [hu.periodic x k]
lemma smoothPeriodic_ofReal_scalar {f : (Fin n → ℝ) → ℝ} (hf : SmoothPeriodic f) :
    ContDiff ℝ ∞ (fun x => ((f x : ℝ) : ℂ)) ∧ IsPeriodic2Pi (fun x => ((f x : ℝ) : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hf.smooth, ?_⟩
  intro x k
  simp only [hf.periodic x k]
lemma pderiv_ofReal {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    pderiv i (fun x => ((f x : ℝ) : ℂ)) = fun x => ((pderiv i f x : ℝ) : ℂ) := by
  funext x
  have hd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have h : HasFDerivAt (fun y => ((f y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ (fun y => ((f y : ℝ) : ℂ)) x (Pi.single i 1) = _
  rw [h.fderiv]
  rfl
lemma pderiv_ofReal_comp {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : ContDiff ℝ ∞ u) (i : Fin n)
    (α : Fin N) :
    pderiv i (fun x => ((u x α : ℝ) : ℂ)) = fun x => ((pderiv i u x α : ℝ) : ℂ) := by
  funext x
  have hd : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have h : HasFDerivAt (fun y => ((u y α : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (((ContinuousLinearMap.proj α : (Fin N → ℝ) →L[ℝ] ℝ)).comp (fderiv ℝ u x))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (((ContinuousLinearMap.proj α : (Fin N → ℝ) →L[ℝ] ℝ)).hasFDerivAt.comp x hd.hasFDerivAt)
  change fderiv ℝ (fun y => ((u y α : ℝ) : ℂ)) x (Pi.single i 1) = _
  rw [h.fderiv]
  rfl
lemma vcoeff_vrapid (hn : 0 < n) {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u) :
    VRapid n N (vcoeff n u) := fun α =>
  isRapidDecay_stdFourierCoeff hn (smoothPeriodic_ofReal_comp hu α).1
      (smoothPeriodic_ofReal_comp hu α).2
lemma vcoeff_vreal {u : (Fin n → ℝ) → (Fin N → ℝ)} :
    VReal (vcoeff n u) := fun α =>
  conjReflect_stdFourierCoeff_of_real (fun x => by simp)
lemma ofReal_vsynth {v : VecSeq n N} (hr : VReal v) (x : Fin n → ℝ) (α : Fin N) :
    ((vsynth n v x α : ℝ) : ℂ) = fourierSynthesis n (v α) x := by
  unfold vsynth
  exact Complex.ext (by simp) (by simp [fourierSynthesis_im_eq_zero (hr α) x])
lemma vsynth_smoothPeriodic (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) :
    SmoothPeriodic (vsynth n v) := by
  constructor
  · rw [contDiff_pi]
    intro α
    exact Complex.reCLM.contDiff.comp (fourierSynthesis_contDiff hn (hv α))
  · intro x k
    funext α
    change (fourierSynthesis n (v α) (x + periodicShift n k)).re = _
    rw [fourierSynthesis_isPeriodic2Pi x k]
    rfl
lemma vcoeff_vsynth (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (hr : VReal v) :
    vcoeff n (vsynth n v) = v := by
  funext α
  unfold vcoeff
  have : (fun x => ((vsynth n v x α : ℝ) : ℂ)) = fourierSynthesis n (v α) := by
    funext x; exact ofReal_vsynth hr x α
  rw [this]
  funext m
  exact stdFourierCoeff_fourierSynthesis_of_rapidDecay hn (hv α) m
lemma vsynth_vcoeff (hn : 0 < n) {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u) :
    vsynth n (vcoeff n u) = u := by
  funext x α
  unfold vsynth vcoeff
  rw [fourierSynthesis_stdFourierCoeff_of_smoothPeriodic hn (smoothPeriodic_ofReal_comp hu α).1
    (smoothPeriodic_ofReal_comp hu α).2 x]
  simp
lemma vcoeff_pderiv (hn : 0 < n) {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u)
    (i : Fin n) : vcoeff n (pderiv i u) = vpartial i (vcoeff n u) := by
  funext α
  change stdFourierCoeff n (fun x => ((pderiv i u x α : ℝ) : ℂ))
      = partialCoeff i (stdFourierCoeff n (fun x => ((u x α : ℝ) : ℂ)))
  rw [← pderiv_ofReal_comp hu.smooth i α]
  exact stdFourierCoeff_partialDeriv' hn (smoothPeriodic_ofReal_comp hu α).1
    (smoothPeriodic_ofReal_comp hu α).2 i
lemma vcoeff_sumSqDeriv (hn : 0 < n) {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u) :
    vcoeff n (sumSqDeriv u) = vlap (vcoeff n u) := by
  funext α
  have hc : ∀ k : Fin n, pderiv k (pderiv k (fun y => ((u y α : ℝ) : ℂ)))
      = fun y => ((pderiv k (pderiv k u) y α : ℝ) : ℂ) := by
    intro k
    rw [pderiv_ofReal_comp hu.smooth k α,
      pderiv_ofReal_comp (pderiv_contDiff hu.smooth k) k α]
  have h : (fun x => ((sumSqDeriv u x α : ℝ) : ℂ))
      = fun x => ∑ k, pderiv k (pderiv k (fun y => ((u y α : ℝ) : ℂ))) x := by
    funext x
    simp only [hc]
    have hsum : sumSqDeriv u x α = ∑ k, pderiv k (pderiv k u) x α := by
      change (∑ k, pderiv k (pderiv k u) x) α = _
      simp [Finset.sum_apply]
    rw [hsum]
    push_cast
    rfl
  change stdFourierCoeff n (fun x => ((sumSqDeriv u x α : ℝ) : ℂ)) = _
  rw [h]
  exact stdFourierCoeff_sumSqDeriv hn (smoothPeriodic_ofReal_comp hu α).1
    (smoothPeriodic_ofReal_comp hu α).2
lemma stdFourierCoeff_dotProduct (hn : 0 < n) {u w : (Fin n → ℝ) → (Fin N → ℝ)}
    (hu : SmoothPeriodic u) (hw : SmoothPeriodic w) :
    stdFourierCoeff n (fun x => ((u x ⬝ᵥ w x : ℝ) : ℂ)) = dotConv (vcoeff n u) (vcoeff n w) := by
  have h : (fun x => ((u x ⬝ᵥ w x : ℝ) : ℂ))
      = fun x => ∑ α : Fin N, ((u x α : ℝ) : ℂ) * ((w x α : ℝ) : ℂ) := by
    funext x
    change ((∑ α : Fin N, u x α * w x α : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [h, stdFourierCoeff_finset_sum'
    (f := fun α x => ((u x α : ℝ) : ℂ) * ((w x α : ℝ) : ℂ)) Finset.univ (fun α _ =>
      ((smoothPeriodic_ofReal_comp hu α).1.continuous.mul
        (smoothPeriodic_ofReal_comp hw α).1.continuous))]
  funext m
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [stdFourierCoeff_mul hn (smoothPeriodic_ofReal_comp hu α).1
    (smoothPeriodic_ofReal_comp hu α).2 (smoothPeriodic_ofReal_comp hw α).1
    (smoothPeriodic_ofReal_comp hw α).2]
  rfl
lemma stdFourierCoeff_pderiv_ofReal (hn : 0 < n) {f : (Fin n → ℝ) → ℝ} (hf : SmoothPeriodic f)
    (i : Fin n) :
    stdFourierCoeff n (fun x => ((pderiv i f x : ℝ) : ℂ))
      = partialCoeff i (stdFourierCoeff n (fun x => ((f x : ℝ) : ℂ))) := by
  rw [← pderiv_ofReal hf.smooth i]
  exact stdFourierCoeff_partialDeriv' hn (smoothPeriodic_ofReal_scalar hf).1
    (smoothPeriodic_ofReal_scalar hf).2 i
lemma stdFourierCoeff_sumSqDeriv_ofReal (hn : 0 < n) {f : (Fin n → ℝ) → ℝ} (hf : SmoothPeriodic f) :
    stdFourierCoeff n (fun x => ((sumSqDeriv f x : ℝ) : ℂ))
      = fun m => -laplacianCoeff (stdFourierCoeff n (fun x => ((f x : ℝ) : ℂ))) m := by
  have hc : ∀ k : Fin n, pderiv k (pderiv k (fun y => ((f y : ℝ) : ℂ)))
      = fun y => ((pderiv k (pderiv k f) y : ℝ) : ℂ) := by
    intro k
    rw [pderiv_ofReal hf.smooth k, pderiv_ofReal (pderiv_contDiff hf.smooth k) k]
  have h : (fun x => ((sumSqDeriv f x : ℝ) : ℂ))
      = fun x => ∑ k, pderiv k (pderiv k (fun y => ((f y : ℝ) : ℂ))) x := by
    funext x
    simp only [hc]
    change ((∑ k, pderiv k (pderiv k f) x : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [h]
  exact stdFourierCoeff_sumSqDeriv hn (smoothPeriodic_ofReal_scalar hf).1
    (smoothPeriodic_ofReal_scalar hf).2
theorem gunther_identity_seq (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (hr : VReal v)
    (i j : Fin n) :
    (fun m => -laplacianCoeff (dotConv (vpartial i v) (vpartial j v)) m) =
      fun m => partialCoeff i (dotConv (vlap v) (vpartial j v)) m
        + partialCoeff j (dotConv (vlap v) (vpartial i v)) m
        - 2 * dotConv (vlap v) (vpartial i (vpartial j v)) m
        + 2 * ∑ k, dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v)) m := by
  obtain ⟨V, hV, hvc⟩ : ∃ V : (Fin n → ℝ) → (Fin N → ℝ), SmoothPeriodic V ∧ vcoeff n V = v :=
    ⟨vsynth n v, vsynth_smoothPeriodic hn hv, vcoeff_vsynth hn hv hr⟩
  have hd : ∀ a, SmoothPeriodic (pderiv a V) := fun a => hV.pderiv a
  have hdd : ∀ a b, SmoothPeriodic (pderiv a (pderiv b V)) := fun a b => (hd b).pderiv a
  have hL : SmoothPeriodic (sumSqDeriv V) := hV.sumSqDeriv
  have hid : (fun x => ((sumSqDeriv (fun y => pderiv i V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ))
      = fun x => ((pderiv i (fun y => sumSqDeriv V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ)
          + ((pderiv j (fun y => sumSqDeriv V y ⬝ᵥ pderiv i V y) x : ℝ) : ℂ)
          - 2 * ((sumSqDeriv V x ⬝ᵥ pderiv i (pderiv j V) x : ℝ) : ℂ)
          + 2 * ∑ k, ((pderiv i (pderiv k V) x ⬝ᵥ pderiv j (pderiv k V) x : ℝ) : ℂ) := by
    funext x
    rw [gunther_identity hV.smooth i j]
    push_cast
    ring
  have hcoef := congrArg (stdFourierCoeff n) hid
  have hLHS : stdFourierCoeff n
      (fun x => ((sumSqDeriv (fun y => pderiv i V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ))
      = fun m => -laplacianCoeff (dotConv (vpartial i v) (vpartial j v)) m := by
    rw [stdFourierCoeff_sumSqDeriv_ofReal hn ((hd i).dotProduct (hd j)),
      stdFourierCoeff_dotProduct hn (hd i) (hd j), vcoeff_pderiv hn hV i,
      vcoeff_pderiv hn hV j, hvc]
  have hA : stdFourierCoeff n
      (fun x => ((pderiv i (fun y => sumSqDeriv V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ))
      = partialCoeff i (dotConv (vlap v) (vpartial j v)) := by
    rw [stdFourierCoeff_pderiv_ofReal hn (hL.dotProduct (hd j)) i,
      stdFourierCoeff_dotProduct hn hL (hd j), vcoeff_sumSqDeriv hn hV,
      vcoeff_pderiv hn hV j, hvc]
  have hB : stdFourierCoeff n
      (fun x => ((pderiv j (fun y => sumSqDeriv V y ⬝ᵥ pderiv i V y) x : ℝ) : ℂ))
      = partialCoeff j (dotConv (vlap v) (vpartial i v)) := by
    rw [stdFourierCoeff_pderiv_ofReal hn (hL.dotProduct (hd i)) j,
      stdFourierCoeff_dotProduct hn hL (hd i), vcoeff_sumSqDeriv hn hV,
      vcoeff_pderiv hn hV i, hvc]
  have hC : stdFourierCoeff n
      (fun x => ((sumSqDeriv V x ⬝ᵥ pderiv i (pderiv j V) x : ℝ) : ℂ))
      = dotConv (vlap v) (vpartial i (vpartial j v)) := by
    rw [stdFourierCoeff_dotProduct hn hL (hdd i j), vcoeff_sumSqDeriv hn hV,
      vcoeff_pderiv hn (hd j) i, vcoeff_pderiv hn hV j, hvc]
  have hD : ∀ k : Fin n, stdFourierCoeff n
      (fun x => ((pderiv i (pderiv k V) x ⬝ᵥ pderiv j (pderiv k V) x : ℝ) : ℂ))
      = dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v)) := by
    intro k
    rw [stdFourierCoeff_dotProduct hn (hdd i k) (hdd j k),
      vcoeff_pderiv hn (hd k) i, vcoeff_pderiv hn (hd k) j, vcoeff_pderiv hn hV k, hvc]
  have cA : Continuous (fun x => ((pderiv i (fun y => sumSqDeriv V y ⬝ᵥ pderiv j V y) x : ℝ) :
      ℂ)) :=
    (smoothPeriodic_ofReal_scalar ((hL.dotProduct (hd j)).pderiv i)).1.continuous
  have cB : Continuous (fun x => ((pderiv j (fun y => sumSqDeriv V y ⬝ᵥ pderiv i V y) x : ℝ) :
      ℂ)) :=
    (smoothPeriodic_ofReal_scalar ((hL.dotProduct (hd i)).pderiv j)).1.continuous
  have cC : Continuous (fun x => ((sumSqDeriv V x ⬝ᵥ pderiv i (pderiv j V) x : ℝ) : ℂ)) :=
    (smoothPeriodic_ofReal_scalar (hL.dotProduct (hdd i j))).1.continuous
  have cD : ∀ k : Fin n,
      Continuous (fun x => ((pderiv i (pderiv k V) x ⬝ᵥ pderiv j (pderiv k V) x : ℝ) : ℂ)) :=
    fun k => (smoothPeriodic_ofReal_scalar ((hdd i k).dotProduct (hdd j k))).1.continuous
  have hRHS : stdFourierCoeff n
      (fun x => ((pderiv i (fun y => sumSqDeriv V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ)
          + ((pderiv j (fun y => sumSqDeriv V y ⬝ᵥ pderiv i V y) x : ℝ) : ℂ)
          - 2 * ((sumSqDeriv V x ⬝ᵥ pderiv i (pderiv j V) x : ℝ) : ℂ)
          + 2 * ∑ k, ((pderiv i (pderiv k V) x ⬝ᵥ pderiv j (pderiv k V) x : ℝ) : ℂ))
      = fun m => partialCoeff i (dotConv (vlap v) (vpartial j v)) m
        + partialCoeff j (dotConv (vlap v) (vpartial i v)) m
        - 2 * dotConv (vlap v) (vpartial i (vpartial j v)) m
        + 2 * ∑ k, dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v)) m := by
    rw [stdFourierCoeff_add
        (f := fun x => ((pderiv i (fun y => sumSqDeriv V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ)
          + ((pderiv j (fun y => sumSqDeriv V y ⬝ᵥ pderiv i V y) x : ℝ) : ℂ)
          - 2 * ((sumSqDeriv V x ⬝ᵥ pderiv i (pderiv j V) x : ℝ) : ℂ))
        (g := fun x => 2 * ∑ k, ((pderiv i (pderiv k V) x ⬝ᵥ pderiv j (pderiv k V) x : ℝ) : ℂ))
        (((cA.add cB).sub (continuous_const.mul cC)))
        (continuous_const.mul (continuous_finsetSum _ fun k _ => cD k)),
      stdFourierCoeff_sub
        (f := fun x => ((pderiv i (fun y => sumSqDeriv V y ⬝ᵥ pderiv j V y) x : ℝ) : ℂ)
          + ((pderiv j (fun y => sumSqDeriv V y ⬝ᵥ pderiv i V y) x : ℝ) : ℂ))
        (g := fun x => 2 * ((sumSqDeriv V x ⬝ᵥ pderiv i (pderiv j V) x : ℝ) : ℂ))
        (cA.add cB) (continuous_const.mul cC),
      stdFourierCoeff_add cA cB, stdFourierCoeff_const_mul, stdFourierCoeff_const_mul,
      stdFourierCoeff_finset_sum'
        (f := fun k x => ((pderiv i (pderiv k V) x ⬝ᵥ pderiv j (pderiv k V) x : ℝ) : ℂ))
        Finset.univ (fun k _ => cD k),
      hA, hB, hC]
    funext m
    simp only [hD]
  rw [hLHS, hRHS] at hcoef
  exact hcoef
theorem dotConv_eq_Fb_Ub (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (hr : VReal v)
    (i j : Fin n) :
    dotConv (vpartial i v) (vpartial j v) =
      fun m => partialCoeff i (Fb j v v) m + partialCoeff j (Fb i v v) m + Ub i j v v m := by
  funext m
  have hgm := congrFun (gunther_identity_seq hn hv hr i j) m
  have hd : ((1 + ∑ i : Fin n, ((m i : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (one_add_sum_sq_pos m).ne'
  simp only [Fb, Ub, partialCoeff, resolventCoeff, laplacianCoeff, ← Finset.sum_div] at hgm ⊢
  push_cast at hgm hd ⊢
  field_simp
  linear_combination -hgm
theorem Ub_symm {v : VecSeq n N} (i j : Fin n) :
    Ub i j v v = Ub j i v v := by
  have hcomm : ∀ a b : VecSeq n N, dotConv a b = dotConv b a := by
    intro a b
    funext m
    exact Finset.sum_congr rfl fun α _ => by rw [seqConv_comm]
  have hswap : vpartial i (vpartial j v) = vpartial j (vpartial i v) := by
    funext α m
    simp only [vpartial, partialCoeff]
    ring
  have h3 : ∀ k : Fin n, dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v))
      = dotConv (vpartial j (vpartial k v)) (vpartial i (vpartial k v)) := fun k => hcomm _ _
  funext m
  simp only [Ub, hcomm (vpartial i v) (vpartial j v), hswap, h3]
end NashEmbedding
end
end M_Torus_Perturbation_GuntherIdentitySeq

section M_Torus_Perturbation_Main
open scoped BigOperators ContDiff
open Filter Topology NashEmbedding.Sobolev Matrix
noncomputable
section
namespace NashEmbedding
variable {n N : ℕ}
abbrev FrameIdx (n : ℕ) := Fin n ⊕ {pq : Fin n × Fin n // pq.1 ≤ pq.2}
def frame (u : (Fin n → ℝ) → (Fin N → ℝ)) : FrameIdx n → (Fin n → ℝ) → (Fin N → ℝ)
  | Sum.inl i => pderiv i u
  | Sum.inr pq => pderiv pq.1.1 (pderiv pq.1.2 u)
def IsFree (u : (Fin n → ℝ) → (Fin N → ℝ)) : Prop := IsPointwiseLinIndep (frame u)
lemma frame_smoothPeriodic {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u) :
    ∀ k, SmoothPeriodic (frame u k)
  | Sum.inl i => hu.pderiv i
  | Sum.inr pq => (hu.pderiv pq.1.2).pderiv pq.1.1
def dualB (u : (Fin n → ℝ) → (Fin N → ℝ)) (p q : Fin n) : (Fin n → ℝ) → (Fin N → ℝ) :=
  if hpq : p ≤ q then dualFrame (frame u) (Sum.inr ⟨(p, q), hpq⟩) else 0
def dualA (u : (Fin n → ℝ) → (Fin N → ℝ)) (i : Fin n) : (Fin n → ℝ) → (Fin N → ℝ) :=
  dualFrame (frame u) (Sum.inl i)
def bLevel (n : ℕ) : ℕ := n / 2 + 4
lemma bLevel_gt (n : ℕ) : 1 + (n : ℝ) / 2 < (bLevel n : ℝ) - 2 := by
  unfold bLevel
  have h : ((n / 2 : ℕ) : ℝ) ≥ (n : ℝ) / 2 - 1 / 2 := by
    have := Nat.div_add_mod n 2
    have hmod : (n % 2 : ℕ) ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num))
    have h1 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = n := by exact_mod_cast this
    have h2 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
    linarith
  push_cast
  linarith
seal bLevel
def hSize (n : ℕ) (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x i j : ℝ) : ℂ)))
def bData (n : ℕ) (u₀ : (Fin n → ℝ) → (Fin N → ℝ))
    (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : GuntherData n N where
  a i := vcoeff n (dualA u₀ i)
  b p q := vcoeff n (dualB u₀ p q)
  h p q := stdFourierCoeff n (fun x => ((h x p q : ℝ) : ℂ))
structure GuntherData.Real (d : GuntherData n N) : Prop where
  a_real : ∀ i, VReal (d.a i)
  b_real : ∀ p q, VReal (d.b p q)
  h_real : ∀ p q, conjReflect (d.h p q) = d.h p q
lemma dualA_smoothPeriodic {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u)
    (hfree : IsFree u) (i : Fin n) : SmoothPeriodic (dualA u i) :=
  dualFrame_smoothPeriodic hfree (frame_smoothPeriodic hu) _
lemma dualB_smoothPeriodic {u : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u)
    (hfree : IsFree u) (p q : Fin n) : SmoothPeriodic (dualB u p q) := by
  unfold dualB
  split_ifs with hpq
  · exact dualFrame_smoothPeriodic hfree (frame_smoothPeriodic hu) _
  · exact ⟨contDiff_const, fun _ _ => rfl⟩
lemma bData_smooth (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) {h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hh : SmoothPeriodic h) :
    (bData n u₀ h).Smooth where
  a_mem i k := (vcoeff_vrapid hn (dualA_smoothPeriodic hu hfree i)).vmem k
  b_mem p q k := (vcoeff_vrapid hn (dualB_smoothPeriodic hu hfree p q)).vmem k
  h_mem p q k := by
    have hs : ContDiff ℝ ∞ (fun x => ((h x p q : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp (contDiff_pi.mp hh.smooth p) q)
    have hp : IsPeriodic2Pi (fun x => ((h x p q : ℝ) : ℂ)) := fun x k => by
      simp [hh.periodic x k]
    exact isRapidDecay_stdFourierCoeff hn hs hp k
lemma bData_real {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} {h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  (hh : SmoothPeriodic h) :
    (bData n u₀ h).Real where
  a_real i := vcoeff_vreal
  b_real p q := vcoeff_vreal
  h_real p q := by
    have hc : Continuous (fun x => ((h x p q : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_apply q).comp ((continuous_apply p).comp hh.smooth.continuous))
    exact conjReflect_stdFourierCoeff_of_real (fun x => by simp)
lemma vecNormSq_smulSeq_le (hn : 0 < n) {s : ℝ} (hs : (n : ℝ) < 2 * s) {f : Seq n}
    (hf : MemSobolev n s f) {a : VecSeq n N} (ha : VMem n N s a) :
    vecNormSq n N s (smulSeq f a) ≤ mt2Const n s * sobolevNormSq n s f * vecNormSq n N s a := by
  unfold vecNormSq smulSeq
  calc ∑ α, sobolevNormSq n s (seqConv f (a α))
      ≤ ∑ α, mt2Const n s * sobolevNormSq n s f * sobolevNormSq n s (a α) :=
        Finset.sum_le_sum fun α _ => (second_multiplication_theorem_seq hn hs hf (ha α)).2
    _ = mt2Const n s * sobolevNormSq n s f * ∑ α, sobolevNormSq n s (a α) := by
        rw [Finset.mul_sum]
lemma vmem_smulSeq (hn : 0 < n) {s : ℝ} (hs : (n : ℝ) < 2 * s) {f : Seq n}
    (hf : MemSobolev n s f) {a : VecSeq n N} (ha : VMem n N s a) : VMem n N s (smulSeq f a) :=
  fun α => (second_multiplication_theorem_seq hn hs hf (ha α)).1
lemma mt2Const_nonneg (n : ℕ) (s : ℝ) : 0 ≤ mt2Const n s := by
  unfold mt2Const sobolevEmbedConstSq
  exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (tsum_nonneg fun _ =>
      weight_nonneg _ _)
def cConst (n N : ℕ) (u₀ : (Fin n → ℝ) → (Fin N → ℝ)) : ℝ :=
  (pairs n).card * (mt2Const n (bLevel n) / 4)
    * ∑ pq ∈ pairs n, vecNormSq n N (bLevel n) (vcoeff n (dualB u₀ pq.1 pq.2))
lemma cConst_nonneg (u₀ : (Fin n → ℝ) → (Fin N → ℝ)) : 0 ≤ cConst n N u₀ := by
  unfold cConst
  have h1 : 0 ≤ mt2Const n (bLevel n) := mt2Const_nonneg n _
  have h2 : 0 ≤ ∑ pq ∈ pairs n, vecNormSq n N (bLevel n) (vcoeff n (dualB u₀ pq.1 pq.2)) :=
    Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _ _
  positivity
lemma gC_bound (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) {h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hh : SmoothPeriodic h) :
    vecNormSq n N (bLevel n) (gC (bData n u₀ h)) ≤ cConst n N u₀ * hSize n h := by
  have hr : (n : ℝ) < 2 * ((bLevel n : ℕ) : ℝ) := by have := bLevel_gt n; linarith
  have hds := bData_smooth hn hu hfree hh
  have hK := mt2Const_nonneg n (bLevel n)
  have hterm : ∀ pq ∈ pairs n,
      vecNormSq n N (bLevel n) (smulSeq (fun m => (1 / 2 : ℂ) * (bData n u₀ h).h pq.1 pq.2 m)
        ((bData n u₀ h).b pq.1 pq.2))
      ≤ (mt2Const n (bLevel n) / 4) * hSize n h * vecNormSq n N (bLevel n) ((bData n u₀ h).b
          pq.1 pq.2) := by
    intro pq _
    have hf : MemSobolev n (bLevel n) (fun m => (1 / 2 : ℂ) * (bData n u₀ h).h pq.1 pq.2 m) :=
      (hds.h_mem pq.1 pq.2 (bLevel n)).smul _
    have h1 := vecNormSq_smulSeq_le hn hr hf (hds.b_mem pq.1 pq.2 (bLevel n))
    rw [sobolevNormSq_smul] at h1
    have hh2 : (bData n u₀ h).h pq.1 pq.2 = stdFourierCoeff n (fun x => ((h x pq.1 pq.2 : ℝ) :
        ℂ)) := rfl
    rw [hh2] at h1
    have h2 : sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x pq.1 pq.2 : ℝ) :
        ℂ))) ≤ hSize n h := by
      unfold hSize
      obtain ⟨p, q⟩ := pq
      calc sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x p q : ℝ) : ℂ)))
          ≤ ∑ j, sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x p j : ℝ) : ℂ))) :=
            Finset.single_le_sum
              (f := fun j => sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x p j :
                  ℝ) : ℂ))))
              (fun j _ => sobolevNormSq_nonneg _ _) (Finset.mem_univ q)
        _ ≤ ∑ i, ∑ j, sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x i j : ℝ) :
            ℂ))) :=
            Finset.single_le_sum
              (f := fun i => ∑ j, sobolevNormSq n (bLevel n) (stdFourierCoeff n (fun x => ((h x
                  i j : ℝ) : ℂ))))
              (fun i _ => Finset.sum_nonneg fun j _ => sobolevNormSq_nonneg _ _) (Finset.mem_univ p)
    have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    rw [hnorm] at h1
    have hb0 := vecNormSq_nonneg ((bLevel n : ℕ) : ℝ) ((bData n u₀ h).b pq.1 pq.2)
    have h3 : mt2Const n (bLevel n) * (1 / 4 * sobolevNormSq n (bLevel n)
          (stdFourierCoeff n (fun x => ((h x pq.1 pq.2 : ℝ) : ℂ))))
        ≤ mt2Const n (bLevel n) / 4 * hSize n h := by nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h3 hb0)
  have hmem : ∀ pq ∈ pairs n, VMem n N (bLevel n)
      (smulSeq (fun m => (1 / 2 : ℂ) * (bData n u₀ h).h pq.1 pq.2 m) ((bData n u₀ h).b pq.1
          pq.2)) :=
    fun pq _ => vmem_smulSeq hn hr ((hds.h_mem pq.1 pq.2 (bLevel n)).smul _) (hds.b_mem pq.1
        pq.2 (bLevel n))
  unfold gC
  rw [vecNormSq_neg]
  calc vecNormSq n N (bLevel n) (∑ pq ∈ pairs n, smulSeq (fun m => (1 / 2 : ℂ) * (bData n u₀
      h).h pq.1 pq.2 m)
          ((bData n u₀ h).b pq.1 pq.2))
      ≤ (pairs n).card * ∑ pq ∈ pairs n, vecNormSq n N (bLevel n)
          (smulSeq (fun m => (1 / 2 : ℂ) * (bData n u₀ h).h pq.1 pq.2 m) ((bData n u₀ h).b pq.1
              pq.2)) :=
        vecNormSq_finset_sum_le _ hmem
    _ ≤ (pairs n).card * ∑ pq ∈ pairs n,
          (mt2Const n (bLevel n) / 4) * hSize n h * vecNormSq n N (bLevel n) ((bData n u₀ h).b
              pq.1 pq.2) := by
        gcongr with pq hpq
        exact hterm pq hpq
    _ = cConst n N u₀ * hSize n h := by
        unfold cConst
        simp only [bData]
        rw [← Finset.mul_sum]
        ring
lemma vrapid_vpartial {v : VecSeq n N} (hv : VRapid n N v) (i : Fin n) :
    VRapid n N (vpartial i v) := fun α => (hv α).partialCoeff i
lemma vrapid_vlap {v : VecSeq n N} (hv : VRapid n N v) : VRapid n N (vlap v) :=
  fun α => ((hv α).laplacianCoeff).neg
lemma isRapidDecay_dotConv (hn : 0 < n) {v w : VecSeq n N} (hv : VRapid n N v)
    (hw : VRapid n N w) : IsRapidDecay n (dotConv v w) :=
  IsRapidDecay.finset_sum Finset.univ (fun α _ => IsRapidDecay.seqConv hn (hv α) (hw α))
lemma isRapidDecay_Fb (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (i : Fin n) :
    IsRapidDecay n (Fb i v v) :=
  (isRapidDecay_dotConv hn (vrapid_vlap hv) (vrapid_vpartial hv i)).resolventCoeff.neg
lemma isRapidDecay_Ub (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (i j : Fin n) :
    IsRapidDecay n (Ub i j v v) := by
  have h1 : IsRapidDecay n (resolventCoeff (dotConv (vpartial i v) (vpartial j v))) :=
    (isRapidDecay_dotConv hn (vrapid_vpartial hv i) (vrapid_vpartial hv j)).resolventCoeff
  have h2 : IsRapidDecay n (fun m => (2 : ℂ) *
      resolventCoeff (dotConv (vlap v) (vpartial i (vpartial j v))) m) :=
    ((isRapidDecay_dotConv hn (vrapid_vlap hv)
      (vrapid_vpartial (vrapid_vpartial hv j) i)).resolventCoeff).const_mul 2
  have h3 : IsRapidDecay n (fun m => (2 : ℂ) * ∑ k, resolventCoeff
      (dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v))) m) :=
    (IsRapidDecay.finset_sum Finset.univ (fun k _ =>
      (isRapidDecay_dotConv hn (vrapid_vpartial (vrapid_vpartial hv k) i)
        (vrapid_vpartial (vrapid_vpartial hv k) j)).resolventCoeff)).const_mul 2
  exact (h1.add h2).sub h3
lemma conjReflect_neg' (a : Seq n) :
    conjReflect (fun m => -a m) = fun m => -conjReflect a m := by
  funext m; simp [conjReflect]
lemma conjReflect_const_mul_of_real {c : ℂ} (hc : (starRingEnd ℂ) c = c) {a : Seq n}
    (ha : conjReflect a = a) : conjReflect (fun m => c * a m) = fun m => c * a m := by
  funext m
  have h := congrFun ha m
  simp only [conjReflect, map_mul] at *
  rw [hc, h]
lemma conjReflect_seqConv_of_fixed {a b : Seq n} (ha : conjReflect a = a)
    (hb : conjReflect b = b) : conjReflect (seqConv a b) = seqConv a b := by
  rw [conjReflect_seqConv, ha, hb]
lemma vreal_vpartial {v : VecSeq n N} (hv : VReal v) (i : Fin n) :
    VReal (vpartial i v) := fun α => by
  change conjReflect (partialCoeff i (v α)) = partialCoeff i (v α)
  rw [conjReflect_partialCoeff, hv α]
lemma vreal_vlap {v : VecSeq n N} (hv : VReal v) : VReal (vlap v) := fun α => by
  change conjReflect (fun m => -(laplacianCoeff (v α) m)) = _
  rw [conjReflect_neg', conjReflect_laplacianCoeff, hv α]
  rfl
lemma conjReflect_dotConv {v w : VecSeq n N} (hv : VReal v) (hw : VReal w) :
    conjReflect (dotConv v w) = dotConv v w := by
  change conjReflect (fun m => ∑ α, seqConv (v α) (w α) m) = _
  rw [conjReflect_finset_sum]
  funext m
  change ∑ α, conjReflect (seqConv (v α) (w α)) m = ∑ α, seqConv (v α) (w α) m
  exact Finset.sum_congr rfl fun α _ =>
    congrFun (conjReflect_seqConv_of_fixed (hv α) (hw α)) m
lemma conjReflect_resolvent_dotConv {v w : VecSeq n N} (hv : VReal v) (hw : VReal w) :
    conjReflect (resolventCoeff (dotConv v w)) = resolventCoeff (dotConv v w) := by
  rw [conjReflect_resolventCoeff, conjReflect_dotConv hv hw]
lemma conjReflect_Fb {v : VecSeq n N} (hv : VReal v) (i : Fin n) :
    conjReflect (Fb i v v) = Fb i v v := by
  change conjReflect (fun m => -(resolventCoeff (dotConv (vlap v) (vpartial i v)) m)) = _
  rw [conjReflect_neg', conjReflect_resolvent_dotConv (vreal_vlap hv) (vreal_vpartial hv i)]
  rfl
lemma conjReflect_Ub {v : VecSeq n N} (hv : VReal v) (i j : Fin n) :
    conjReflect (Ub i j v v) = Ub i j v v := by
  have hc2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have h1 := conjReflect_resolvent_dotConv (vreal_vpartial hv i) (vreal_vpartial hv j)
  have h2 := conjReflect_const_mul_of_real hc2
    (conjReflect_resolvent_dotConv (vreal_vlap hv) (vreal_vpartial (vreal_vpartial hv j) i))
  have h3 : conjReflect (fun m => ∑ k, resolventCoeff
      (dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v))) m)
      = fun m => ∑ k, resolventCoeff
      (dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v))) m := by
    rw [conjReflect_finset_sum]
    funext m
    exact Finset.sum_congr rfl fun k _ => congrFun
      (conjReflect_resolvent_dotConv (vreal_vpartial (vreal_vpartial hv k) i)
        (vreal_vpartial (vreal_vpartial hv k) j)) m
  have h4 := conjReflect_const_mul_of_real hc2 h3
  change conjReflect (fun m => (resolventCoeff (dotConv (vpartial i v) (vpartial j v)) m
      + (2 : ℂ) * resolventCoeff (dotConv (vlap v) (vpartial i (vpartial j v))) m)
      - (2 : ℂ) * ∑ k, resolventCoeff
          (dotConv (vpartial i (vpartial k v)) (vpartial j (vpartial k v))) m) = _
  rw [conjReflect_sub, conjReflect_add, h1, h2, h4]
  rfl
lemma vreal_zero : VReal (0 : VecSeq n N) := fun _ => by funext m; simp [conjReflect]
lemma vreal_gT {d : GuntherData n N} (hd : d.Real) {v : VecSeq n N} (hv : VReal v) :
    VReal (gC d + gB d v v) := by
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  intro α
  have hform : (gC d + gB d v v) α = fun m =>
      -(∑ pq ∈ pairs n, seqConv (fun m => (1 / 2 : ℂ) * d.h pq.1 pq.2 m) (d.b pq.1 pq.2 α) m)
      + (-(∑ i, seqConv (Fb i v v) (d.a i α) m)
         + ∑ pq ∈ pairs n,
            seqConv (fun m => (1 / 2 : ℂ) * Ub pq.1 pq.2 v v m) (d.b pq.1 pq.2 α) m) := by
    funext m
    simp [gC, gB, smulSeq, Finset.sum_apply]
  have hs1 : conjReflect (fun m =>
      ∑ pq ∈ pairs n, seqConv (fun m => (1 / 2 : ℂ) * d.h pq.1 pq.2 m) (d.b pq.1 pq.2 α) m)
      = fun m => ∑ pq ∈ pairs n,
        seqConv (fun m => (1 / 2 : ℂ) * d.h pq.1 pq.2 m) (d.b pq.1 pq.2 α) m := by
    rw [conjReflect_finset_sum]
    funext m
    exact Finset.sum_congr rfl fun pq _ => congrFun (conjReflect_seqConv_of_fixed
      (conjReflect_const_mul_of_real hhalf (hd.h_real pq.1 pq.2)) (hd.b_real pq.1 pq.2 α)) m
  have hs2 : conjReflect (fun m => ∑ i, seqConv (Fb i v v) (d.a i α) m)
      = fun m => ∑ i, seqConv (Fb i v v) (d.a i α) m := by
    rw [conjReflect_finset_sum]
    funext m
    exact Finset.sum_congr rfl fun i _ => congrFun
      (conjReflect_seqConv_of_fixed (conjReflect_Fb hv i) (hd.a_real i α)) m
  have hs3 : conjReflect (fun m =>
      ∑ pq ∈ pairs n, seqConv (fun m => (1 / 2 : ℂ) * Ub pq.1 pq.2 v v m) (d.b pq.1 pq.2 α) m)
      = fun m => ∑ pq ∈ pairs n,
        seqConv (fun m => (1 / 2 : ℂ) * Ub pq.1 pq.2 v v m) (d.b pq.1 pq.2 α) m := by
    rw [conjReflect_finset_sum]
    funext m
    exact Finset.sum_congr rfl fun pq _ => congrFun (conjReflect_seqConv_of_fixed
      (conjReflect_const_mul_of_real hhalf (conjReflect_Ub hv pq.1 pq.2))
      (hd.b_real pq.1 pq.2 α)) m
  rw [hform, conjReflect_add, conjReflect_neg', hs1, conjReflect_add, conjReflect_neg', hs2, hs3]
lemma vreal_of_tendsto {u : ℕ → VecSeq n N} {a : VecSeq n N} (hu : ∀ p, VReal (u p))
    (hlim : ∀ α m, Tendsto (fun p => u p α m) atTop (𝓝 (a α m))) : VReal a := by
  intro α
  funext m
  have h1 : Tendsto (fun p => conjReflect (u p α) m) atTop (𝓝 (conjReflect (a α) m)) := by
    unfold conjReflect
    exact (Complex.continuous_conj.tendsto _).comp (hlim α (-m))
  have h2 : (fun p => conjReflect (u p α) m) = fun p => u p α m := by
    funext p; rw [hu p α]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (hlim α m)
def ssynth (n : ℕ) (f : Seq n) : (Fin n → ℝ) → ℝ := fun x => (fourierSynthesis n f x).re
lemma ssynth_smoothPeriodic (hn : 0 < n) {f : Seq n} (hf : IsRapidDecay n f) :
    SmoothPeriodic (ssynth n f) := by
  constructor
  · have h := Complex.reCLM.contDiff.comp (fourierSynthesis_contDiff hn hf)
    unfold ssynth
    exact h
  · intro x k
    unfold ssynth
    rw [fourierSynthesis_isPeriodic2Pi x k]
lemma stdFourierCoeff_ssynth (hn : 0 < n) {f : Seq n} (hf : IsRapidDecay n f)
    (hfix : conjReflect f = f) :
    stdFourierCoeff n (fun x => ((ssynth n f x : ℝ) : ℂ)) = f := by
  have h : (fun x => ((ssynth n f x : ℝ) : ℂ)) = fourierSynthesis n f := by
    funext x
    exact Complex.ext (by simp [ssynth]) (by simp [ssynth, fourierSynthesis_im_eq_zero hfix x])
  rw [h]
  funext m
  exact stdFourierCoeff_fourierSynthesis_of_rapidDecay hn hf m
lemma continuous_ofReal_of_contDiff {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun y => ((f y : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
lemma isPeriodic2Pi_const_mul {f : (Fin n → ℝ) → ℂ} (hf : IsPeriodic2Pi f) (c : ℂ) :
    IsPeriodic2Pi (fun x => c * f x) := fun x k => by
  change c * f (x + periodicShift n k) = c * f x
  rw [hf x k]
def Ftil (n : ℕ) (v : VecSeq n N) (i : Fin n) : (Fin n → ℝ) → ℝ := ssynth n (Fb i v v)
def Util (n : ℕ) (v : VecSeq n N) (i j : Fin n) : (Fin n → ℝ) → ℝ := ssynth n (Ub i j v v)
def Wfun (n : ℕ) (u₀ : (Fin n → ℝ) → (Fin N → ℝ)) (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v : VecSeq n N) : (Fin n → ℝ) → (Fin N → ℝ) :=
  fun x => -(∑ i, Ftil n v i x • dualA u₀ i x)
    + ∑ pq ∈ pairs n, ((1 / 2 : ℝ) * (Util n v pq.1 pq.2 x - h x pq.1 pq.2)) • dualB u₀ pq.1 pq.2 x
lemma Ftil_smoothPeriodic (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v)
    (i : Fin n) : SmoothPeriodic (Ftil n v i) :=
  ssynth_smoothPeriodic hn (isRapidDecay_Fb hn hv i)
lemma Util_smoothPeriodic (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v)
    (i j : Fin n) : SmoothPeriodic (Util n v i j) :=
  ssynth_smoothPeriodic hn (isRapidDecay_Ub hn hv i j)
lemma coeff_Ftil (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (hr : VReal v)
    (i : Fin n) : stdFourierCoeff n (fun x => ((Ftil n v i x : ℝ) : ℂ)) = Fb i v v :=
  stdFourierCoeff_ssynth hn (isRapidDecay_Fb hn hv i) (conjReflect_Fb hr i)
lemma coeff_Util (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v) (hr : VReal v)
    (i j : Fin n) : stdFourierCoeff n (fun x => ((Util n v i j x : ℝ) : ℂ)) = Ub i j v v :=
  stdFourierCoeff_ssynth hn (isRapidDecay_Ub hn hv i j) (conjReflect_Ub hr i j)
lemma Util_symm {v : VecSeq n N} (i j : Fin n) :
    Util n v i j = Util n v j i := by
  unfold Util; rw [Ub_symm i j]
theorem vcoeff_Wfun (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) {h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hh : SmoothPeriodic h)
    {v : VecSeq n N} (hv : VRapid n N v) (hr : VReal v) :
    vcoeff n (Wfun n u₀ h v) = gC (bData n u₀ h) + gB (bData n u₀ h) v v := by
  have hF : ∀ i, SmoothPeriodic (Ftil n v i) := fun i => Ftil_smoothPeriodic hn hv i
  have hU : ∀ p q, SmoothPeriodic (Util n v p q) := fun p q => Util_smoothPeriodic hn hv p q
  have hA : ∀ i, SmoothPeriodic (dualA u₀ i) := fun i => dualA_smoothPeriodic hu hfree i
  have hB : ∀ p q, SmoothPeriodic (dualB u₀ p q) := fun p q => dualB_smoothPeriodic hu hfree p q
  have hhs : ∀ p q : Fin n, SmoothPeriodic (fun x => h x p q) := fun p q =>
    ⟨contDiff_pi.mp (contDiff_pi.mp hh.smooth p) q, fun x k => by rw [hh.periodic x k]⟩
  funext α
  have cFt : ∀ i, ContDiff ℝ ∞ (fun x => ((Ftil n v i x : ℝ) : ℂ))
      ∧ IsPeriodic2Pi (fun x => ((Ftil n v i x : ℝ) : ℂ)) :=
    fun i => smoothPeriodic_ofReal_scalar (hF i)
  have cUt : ∀ p q, ContDiff ℝ ∞ (fun x => ((Util n v p q x : ℝ) : ℂ))
      ∧ IsPeriodic2Pi (fun x => ((Util n v p q x : ℝ) : ℂ)) :=
    fun p q => smoothPeriodic_ofReal_scalar (hU p q)
  have cAv : ∀ i, ContDiff ℝ ∞ (fun x => ((dualA u₀ i x α : ℝ) : ℂ))
      ∧ IsPeriodic2Pi (fun x => ((dualA u₀ i x α : ℝ) : ℂ)) :=
    fun i => smoothPeriodic_ofReal_comp (hA i) α
  have cBv : ∀ p q, ContDiff ℝ ∞ (fun x => ((dualB u₀ p q x α : ℝ) : ℂ))
      ∧ IsPeriodic2Pi (fun x => ((dualB u₀ p q x α : ℝ) : ℂ)) :=
    fun p q => smoothPeriodic_ofReal_comp (hB p q) α
  have cHv : ∀ p q : Fin n, ContDiff ℝ ∞ (fun x => ((h x p q : ℝ) : ℂ))
      ∧ IsPeriodic2Pi (fun x => ((h x p q : ℝ) : ℂ)) :=
    fun p q => smoothPeriodic_ofReal_scalar (hhs p q)
  have cA : ∀ i, stdFourierCoeff n
      (fun x => ((Ftil n v i x : ℝ) : ℂ) * ((dualA u₀ i x α : ℝ) : ℂ))
      = seqConv (Fb i v v) ((bData n u₀ h).a i α) := by
    intro i
    rw [stdFourierCoeff_mul hn (cFt i).1 (cFt i).2 (cAv i).1 (cAv i).2, coeff_Ftil hn hv hr i]
    rfl
  have cU2 : ∀ pq : Fin n × Fin n, stdFourierCoeff n
      (fun x => ((1 / 2 : ℂ) * ((Util n v pq.1 pq.2 x : ℝ) : ℂ))
        * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ))
      = seqConv (fun m => (1 / 2 : ℂ) * Ub pq.1 pq.2 v v m) ((bData n u₀ h).b pq.1 pq.2 α) := by
    intro pq
    rw [stdFourierCoeff_mul hn (contDiff_const.mul (cUt pq.1 pq.2).1)
        (isPeriodic2Pi_const_mul (cUt pq.1 pq.2).2 _) (cBv pq.1 pq.2).1 (cBv pq.1 pq.2).2,
      stdFourierCoeff_const_mul, coeff_Util hn hv hr pq.1 pq.2]
    rfl
  have cH2 : ∀ pq : Fin n × Fin n, stdFourierCoeff n
      (fun x => ((1 / 2 : ℂ) * ((h x pq.1 pq.2 : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ))
      = seqConv (fun m => (1 / 2 : ℂ) * (bData n u₀ h).h pq.1 pq.2 m)
          ((bData n u₀ h).b pq.1 pq.2 α) := by
    intro pq
    rw [stdFourierCoeff_mul hn (contDiff_const.mul (cHv pq.1 pq.2).1)
        (isPeriodic2Pi_const_mul (cHv pq.1 pq.2).2 _) (cBv pq.1 pq.2).1 (cBv pq.1 pq.2).2,
      stdFourierCoeff_const_mul]
    rfl
  have hfun : (fun x => ((Wfun n u₀ h v x α : ℝ) : ℂ))
      = fun x => -(∑ i, ((Ftil n v i x : ℝ) : ℂ) * ((dualA u₀ i x α : ℝ) : ℂ))
        + ∑ pq ∈ pairs n, (((1 / 2 : ℂ) * ((Util n v pq.1 pq.2 x : ℝ) : ℂ))
              * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)
            - ((1 / 2 : ℂ) * ((h x pq.1 pq.2 : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)) := by
    funext x
    simp only [Wfun, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun pq _ => by ring
  have ctA : ∀ i, Continuous (fun x => ((Ftil n v i x : ℝ) : ℂ) * ((dualA u₀ i x α : ℝ) : ℂ)) :=
    fun i => ((cFt i).1.continuous).mul ((cAv i).1.continuous)
  have ctU : ∀ pq : Fin n × Fin n, Continuous (fun x =>
      ((1 / 2 : ℂ) * ((Util n v pq.1 pq.2 x : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)) :=
    fun pq => (continuous_const.mul (cUt pq.1 pq.2).1.continuous).mul (cBv pq.1 pq.2).1.continuous
  have ctH : ∀ pq : Fin n × Fin n, Continuous (fun x =>
      ((1 / 2 : ℂ) * ((h x pq.1 pq.2 : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)) :=
    fun pq => (continuous_const.mul (cHv pq.1 pq.2).1.continuous).mul (cBv pq.1 pq.2).1.continuous
  have ctN : Continuous
      (fun x => -∑ i, ((Ftil n v i x : ℝ) : ℂ) * ((dualA u₀ i x α : ℝ) : ℂ)) :=
    (continuous_finsetSum _ fun i _ => ctA i).neg
  have ctS2 : Continuous (fun x => ∑ pq ∈ pairs n,
      (((1 / 2 : ℂ) * ((Util n v pq.1 pq.2 x : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)
        - ((1 / 2 : ℂ) * ((h x pq.1 pq.2 : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ))) :=
    continuous_finsetSum _ fun pq _ => (ctU pq).sub (ctH pq)
  change stdFourierCoeff n (fun x => ((Wfun n u₀ h v x α : ℝ) : ℂ)) = _
  rw [hfun, stdFourierCoeff_add ctN ctS2, stdFourierCoeff_neg,
    stdFourierCoeff_finset_sum' _ (fun i _ => ctA i),
    stdFourierCoeff_finset_sum' (f := fun pq x =>
      ((1 / 2 : ℂ) * ((Util n v pq.1 pq.2 x : ℝ) : ℂ)) *
          ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ) -
        ((1 / 2 : ℂ) * ((h x pq.1 pq.2 : ℝ) : ℂ)) *
          ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)) (pairs n)
      (fun pq _ => by exact (ctU pq).sub (ctH pq))]
  funext m
  simp only [gC, gB, smulSeq, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => congrFun (cA i) m)]
  rw [Finset.sum_congr rfl (fun pq (_ : pq ∈ pairs n) => by
    rw [stdFourierCoeff_sub (ctU pq) (ctH pq)]
    change stdFourierCoeff n _ m - stdFourierCoeff n _ m = _
    rw [cU2 pq, cH2 pq] :
    ∀ pq ∈ pairs n, stdFourierCoeff n (fun x =>
      ((1 / 2 : ℂ) * ((Util n v pq.1 pq.2 x : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)
        - ((1 / 2 : ℂ) * ((h x pq.1 pq.2 : ℝ) : ℂ)) * ((dualB u₀ pq.1 pq.2 x α : ℝ) : ℂ)) m
      = seqConv (fun m => (1 / 2 : ℂ) * Ub pq.1 pq.2 v v m) ((bData n u₀ h).b pq.1 pq.2 α) m
        - seqConv (fun m => (1 / 2 : ℂ) * (bData n u₀ h).h pq.1 pq.2 m)
            ((bData n u₀ h).b pq.1 pq.2 α) m)]
  rw [Finset.sum_sub_distrib]
  ring
lemma Wfun_smoothPeriodic (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) {h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hh : SmoothPeriodic h)
    {v : VecSeq n N} (hv : VRapid n N v) :
    SmoothPeriodic (Wfun n u₀ h v) := by
  have hF : ∀ i, SmoothPeriodic (Ftil n v i) := fun i => Ftil_smoothPeriodic hn hv i
  have hU : ∀ p q, SmoothPeriodic (Util n v p q) := fun p q => Util_smoothPeriodic hn hv p q
  have hA : ∀ i, SmoothPeriodic (dualA u₀ i) := fun i => dualA_smoothPeriodic hu hfree i
  have hB : ∀ p q, SmoothPeriodic (dualB u₀ p q) := fun p q => dualB_smoothPeriodic hu hfree p q
  have hhc : ∀ p q : Fin n, ContDiff ℝ ∞ (fun x => h x p q) := fun p q =>
    contDiff_pi.mp (contDiff_pi.mp hh.smooth p) q
  constructor
  · unfold Wfun
    refine ContDiff.add (ContDiff.neg (ContDiff.sum fun i _ => ?_)) (ContDiff.sum fun pq _ => ?_)
    · exact ContDiff.smul (f := fun x => Ftil n v i x) (g := fun x => dualA u₀ i x)
        (hF i).smooth (hA i).smooth
    · exact ContDiff.smul (f := fun x => (1 / 2 : ℝ) * (Util n v pq.1 pq.2 x - h x pq.1 pq.2))
        (g := fun x => dualB u₀ pq.1 pq.2 x)
        (contDiff_const.mul ((hU pq.1 pq.2).smooth.sub (hhc pq.1 pq.2))) (hB pq.1 pq.2).smooth
  · intro x k
    unfold Wfun
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [(hF i).periodic x k, (hA i).periodic x k]
    · exact Finset.sum_congr rfl fun pq _ => by
        rw [(hU pq.1 pq.2).periodic x k, (hB pq.1 pq.2).periodic x k, hh.periodic x k]
theorem pderiv_dot_pderiv_vsynth (hn : 0 < n) {v : VecSeq n N} (hv : VRapid n N v)
    (hr : VReal v) (i j : Fin n) (x : Fin n → ℝ) :
    pderiv i (vsynth n v) x ⬝ᵥ pderiv j (vsynth n v) x
      = pderiv i (Ftil n v j) x + pderiv j (Ftil n v i) x + Util n v i j x := by
  have hFi := Ftil_smoothPeriodic hn hv i
  have hFj := Ftil_smoothPeriodic hn hv j
  have hUij := Util_smoothPeriodic hn hv i j
  have hVsp : SmoothPeriodic (vsynth n v) := vsynth_smoothPeriodic hn hv
  have hL : SmoothPeriodic (fun y => pderiv i (vsynth n v) y ⬝ᵥ pderiv j (vsynth n v) y) :=
    (hVsp.pderiv i).dotProduct (hVsp.pderiv j)
  have hR : SmoothPeriodic
      (fun y => pderiv i (Ftil n v j) y + pderiv j (Ftil n v i) y + Util n v i j y) := by
    constructor
    · exact ((pderiv_contDiff hFj.smooth i).add (pderiv_contDiff hFi.smooth j)).add hUij.smooth
    · intro y k
      change pderiv i (Ftil n v j) (y + periodicShift n k)
          + pderiv j (Ftil n v i) (y + periodicShift n k) + Util n v i j (y + periodicShift n k)
        = pderiv i (Ftil n v j) y + pderiv j (Ftil n v i) y + Util n v i j y
      rw [(hFj.pderiv i).periodic y k, (hFi.pderiv j).periodic y k, hUij.periodic y k]
  have hLc := smoothPeriodic_ofReal_scalar hL
  have hRc := smoothPeriodic_ofReal_scalar hR
  have hc1 : Continuous (fun y => ((pderiv i (Ftil n v j) y : ℝ) : ℂ)) :=
    continuous_ofReal_of_contDiff (pderiv_contDiff hFj.smooth i)
  have hc2 : Continuous (fun y => ((pderiv j (Ftil n v i) y : ℝ) : ℂ)) :=
    continuous_ofReal_of_contDiff (pderiv_contDiff hFi.smooth j)
  have hc3 : Continuous (fun y => ((Util n v i j y : ℝ) : ℂ)) :=
    continuous_ofReal_of_contDiff hUij.smooth
  have hc12 : Continuous (fun y => ((pderiv i (Ftil n v j) y : ℝ) : ℂ)
      + ((pderiv j (Ftil n v i) y : ℝ) : ℂ)) := hc1.add hc2
  have hadd1 := stdFourierCoeff_add hc12 hc3
  have hadd2 := stdFourierCoeff_add hc1 hc2
  have hcoeff : stdFourierCoeff n
        (fun y => ((pderiv i (vsynth n v) y ⬝ᵥ pderiv j (vsynth n v) y : ℝ) : ℂ))
      = stdFourierCoeff n
        (fun y => ((pderiv i (Ftil n v j) y + pderiv j (Ftil n v i) y
          + Util n v i j y : ℝ) : ℂ)) := by
    rw [stdFourierCoeff_dotProduct hn (hVsp.pderiv i) (hVsp.pderiv j),
      vcoeff_pderiv hn hVsp i, vcoeff_pderiv hn hVsp j, vcoeff_vsynth hn hv hr,
      dotConv_eq_Fb_Ub hn hv hr i j]
    have hcast : (fun y => ((pderiv i (Ftil n v j) y + pderiv j (Ftil n v i) y
          + Util n v i j y : ℝ) : ℂ))
        = fun y => (((pderiv i (Ftil n v j) y : ℝ) : ℂ) + ((pderiv j (Ftil n v i) y : ℝ) : ℂ))
            + ((Util n v i j y : ℝ) : ℂ) := by
      funext y; push_cast; ring
    rw [hcast, hadd1, hadd2,
      stdFourierCoeff_pderiv_ofReal hn hFj i, stdFourierCoeff_pderiv_ofReal hn hFi j,
      coeff_Ftil hn hv hr i, coeff_Ftil hn hv hr j, coeff_Util hn hv hr i j]
  have hx := congrFun (eq_of_stdFourierCoeff_eq hn hLc.1 hLc.2 hRc.1 hRc.2 hcoeff) x
  exact_mod_cast hx
lemma Wfun_dot_pderiv {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hfree : IsFree u₀)
    (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (v : VecSeq n N) (i : Fin n) (x : Fin n → ℝ) :
    Wfun n u₀ h v x ⬝ᵥ pderiv i u₀ x = -Ftil n v i x := by
  have hd := dualFrame_dotProduct hfree
  have hA : ∀ k, dualA u₀ k x ⬝ᵥ pderiv i u₀ x = if k = i then 1 else 0 := fun k => by
    have := hd (Sum.inl k) (Sum.inl i) x
    simpa [dualA, frame] using this
  have hB : ∀ pq ∈ pairs n, dualB u₀ pq.1 pq.2 x ⬝ᵥ pderiv i u₀ x = 0 := fun pq hpq => by
    have hle : pq.1 ≤ pq.2 := (Finset.mem_filter.mp hpq).2
    have := hd (Sum.inr ⟨pq, hle⟩) (Sum.inl i) x
    simp only [frame, reduceCtorEq, ite_false] at this
    simp [dualB, hle, this]
  unfold Wfun
  rw [add_dotProduct, neg_dotProduct, sum_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, hA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_zero (fun pq hpq => by rw [hB pq hpq, mul_zero]), add_zero]
lemma Wfun_dot_pderiv_pderiv {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hfree : IsFree u₀)
    (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (v : VecSeq n N) {p q : Fin n} (hpq : p ≤ q)
    (x : Fin n → ℝ) :
    Wfun n u₀ h v x ⬝ᵥ pderiv p (pderiv q u₀) x = (1 / 2 : ℝ) * (Util n v p q x - h x p q) := by
  have hd := dualFrame_dotProduct hfree
  have hA : ∀ k, dualA u₀ k x ⬝ᵥ pderiv p (pderiv q u₀) x = 0 := fun k => by
    have := hd (Sum.inl k) (Sum.inr ⟨(p, q), hpq⟩) x
    simpa [dualA, frame] using this
  have hB : ∀ pq ∈ pairs n, dualB u₀ pq.1 pq.2 x ⬝ᵥ pderiv p (pderiv q u₀) x
      = if pq = (p, q) then 1 else 0 := fun pq hpq' => by
    have hle : pq.1 ≤ pq.2 := (Finset.mem_filter.mp hpq').2
    have := hd (Sum.inr ⟨pq, hle⟩) (Sum.inr ⟨(p, q), hpq⟩) x
    simp only [frame, Sum.inr.injEq, Subtype.mk.injEq] at this
    simp [dualB, hle, this]
  have hmem : (p, q) ∈ pairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
  unfold Wfun
  rw [add_dotProduct, neg_dotProduct, sum_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, hA, mul_zero, Finset.sum_const_zero, neg_zero, zero_add]
  rw [Finset.sum_congr rfl fun pq hpq' => by rw [hB pq hpq']]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (pairs n) (p, q)]
  simp [hmem]
lemma pderiv_neg (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    pderiv i (fun y => -f y) = fun y => -pderiv i f y := by
  funext y
  unfold pderiv
  rw [fderiv_fun_neg]
  simp
end NashEmbedding
end
end M_Torus_Perturbation_Main

section M_Torus_FreeEmbedding
open scoped BigOperators ContDiff
open NashEmbedding.Sobolev Matrix
noncomputable
section
namespace NashEmbedding
abbrev FreeIdx (n : ℕ) :=
  Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}
def freeEmb₀ (n : ℕ) (x : Fin n → ℝ) : FreeIdx n → ℝ
  | Sum.inl i => Real.cos (x i)
  | Sum.inr (Sum.inl i) => Real.sin (x i)
  | Sum.inr (Sum.inr (Sum.inl p)) => Real.cos (x p.1.1 + x p.1.2)
  | Sum.inr (Sum.inr (Sum.inr p)) => Real.sin (x p.1.1 + x p.1.2)
def freeDim (n : ℕ) : ℕ := Fintype.card (FreeIdx n)
def freeEmb (n : ℕ) : (Fin n → ℝ) → (Fin (freeDim n) → ℝ) :=
  fun x k => freeEmb₀ n x ((Fintype.equivFin (FreeIdx n)).symm k)
lemma freeEmb₀_contDiff (n : ℕ) (k : FreeIdx n) : ContDiff ℝ ∞ (fun x => freeEmb₀ n x k) := by
  rcases k with i | i | p | p
  · exact Real.contDiff_cos.comp (contDiff_apply ℝ (ℝ) i)
  · exact Real.contDiff_sin.comp (contDiff_apply ℝ (ℝ) i)
  · exact Real.contDiff_cos.comp
      ((contDiff_apply ℝ (ℝ) p.1.1).add (contDiff_apply ℝ (ℝ) p.1.2))
  · exact Real.contDiff_sin.comp
      ((contDiff_apply ℝ (ℝ) p.1.1).add (contDiff_apply ℝ (ℝ) p.1.2))
lemma freeEmb₀_periodic (n : ℕ) (k : FreeIdx n) : IsPeriodic2Pi (fun x => freeEmb₀ n x k) := by
  intro x m
  have hshift : ∀ i, (x + periodicShift n m) i = x i + (m i : ℤ) * (2 * Real.pi) := by
    intro i; simp [periodicShift]; ring
  rcases k with i | i | p | p
  · simp only [freeEmb₀, hshift]; exact Real.cos_add_int_mul_two_pi _ _
  · simp only [freeEmb₀, hshift]; exact Real.sin_add_int_mul_two_pi _ _
  · simp only [freeEmb₀, hshift]
    rw [show x p.1.1 + (m p.1.1 : ℝ) * (2 * Real.pi) + (x p.1.2 + (m p.1.2 : ℝ) * (2 * Real.pi))
        = (x p.1.1 + x p.1.2) + ((m p.1.1 + m p.1.2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_add_int_mul_two_pi _ _
  · simp only [freeEmb₀, hshift]
    rw [show x p.1.1 + (m p.1.1 : ℝ) * (2 * Real.pi) + (x p.1.2 + (m p.1.2 : ℝ) * (2 * Real.pi))
        = (x p.1.1 + x p.1.2) + ((m p.1.1 + m p.1.2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ _
theorem freeEmb_smoothPeriodic (n : ℕ) : SmoothPeriodic (freeEmb n) := by
  refine ⟨contDiff_pi.mpr fun k => freeEmb₀_contDiff n _, fun x m => ?_⟩
  funext k
  exact freeEmb₀_periodic n _ x m
lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
  hasFDerivAt_apply (𝕜 := ℝ) i x
lemma hasFDerivAt_coord_add {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y i + y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
        + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
  (hasFDerivAt_coord i x).add (hasFDerivAt_coord j x)
lemma pderiv_of_hasFDerivAt {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {f' : (Fin n → ℝ) →L[ℝ] V} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x)
    (a : Fin n) : pderiv a f x = f' (Pi.single a 1) := by
  rw [pderiv, hf.fderiv]
lemma pderiv_comp_scalar {n : ℕ} {g : ℝ → ℝ} {g' : ℝ} {c : (Fin n → ℝ) → ℝ}
    {c' : (Fin n → ℝ) →L[ℝ] ℝ} (a : Fin n) (x : Fin n → ℝ) (hg : HasDerivAt g g' (c x))
    (hc : HasFDerivAt c c' x) : pderiv a (fun y => g (c y)) x = g' * pderiv a c x := by
  have h2 : HasFDerivAt (fun y => g (c y)) (g' • c') x := hg.comp_hasFDerivAt x hc
  rw [pderiv_of_hasFDerivAt h2 a, pderiv_of_hasFDerivAt hc a]
  simp
lemma pderiv_const_mul {n : ℕ} {f : (Fin n → ℝ) → ℝ} {f' : (Fin n → ℝ) →L[ℝ] ℝ}
    {x : Fin n → ℝ} (c : ℝ) (hf : HasFDerivAt f f' x) (a : Fin n) :
    pderiv a (fun y => c * f y) x = c * pderiv a f x := by
  rw [pderiv_of_hasFDerivAt (hf.const_mul c) a, pderiv_of_hasFDerivAt hf a]
  simp
lemma pderiv_coord {n : ℕ} (a i : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y : Fin n → ℝ => y i) x = if a = i then 1 else 0 := by
  simp [pderiv_of_hasFDerivAt (hasFDerivAt_coord i x) a, Pi.single_apply, eq_comm]
lemma pderiv_coord_add {n : ℕ} (a i j : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y : Fin n → ℝ => y i + y j) x
      = (if a = i then 1 else 0) + (if a = j then 1 else 0) := by
  simp [pderiv_of_hasFDerivAt (hasFDerivAt_coord_add i j x) a, Pi.single_apply, eq_comm]
lemma hasFDerivAt_cos_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => Real.cos (y i))
      ((-Real.sin (x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
  HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) x (Real.hasDerivAt_cos (x i))
    (hasFDerivAt_coord i x)
lemma hasFDerivAt_sin_coord {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => Real.sin (y i))
      ((Real.cos (x i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
  HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) x (Real.hasDerivAt_sin (x i))
    (hasFDerivAt_coord i x)
lemma hasFDerivAt_cos_coord_add {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => Real.cos (y i + y j))
      ((-Real.sin (x i + x j)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
          + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) x :=
  HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) x (Real.hasDerivAt_cos (x i + x j))
    (hasFDerivAt_coord_add i j x)
lemma hasFDerivAt_sin_coord_add {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => Real.sin (y i + y j))
      ((Real.cos (x i + x j)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
          + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) x :=
  HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) x (Real.hasDerivAt_sin (x i + x j))
    (hasFDerivAt_coord_add i j x)
lemma pderiv_cos_coord {n : ℕ} (a i : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y : Fin n → ℝ => Real.cos (y i)) x
      = -(if a = i then 1 else 0) * Real.sin (x i) := by
  rw [pderiv_comp_scalar a x (Real.hasDerivAt_cos (x i)) (hasFDerivAt_coord i x), pderiv_coord]
  ring
lemma pderiv_sin_coord {n : ℕ} (a i : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y : Fin n → ℝ => Real.sin (y i)) x
      = (if a = i then 1 else 0) * Real.cos (x i) := by
  rw [pderiv_comp_scalar a x (Real.hasDerivAt_sin (x i)) (hasFDerivAt_coord i x), pderiv_coord]
  ring
lemma pderiv_cos_coord_add {n : ℕ} (a i j : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y : Fin n → ℝ => Real.cos (y i + y j)) x
      = -((if a = i then 1 else 0) + (if a = j then 1 else 0)) * Real.sin (x i + x j) := by
  rw [pderiv_comp_scalar a x (Real.hasDerivAt_cos (x i + x j)) (hasFDerivAt_coord_add i j x),
    pderiv_coord_add]
  ring
lemma pderiv_sin_coord_add {n : ℕ} (a i j : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y : Fin n → ℝ => Real.sin (y i + y j)) x
      = ((if a = i then 1 else 0) + (if a = j then 1 else 0)) * Real.cos (x i + x j) := by
  rw [pderiv_comp_scalar a x (Real.hasDerivAt_sin (x i + x j)) (hasFDerivAt_coord_add i j x),
    pderiv_coord_add]
  ring
lemma pderiv_freeEmb₀ (n : ℕ) (a : Fin n) (x : Fin n → ℝ) :
    (fun k => pderiv a (fun y => freeEmb₀ n y k) x) = fun k =>
      match k with
      | Sum.inl i => -(if a = i then 1 else 0) * Real.sin (x i)
      | Sum.inr (Sum.inl i) => (if a = i then 1 else 0) * Real.cos (x i)
      | Sum.inr (Sum.inr (Sum.inl p)) =>
          -((if a = p.1.1 then 1 else 0) + (if a = p.1.2 then 1 else 0)) * Real.sin (x p.1.1 + x
              p.1.2)
      | Sum.inr (Sum.inr (Sum.inr p)) =>
          ((if a = p.1.1 then 1 else 0) + (if a = p.1.2 then 1 else 0)) * Real.cos (x p.1.1 + x
              p.1.2) := by
  funext k
  rcases k with i | i | p | p
  · exact pderiv_cos_coord a i x
  · exact pderiv_sin_coord a i x
  · exact pderiv_cos_coord_add a p.1.1 p.1.2 x
  · exact pderiv_sin_coord_add a p.1.1 p.1.2 x
lemma pderiv_pderiv_freeEmb₀ (n : ℕ) (a b : Fin n) (x : Fin n → ℝ) :
    (fun k => pderiv a (pderiv b (fun y => freeEmb₀ n y k)) x) = fun k =>
      match k with
      | Sum.inl i => -(if a = i then 1 else 0) * (if b = i then 1 else 0) * Real.cos (x i)
      | Sum.inr (Sum.inl i) => -(if a = i then 1 else 0) * (if b = i then 1 else 0) * Real.sin (x i)
      | Sum.inr (Sum.inr (Sum.inl p)) =>
          -((if a = p.1.1 then 1 else 0) + (if a = p.1.2 then 1 else 0))
            * ((if b = p.1.1 then 1 else 0) + (if b = p.1.2 then 1 else 0)) * Real.cos (x p.1.1
                + x p.1.2)
      | Sum.inr (Sum.inr (Sum.inr p)) =>
          -((if a = p.1.1 then 1 else 0) + (if a = p.1.2 then 1 else 0))
            * ((if b = p.1.1 then 1 else 0) + (if b = p.1.2 then 1 else 0)) * Real.sin (x p.1.1
                + x p.1.2) := by
  funext k
  rcases k with i | i | p | p
  · have h : pderiv b (fun y : Fin n → ℝ => Real.cos (y i))
        = fun y => -(if b = i then 1 else 0) * Real.sin (y i) :=
      funext fun y => pderiv_cos_coord b i y
    change pderiv a (pderiv b (fun y : Fin n → ℝ => Real.cos (y i))) x = _
    rw [h, pderiv_const_mul _ (hasFDerivAt_sin_coord i x) a, pderiv_sin_coord]
    ring
  · have h : pderiv b (fun y : Fin n → ℝ => Real.sin (y i))
        = fun y => (if b = i then 1 else 0) * Real.cos (y i) :=
      funext fun y => pderiv_sin_coord b i y
    change pderiv a (pderiv b (fun y : Fin n → ℝ => Real.sin (y i))) x = _
    rw [h, pderiv_const_mul _ (hasFDerivAt_cos_coord i x) a, pderiv_cos_coord]
    ring
  · have h : pderiv b (fun y : Fin n → ℝ => Real.cos (y p.1.1 + y p.1.2))
        = fun y => -((if b = p.1.1 then 1 else 0) + (if b = p.1.2 then 1 else 0))
            * Real.sin (y p.1.1 + y p.1.2) :=
      funext fun y => pderiv_cos_coord_add b p.1.1 p.1.2 y
    change pderiv a (pderiv b (fun y : Fin n → ℝ => Real.cos (y p.1.1 + y p.1.2))) x = _
    rw [h, pderiv_const_mul _ (hasFDerivAt_sin_coord_add p.1.1 p.1.2 x) a, pderiv_sin_coord_add]
    ring
  · have h : pderiv b (fun y : Fin n → ℝ => Real.sin (y p.1.1 + y p.1.2))
        = fun y => ((if b = p.1.1 then 1 else 0) + (if b = p.1.2 then 1 else 0))
            * Real.cos (y p.1.1 + y p.1.2) :=
      funext fun y => pderiv_sin_coord_add b p.1.1 p.1.2 y
    change pderiv a (pderiv b (fun y : Fin n → ℝ => Real.sin (y p.1.1 + y p.1.2))) x = _
    rw [h, pderiv_const_mul _ (hasFDerivAt_cos_coord_add p.1.1 p.1.2 x) a, pderiv_cos_coord_add]
    ring
lemma pderiv_freeEmb₀_cos (n : ℕ) (a i : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y => freeEmb₀ n y (Sum.inl i)) x = -(if a = i then 1 else 0) * Real.sin (x i) :=
  congrFun (pderiv_freeEmb₀ n a x) (Sum.inl i)
lemma pderiv_freeEmb₀_sin (n : ℕ) (a i : Fin n) (x : Fin n → ℝ) :
    pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x
      = (if a = i then 1 else 0) * Real.cos (x i) :=
  congrFun (pderiv_freeEmb₀ n a x) (Sum.inr (Sum.inl i))
lemma pderiv_pderiv_freeEmb₀_cos (n : ℕ) (a b i : Fin n) (x : Fin n → ℝ) :
    pderiv a (pderiv b (fun y => freeEmb₀ n y (Sum.inl i))) x
      = -(if a = i then 1 else 0) * (if b = i then 1 else 0) * Real.cos (x i) :=
  congrFun (pderiv_pderiv_freeEmb₀ n a b x) (Sum.inl i)
lemma pderiv_pderiv_freeEmb₀_sin (n : ℕ) (a b i : Fin n) (x : Fin n → ℝ) :
    pderiv a (pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i)))) x
      = -(if a = i then 1 else 0) * (if b = i then 1 else 0) * Real.sin (x i) :=
  congrFun (pderiv_pderiv_freeEmb₀ n a b x) (Sum.inr (Sum.inl i))
lemma pderiv_pderiv_freeEmb₀_cos_add (n : ℕ) (a b j k : Fin n) (hjk : j < k) (x : Fin n → ℝ) :
    pderiv a (pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inr (Sum.inl ⟨(j, k), hjk⟩))))) x
      = -((if a = j then 1 else 0) + (if a = k then 1 else 0))
          * ((if b = j then 1 else 0) + (if b = k then 1 else 0)) * Real.cos (x j + x k) :=
  congrFun (pderiv_pderiv_freeEmb₀ n a b x) (Sum.inr (Sum.inr (Sum.inl ⟨(j, k), hjk⟩)))
lemma pderiv_pderiv_freeEmb₀_sin_add (n : ℕ) (a b j k : Fin n) (hjk : j < k) (x : Fin n → ℝ) :
    pderiv a (pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inr (Sum.inr ⟨(j, k), hjk⟩))))) x
      = -((if a = j then 1 else 0) + (if a = k then 1 else 0))
          * ((if b = j then 1 else 0) + (if b = k then 1 else 0)) * Real.sin (x j + x k) :=
  congrFun (pderiv_pderiv_freeEmb₀ n a b x) (Sum.inr (Sum.inr (Sum.inr ⟨(j, k), hjk⟩)))
theorem freeEmb₀_linearIndependent (n : ℕ) (x : Fin n → ℝ) :
    LinearIndependent ℝ (fun k : FrameIdx n =>
      match k with
      | Sum.inl a => fun i => pderiv a (fun y => freeEmb₀ n y i) x
      | Sum.inr pq => fun i => pderiv pq.1.1 (pderiv pq.1.2 (fun y => freeEmb₀ n y i)) x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ m : FreeIdx n,
      (∑ a : Fin n, c (Sum.inl a) * pderiv a (fun y => freeEmb₀ n y m) x)
        + ∑ pq : {pq : Fin n × Fin n // pq.1 ≤ pq.2},
            c (Sum.inr pq) * pderiv pq.1.1 (pderiv pq.1.2 (fun y => freeEmb₀ n y m)) x = 0 := by
    intro m
    have h := congrFun hc m
    simpa [Fintype.sum_sum_type, Finset.sum_apply, smul_eq_mul] using h
  have hdiag : ∀ i : Fin n,
      c (Sum.inl i) = 0 ∧ c (Sum.inr ⟨(i, i), le_rfl⟩) = 0 := by
    intro i
    have hsc := Real.sin_sq_add_cos_sq (x i)
    have h1 : -(c (Sum.inl i) * Real.sin (x i)) - c (Sum.inr ⟨(i, i), le_rfl⟩) * Real.cos (x i)
        = 0 := by
      have e1 : (∑ a : Fin n, c (Sum.inl a) * pderiv a (fun y => freeEmb₀ n y (Sum.inl i)) x)
          = -(c (Sum.inl i) * Real.sin (x i)) := by
        have hterm : ∀ a : Fin n,
            c (Sum.inl a) * pderiv a (fun y => freeEmb₀ n y (Sum.inl i)) x
              = if a = i then -(c (Sum.inl i) * Real.sin (x i)) else 0 := by
          intro a
          rw [pderiv_freeEmb₀_cos]
          by_cases h : a = i <;> simp [h]
        simp [hterm]
      have e2 : (∑ pq : {pq : Fin n × Fin n // pq.1 ≤ pq.2},
            c (Sum.inr pq)
              * pderiv pq.1.1 (pderiv pq.1.2 (fun y => freeEmb₀ n y (Sum.inl i))) x)
          = -(c (Sum.inr ⟨(i, i), le_rfl⟩) * Real.cos (x i)) := by
        rw [Finset.sum_eq_single (⟨(i, i), le_rfl⟩ :
            {pq : Fin n × Fin n // pq.1 ≤ pq.2})]
        · rw [pderiv_pderiv_freeEmb₀_cos]; simp
        · intro pq _ hne
          rw [pderiv_pderiv_freeEmb₀_cos]
          by_cases hp : pq.1.1 = i
          · by_cases hq : pq.1.2 = i
            · exact absurd (Subtype.ext (Prod.ext hp hq)) hne
            · simp [hq]
          · simp [hp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hk := key (Sum.inl i)
      rw [e1, e2] at hk
      linarith
    have h2 : c (Sum.inl i) * Real.cos (x i) - c (Sum.inr ⟨(i, i), le_rfl⟩) * Real.sin (x i)
        = 0 := by
      have e1 : (∑ a : Fin n,
            c (Sum.inl a) * pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x)
          = c (Sum.inl i) * Real.cos (x i) := by
        have hterm : ∀ a : Fin n,
            c (Sum.inl a) * pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x
              = if a = i then c (Sum.inl i) * Real.cos (x i) else 0 := by
          intro a
          rw [pderiv_freeEmb₀_sin]
          by_cases h : a = i <;> simp [h]
        simp [hterm]
      have e2 : (∑ pq : {pq : Fin n × Fin n // pq.1 ≤ pq.2},
            c (Sum.inr pq)
              * pderiv pq.1.1 (pderiv pq.1.2
                  (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i)))) x)
          = -(c (Sum.inr ⟨(i, i), le_rfl⟩) * Real.sin (x i)) := by
        rw [Finset.sum_eq_single (⟨(i, i), le_rfl⟩ :
            {pq : Fin n × Fin n // pq.1 ≤ pq.2})]
        · rw [pderiv_pderiv_freeEmb₀_sin]; simp
        · intro pq _ hne
          rw [pderiv_pderiv_freeEmb₀_sin]
          by_cases hp : pq.1.1 = i
          · by_cases hq : pq.1.2 = i
            · exact absurd (Subtype.ext (Prod.ext hp hq)) hne
            · simp [hq]
          · simp [hp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hk := key (Sum.inr (Sum.inl i))
      rw [e1, e2] at hk
      linarith
    refine ⟨?_, ?_⟩
    · linear_combination (-Real.sin (x i)) * h1 + Real.cos (x i) * h2
        - c (Sum.inl i) * hsc
    · linear_combination (-Real.cos (x i)) * h1 + (-Real.sin (x i)) * h2
        - c (Sum.inr ⟨(i, i), le_rfl⟩) * hsc
  have hoff : ∀ (j k : Fin n) (hjk : j < k), c (Sum.inr ⟨(j, k), hjk.le⟩) = 0 := by
    intro j k hjk
    have hsc := Real.sin_sq_add_cos_sq (x j + x k)
    have hjne : j ≠ k := ne_of_lt hjk
    have e2 : ∀ m : FreeIdx n, ∀ C : ℝ,
        (∀ a b : Fin n, pderiv a (pderiv b (fun y => freeEmb₀ n y m)) x
          = -((if a = j then 1 else 0) + (if a = k then 1 else 0))
              * ((if b = j then 1 else 0) + (if b = k then 1 else 0)) * C) →
        (∑ pq : {pq : Fin n × Fin n // pq.1 ≤ pq.2},
            c (Sum.inr pq) * pderiv pq.1.1 (pderiv pq.1.2 (fun y => freeEmb₀ n y m)) x)
          = -(c (Sum.inr ⟨(j, k), hjk.le⟩) * C) := by
      intro m C hform
      rw [Finset.sum_eq_single (⟨(j, k), hjk.le⟩ : {pq : Fin n × Fin n // pq.1 ≤ pq.2})]
      · rw [hform]
        simp [hjne, hjne.symm]
      · intro pq _ hne
        rw [hform]
        by_cases hp : pq.1.1 = j
        · by_cases hq : pq.1.2 = j
          · have hpq : pq = ⟨(j, j), le_rfl⟩ := Subtype.ext (Prod.ext hp hq)
            rw [hpq, (hdiag j).2]; ring
          · by_cases hq' : pq.1.2 = k
            · exact absurd (Subtype.ext (Prod.ext hp hq') : pq = ⟨(j, k), hjk.le⟩) hne
            · simp [hq, hq']
        · by_cases hp' : pq.1.1 = k
          · by_cases hq : pq.1.2 = k
            · have hpq : pq = ⟨(k, k), le_rfl⟩ := Subtype.ext (Prod.ext hp' hq)
              rw [hpq, (hdiag k).2]; ring
            · by_cases hq' : pq.1.2 = j
              · have hle := pq.2
                rw [hp', hq'] at hle
                exact absurd hle (not_le.mpr hjk)
              · simp [hq, hq']
          · simp [hp, hp']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h1 : -(c (Sum.inr ⟨(j, k), hjk.le⟩) * Real.cos (x j + x k)) = 0 := by
      have hk := key (Sum.inr (Sum.inr (Sum.inl ⟨(j, k), hjk⟩)))
      rw [Finset.sum_eq_zero (fun a _ => by rw [(hdiag a).1]; ring),
        e2 _ _ (fun a b => pderiv_pderiv_freeEmb₀_cos_add n a b j k hjk x)] at hk
      linarith
    have h2 : -(c (Sum.inr ⟨(j, k), hjk.le⟩) * Real.sin (x j + x k)) = 0 := by
      have hk := key (Sum.inr (Sum.inr (Sum.inr ⟨(j, k), hjk⟩)))
      rw [Finset.sum_eq_zero (fun a _ => by rw [(hdiag a).1]; ring),
        e2 _ _ (fun a b => pderiv_pderiv_freeEmb₀_sin_add n a b j k hjk x)] at hk
      linarith
    linear_combination (-Real.cos (x j + x k)) * h1 + (-Real.sin (x j + x k)) * h2
      - c (Sum.inr ⟨(j, k), hjk.le⟩) * hsc
  intro k
  rcases k with a | ⟨⟨p, q⟩, hpq⟩
  · exact (hdiag a).1
  · rcases lt_or_eq_of_le hpq with h | h
    · exact hoff p q h
    · have h' : p = q := h
      subst h'
      exact (hdiag p).2
lemma pderiv_pi_apply {n N : ℕ} {f : (Fin n → ℝ) → (Fin N → ℝ)}
    (hf : ∀ m, Differentiable ℝ (fun y => f y m)) (a : Fin n) (x : Fin n → ℝ) (m : Fin N) :
    pderiv a f x m = pderiv a (fun y => f y m) x := by
  rw [pderiv, fderiv_pi (fun j => hf j x)]
  simp [pderiv]
lemma freeEmb_component_contDiff (n : ℕ) (m : Fin (freeDim n)) :
    ContDiff ℝ ∞ (fun y => freeEmb n y m) :=
  freeEmb₀_contDiff n _
lemma pderiv_freeEmb_apply (n : ℕ) (a : Fin n) (x : Fin n → ℝ) (m : Fin (freeDim n)) :
    pderiv a (freeEmb n) x m
      = pderiv a (fun y => freeEmb₀ n y ((Fintype.equivFin (FreeIdx n)).symm m)) x :=
  pderiv_pi_apply (fun j => (freeEmb_component_contDiff n j).differentiable (by simp)) a x m
lemma pderiv_pderiv_freeEmb_apply (n : ℕ) (p q : Fin n) (x : Fin n → ℝ) (m : Fin (freeDim n)) :
    pderiv p (pderiv q (freeEmb n)) x m
      = pderiv p (pderiv q (fun y => freeEmb₀ n y ((Fintype.equivFin (FreeIdx n)).symm m))) x := by
  have hcomp : ∀ j : Fin (freeDim n), (fun y => pderiv q (freeEmb n) y j)
      = fun y => pderiv q (fun z => freeEmb₀ n z ((Fintype.equivFin (FreeIdx n)).symm j)) y :=
    fun j => funext fun y => pderiv_freeEmb_apply n q y j
  have hdiff : ∀ j : Fin (freeDim n), Differentiable ℝ (fun y => pderiv q (freeEmb n) y j) := by
    intro j
    rw [hcomp j]
    exact (pderiv_contDiff (freeEmb₀_contDiff n _) q).differentiable (by simp)
  rw [pderiv_pi_apply hdiff p x m, hcomp m]
theorem freeEmb_isFree (n : ℕ) : IsFree (freeEmb n) := by
  intro x
  have hli := freeEmb₀_linearIndependent n x
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  refine hli g ?_
  funext m
  let e : FreeIdx n ≃ Fin (freeDim n) := Fintype.equivFin (FreeIdx n)
  have h := congrFun hg (e m)
  change _ = (0 : ℝ) at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with a | pq
  · change _ = g (Sum.inl a) * pderiv a (freeEmb n) x _
    rw [pderiv_freeEmb_apply]
    exact congrArg (fun j => g (Sum.inl a) * pderiv a (fun y => freeEmb₀ n y j) x)
      (e.symm_apply_apply m).symm
  · change _ = g (Sum.inr pq) * pderiv pq.1.1 (pderiv pq.1.2 (freeEmb n)) x _
    rw [pderiv_pderiv_freeEmb_apply]
    exact congrArg (fun j => g (Sum.inr pq) *
      pderiv pq.1.1 (pderiv pq.1.2 (fun y => freeEmb₀ n y j)) x)
      (e.symm_apply_apply m).symm
end NashEmbedding
end
end M_Torus_FreeEmbedding

section M_Compact_Periodization
open scoped BigOperators ContDiff Manifold Topology
open Matrix NashEmbedding.Sobolev Set
noncomputable
section
namespace NashEmbedding
variable {N : ℕ}
theorem posDef_of_isSymm_of_quadForm_pos {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A.mulVec x) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => by simpa using hpos x hx⟩
  change Aᴴ = A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA
lemma contDiff_matrix_entry (i j : Fin N) :
    ContDiff ℝ ∞ fun A : Matrix (Fin N) (Fin N) ℝ => A i j :=
  (contDiff_apply ℝ (ℝ) j).comp (contDiff_apply ℝ (Fin N → ℝ) i)
def openCube (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ j, |x j| < Real.pi}
def periodicExtR (N : ℕ) (φ : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  (periodicExtension N (fun y => (φ y : ℂ)) x).re
theorem periodicExtR_isPeriodic2Pi (φ : (Fin N → ℝ) → ℝ) :
    IsPeriodic2Pi (periodicExtR N φ) := by
  intro x k
  simp [periodicExtR, periodicExtension_isPeriodic2Pi _ x k]
theorem periodicExtR_contDiff {φ : (Fin N → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) : ContDiff ℝ ∞ (periodicExtR N φ) := by
  have h1 : ContDiff ℝ ∞ fun y : Fin N → ℝ => (φ y : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
  have h2 : HasCompactSupport fun y : Fin N → ℝ => (φ y : ℂ) :=
    hsupp.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  exact Complex.reCLM.contDiff.comp (periodicExtension_contDiff h1 h2)
theorem periodicExtR_eq_self_of_mem {φ : (Fin N → ℝ) → ℝ} (hsupp : ∀ x, φ x ≠ 0 → x ∈ openCube N)
    {x : Fin N → ℝ} (hx : ∀ j, |x j| ≤ Real.pi) : periodicExtR N φ x = φ x := by
  have h : periodicExtension N (fun y => (φ y : ℂ)) x = (φ x : ℂ) := by
    unfold periodicExtension
    rw [tsum_eq_single 0]
    · have h0 : periodicShift N 0 = 0 := by funext i; simp [periodicShift]
      rw [h0, add_zero]
    · intro l hl
      obtain ⟨j, hj⟩ : ∃ j, l j ≠ 0 := by
        by_contra h
        push Not at h
        exact hl (funext h)
      have hzero : φ (x + periodicShift N l) = 0 := by
        by_contra hne
        have hb := hsupp _ hne j
        have hxj := hx j
        have hl1 : (1 : ℝ) ≤ |(l j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
        have hpi := Real.pi_pos
        have hcoord : (x + periodicShift N l) j = x j + 2 * Real.pi * (l j : ℝ) := by
          simp [periodicShift]
        rw [hcoord] at hb
        have h2 : |2 * Real.pi * (l j : ℝ)| = 2 * Real.pi * |(l j : ℝ)| := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
        have h3 : |2 * Real.pi * (l j : ℝ)| ≤ |x j + 2 * Real.pi * (l j : ℝ)| + |x j| :=
          calc |2 * Real.pi * (l j : ℝ)| = |(x j + 2 * Real.pi * (l j : ℝ)) - x j| := by ring_nf
            _ ≤ |x j + 2 * Real.pi * (l j : ℝ)| + |x j| := abs_sub _ _
        nlinarith
      simp [hzero]
  simp [periodicExtR, h]
theorem exists_periodicShift_mem_cube (x : Fin N → ℝ) :
    ∃ k : Fin N → ℤ, ∀ j, |(x + periodicShift N k) j| ≤ Real.pi := by
  refine ⟨fun j => -round (x j / (2 * Real.pi)), fun j => ?_⟩
  have hpi := Real.pi_pos
  have hcoord : (x + periodicShift N (fun j => -round (x j / (2 * Real.pi)))) j
      = 2 * Real.pi * (x j / (2 * Real.pi) - (round (x j / (2 * Real.pi)) : ℝ)) := by
    simp [periodicShift]
    field_simp
    ring
  rw [hcoord, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
  have := abs_sub_round (x j / (2 * Real.pi))
  nlinarith
def periodicMatrixExt (N : ℕ) (G : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + Matrix.of fun i j => periodicExtR N (fun y => (G y - 1) i j) x
theorem periodicMatrixExt_isPeriodic2Pi (G : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) :
    IsPeriodic2Pi (periodicMatrixExt N G) := by
  intro x k
  ext i j
  simp only [periodicMatrixExt, Matrix.add_apply, Matrix.of_apply]
  rw [periodicExtR_isPeriodic2Pi (fun y => (G y - 1) i j) x k]
theorem periodicMatrixExt_smoothPeriodic {G : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hG : ContDiff ℝ ∞ G) (hsupp : HasCompactSupport fun y => G y - 1) :
    SmoothPeriodic (periodicMatrixExt N G) := by
  refine ⟨?_, periodicMatrixExt_isPeriodic2Pi G⟩
  have hentry : ∀ i j : Fin N, ContDiff ℝ ∞ (periodicExtR N fun y => (G y - 1) i j) := by
    intro i j
    refine periodicExtR_contDiff ((contDiff_matrix_entry i j).comp (hG.sub contDiff_const)) ?_
    exact hsupp.comp_left (g := fun M : Matrix (Fin N) (Fin N) ℝ => M i j) (by simp)
  have hmat : ContDiff ℝ ∞ fun x : Fin N → ℝ =>
      Matrix.of fun i j => periodicExtR N (fun y => (G y - 1) i j) x :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun j => hentry i j
  exact contDiff_const.add hmat
theorem periodicMatrixExt_eq_of_mem {G : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hsupp : ∀ y, G y - 1 ≠ 0 → y ∈ openCube N) {x : Fin N → ℝ} (hx : ∀ j, |x j| ≤ Real.pi) :
    periodicMatrixExt N G x = G x := by
  ext i j
  have h : periodicExtR N (fun y => (G y - 1) i j) x = (G x - 1) i j := by
    refine periodicExtR_eq_self_of_mem (fun y hy => hsupp y fun h0 => hy ?_) hx
    rw [h0]
    simp
  change (1 : Matrix (Fin N) (Fin N) ℝ) i j + periodicExtR N (fun y => (G y - 1) i j) x = G x i j
  rw [h, Matrix.sub_apply]
  ring
theorem periodicMatrixExt_posDef {G : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hsupp : ∀ y, G y - 1 ≠ 0 → y ∈ openCube N) (hG : ∀ y, (G y).PosDef) (x : Fin N → ℝ) :
    (periodicMatrixExt N G x).PosDef := by
  obtain ⟨k, hk⟩ := exists_periodicShift_mem_cube x
  have h1 : periodicMatrixExt N G (x + periodicShift N k) = periodicMatrixExt N G x :=
    periodicMatrixExt_isPeriodic2Pi G x k
  have h2 : periodicMatrixExt N G (x + periodicShift N k) = G (x + periodicShift N k) :=
    periodicMatrixExt_eq_of_mem hsupp hk
  rw [← h1, h2]
  exact hG _
end NashEmbedding
end
end M_Compact_Periodization

section P_PSk
open Set Filter Topology
open scoped ContDiff
namespace NashSel
variable {T : Type*} [TopologicalSpace T]
structure PSOn {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set E) (F : T → E → V) : Prop where
  smooth : ∀ t, ContDiffOn ℝ ∞ (F t) U
  cont : ∀ k : ℕ, ContinuousOn (fun p : T × E => iteratedFDeriv ℝ k (F p.1) p.2) (univ ×ˢ U)
section
variable {E V W X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {U : Set E}
lemma PSOn.contDiffAt {F : T → E → V} (h : PSOn U F) (hU : IsOpen U) (t : T) {x : E}
    (hx : x ∈ U) : ContDiffAt ℝ ∞ (F t) x := (h.smooth t).contDiffAt (hU.mem_nhds hx)
lemma contOn_iter_congr (hU : IsOpen U) {F G : T → E → V} (h : ∀ t, EqOn (F t) (G t) U) (k : ℕ)
    (hF : ContinuousOn (fun p : T × E => iteratedFDeriv ℝ k (F p.1) p.2) (univ ×ˢ U)) :
    ContinuousOn (fun p : T × E => iteratedFDeriv ℝ k (G p.1) p.2) (univ ×ˢ U) := by
  refine hF.congr fun p hp => ?_
  have : F p.1 =ᶠ[𝓝 p.2] G p.1 := (h p.1).eventuallyEq_of_mem (hU.mem_nhds hp.2)
  exact ((this.iteratedFDeriv ℝ k).eq_of_nhds).symm
lemma PSOn.congr (hU : IsOpen U) {F G : T → E → V} (hF : PSOn U F)
    (h : ∀ t, EqOn (F t) (G t) U) : PSOn U G :=
  ⟨fun t => (hF.smooth t).congr fun _ hx => (h t hx).symm,
    fun k => contOn_iter_congr hU h k (hF.cont k)⟩
lemma PSOn.mono {F : T → E → V} (hF : PSOn U F) {U' : Set E} (h : U' ⊆ U) : PSOn U' F :=
  ⟨fun t => (hF.smooth t).mono h, fun k => (hF.cont k).mono (prod_mono le_rfl h)⟩
lemma contOn_iter_succ {F : T → E → V} (k : ℕ)
    (h : ContinuousOn (fun p : T × E => iteratedFDeriv ℝ k (fderiv ℝ (F p.1)) p.2) (univ ×ˢ U)) :
    ContinuousOn (fun p : T × E => iteratedFDeriv ℝ (k + 1) (F p.1) p.2) (univ ×ˢ U) := by
  have h' : ContinuousOn (fun p : T × E => (continuousMultilinearCurryRightEquiv' ℝ k E V).symm
      (iteratedFDeriv ℝ k (fderiv ℝ (F p.1)) p.2)) (univ ×ˢ U) :=
    (LinearIsometryEquiv.continuous _).comp_continuousOn' h
  exact h'.congr fun p _ => by rw [iteratedFDeriv_succ_eq_comp_right]; rfl
lemma contOn_iter_pred {F : T → E → V} (k : ℕ)
    (h : ContinuousOn (fun p : T × E => iteratedFDeriv ℝ (k + 1) (F p.1) p.2) (univ ×ˢ U)) :
    ContinuousOn (fun p : T × E => iteratedFDeriv ℝ k (fderiv ℝ (F p.1)) p.2) (univ ×ˢ U) := by
  have h' : ContinuousOn (fun p : T × E => continuousMultilinearCurryRightEquiv' ℝ k E V
      (iteratedFDeriv ℝ (k + 1) (F p.1) p.2)) (univ ×ˢ U) :=
    (LinearIsometryEquiv.continuous _).comp_continuousOn' h
  exact h'.congr fun p _ => by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp]
    exact ((continuousMultilinearCurryRightEquiv' ℝ k E V).apply_symm_apply _).symm
lemma PSOn.fderiv (hU : IsOpen U) {F : T → E → V} (hF : PSOn U F) :
    PSOn U (fun t => fderiv ℝ (F t)) :=
  ⟨fun t => (hF.smooth t).fderiv_of_isOpen hU (by simp), fun k => contOn_iter_pred k (hF.cont _)⟩
lemma contOn_iter_zero {F : T → E → V} (h : ContinuousOn (fun p : T × E => F p.1 p.2) (univ ×ˢ U)) :
    ContinuousOn (fun p : T × E => iteratedFDeriv ℝ 0 (F p.1) p.2) (univ ×ˢ U) := by
  have h' : ContinuousOn (fun p : T × E => (continuousMultilinearCurryFin0 ℝ E V).symm
      (F p.1 p.2)) (univ ×ˢ U) := (LinearIsometryEquiv.continuous _).comp_continuousOn' h
  exact h'.congr fun p _ => by simp [iteratedFDeriv_zero_eq_comp]
def PSn (k : ℕ) (U : Set E) (F : T → E → V) : Prop :=
  (∀ t, ContDiffOn ℝ ∞ (F t) U) ∧
  ∀ j ≤ k, ContinuousOn (fun p : T × E => iteratedFDeriv ℝ j (F p.1) p.2) (univ ×ˢ U)
lemma PSOn.psn {F : T → E → V} (h : PSOn U F) (k : ℕ) : PSn k U F := ⟨h.smooth, fun j _ => h.cont j⟩
lemma psOn_of_psn {F : T → E → V} (h : ∀ k, PSn k U F) : PSOn U F :=
  ⟨(h 0).1, fun k => (h k).2 k le_rfl⟩
lemma PSn.le {F : T → E → V} {k j : ℕ} (h : PSn k U F) (hj : j ≤ k) : PSn j U F :=
  ⟨h.1, fun i hi => h.2 i (hi.trans hj)⟩
lemma PSn.fderiv (hU : IsOpen U) {F : T → E → V} {k : ℕ} (hF : PSn (k + 1) U F) :
    PSn k U (fun t => _root_.fderiv ℝ (F t)) :=
  ⟨fun t => (hF.1 t).fderiv_of_isOpen hU (by simp),
    fun j hj => contOn_iter_pred j (hF.2 _ (by omega))⟩
lemma PSn.continuousOn {F : T → E → V} {k : ℕ} (hF : PSn k U F) :
    ContinuousOn (fun p : T × E => F p.1 p.2) (univ ×ˢ U) := by
  have h : ContinuousOn (fun p : T × E => continuousMultilinearCurryFin0 ℝ E V
      (iteratedFDeriv ℝ 0 (F p.1) p.2)) (univ ×ˢ U) :=
    (LinearIsometryEquiv.continuous _).comp_continuousOn' (hF.2 0 (Nat.zero_le _))
  exact h.congr fun p _ => by simp [iteratedFDeriv_zero_eq_comp]
lemma psn_of_fderiv {F : T → E → V} {k : ℕ} (hs : ∀ t, ContDiffOn ℝ ∞ (F t) U)
    (h0 : ContinuousOn (fun p : T × E => F p.1 p.2) (univ ×ˢ U))
    (h1 : PSn k U (fun t => _root_.fderiv ℝ (F t))) : PSn (k + 1) U F := by
  refine ⟨hs, fun j hj => ?_⟩
  rcases j with _ | j
  · exact contOn_iter_zero h0
  · exact contOn_iter_succ j (h1.2 j (by omega))
lemma PSn.congr (hU : IsOpen U) {F G : T → E → V} {k : ℕ} (hF : PSn k U F)
    (h : ∀ t, EqOn (F t) (G t) U) : PSn k U G :=
  ⟨fun t => (hF.1 t).congr fun _ hx => (h t hx).symm,
    fun j hj => contOn_iter_congr hU h j (hF.2 j hj)⟩
lemma PSn.add (hU : IsOpen U) {F G : T → E → V} {k : ℕ} (hF : PSn k U F) (hG : PSn k U G) :
    PSn k U (fun t x => F t x + G t x) := by
  refine ⟨fun t => (hF.1 t).add (hG.1 t), fun j hj => ?_⟩
  refine ((hF.2 j hj).add (hG.2 j hj)).congr fun p hp => ?_
  exact iteratedFDeriv_add_apply
    (((hF.1 p.1).contDiffAt (hU.mem_nhds hp.2)).of_le (by exact_mod_cast le_top))
    (((hG.1 p.1).contDiffAt (hU.mem_nhds hp.2)).of_le (by exact_mod_cast le_top))
lemma PSOn.add (hU : IsOpen U) {F G : T → E → V} (hF : PSOn U F) (hG : PSOn U G) :
    PSOn U (fun t x => F t x + G t x) := psOn_of_psn fun k => (hF.psn k).add hU (hG.psn k)
lemma PSOn.of_const {f : E → V} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    PSOn U (fun _ : T => f) := by
  refine ⟨fun _ => hf, fun k => ?_⟩
  have h : ContinuousOn (iteratedFDeriv ℝ k f) U := fun x hx =>
    ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  exact h.comp continuousOn_snd fun p hp => hp.2
lemma PSOn.scalar {a : T → V} (ha : Continuous a) : PSOn U (fun t (_ : E) => a t) := by
  refine ⟨fun _ => contDiffOn_const, fun k => ?_⟩
  rcases k with _ | k
  · exact contOn_iter_zero (F := fun t (_ : E) => a t) (ha.comp continuous_fst).continuousOn
  · simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    exact continuousOn_const
lemma bilin_aux (hU : IsOpen U) (k : ℕ) : ∀ {V W X : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (B : V →L[ℝ] W →L[ℝ] X) {F : T → E → V} {G : T → E → W},
    PSn k U F → PSn k U G → PSn k U (fun t x => B (F t x) (G t x)) := by
  induction k with
  | zero =>
    intro V W X _ _ _ _ _ _ B F G hF hG
    refine ⟨fun t => (B.contDiff.comp_contDiffOn (hF.1 t)).clm_apply (hG.1 t), fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact contOn_iter_zero (F := fun t x => B (F t x) (G t x))
      ((B.continuous.comp_continuousOn' hF.continuousOn).clm_apply hG.continuousOn)
  | succ k ih =>
    intro V W X _ _ _ _ _ _ B F G hF hG
    refine psn_of_fderiv (fun t => (B.contDiff.comp_contDiffOn (hF.1 t)).clm_apply (hG.1 t))
      ((B.continuous.comp_continuousOn' hF.continuousOn).clm_apply hG.continuousOn) ?_
    refine ((ih (B.precompR E) (hF.le k.le_succ) (hG.fderiv hU)).add hU
      (ih (B.precompL E) (hF.fderiv hU) (hG.le k.le_succ))).congr hU fun t x hx => ?_
    exact (B.hasFDerivAt_of_bilinear
      ((((hF.1 t).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
      ((((hG.1 t).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)).fderiv.symm
lemma PSOn.bilin (hU : IsOpen U) (B : V →L[ℝ] W →L[ℝ] X) {F : T → E → V} {G : T → E → W}
    (hF : PSOn U F) (hG : PSOn U G) : PSOn U (fun t x => B (F t x) (G t x)) :=
  psOn_of_psn fun k => bilin_aux hU k B (hF.psn k) (hG.psn k)
lemma comp_aux (hU : IsOpen U) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set V}
    (hO : IsOpen O) {F : T → E → V} (hF : PSOn U F) (hm : ∀ t, MapsTo (F t) U O) (k : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : T → V → W}, PSOn O Φ →
    PSn k U (fun t x => Φ t (F t x)) := by
  have hc : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : T → V → W}, PSOn O Φ →
      ContinuousOn (fun p : T × E => Φ p.1 (F p.1 p.2)) (univ ×ˢ U) := by
    intro W _ _ Φ hΦ
    have h1 := (hΦ.psn 0).continuousOn
    have h2 : ContinuousOn (fun p : T × E => (p.1, F p.1 p.2)) (univ ×ˢ U) :=
      continuousOn_fst.prodMk (hF.psn 0).continuousOn
    exact h1.comp h2 fun p hp => ⟨trivial, hm p.1 hp.2⟩
  induction k with
  | zero =>
    intro W _ _ Φ hΦ
    refine ⟨fun t => (hΦ.smooth t).comp (hF.smooth t) (hm t), fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact contOn_iter_zero (F := fun t x => Φ t (F t x)) (hc hΦ)
  | succ k ih =>
    intro W _ _ Φ hΦ
    refine psn_of_fderiv (fun t => (hΦ.smooth t).comp (hF.smooth t) (hm t)) (hc hΦ) ?_
    refine (bilin_aux hU k (ContinuousLinearMap.compL ℝ E V W) (ih (hΦ.fderiv hO))
      ((hF.fderiv hU).psn k)).congr hU fun t x hx => ?_
    have h1 := ((hΦ.contDiffAt hO t (hm t hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hF.contDiffAt hU t hx).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp x h2).fderiv.symm
lemma PSOn.comp (hU : IsOpen U) {O : Set V} (hO : IsOpen O) {Φ : T → V → W} {F : T → E → V}
    (hΦ : PSOn O Φ) (hF : PSOn U F) (hm : ∀ t, MapsTo (F t) U O) :
    PSOn U (fun t x => Φ t (F t x)) := psOn_of_psn fun k => comp_aux hU hO hF hm k hΦ
lemma PSOn.sum (hU : IsOpen U) {ι : Type*} (s : Finset ι) {F : ι → T → E → V}
    (h : ∀ i ∈ s, PSOn U (F i)) : PSOn U (fun t x => ∑ i ∈ s, F i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PSOn.scalar (T := T) (U := U) (a := fun _ => (0 : V)) continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add hU (ih fun j hj => h j (by simp [hj]))
lemma PSOn.clm (hU : IsOpen U) (L : V →L[ℝ] W) {F : T → E → V} (hF : PSOn U F) :
    PSOn U (fun t x => L (F t x)) :=
  PSOn.comp (Φ := fun _ => L) hU isOpen_univ (PSOn.of_const isOpen_univ L.contDiff.contDiffOn) hF
    (fun _ _ _ => trivial)
lemma PSOn.pi (hU : IsOpen U) {ι : Type} [Fintype ι] {F : T → E → ι → V}
    (h : ∀ i, PSOn U (fun t x => F t x i)) : PSOn U F := by
  classical
  refine (PSOn.sum hU Finset.univ (F := fun i t x => ContinuousLinearMap.single ℝ
    (fun _ : ι => V) i (F t x i)) fun i _ => (h i).clm hU _).congr hU fun t x _ => ?_
  exact Finset.univ_sum_single (F t x)
lemma PSOn.mul (hU : IsOpen U) {F G : T → E → ℝ} (hF : PSOn U F) (hG : PSOn U G) :
    PSOn U (fun t x => F t x * G t x) := PSOn.bilin hU (ContinuousLinearMap.mul ℝ ℝ) hF hG
lemma psOn_of_locally {F : T → E → V}
    (h : ∀ t₀, ∃ N ∈ 𝓝 t₀, ∃ G : T → E → V, PSOn U G ∧ ∀ t ∈ N, F t = G t) : PSOn U F := by
  refine ⟨fun t => ?_, fun k p hp => ?_⟩
  · obtain ⟨N, hN, G, hG, he⟩ := h t
    rw [he t (mem_of_mem_nhds hN)]; exact hG.smooth t
  · obtain ⟨N, hN, G, hG, he⟩ := h p.1
    refine (hG.cont k p hp).congr_of_eventuallyEq ?_ (by simp only [he _ (mem_of_mem_nhds hN)])
    exact eventually_nhdsWithin_of_eventually_nhds
      ((continuous_fst.continuousAt.eventually_mem hN).mono fun q hq => by simp only [he _ hq])
end
end NashSel
end P_PSk

section P_FP
open Filter Topology NashEmbedding NashEmbedding.Sobolev
namespace NashSel
variable {n N : ℕ}
lemma fp_split {r : ℕ} {c₀ : VecSeq n N} {B : VecSeq n N → VecSeq n N → VecSeq n N} {A A' : ℝ}
    {Bk : ℕ → ℝ} (h : IterHyp n N r c₀ B A A' Bk) {c c' v v' : VecSeq n N}
    (hc : ∀ k : ℕ, VMem n N k c) (hc' : ∀ k : ℕ, VMem n N k c')
    (hv : ∀ k : ℕ, VMem n N k v) (hv' : ∀ k : ℕ, VMem n N k v')
    (e : v = c + B v v) (e' : v' = c' + B v' v') (k : ℕ) (hk : r ≤ k) :
    vecNormSq n N k (v' - v) ≤ 2 * vecNormSq n N k (c' - c)
      + 4 * vecNormSq n N k (B (v' - v) v') + 4 * vecNormSq n N k (B v (v' - v)) := by
  have hw : v' - v = (c' - c) + (B (v' - v) v' + B v (v' - v)) := by
    rw [← h.polar v' v (hv' r) (hv r)]
    calc v' - v = (c' + B v' v') - (c + B v v) := by rw [← e, ← e']
      _ = _ := by abel
  have m1 := h.B_mem k hk _ _ ((hv' k).sub (hv k)) (hv' k)
  have m2 := h.B_mem k hk _ _ (hv k) ((hv' k).sub (hv k))
  have h1 := vecNormSq_add_le ((hc' k).sub (hc k)) (m1.add m2)
  have h2 := vecNormSq_add_le m1 m2
  rw [← hw] at h1
  linarith
theorem fp_tendsto {ι : Type*} {l : Filter ι} {r : ℕ} {c₀ : VecSeq n N}
    {B : VecSeq n N → VecSeq n N → VecSeq n N} {A A' : ℝ} {Bk : ℕ → ℝ}
    (h : IterHyp n N r c₀ B A A' Bk) {ρ : ℝ} (hA : 4 * A * ρ ≤ 1 / 4)
    (hA' : 4 * A' * ρ ≤ 1 / 4) {c v : VecSeq n N} {c' v' : ι → VecSeq n N}
    (hc : ∀ k : ℕ, VMem n N k c) (hc' : ∀ j, ∀ k : ℕ, VMem n N k (c' j))
    (hv : ∀ k : ℕ, VMem n N k v) (hv' : ∀ j, ∀ k : ℕ, VMem n N k (v' j))
    (e : v = c + B v v) (e' : ∀ j, v' j = c' j + B (v' j) (v' j))
    (hb : vecNormSq n N r v ≤ ρ) (hb' : ∀ j, vecNormSq n N r (v' j) ≤ ρ)
    (hlim : ∀ k : ℕ, Tendsto (fun j => vecNormSq n N k (c' j - c)) l (𝓝 0)) (k : ℕ) (hk : r ≤ k) :
    Tendsto (fun j => vecNormSq n N k (v' j - v)) l (𝓝 0) := by
  have base : Tendsto (fun j => vecNormSq n N r (v' j - v)) l (𝓝 0) := by
    refine squeeze_zero (fun j => vecNormSq_nonneg _ _) (g := fun j =>
      4 * vecNormSq n N r (c' j - c)) (fun j => ?_) (by simpa using (hlim r).const_mul 4)
    have h1 := fp_split h hc (hc' j) hv (hv' j) e (e' j) r le_rfl
    have hd := (hv' j r).sub (hv r)
    have h2 := h.E1 _ _ hd (hv' j r)
    have h3 := h.E1 _ _ (hv r) hd
    have hz := vecNormSq_nonneg (r : ℝ) (v' j - v)
    have hAz := mul_nonneg h.A_nonneg hz
    have h4 := mul_le_mul_of_nonneg_left (hb' j) hAz
    have h5 := mul_le_mul_of_nonneg_left hb hAz
    nlinarith
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k hrk ih =>
    have hlt : r < k + 1 := Nat.lt_succ_of_le hrk
    set V := vecNormSq n N (k + 1 : ℕ) v with hV
    set W := vecNormSq n N k v with hW
    have hA'0 := h.A'_nonneg
    have hB0 := h.Bk_nonneg (k + 1)
    set b := Bk (k + 1)
    have hsm : ∀ᶠ j in l, 8 * A' * vecNormSq n N r (v' j - v) < 1 / 4 := by
      have : Tendsto (fun j => 8 * A' * vecNormSq n N r (v' j - v)) l (𝓝 0) := by
        simpa using base.const_mul (8 * A')
      exact this.eventually_lt_const (by norm_num)
    have hg : Tendsto (fun j => 8 * vecNormSq n N (k + 1 : ℕ) (c' j - c)
        + 4 * (12 * A' * V * vecNormSq n N r (v' j - v)
          + 4 * b * (2 * ρ * vecNormSq n N k (v' j - v)
            + 2 * (vecNormSq n N r (v' j - v) * vecNormSq n N k (v' j - v))
            + 3 * W * vecNormSq n N r (v' j - v) + 2 * ρ * vecNormSq n N r (v' j - v)))) l
        (𝓝 0) := by
      have t1 := (hlim (k + 1)).const_mul 8
      have t2 := base.const_mul (12 * A' * V)
      have t3 := ih.const_mul (2 * ρ)
      have t4 := (base.mul ih).const_mul 2
      have t5 := base.const_mul (3 * W)
      have t6 := base.const_mul (2 * ρ)
      simpa using t1.add ((t2.add ((((t3.add t4).add t5).add t6).const_mul (4 * b))).const_mul 4)
    refine squeeze_zero' (Eventually.of_forall fun j => vecNormSq_nonneg _ _) ?_ hg
    filter_upwards [hsm] with j hj
    have h1 := fp_split h hc (hc' j) hv (hv' j) e (e' j) (k + 1) hlt.le
    have hd := (hv' j (k + 1)).sub (hv (k + 1))
    have h2 := h.E2 (k + 1) hlt _ _ hd (hv' j (k + 1))
    have h3 := h.E2 (k + 1) hlt _ _ (hv (k + 1)) hd
    rw [Nat.add_sub_cancel] at h2 h3
    have hsum : ∀ i : ℕ, vecNormSq n N i (v' j) ≤
        2 * vecNormSq n N i (v' j - v) + 2 * vecNormSq n N i v := fun i => by
      have := vecNormSq_add_le ((hv' j i).sub (hv i)) (hv i)
      rwa [sub_add_cancel] at this
    have s1 := hsum (k + 1)
    have s2 := hsum k
    have hx := vecNormSq_nonneg ((k + 1 : ℕ) : ℝ) (v' j - v)
    have hy := vecNormSq_nonneg (k : ℝ) (v' j - v)
    have hz := vecNormSq_nonneg (r : ℝ) (v' j - v)
    have hbj := hb' j
    generalize vecNormSq n N (k + 1 : ℕ) (v' j - v) = x at *
    generalize vecNormSq n N k (v' j - v) = y at *
    generalize vecNormSq n N r (v' j - v) = z at *
    generalize vecNormSq n N (k + 1 : ℕ) (c' j - c) = d at *
    generalize vecNormSq n N (k + 1 : ℕ) (v' j) = p at *
    generalize vecNormSq n N k (v' j) = q at *
    generalize vecNormSq n N r (v' j) = u at *
    generalize vecNormSq n N r v = u' at *
    have a1 : A' * (x * u + z * p) ≤ A' * (x * ρ + z * (2 * x + 2 * V)) := by gcongr
    have a2 : b * (y * u + z * q + z * u) ≤ b * (y * ρ + z * (2 * y + 2 * W) + z * ρ) := by gcongr
    have a3 : A' * (V * z + u' * x) ≤ A' * (V * z + ρ * x) := by gcongr
    have a4 : b * (W * z + u' * y + u' * z) ≤ b * (W * z + ρ * y + ρ * z) := by gcongr
    have a5 : 4 * A' * ρ * x ≤ 1 / 4 * x := by gcongr
    have a6 : 8 * A' * z * x ≤ 1 / 4 * x := by gcongr
    nlinarith
end NashSel
end P_FP

section P_Coef
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev
open scoped ContDiff
namespace NashSel
variable {n N : ℕ}
abbrev cube (n : ℕ) : Set (Fin n → ℝ) :=
  Icc (0 : Fin n → ℝ) (2 * Real.pi • (1 : Fin n → ℝ))
lemma coeff_decay (hn : 0 < n) {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic2Pi f) (K : ℕ) {δ : ℝ} (h0 : ∀ θ ∈ cube n, ‖f θ‖ ≤ δ)
    (hK : ∀ θ ∈ cube n, ‖(laplacian^[K] f) θ‖ ≤ δ) (m : Fin n → ℤ) :
    weight n (K : ℝ) m * ‖stdFourierCoeff n f m‖ ≤ 2 ^ K * (2 * δ) := by
  set S : ℝ := ∑ j, ((m j : ℝ)) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h0' : ‖stdFourierCoeff n f m‖ ≤ δ := norm_stdFourierCoeff_le h0 m
  have hN : S ^ K * ‖stdFourierCoeff n f m‖ ≤ δ := by
    have h := norm_stdFourierCoeff_le hK m
    rw [stdFourierCoeff_laplacian_iterate hn hf hp K m, norm_mul, norm_pow, norm_neg] at h
    have hcast : ‖∑ j, ((m j : ℂ)) ^ 2‖ = S := by
      have : (∑ j, ((m j : ℂ)) ^ 2) = ((S : ℝ) : ℂ) := by simp [hS]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
    rwa [hcast] at h
  have hw : weight n (K : ℝ) m ≤ 2 ^ K * (1 + S ^ K) := by
    calc weight n (K : ℝ) m = (1 + S) ^ K := by unfold weight; rw [Real.rpow_natCast]
      _ ≤ (2 * max 1 S) ^ K :=
          pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 S, le_max_right 1 S]) K
      _ = 2 ^ K * (max 1 S) ^ K := mul_pow _ _ _
      _ ≤ 2 ^ K * (1 + S ^ K) := by
          gcongr
          rcases le_total 1 S with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hS0 K]
  calc weight n (K : ℝ) m * ‖stdFourierCoeff n f m‖
      ≤ 2 ^ K * (1 + S ^ K) * ‖stdFourierCoeff n f m‖ := by gcongr
    _ = 2 ^ K * (‖stdFourierCoeff n f m‖ + S ^ K * ‖stdFourierCoeff n f m‖) := by ring
    _ ≤ 2 ^ K * (2 * δ) := by gcongr; linarith
lemma sob_le (hn : 0 < n) {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic2Pi f) (k : ℕ) {δ : ℝ} (h0 : ∀ θ ∈ cube n, ‖f θ‖ ≤ δ)
    (hK : ∀ θ ∈ cube n, ‖(laplacian^[k + n] f) θ‖ ≤ δ) :
    sobolevNormSq n k (stdFourierCoeff n f) ≤
      (∑' m : Fin n → ℤ, weight n (-(n : ℝ)) m) * (2 ^ (k + n) * (2 * δ)) ^ 2 := by
  have hs := summable_weight_neg (s := (n : ℝ)) hn (by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith)
  rw [← tsum_mul_right]
  have hb : ∀ m, weight n k m * ‖stdFourierCoeff n f m‖ ^ 2 ≤
      weight n (-(n : ℝ)) m * (2 ^ (k + n) * (2 * δ)) ^ 2 := by
    intro m
    have h := coeff_decay hn hf hp (k + n) h0 hK m
    have hw := weight_pos (n := n) ((k + n : ℕ) : ℝ) m
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow] at h2
    have h3 : weight n (-(n : ℝ)) m * weight n ((k + n : ℕ) : ℝ) m ^ 2 =
        weight n ((k : ℝ) + (k + n : ℕ)) m := by
      rw [sq, weight_mul, weight_mul]; congr 1; push_cast; ring
    have h4 : weight n k m ≤ weight n ((k : ℝ) + (k + n : ℕ)) m :=
      weight_mono (by linarith [(Nat.cast_nonneg (k + n) : (0 : ℝ) ≤ _)]) m
    calc weight n k m * ‖stdFourierCoeff n f m‖ ^ 2
        ≤ weight n ((k : ℝ) + (k + n : ℕ)) m * ‖stdFourierCoeff n f m‖ ^ 2 := by gcongr
      _ = weight n (-(n : ℝ)) m * (weight n ((k + n : ℕ) : ℝ) m ^ 2 *
          ‖stdFourierCoeff n f m‖ ^ 2) := by rw [← h3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (weight_nonneg _ _)
  exact Summable.tsum_le_tsum hb (isRapidDecay_stdFourierCoeff hn hf hp k) (hs.mul_right _)
section
variable {T : Type*} [TopologicalSpace T]
lemma PSOn.laplacian_iter {F : T → (Fin n → ℝ) → ℂ} (hF : PSOn univ F) (K : ℕ) :
    PSOn univ (fun t => laplacian^[K] (F t)) := by
  induction K with
  | zero => simpa using hF
  | succ K ih =>
    simp only [Function.iterate_succ_apply']
    have hpd : ∀ (j : Fin n) {G : T → (Fin n → ℝ) → ℂ}, PSOn univ G →
        PSOn univ (fun t => Sobolev.partialDeriv j (G t)) := fun j G hG =>
      (hG.fderiv isOpen_univ).clm isOpen_univ
        (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ) : Fin n → ℝ))
    exact PSOn.sum isOpen_univ Finset.univ
      (F := fun j t => Sobolev.partialDeriv j (Sobolev.partialDeriv j (laplacian^[K] (F t))))
      fun j _ => hpd j (hpd j ih)
lemma coeff_tendsto (hn : 0 < n) {F : T → (Fin n → ℝ) → ℂ} (hF : PSOn univ F)
    (hp : ∀ t, IsPeriodic2Pi (F t)) (t₀ : T) (k : ℕ) :
    Tendsto (fun t => sobolevNormSq n k (stdFourierCoeff n (F t) - stdFourierCoeff n (F t₀)))
      (𝓝 t₀) (𝓝 0) := by
  have hs : ∀ t, ContDiff ℝ ∞ (F t) := fun t => contDiffOn_univ.1 (hF.smooth t)
  set G : T → (Fin n → ℝ) → ℂ := fun t x => F t x - F t₀ x with hG
  have hGP : PSOn univ G := by
    refine (hF.add isOpen_univ (PSOn.of_const (f := fun x => -F t₀ x) isOpen_univ
      (hs t₀).neg.contDiffOn)).congr isOpen_univ fun t x _ => ?_
    simp [hG, sub_eq_add_neg]
  have hGp : ∀ t, IsPeriodic2Pi (G t) := fun t x m => by simp only [hG]; rw [hp t, hp t₀]
  have hGs : ∀ t, ContDiff ℝ ∞ (G t) := fun t => contDiffOn_univ.1 (hGP.smooth t)
  have hG0 : G t₀ = fun _ => 0 := by funext x; simp [hG]
  have hlap0 : ∀ K x, (laplacian^[K] (G t₀)) x = 0 := by
    intro K
    have : laplacian^[K] (G t₀) = fun _ => 0 := by
      induction K with
      | zero => simpa using hG0
      | succ K ih =>
        rw [Function.iterate_succ_apply', ih]
        funext x
        have pd0 : ∀ j : Fin n, Sobolev.partialDeriv j (fun _ : Fin n → ℝ => (0 : ℂ)) = fun _ => 0 :=
          fun j => by funext y; simp [Sobolev.partialDeriv]
        simp [laplacian, pd0]
    intro x; rw [this]
  have hev : ∀ K : ℕ, ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ cube n, ‖(laplacian^[K] (G t)) x‖ ≤ δ := by
    intro K δ hδ
    have hc := ((hGP.laplacian_iter K).psn 0).continuousOn
    rw [univ_prod_univ, continuousOn_univ] at hc
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have h1 : Tendsto (fun p : T × (Fin n → ℝ) => ‖(laplacian^[K] (G p.1)) p.2‖) (𝓝 (t₀, x))
        (𝓝 0) := by
      have := (hc.norm.tendsto (t₀, x))
      simpa [hlap0] using this
    exact (h1.eventually_lt_const hδ).mono fun p hp => hp.le
  have hdiff : ∀ t, stdFourierCoeff n (F t) - stdFourierCoeff n (F t₀) = stdFourierCoeff n (G t) :=
    fun t => (stdFourierCoeff_sub (hs t).continuous (hs t₀).continuous).symm
  simp only [hdiff]
  set C := (∑' m : Fin n → ℤ, weight n (-(n : ℝ)) m) with hC
  have hC0 : 0 ≤ C := tsum_nonneg fun _ => weight_nonneg _ _
  have hg : Tendsto (fun δ : ℝ => C * (2 ^ (k + n) * (2 * δ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => C * (2 ^ (k + n) * (2 * δ)) ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδε, hδ⟩ := ((hg.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [hev 0 δ hδ, hev (k + n) δ hδ] with t h0 h1
  have := sob_le hn (hGs t) (hGp t) k (by simpa using h0) h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevNormSq_nonneg _ _)]
  exact this.trans_lt hδε
lemma synth_bound (hn : 0 < n) {a : (Fin n → ℤ) → ℂ} (ha : IsRapidDecay n a) (k : ℕ)
    (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ k (fourierSynthesis n a) x‖ ≤ (n : ℝ) ^ k *
      Real.sqrt ((∑' m : Fin n → ℤ, weight n (-(n : ℝ)) m) * sobolevNormSq n ((n + k : ℕ) : ℝ) a) := by
  have hterm : ∀ (j : ℕ) (m : Fin n → ℤ) (θ : Fin n → ℝ),
      ‖iteratedFDeriv ℝ j (fun θ => a m * fourierExp n m θ) θ‖ ≤
        (n : ℝ) ^ j * (weight n (j / 2 : ℝ) m * ‖a m‖) := by
    intro k m θ
    have hsmul : (fun θ => a m * fourierExp n m θ) = a m • fourierExp n m := by
      funext θ; simp [smul_eq_mul]
    have hcd : ContDiffAt ℝ (k : WithTop ℕ∞) (fourierExp n m) θ :=
      ((fourierExp_contDiff m).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [hsmul, iteratedFDeriv_const_smul_apply hcd, norm_smul]
    have h1 : ‖iteratedFDeriv ℝ k (fourierExp n m) θ‖ ≤ ((n : ℝ) * weight n (1 / 2 : ℝ) m) ^ k :=
      (norm_iteratedFDeriv_fourierExp_le m k θ).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_le_weight m) k)
    rw [mul_pow, weight_half_pow] at h1
    calc ‖a m‖ * ‖iteratedFDeriv ℝ k (fourierExp n m) θ‖
        ≤ ‖a m‖ * ((n : ℝ) ^ k * weight n (k / 2 : ℝ) m) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (n : ℝ) ^ k * (weight n (k / 2 : ℝ) m * ‖a m‖) := by ring
  have hsum : ∀ j : ℕ, Summable fun m => (n : ℝ) ^ j * (weight n (j / 2 : ℝ) m * ‖a m‖) :=
    fun j => (summable_weight_mul_norm hn ha (j / 2 : ℝ)).mul_left _
  have h1 : iteratedFDeriv ℝ k (fourierSynthesis n a) x =
      ∑' m, iteratedFDeriv ℝ k (fun θ => a m * fourierExp n m θ) x := by
    have := iteratedFDeriv_tsum (𝕜 := ℝ) (N := (⊤ : ℕ∞))
      (f := fun m θ => a m * fourierExp n m θ)
      (fun m => contDiff_const.mul (fourierExp_contDiff m)) (fun j _ => hsum j)
      (fun j m θ _ => hterm j m θ) (k := k) (by exact_mod_cast le_top)
    exact congrFun this x
  have h2 : ‖iteratedFDeriv ℝ k (fourierSynthesis n a) x‖ ≤
      (n : ℝ) ^ k * ∑' m, weight n (k / 2 : ℝ) m * ‖a m‖ := by
    rw [h1, ← tsum_mul_left]
    exact tsum_of_norm_bounded (hsum k).hasSum fun m => hterm k m x
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnorm : ∀ m : Fin n → ℤ, ‖(weight n (k / 2 : ℝ) m : ℂ) * a m‖ =
      weight n (k / 2 : ℝ) m * ‖a m‖ := by
    intro m; simp [abs_of_nonneg (weight_nonneg (k / 2 : ℝ) m)]
  have hw : ∀ m : Fin n → ℤ, weight n n m * ‖(weight n (k / 2 : ℝ) m : ℂ) * a m‖ ^ 2 =
      weight n ((n + k : ℕ) : ℝ) m * ‖a m‖ ^ 2 := by
    intro m
    have : weight n ((n + k : ℕ) : ℝ) m =
        weight n n m * (weight n (k / 2 : ℝ) m * weight n (k / 2 : ℝ) m) := by
      rw [weight_mul, weight_mul]; congr 1; push_cast; ring
    rw [hnorm, this]; ring
  have hmem : MemSobolev n n (fun m => (weight n (k / 2 : ℝ) m : ℂ) * a m) :=
    (ha ((n + k : ℕ) : ℝ)).congr fun m => (hw m).symm
  have h3 := tsum_norm_sq_le (s := (n : ℝ)) hn (by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith) hmem
  have h4 : sobolevNormSq n n (fun m => (weight n (k / 2 : ℝ) m : ℂ) * a m) =
      sobolevNormSq n ((n + k : ℕ) : ℝ) a := tsum_congr hw
  rw [h4] at h3
  simp only [hnorm] at h3
  exact Real.le_sqrt_of_sq_le h3
lemma synth_psOn (hn : 0 < n) {a : T → (Fin n → ℤ) → ℂ} (ha : ∀ t, IsRapidDecay n (a t))
    (h : ∀ t₀, ∀ k : ℕ, Tendsto (fun t => sobolevNormSq n k (a t - a t₀)) (𝓝 t₀) (𝓝 0)) :
    PSOn univ (fun t => fourierSynthesis n (a t)) := by
  have hs : ∀ t, ContDiff ℝ ∞ (fourierSynthesis n (a t)) := fun t =>
    fourierSynthesis_contDiff hn (ha t)
  refine ⟨fun t => (hs t).contDiffOn, fun k => ?_⟩
  rw [univ_prod_univ, continuousOn_univ, continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have h1 : Tendsto (fun p : T × (Fin n → ℝ) => iteratedFDeriv ℝ k (fourierSynthesis n (a t₀)) p.2)
      (𝓝 (t₀, x₀)) (𝓝 (iteratedFDeriv ℝ k (fourierSynthesis n (a t₀)) x₀)) :=
    (((hs t₀).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      continuous_snd).tendsto (t₀, x₀)
  have h2 : Tendsto (fun p : T × (Fin n → ℝ) => iteratedFDeriv ℝ k (fourierSynthesis n (a p.1)) p.2 -
      iteratedFDeriv ℝ k (fourierSynthesis n (a t₀)) p.2) (𝓝 (t₀, x₀)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => (n : ℝ) ^ k *
      Real.sqrt ((∑' m : Fin n → ℤ, weight n (-(n : ℝ)) m) *
        sobolevNormSq n ((n + k : ℕ) : ℝ) (a p.1 - a t₀))) (fun p => ?_) ?_
    · have hsub : fourierSynthesis n (a p.1 - a t₀) =
          fourierSynthesis n (a p.1) - fourierSynthesis n (a t₀) :=
        fourierSynthesis_sub ((ha p.1).summable_norm hn) ((ha t₀).summable_norm hn)
      have := synth_bound hn ((ha p.1).sub (ha t₀)) k p.2
      rw [show (fun m => a p.1 m - a t₀ m) = a p.1 - a t₀ from rfl, hsub,
        iteratedFDeriv_sub_apply ((hs p.1).contDiffAt.of_le (by exact_mod_cast le_top))
          ((hs t₀).contDiffAt.of_le (by exact_mod_cast le_top))] at this
      exact this
    · have h3 := (h t₀ (n + k)).comp (continuous_fst.tendsto (t₀, x₀))
      have h4 := ((Real.continuous_sqrt.tendsto _).comp
        (h3.const_mul (∑' m : Fin n → ℤ, weight n (-(n : ℝ)) m))).const_mul ((n : ℝ) ^ k)
      simpa using h4
  have h3 := h2.add h1
  simpa [ContinuousAt] using h3
end
end NashSel
end P_Coef

section P_Sqrt
open Topology Matrix
namespace NashSel
variable {n : ℕ}
-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Matrix/FunctionalCalculus.lean
open scoped Matrix.Norms.L2Operator in
theorem continuousOn_matrix_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (cfc f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      {A | A.IsHermitian} := by
  exact ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ)
    (t := {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian})
    f Filter.univ_mem continuousOn_id (fun _ hA ↦ Matrix.IsHermitian.isSelfAdjoint hA)
    hf.continuousOn
open scoped MatrixOrder ComplexOrder in
theorem exists_sqrt (n : ℕ) : ∃ S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn S {A | A.PosSemidef} ∧ ∀ A, A.PosSemidef → (S A)ᵀ * S A = A := by
  refine ⟨cfc Real.sqrt, (continuousOn_matrix_cfc Real.continuous_sqrt).mono
    fun A hA => hA.isHermitian, fun A hA => ?_⟩
  have hsa : IsSelfAdjoint (cfc Real.sqrt A) := cfc_predicate _ _
  have h1 : (cfc Real.sqrt A)ᵀ = cfc Real.sqrt A := by
    have := hsa.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]
  rw [h1, ← h2]
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg
end NashSel
end P_Sqrt

section P_GCont
seal NashEmbedding.bLevel
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n N : ℕ}
theorem gunther_data (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) :
    ∃ ε ρ : ℝ, 0 < ε ∧ 4 * gA n N (bLevel n) (bData n u₀ 0) * ρ ≤ 1 / 4 ∧
      4 * gBTop n N (bLevel n) (bData n u₀ 0) * ρ ≤ 1 / 4 ∧
      ∀ h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, SmoothPeriodic h →
      (∀ x, (h x).IsSymm) → hSize n h < ε →
      ∃ v : VecSeq n N, (∀ k : ℕ, VMem n N k v) ∧
        v = gC (bData n u₀ h) + gB (bData n u₀ 0) v v ∧ vecNormSq n N (bLevel n) v ≤ ρ ∧
        ∀ (x : Fin n → ℝ) (i j : Fin n),
          pderiv i (u₀ + vsynth n v) x ⬝ᵥ pderiv j (u₀ + vsynth n v) x =
            pderiv i u₀ x ⬝ᵥ pderiv j u₀ x + h x i j := by
  set r := bLevel n with hr_def
  have hr2 : 1 + (n : ℝ) / 2 < (r : ℝ) - 2 := bLevel_gt n
  set d₀ : GuntherData n N := bData n u₀ 0 with hd₀
  set A : ℝ := gA n N r d₀ with hA_def
  set A' : ℝ := gBTop n N r d₀ with hA'_def
  set ρ : ℝ := 1 / (16 * A + 16 * A' + 1) with hρ_def
  have hd₀s : d₀.Smooth := bData_smooth hn hu hfree ⟨contDiff_const, fun _ _ => rfl⟩
  have hIter₀ := gunther_iterHyp hn hr2 d₀ hd₀s
  have hA0 : 0 ≤ A := hIter₀.A_nonneg
  have hA'0 : 0 ≤ A' := hIter₀.A'_nonneg
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  have hAρ : 4 * A * ρ ≤ 1 / 4 := by
    rw [hρ_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hA'ρ : 4 * A' * ρ ≤ 1 / 4 := by
    rw [hρ_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨ρ / (4 * cConst n N u₀ + 1), ρ, by
    have := cConst_nonneg (n := n) (N := N) u₀; positivity, hAρ, hA'ρ, fun h hh hsymm hsmall => ?_⟩
  set d : GuntherData n N := bData n u₀ h with hd
  have hds : d.Smooth := bData_smooth hn hu hfree hh
  have hdr : d.Real := bData_real hh
  have hIter : IterHyp n N r (gC d) (gB d) A A' (gBLow n N r d) := gunther_iterHyp hn hr2 d hds
  have hc : 4 * vecNormSq n N r (gC d) ≤ ρ := by
    have h1 := gC_bound hn hu hfree hh
    have h2 := cConst_nonneg (n := n) (N := N) u₀
    have h4 : cConst n N u₀ * hSize n h ≤ cConst n N u₀ * (ρ / (4 * cConst n N u₀ + 1)) :=
      mul_le_mul_of_nonneg_left hsmall.le h2
    have h5 : 4 * (cConst n N u₀ * (ρ / (4 * cConst n N u₀ + 1))) ≤ ρ := by
      have hpos : 0 < 4 * cConst n N u₀ + 1 := by positivity
      have : cConst n N u₀ * (ρ / (4 * cConst n N u₀ + 1)) ≤ ρ / 4 := by
        rw [← mul_div_assoc, div_le_iff₀ hpos]; nlinarith
      linarith
    linarith
  obtain ⟨v, hvmem, hvfix, hvb, hvreal⟩ := exists_fixed_point hIter hρ hAρ
    (hA'ρ.trans (by norm_num)) hc VReal vreal_zero
    (fun v hv => vreal_gT hdr hv) (fun u a hu hlim => vreal_of_tendsto hu hlim)
  refine ⟨v, hvmem, hvfix, hvb, ?_⟩
  have hvrapid : VRapid n N v := vrapid_of_vmem hvmem
  set V := vsynth n v with hV
  have hVsp : SmoothPeriodic V := vsynth_smoothPeriodic hn hvrapid
  have hVW : V = Wfun n u₀ h v := by
    have h1 : vcoeff n V = vcoeff n (Wfun n u₀ h v) := by
      rw [hV, vcoeff_vsynth hn hvrapid hvreal, vcoeff_Wfun hn hu hfree hh hvrapid hvreal, ← hvfix]
    have h2 := congrArg (vsynth n) h1
    rwa [vsynth_vcoeff hn hVsp, vsynth_vcoeff hn (Wfun_smoothPeriodic hn hu hfree hh hvrapid)] at h2
  have hans1 : ∀ i x, V x ⬝ᵥ pderiv i u₀ x = -Ftil n v i x := by
    intro i x; rw [hVW]; exact Wfun_dot_pderiv hfree h v i x
  have hans2 : ∀ i j x, V x ⬝ᵥ pderiv i (pderiv j u₀) x =
      (1 / 2 : ℝ) * (Util n v i j x - h x i j) := by
    intro i j x
    rcases le_or_gt i j with hij | hij
    · rw [hVW]; exact Wfun_dot_pderiv_pderiv hfree h v hij x
    · rw [pderiv_comm hu.smooth i j, hVW, Wfun_dot_pderiv_pderiv hfree h v hij.le x,
        Util_symm j i, (hsymm x).apply j i]
  have hprod := pderiv_dot_pderiv_vsynth hn hvrapid hvreal
  intro x i j
  have hVs := hVsp.smooth
  have hus := hu.smooth
  have hdi : pderiv i (u₀ + V) x = pderiv i u₀ x + pderiv i V x := by
    change pderiv i (fun y => u₀ y + V y) x = _
    rw [pderiv_add hus hVs]
  have hdj : pderiv j (u₀ + V) x = pderiv j u₀ x + pderiv j V x := by
    change pderiv j (fun y => u₀ y + V y) x = _
    rw [pderiv_add hus hVs]
  have hpr_i : pderiv i (fun y => V y ⬝ᵥ pderiv j u₀ y) x
      = pderiv i V x ⬝ᵥ pderiv j u₀ x + V x ⬝ᵥ pderiv i (pderiv j u₀) x :=
    pderiv_dotProduct hVs (pderiv_contDiff hus j) i x
  have hpr_j : pderiv j (fun y => V y ⬝ᵥ pderiv i u₀ y) x
      = pderiv j V x ⬝ᵥ pderiv i u₀ x + V x ⬝ᵥ pderiv j (pderiv i u₀) x :=
    pderiv_dotProduct hVs (pderiv_contDiff hus i) j x
  have hfun_j : (fun y => V y ⬝ᵥ pderiv j u₀ y) = fun y => -Ftil n v j y := funext fun y =>
      hans1 j y
  have hfun_i : (fun y => V y ⬝ᵥ pderiv i u₀ y) = fun y => -Ftil n v i y := funext fun y =>
      hans1 i y
  rw [hfun_j, pderiv_neg (Ftil n v j)] at hpr_i
  rw [hfun_i, pderiv_neg (Ftil n v i)] at hpr_j
  simp only at hpr_i hpr_j
  rw [hans2 i j x] at hpr_i
  rw [hans2 j i x, Util_symm j i, (hsymm x).apply i j] at hpr_j
  rw [hdi, hdj, add_dotProduct, dotProduct_add, dotProduct_add, hprod i j x]
  have hcomm : pderiv i u₀ x ⬝ᵥ pderiv j V x = pderiv j V x ⬝ᵥ pderiv i u₀ x := dotProduct_comm _ _
  rw [hcomm]
  linarith [hpr_i, hpr_j]
section
variable {T : Type*} [TopologicalSpace T]
lemma gC_tendsto (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) {h : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hh : ∀ t, SmoothPeriodic (h t)) (hP : ∀ i j, PSOn univ (fun t x => h t x i j)) (t₀ : T)
    (k : ℕ) :
    Tendsto (fun t => vecNormSq n N k (gC (bData n u₀ (h t)) - gC (bData n u₀ (h t₀)))) (𝓝 t₀)
      (𝓝 0) := by
  have h0 : VRapid n N (0 : VecSeq n N) := vrapid_of_vmem fun k => vmem_zero _
  have hW : ∀ t, vcoeff n (Wfun n u₀ (h t) 0) = gC (bData n u₀ (h t)) + gB (bData n u₀ 0) 0 0 :=
    fun t => vcoeff_Wfun hn hu hfree (hh t) h0 vreal_zero
  have hd : ∀ t, gC (bData n u₀ (h t)) - gC (bData n u₀ (h t₀)) =
      vcoeff n (Wfun n u₀ (h t) 0) - vcoeff n (Wfun n u₀ (h t₀) 0) := fun t => by
    rw [hW, hW]; abel
  simp only [hd, vecNormSq]
  have hs : ∀ t, SmoothPeriodic (Wfun n u₀ (h t) 0) := fun t =>
    Wfun_smoothPeriodic hn hu hfree (hh t) h0
  have hsum : Tendsto (fun t => ∑ α, sobolevNormSq n k
      (vcoeff n (Wfun n u₀ (h t) 0) α - vcoeff n (Wfun n u₀ (h t₀) 0) α)) (𝓝 t₀)
      (𝓝 (∑ _α : Fin N, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun α _ => ?_
    refine coeff_tendsto hn (F := fun t x => ((Wfun n u₀ (h t) 0 x α : ℝ) : ℂ)) ?_ ?_ t₀ k
    · refine PSOn.clm isOpen_univ Complex.ofRealCLM (F := fun t x => Wfun n u₀ (h t) 0 x α) ?_
      have e : ∀ (t : T) x, Wfun n u₀ (h t) 0 x α = -(∑ i, Ftil n (0 : VecSeq n N) i x * dualA u₀ i x α) +
          ∑ pq ∈ pairs n, ((1 / 2 : ℝ) * (Util n (0 : VecSeq n N) pq.1 pq.2 x + -1 * h t x pq.1 pq.2)) *
            dualB u₀ pq.1 pq.2 x α := by
        intro t x
        simp [Wfun, Finset.sum_apply, sub_eq_add_neg]
      have cc : ∀ {f : (Fin n → ℝ) → ℝ}, ContDiff ℝ ∞ f → PSOn univ (fun _ : T => f) :=
        fun hf => PSOn.of_const isOpen_univ hf.contDiffOn
      have hAs : ∀ i, ContDiff ℝ ∞ (fun x => dualA u₀ i x α) := fun i =>
        contDiff_pi.1 (dualA_smoothPeriodic hu hfree i).smooth α
      have hBs : ∀ p q, ContDiff ℝ ∞ (fun x => dualB u₀ p q x α) := fun p q =>
        contDiff_pi.1 (dualB_smoothPeriodic hu hfree p q).smooth α
      have p1 : PSOn univ (fun (_ : T) x => -(∑ i, Ftil n (0 : VecSeq n N) i x * dualA u₀ i x α)) :=
        cc (ContDiff.sum fun i _ => (Ftil_smoothPeriodic hn h0 i).smooth.mul (hAs i)).neg
      have p2 : ∀ pq : Fin n × Fin n, PSOn univ (fun (t : T) x =>
          ((1 / 2 : ℝ) * (Util n (0 : VecSeq n N) pq.1 pq.2 x + -1 * h t x pq.1 pq.2)) *
            dualB u₀ pq.1 pq.2 x α) := fun pq => by
        have q0 : PSOn univ (fun (_ : T) (_ : Fin n → ℝ) => (-1 : ℝ)) := PSOn.scalar continuous_const
        have q1 : PSOn univ (fun (_ : T) (_ : Fin n → ℝ) => (1 / 2 : ℝ)) := PSOn.scalar continuous_const
        have q2 : PSOn univ (fun (_ : T) x => Util n (0 : VecSeq n N) pq.1 pq.2 x) :=
          cc (Util_smoothPeriodic hn h0 _ _).smooth
        have q3 := q0.mul isOpen_univ (hP pq.1 pq.2)
        have q4 := q1.mul isOpen_univ (q2.add isOpen_univ q3)
        exact q4.mul isOpen_univ (cc (hBs pq.1 pq.2))
      have p3 := PSOn.sum isOpen_univ (pairs n) fun pq _ => p2 pq
      exact (p1.add isOpen_univ p3).congr isOpen_univ fun t x _ => (e t x).symm
    · intro t x m
      simp only [(hs t).periodic x m]
  simpa using hsum
theorem gunther_cont (hn : 0 < n) {u₀ : (Fin n → ℝ) → (Fin N → ℝ)} (hu : SmoothPeriodic u₀)
    (hfree : IsFree u₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ S : ((Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) → (Fin n → ℝ) → (Fin N → ℝ),
      (∀ h, SmoothPeriodic h → (∀ x, (h x).IsSymm) → hSize n h < ε → SmoothPeriodic (S h) ∧
        ∀ (x : Fin n → ℝ) (i j : Fin n), pderiv i (u₀ + S h) x ⬝ᵥ pderiv j (u₀ + S h) x =
          pderiv i u₀ x ⬝ᵥ pderiv j u₀ x + h x i j) ∧
      ∀ h : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, (∀ t, SmoothPeriodic (h t)) →
        (∀ t x, (h t x).IsSymm) → (∀ t, hSize n (h t) < ε) →
        (∀ i j, PSOn univ (fun t x => h t x i j)) → PSOn univ (fun t => S (h t)) := by
  classical
  obtain ⟨ε, ρ, hε, hA, hA', H⟩ := gunther_data hn hu hfree
  choose! v hv1 hv2 hv3 hv4 using H
  refine ⟨ε, hε, fun h => vsynth n (v h), fun h a b c =>
    ⟨vsynth_smoothPeriodic hn (vrapid_of_vmem (hv1 h a b c)), hv4 h a b c⟩, ?_⟩
  intro h hh hsy hsz hP
  have hr2 : 1 + (n : ℝ) / 2 < (bLevel n : ℝ) - 2 := bLevel_gt n
  have hd₀s : (bData n u₀ 0).Smooth := bData_smooth hn hu hfree ⟨contDiff_const, fun _ _ => rfl⟩
  have hI := gunther_iterHyp hn hr2 (bData n u₀ 0) hd₀s
  have hcm : ∀ t, ∀ k : ℕ, VMem n N k (gC (bData n u₀ (h t))) := fun t =>
    gC_mem hn (r := bLevel n) (by linarith) _ (bData_smooth hn hu hfree (hh t))
  have hvm := fun t => hv1 (h t) (hh t) (hsy t) (hsz t)
  have hr : ∀ t, VRapid n N (v (h t)) := fun t => vrapid_of_vmem (hvm t)
  have key : ∀ t₀, ∀ k : ℕ, Tendsto (fun t => vecNormSq n N k (v (h t) - v (h t₀))) (𝓝 t₀) (𝓝 0) := by
    intro t₀ k
    have h1 := fp_tendsto (l := 𝓝 t₀) hI hA hA' (hcm t₀) hcm (hvm t₀) hvm
      (hv2 _ (hh t₀) (hsy t₀) (hsz t₀)) (fun t => hv2 _ (hh t) (hsy t) (hsz t))
      (hv3 _ (hh t₀) (hsy t₀) (hsz t₀)) (fun t => hv3 _ (hh t) (hsy t) (hsz t))
      (fun k => gC_tendsto hn hu hfree hh hP t₀ k) (max k (bLevel n)) (le_max_right _ _)
    refine squeeze_zero (fun t => vecNormSq_nonneg _ _) (fun t => ?_) h1
    exact vecNormSq_mono ((hvm t _).sub (hvm t₀ _)) (by exact_mod_cast le_max_left _ _)
  refine PSOn.pi isOpen_univ fun α => ?_
  refine PSOn.clm isOpen_univ Complex.reCLM (F := fun t => fourierSynthesis n (v (h t) α)) ?_
  refine synth_psOn hn (fun t => hr t α) fun t₀ k => ?_
  refine squeeze_zero (fun t => sobolevNormSq_nonneg _ _) (fun t => ?_) (key t₀ k)
  exact sobolevNormSq_le_vecNormSq (k : ℝ) (v (h t) - v (h t₀)) α
end
end NashSel
end P_GCont

section P_Cut
open Filter Topology Set
open scoped ContDiff
namespace NashSel
lemma exists_AB : ∃ A B : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ (∀ c, A c ^ 2 + B c ^ 2 = 1) ∧
    (∀ c ≤ -(1 / 2), A c = 0) ∧ (∀ c, 1 / 2 ≤ c → B c = 0) := by
  refine ⟨fun c => Real.sin (Real.pi / 2 * Real.smoothTransition (c + 1 / 2)),
    fun c => Real.cos (Real.pi / 2 * Real.smoothTransition (c + 1 / 2)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_sin.comp (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))
  · exact Real.contDiff_cos.comp (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))
  · exact fun c => Real.sin_sq_add_cos_sq _
  · intro c hc
    simp only [Real.smoothTransition.zero_of_nonpos (show c + 1 / 2 ≤ 0 by linarith), mul_zero, Real.sin_zero]
  · intro c hc
    simp only [Real.smoothTransition.one_of_one_le (show 1 ≤ c + 1 / 2 by linarith), mul_one, Real.cos_pi_div_two]
noncomputable def ctr (b : Bool) (s : ℝ) : ℝ := if b then (⌊s⌋ : ℝ) + 1 / 2 else (round s : ℝ)
lemma ctr_add_int (b : Bool) (s : ℝ) (k : ℤ) : ctr b (s + k) = ctr b s + k := by
  cases b
  · simp [ctr, round_add_intCast]
  · simp only [ctr, if_true, Int.floor_add_intCast, Int.cast_add]; ring
lemma abs_sub_ctr (b : Bool) (s : ℝ) : |s - ctr b s| ≤ 1 / 2 := by
  cases b
  · simpa [ctr] using abs_sub_round s
  · simp only [ctr, if_true]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s]
def bad (b : Bool) : ℝ := if b then 1 else -1
lemma ctr_locally_const (b : Bool) (s : ℝ) (h : Real.cos (2 * Real.pi * s) ≠ bad b) :
    ∀ᶠ s' in 𝓝 s, ctr b s' = ctr b s := by
  cases b
  ·
    have h1 : ∀ k : ℤ, s + 1 / 2 ≠ k := by
      rintro k hk
      refine h ?_
      have : 2 * Real.pi * s = (k : ℝ) * (2 * Real.pi) - Real.pi := by
        rw [show s = k - 1 / 2 by linarith]; ring
      simp [this, bad, Real.cos_int_mul_two_pi_sub_pi]
    have hlt : (⌊s + 1 / 2⌋ : ℝ) < s + 1 / 2 := lt_of_le_of_ne (Int.floor_le _) (h1 _).symm
    have hU : Ioo ((⌊s + 1 / 2⌋ : ℝ) - 1 / 2) (⌊s + 1 / 2⌋ + 1 / 2) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith) (by linarith [Int.lt_floor_add_one (s + 1 / 2)])
    filter_upwards [hU] with s' hs'
    simp only [ctr, Bool.false_eq_true, if_false, round_eq]
    rw [show ⌊s' + 1 / 2⌋ = ⌊s + 1 / 2⌋ from
      Int.floor_eq_iff.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
  · have h1 : ∀ k : ℤ, s ≠ k := by
      rintro k hk
      refine h ?_
      have : 2 * Real.pi * s = (k : ℝ) * (2 * Real.pi) := by rw [hk]; ring
      simp [this, bad, Real.cos_int_mul_two_pi]
    have hlt : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le _) (h1 _).symm
    filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one s)] with s' hs'
    simp only [ctr, if_true]
    rw [show ⌊s'⌋ = ⌊s⌋ from Int.floor_eq_iff.2 ⟨hs'.1.le, hs'.2⟩]
lemma exists_cut : ∃ χ : Bool → ℝ → ℝ, (∀ b, ContDiff ℝ ∞ (χ b)) ∧
    (∀ s, ∑ b, χ b s ^ 2 = 1) ∧ (∀ b s (k : ℤ), χ b (s + k) = χ b s) ∧
    (∀ b s, (∀ᶠ s' in 𝓝 s, ctr b s' = ctr b s) ∨ ∀ᶠ s' in 𝓝 s, χ b s' = 0) := by
  obtain ⟨A, B, hA, hB, hAB, hA0, hB0⟩ := exists_AB
  have hcos : ContDiff ℝ ∞ (fun s : ℝ => Real.cos (2 * Real.pi * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  refine ⟨fun b s => if b then B (Real.cos (2 * Real.pi * s)) else A (Real.cos (2 * Real.pi * s)),
    ?_, ?_, ?_, ?_⟩
  · intro b; cases b
    · simpa [Function.comp_def] using hA.comp hcos
    · simpa [Function.comp_def] using hB.comp hcos
  · intro s
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    linarith [hAB (Real.cos (2 * Real.pi * s))]
  · intro b s k
    have : 2 * Real.pi * (s + k) = 2 * Real.pi * s + k * (2 * Real.pi) := by ring
    simp only [this, Real.cos_add_int_mul_two_pi]
  · intro b s
    by_cases h : Real.cos (2 * Real.pi * s) = bad b
    · right
      cases b
      · have : ∀ᶠ s' in 𝓝 s, Real.cos (2 * Real.pi * s') < -(1 / 2) :=
          hcos.continuous.continuousAt.eventually_lt_const (by beta_reduce; rw [h]; norm_num [bad])
        filter_upwards [this] with s' hs'
        simpa using hA0 _ hs'.le
      · have : ∀ᶠ s' in 𝓝 s, 1 / 2 < Real.cos (2 * Real.pi * s') :=
          hcos.continuous.continuousAt.eventually_const_lt (by beta_reduce; rw [h]; norm_num [bad])
        filter_upwards [this] with s' hs'
        simpa using hB0 _ hs'.le
    · exact Or.inl (ctr_locally_const b s h)
lemma psOn_of_locally₂ {T : Type*} [TopologicalSpace T] {E V : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : T → E → V}
    (h : ∀ t₀ x₀, ∃ N ∈ 𝓝 t₀, ∃ O : Set E, IsOpen O ∧ x₀ ∈ O ∧ ∃ G : T → E → V, PSOn O G ∧
      ∀ t ∈ N, EqOn (F t) (G t) O) : PSOn univ F := by
  refine ⟨fun t => ?_, fun k => ?_⟩
  · intro x _
    obtain ⟨N, hN, O, hO, hx, G, hG, he⟩ := h t x
    refine ContDiffAt.contDiffWithinAt ?_
    refine (hG.contDiffAt hO t hx).congr_of_eventuallyEq ?_
    exact (he t (mem_of_mem_nhds hN)).eventuallyEq_of_mem (hO.mem_nhds hx)
  · rw [univ_prod_univ, continuousOn_univ, continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    obtain ⟨N, hN, O, hO, hx, G, hG, he⟩ := h t x
    have h1 := (hG.cont k).continuousAt (x := (t, x))
      (prod_mem_nhds univ_mem (hO.mem_nhds hx))
    refine h1.congr ?_
    filter_upwards [prod_mem_nhds hN (hO.mem_nhds hx)] with p hp
    have : F p.1 =ᶠ[𝓝 p.2] G p.1 := (he p.1 hp.1).eventuallyEq_of_mem (hO.mem_nhds hp.2)
    exact ((this.iteratedFDeriv ℝ k).eq_of_nhds).symm
end NashSel
end P_Cut

section P_Tor
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
noncomputable def sc (m : ℕ) (s : ℝ) : ℝ := m * s / (2 * Real.pi)
lemma sc_shift {m : ℕ} (s : ℝ) (k : ℤ) :
    sc m (s + 2 * Real.pi * k) = sc m s + ((m * k : ℤ) : ℝ) := by
  have := Real.pi_pos.ne'
  simp only [sc]; push_cast; field_simp
lemma sc_contDiff (m : ℕ) : ContDiff ℝ ∞ (sc m) :=
  (contDiff_const.mul contDiff_id).div_const _
noncomputable def cen (m : ℕ) (c : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun a => 2 * Real.pi / m * ctr (c a) (sc m (x a))
noncomputable def cutf (χ : Bool → ℝ → ℝ) (m : ℕ) (c : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∏ a, χ (c a) (sc m (x a))
lemma cen_shift {m : ℕ} (hm : 0 < m) (c : Fin n → Bool) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    cen m c (x + periodicShift n k) = cen m c x + periodicShift n k := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  funext a
  simp only [cen, Pi.add_apply, periodicShift, sc_shift, ctr_add_int]
  push_cast; field_simp
lemma abs_sub_cen {m : ℕ} (hm : 0 < m) (c : Fin n → Bool) (x : Fin n → ℝ) (a : Fin n) :
    |x a - cen m c x a| ≤ Real.pi / m := by
  have hm' : (0 : ℝ) < m := by positivity
  have h := abs_sub_ctr (c a) (sc m (x a))
  have hx : x a = 2 * Real.pi / m * sc m (x a) := by
    have := Real.pi_pos.ne'
    simp only [sc]; field_simp
  have : x a - cen m c x a = 2 * Real.pi / m * (sc m (x a) - ctr (c a) (sc m (x a))) := by
    rw [cen, mul_sub, ← hx]
  rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / m)]
  calc 2 * Real.pi / m * |sc m (x a) - ctr (c a) (sc m (x a))| ≤ 2 * Real.pi / m * (1 / 2) := by
        gcongr
    _ = Real.pi / m := by ring
section
variable {χ : Bool → ℝ → ℝ} (h1 : ∀ b, ContDiff ℝ ∞ (χ b)) (h2 : ∀ s, ∑ b, χ b s ^ 2 = 1)
  (h3 : ∀ b s (k : ℤ), χ b (s + k) = χ b s)
  (h4 : ∀ b s, (∀ᶠ s' in 𝓝 s, ctr b s' = ctr b s) ∨ ∀ᶠ s' in 𝓝 s, χ b s' = 0)
include h1 in
lemma cutf_contDiff (m : ℕ) (c : Fin n → Bool) : ContDiff ℝ ∞ (cutf χ m c) := by
  unfold cutf
  exact contDiff_prod fun a _ => (h1 _).comp ((sc_contDiff m).comp (contDiff_apply ℝ ℝ a))
include h2 in
lemma cutf_sum (m : ℕ) (x : Fin n → ℝ) : ∑ c : Fin n → Bool, cutf χ m c x ^ 2 = 1 := by
  simp only [cutf, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (a : Fin n) (b : Bool) => χ b (sc m (x a)) ^ 2)]
  refine Finset.prod_eq_one fun a _ => ?_
  exact h2 _
include h3 in
lemma cutf_shift (m : ℕ) (c : Fin n → Bool) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    cutf χ m c (x + periodicShift n k) = cutf χ m c x := by
  simp only [cutf, Pi.add_apply, periodicShift, sc_shift, h3]
include h4 in
lemma cen_or (m : ℕ) (c : Fin n → Bool) (x : Fin n → ℝ) :
    (∀ᶠ y in 𝓝 x, cen m c y = cen m c x) ∨ ∀ᶠ y in 𝓝 x, cutf χ m c y = 0 := by
  have hc : ∀ a, Tendsto (fun y : Fin n → ℝ => sc m (y a)) (𝓝 x) (𝓝 (sc m (x a))) := fun a =>
    ((sc_contDiff m).continuous.comp (continuous_apply a)).tendsto x
  by_cases h : ∀ a, ∀ᶠ s' in 𝓝 (sc m (x a)), ctr (c a) s' = ctr (c a) (sc m (x a))
  · left
    filter_upwards [eventually_all.2 fun a => (hc a).eventually (h a)] with y hy
    funext a; simp only [cen, hy a]
  · right
    obtain ⟨a, ha⟩ := not_forall.1 h
    filter_upwards [(hc a).eventually ((h4 (c a) (sc m (x a))).resolve_left ha)] with y hy
    exact Finset.prod_eq_zero (Finset.mem_univ a) hy
include h1 h4 in
lemma glue_psOn (m : ℕ) (c : Fin n → Bool) {H : T → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hH : ∀ p, PSOn univ (fun t x => H t p x)) :
    PSOn univ (fun t x => cutf χ m c x * H t (cen m c x) x) := by
  refine psOn_of_locally₂ fun t₀ x₀ => ⟨univ, univ_mem, ?_⟩
  rcases cen_or h4 m c x₀ with h | h
  · obtain ⟨O, hO, hOo, hx⟩ := eventually_nhds_iff.1 h
    refine ⟨O, hOo, hx, fun t x => cutf χ m c x * H t (cen m c x₀) x, ?_, fun t _ x hx => ?_⟩
    · exact ((PSOn.of_const isOpen_univ (cutf_contDiff h1 m c).contDiffOn).mul isOpen_univ
        (hH _)).mono (subset_univ _)
    · simp only [hO x hx]
  · obtain ⟨O, hO, hOo, hx⟩ := eventually_nhds_iff.1 h
    refine ⟨O, hOo, hx, fun _ _ => 0, PSOn.scalar continuous_const, fun t _ x hx => ?_⟩
    simp only [hO x hx, zero_mul]
end
lemma pair_gram {ξ P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hξ : DifferentiableAt ℝ ξ x)
    (hP : DifferentiableAt ℝ P x) {l : ℝ} (hl : l ≠ 0) (i j : Fin n) :
    pderiv i (fun y => ξ y * (l⁻¹ * Real.cos (l * P y))) x *
        pderiv j (fun y => ξ y * (l⁻¹ * Real.cos (l * P y))) x +
      pderiv i (fun y => ξ y * (l⁻¹ * Real.sin (l * P y))) x *
        pderiv j (fun y => ξ y * (l⁻¹ * Real.sin (l * P y))) x =
      ξ x ^ 2 * (pderiv i P x * pderiv j P x) + l⁻¹ ^ 2 * (pderiv i ξ x * pderiv j ξ x) := by
  have hc : ∀ a, pderiv a (fun y => ξ y * (l⁻¹ * Real.cos (l * P y))) x =
      l⁻¹ * Real.cos (l * P x) * pderiv a ξ x - ξ x * Real.sin (l * P x) * pderiv a P x := by
    intro a
    have h := (hξ.hasFDerivAt.mul (((hP.hasFDerivAt.const_mul l).cos).const_mul l⁻¹)).fderiv
    simp only [pderiv]
    rw [show (fun y => ξ y * (l⁻¹ * Real.cos (l * P y))) = ξ * fun y => l⁻¹ * Real.cos (l * P y) from rfl, h]
    simp [smul_eq_mul]
    field_simp
    ring
  have hs : ∀ a, pderiv a (fun y => ξ y * (l⁻¹ * Real.sin (l * P y))) x =
      l⁻¹ * Real.sin (l * P x) * pderiv a ξ x + ξ x * Real.cos (l * P x) * pderiv a P x := by
    intro a
    have h := (hξ.hasFDerivAt.mul (((hP.hasFDerivAt.const_mul l).sin).const_mul l⁻¹)).fderiv
    simp only [pderiv]
    rw [show (fun y => ξ y * (l⁻¹ * Real.sin (l * P y))) = ξ * fun y => l⁻¹ * Real.sin (l * P y) from rfl, h]
    simp [smul_eq_mul]
    field_simp
    ring
  rw [hc, hc, hs, hs]
  linear_combination (l⁻¹ ^ 2 * pderiv i ξ x * pderiv j ξ x + ξ x ^ 2 * pderiv i P x * pderiv j P x) *
    Real.sin_sq_add_cos_sq (l * P x)
end NashSel
end P_Tor

section P_TorB
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
noncomputable def phase (s : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (p x : Fin n → ℝ) : ℝ :=
  ∑ b, s a b * Real.sin (x b - p b)
lemma phase_contDiff (s : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (p : Fin n → ℝ) :
    ContDiff ℝ ∞ (phase s a p) := by
  unfold phase
  exact ContDiff.sum fun b _ => contDiff_const.mul
    (Real.contDiff_sin.comp ((contDiff_apply ℝ ℝ b).sub contDiff_const))
lemma pderiv_phase (s : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) (p x : Fin n → ℝ) (i : Fin n) :
    pderiv i (phase s a p) x = s a i * Real.cos (x i - p i) := by
  have h : HasFDerivAt (phase s a p) (∑ b, s a b • (Real.cos (x b - p b) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b))) x := by
    unfold phase
    exact HasFDerivAt.fun_sum fun b _ =>
      (((hasFDerivAt_apply (𝕜 := ℝ) b x).sub_const (p b)).sin).const_mul (s a b)
  simp only [pderiv]
  rw [h.fderiv]
  simp [Pi.single_apply]
lemma pderiv_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : (Fin n → ℝ) → V} {x : Fin n → ℝ} (h : ∀ᶠ y in 𝓝 x, f y = g y) (i : Fin n) :
    pderiv i f x = pderiv i g x := by
  simp only [pderiv]
  rw [Filter.EventuallyEq.fderiv_eq h]
lemma pderiv_zero' (x : Fin n → ℝ) (i : Fin n) :
    pderiv i (fun _ : Fin n → ℝ => (0 : ℝ)) x = 0 := by simp [pderiv]
noncomputable def osc (χ : Bool → ℝ → ℝ) (m : ℕ) (l : ℝ)
    (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (e : (Fin n → Bool) × Fin n × Bool)
    (x : Fin n → ℝ) : ℝ :=
  cutf χ m e.1 x * (l⁻¹ * (if e.2.2 then Real.cos (l * phase (s (cen m e.1 x)) e.2.1 (cen m e.1 x) x)
    else Real.sin (l * phase (s (cen m e.1 x)) e.2.1 (cen m e.1 x) x)))
section
variable {χ : Bool → ℝ → ℝ} (h1 : ∀ b, ContDiff ℝ ∞ (χ b)) (h2 : ∀ s, ∑ b, χ b s ^ 2 = 1)
  (h3 : ∀ b s (k : ℤ), χ b (s + k) = χ b s)
  (h4 : ∀ b s, (∀ᶠ s' in 𝓝 s, ctr b s' = ctr b s) ∨ ∀ᶠ s' in 𝓝 s, χ b s' = 0)
include h1 h4 in
lemma osc_gram (m : ℕ) {l : ℝ} (hl : l ≠ 0) (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    ∑ e, pderiv i (osc χ m l s e) x * pderiv j (osc χ m l s e) x =
      ∑ c, (cutf χ m c x ^ 2 * (Real.cos (x i - cen m c x i) *
        ((s (cen m c x))ᵀ * s (cen m c x)) i j * Real.cos (x j - cen m c x j))) +
      l⁻¹ ^ 2 * (n * ∑ c, pderiv i (cutf χ m c) x * pderiv j (cutf χ m c) x) := by
  have key : ∀ (c : Fin n → Bool) (a : Fin n),
      pderiv i (osc χ m l s (c, a, true)) x * pderiv j (osc χ m l s (c, a, true)) x +
      pderiv i (osc χ m l s (c, a, false)) x * pderiv j (osc χ m l s (c, a, false)) x =
      cutf χ m c x ^ 2 * ((s (cen m c x) a i * Real.cos (x i - cen m c x i)) *
        (s (cen m c x) a j * Real.cos (x j - cen m c x j))) +
      l⁻¹ ^ 2 * (pderiv i (cutf χ m c) x * pderiv j (cutf χ m c) x) := by
    intro c a
    rcases cen_or h4 m c x with h | h
    · have e1 : ∀ᶠ y in 𝓝 x, osc χ m l s (c, a, true) y = cutf χ m c y *
          (l⁻¹ * Real.cos (l * phase (s (cen m c x)) a (cen m c x) y)) :=
        h.mono fun y hy => by simp only [osc, hy, if_true]
      have e2 : ∀ᶠ y in 𝓝 x, osc χ m l s (c, a, false) y = cutf χ m c y *
          (l⁻¹ * Real.sin (l * phase (s (cen m c x)) a (cen m c x) y)) :=
        h.mono fun y hy => by simp only [osc, hy, Bool.false_eq_true, if_false]
      rw [pderiv_congr e1, pderiv_congr e1, pderiv_congr e2, pderiv_congr e2,
        pair_gram ((cutf_contDiff h1 m c).differentiable (by simp) x)
          ((phase_contDiff _ a _).differentiable (by simp) x) hl, pderiv_phase, pderiv_phase]
    · have e1 : ∀ b, ∀ᶠ y in 𝓝 x, osc χ m l s (c, a, b) y = 0 := fun b =>
        h.mono fun y hy => by simp only [osc, hy, zero_mul]
      simp only [pderiv_congr (e1 _), pderiv_congr h, pderiv_zero', h.self_of_nhds]
      ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, key, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
include h1 h4 in
lemma osc_psOn (m : ℕ) {l : T → ℝ} (hl : Continuous l) (hl0 : ∀ t, l t ≠ 0)
    {s : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hs : ∀ p a b, Continuous fun t => s t p a b)
    (e : (Fin n → Bool) × Fin n × Bool) : PSOn univ (fun t x => osc χ m (l t) (s t) e x) := by
  obtain ⟨c, a, b⟩ := e
  have hph : ∀ p, PSOn univ (fun t x => l t * phase (s t p) a p x) := fun p => by
    have q1 : ∀ b, PSOn univ (fun (_ : T) (x : Fin n → ℝ) => Real.sin (x b - p b)) := fun b =>
      PSOn.of_const isOpen_univ
        (Real.contDiff_sin.comp ((contDiff_apply ℝ ℝ b).sub contDiff_const)).contDiffOn
    have q2 : ∀ b, PSOn univ (fun (t : T) (x : Fin n → ℝ) => s t p a b * Real.sin (x b - p b)) :=
      fun b => (PSOn.scalar (hs p a b)).mul isOpen_univ (q1 b)
    have q3 := PSOn.sum isOpen_univ Finset.univ fun b _ => q2 b
    exact (PSOn.scalar hl).mul isOpen_univ q3
  have hli : PSOn univ (fun t (_ : Fin n → ℝ) => (l t)⁻¹) := PSOn.scalar (hl.inv₀ hl0)
  have g : ∀ trig : ℝ → ℝ, ContDiff ℝ ∞ trig → PSOn univ (fun t x => cutf χ m c x *
      ((l t)⁻¹ * trig (l t * phase (s t (cen m c x)) a (cen m c x) x))) := fun trig ht => by
    have q : ∀ p, PSOn univ (fun t x => (l t)⁻¹ * trig (l t * phase (s t p) a p x)) := fun p =>
      hli.mul isOpen_univ (PSOn.comp (Φ := fun _ => trig) isOpen_univ isOpen_univ
        (PSOn.of_const isOpen_univ ht.contDiffOn) (hph p) fun _ _ _ => trivial)
    exact glue_psOn h1 h4 m c (H := fun t p x => (l t)⁻¹ * trig (l t * phase (s t p) a p x)) q
  cases b
  · exact (g Real.sin Real.contDiff_sin).congr isOpen_univ fun t x _ => by
      simp only [osc, Bool.false_eq_true, if_false]
  · exact (g Real.cos Real.contDiff_cos).congr isOpen_univ fun t x _ => by
      simp only [osc, if_true]
include h3 in
lemma osc_shift {m : ℕ} (hm : 0 < m) (l : ℝ) {s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hs : IsPeriodic2Pi s) (e : (Fin n → Bool) × Fin n × Bool) :
    IsPeriodic2Pi (osc χ m l s e) := by
  intro x k
  have : ∀ (S : Matrix (Fin n) (Fin n) ℝ) a (p : Fin n → ℝ),
      phase S a (p + periodicShift n k) (x + periodicShift n k) = phase S a p x := by
    intro S a p; simp only [phase, Pi.add_apply, add_sub_add_right_eq_sub]
  simp only [osc, cutf_shift h3, cen_shift hm, hs _ k, this]
end
end NashSel
end P_TorB

section P_TorC
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
lemma exists_sqrt_ext : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ r, 1 / 2 ≤ r → φ r ^ 2 = r := by
  have hpos : ∀ r : ℝ, 0 < Real.smoothTransition (4 * r - 1) * r +
      (1 - Real.smoothTransition (4 * r - 1)) := fun r => by
    rcases le_or_gt r (1 / 4) with h | h
    · simp only [Real.smoothTransition.zero_of_nonpos (show 4 * r - 1 ≤ 0 by linarith)]; norm_num
    · nlinarith [Real.smoothTransition.nonneg (4 * r - 1), Real.smoothTransition.le_one (4 * r - 1)]
  have hst : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (4 * r - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun r => Real.sqrt (Real.smoothTransition (4 * r - 1) * r +
      (1 - Real.smoothTransition (4 * r - 1))), ?_, fun r hr => ?_⟩
  · exact ((hst.mul contDiff_id).add (contDiff_const.sub hst)).sqrt fun r => (hpos r).ne'
  · rw [Real.sq_sqrt (hpos r).le, Real.smoothTransition.one_of_one_le (by linarith)]; ring
lemma exists_shift_mem_cube (x : Fin n → ℝ) : ∃ k : Fin n → ℤ, x + periodicShift n k ∈
    Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi) := by
  have hp := Real.two_pi_pos
  refine ⟨fun a => -⌊x a / (2 * Real.pi)⌋, ?_, ?_⟩ <;> intro a
  · have := (le_div_iff₀ hp).1 (Int.floor_le (x a / (2 * Real.pi)))
    simp only [Pi.zero_apply, Pi.add_apply, periodicShift, Int.cast_neg]
    linarith
  · have := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (x a / (2 * Real.pi)))
    simp only [Pi.add_apply, periodicShift, Int.cast_neg]
    linarith
lemma sup_bound {f : T → (Fin n → ℝ) → ℝ} (hf : Continuous fun p : T × (Fin n → ℝ) => f p.1 p.2)
    (hp : ∀ t, IsPeriodic2Pi (f t)) : ∃ s : T → ℝ, Continuous s ∧ ∀ t x, f t x ≤ s t := by
  have hK : IsCompact (Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) := isCompact_Icc
  refine ⟨fun t => sSup (f t '' Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)),
    hK.continuous_sSup hf, fun t x => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_cube x
  rw [← hp t x k]
  exact le_csSup (hK.image (hf.comp (Continuous.prodMk_right t))).bddAbove (mem_image_of_mem _ hk)
end NashSel
end P_TorC

section P_TorD
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
lemma quad_smul (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (v : Fin n → ℝ) :
    (r • v) ⬝ᵥ A.mulVec (r • v) = r ^ 2 * (v ⬝ᵥ A.mulVec v) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
lemma grid_error {h : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hh : ∀ t, SmoothPeriodic (h t)) (hP : ∀ i j, PSOn univ (fun t x => h t x i j))
    {χ : Bool → ℝ → ℝ} (h2 : ∀ s, ∑ b, χ b s ^ 2 = 1) :
    ∃ B : T → ℝ, Continuous B ∧ (∀ t, 0 ≤ B t) ∧ ∀ t (m : ℕ), 0 < m → ∀ x i j,
      |h t x i j - ∑ c, cutf χ m c x ^ 2 * (Real.cos (x i - cen m c x i) *
        h t (cen m c x) i j * Real.cos (x j - cen m c x j))| ≤ B t / m := by
  have hsm : ∀ t i j, ContDiff ℝ ∞ (fun x => h t x i j) := fun t i j =>
    contDiffOn_univ.1 ((hP i j).smooth t)
  have hper : ∀ t i j, IsPeriodic2Pi (fun x => h t x i j) := fun t i j x k => by
    simp only [(hh t).periodic x k]
  have c0 : ∀ i j, Continuous fun p : T × (Fin n → ℝ) => |h p.1 p.2 i j| := fun i j => by
    have := ((hP i j).psn 0).continuousOn
    rw [univ_prod_univ, continuousOn_univ] at this
    exact this.abs
  have c1 : ∀ i j, Continuous fun p : T × (Fin n → ℝ) => ‖fderiv ℝ (fun x => h p.1 x i j) p.2‖ :=
    fun i j => by
      have := (((hP i j).fderiv isOpen_univ).psn 0).continuousOn
      rw [univ_prod_univ, continuousOn_univ] at this
      exact this.norm
  have p1 : ∀ i j t, IsPeriodic2Pi (fun x => ‖fderiv ℝ (fun x => h t x i j) x‖) := by
    intro i j t x k
    have e : (fun y => h t y i j) = fun y => h t (y + periodicShift n k) i j := by
      funext y; exact (hper t i j y k).symm
    have : fderiv ℝ (fun y => h t y i j) x =
        fderiv ℝ (fun y => h t y i j) (x + periodicShift n k) := by
      conv_lhs => rw [e]
      exact fderiv_comp_add_right (f := fun y => h t y i j) (periodicShift n k)
    simp only [← this]
  choose H Hc Hb using fun i j => sup_bound (T := T) (f := fun t x => |h t x i j|) (c0 i j) (fun t x k => by
    simp only [(hh t).periodic x k])
  choose L Lc Lb using fun i j => sup_bound (T := T) (f := fun t x => ‖fderiv ℝ (fun x => h t x i j) x‖) (c1 i j) (p1 i j)
  have H0 : ∀ i j t, 0 ≤ H i j t := fun i j t => (abs_nonneg _).trans (Hb i j t 0)
  have L0 : ∀ i j t, 0 ≤ L i j t := fun i j t => (norm_nonneg _).trans (Lb i j t 0)
  refine ⟨fun t => ∑ i, ∑ j, (L i j t + 2 * H i j t) * Real.pi, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((Lc i j).add (continuous_const.mul (Hc i j))).mul continuous_const
  · exact fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_nonneg (L0 i j t) (mul_nonneg (by norm_num) (H0 i j t))) Real.pi_pos.le
  · intro t m hm x i j
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hcos : ∀ a : ℝ, |Real.cos a - 1| ≤ |a| := fun a => by
      have := Real.abs_cos_sub_cos_le a 0
      simpa using this
    have hone : ∀ c, |h t x i j - Real.cos (x i - cen m c x i) * h t (cen m c x) i j *
        Real.cos (x j - cen m c x j)| ≤ (L i j t + 2 * H i j t) * Real.pi / m := by
      intro c
      set p := cen m c x with hp
      have d1 : ‖x - p‖ ≤ Real.pi / m :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => abs_sub_cen hm c x a
      have d2 : |h t x i j - h t p i j| ≤ L i j t * (Real.pi / m) := by
        have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => h t x i j)
          (s := univ) (fun y _ => (hsm t i j).differentiable (by simp) y)
          (fun y _ => Lb i j t y) convex_univ (mem_univ p) (mem_univ x)
        exact this.trans (mul_le_mul_of_nonneg_left d1 (L0 i j t))
      have a1 := hcos (x i - p i)
      have a2 := hcos (x j - p j)
      have b1 := abs_sub_cen hm c x i
      have b2 := abs_sub_cen hm c x j
      have a3 := Real.abs_cos_le_one (x i - p i)
      have hHp := Hb i j t p
      have e : h t x i j - Real.cos (x i - p i) * h t p i j * Real.cos (x j - p j) =
          (h t x i j - h t p i j) - h t p i j * ((Real.cos (x i - p i) - 1) +
            Real.cos (x i - p i) * (Real.cos (x j - p j) - 1)) := by ring
      rw [e]
      have d3 : |(Real.cos (x i - p i) - 1) + Real.cos (x i - p i) * (Real.cos (x j - p j) - 1)| ≤
          2 * (Real.pi / m) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have : |Real.cos (x i - p i)| * |Real.cos (x j - p j) - 1| ≤ 1 * (Real.pi / m) :=
          mul_le_mul a3 (a2.trans b2) (abs_nonneg _) zero_le_one
        linarith [a1.trans b1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have d4 := mul_le_mul hHp d3 (abs_nonneg _) (H0 i j t)
      calc _ ≤ L i j t * (Real.pi / m) + H i j t * (2 * (Real.pi / m)) := add_le_add d2 d4
        _ = _ := by ring
    have hs := cutf_sum (n := n) h2 m x
    have e : h t x i j - ∑ c, cutf χ m c x ^ 2 * (Real.cos (x i - cen m c x i) *
        h t (cen m c x) i j * Real.cos (x j - cen m c x j)) =
        ∑ c, cutf χ m c x ^ 2 * (h t x i j - Real.cos (x i - cen m c x i) *
          h t (cen m c x) i j * Real.cos (x j - cen m c x j)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [e]
    have big : (L i j t + 2 * H i j t) * Real.pi / m ≤
        (∑ i, ∑ j, (L i j t + 2 * H i j t) * Real.pi) / m := by
      have nn : ∀ i j, 0 ≤ (L i j t + 2 * H i j t) * Real.pi := fun i j =>
        mul_nonneg (add_nonneg (L0 i j t) (mul_nonneg (by norm_num) (H0 i j t))) Real.pi_pos.le
      gcongr
      exact (Finset.single_le_sum (f := fun j => (L i j t + 2 * H i j t) * Real.pi)
        (fun j _ => nn i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (L i j t + 2 * H i j t) * Real.pi)
          (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ big)
    calc _ ≤ ∑ c, cutf χ m c x ^ 2 * ((L i j t + 2 * H i j t) * Real.pi / m) :=
          Finset.sum_le_sum fun c _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hone c) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
lemma exists_eta' (hn : 0 < n) {g : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ t, IsPosDefSmoothMetric (g t)) (hP : ∀ i j, PSOn univ (fun t x => g t x i j))
    {q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hq : SmoothPeriodic q)
    (hqs : ∀ x, (q x).IsSymm) : ∃ η : T → ℝ, Continuous η ∧ (∀ t, 0 < η t) ∧
      ∀ t x, (g t x - η t • q x).PosDef := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi) ×ˢ Metric.sphere (0 : Fin n → ℝ) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hKn : K.Nonempty := by
    refine ⟨(0, fun _ => 1), ⟨le_rfl, fun _ => Real.two_pi_pos.le⟩, ?_⟩
    simp [pi_norm_const]
  have cg : ∀ i j, Continuous fun p : T × (Fin n → ℝ) => g p.1 p.2 i j := fun i j => by
    have := ((hP i j).psn 0).continuousOn
    rwa [univ_prod_univ, continuousOn_univ] at this
  have cf : Continuous fun p : T × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      -(p.2.2 ⬝ᵥ (g p.1 p.2.1).mulVec p.2.2) := by
    simp only [dotProduct, Matrix.mulVec]
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    refine ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul ?_
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((cg i j).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have cq : ∀ i j, Continuous fun x => q x i j := fun i j =>
    (continuous_apply_apply i j).comp hq.smooth.continuous
  have cq' : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 ⬝ᵥ (q p.1).mulVec p.2 := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum _ fun i _ => ?_
    refine ((continuous_apply i).comp continuous_snd).mul ?_
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((cq i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn cq'.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hKn.some_mem)
  set μ : T → ℝ := fun t => -sSup ((fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
    -(p.2 ⬝ᵥ (g t p.1).mulVec p.2)) '' K) with hμ
  have hμc : Continuous μ := (hK.continuous_sSup cf).neg
  have cft : ∀ t, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
    -(p.2 ⬝ᵥ (g t p.1).mulVec p.2)) := fun t => cf.comp (Continuous.prodMk_right t)
  have hμle : ∀ t, ∀ p ∈ K, μ t ≤ p.2 ⬝ᵥ (g t p.1).mulVec p.2 := fun t p hp => by
    have := le_csSup (hK.image (cft t)).bddAbove (mem_image_of_mem _ hp)
    simp only [hμ]; linarith
  have hμ0 : ∀ t, 0 < μ t := fun t => by
    obtain ⟨p, hp, he⟩ := (hK.image (cft t)).sSup_mem (hKn.image _)
    have hv : p.2 ≠ 0 := fun h0 => by
      have := hp.2; simp [h0] at this
    have h3 := ((Matrix.posDef_iff_dotProduct_mulVec.1 ((hg t).posDef p.1)).2 hv)
    simp only [hμ, ← he, neg_neg]
    simpa using h3
  refine ⟨fun t => μ t / (C + 1), hμc.div_const _, fun t => div_pos (hμ0 t) (by linarith),
    fun t x => ?_⟩
  have hsymg : (g t x).IsSymm := by
    have := ((hg t).posDef x).1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine posDef_of_isSymm_of_quadForm_pos (hsymg.sub ((hqs x).smul _)) fun v hv => ?_
  obtain ⟨k, hk⟩ := exists_shift_mem_cube x
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hvu : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmem : (x + periodicShift n k, ‖v‖⁻¹ • v) ∈ K := ⟨hk, by
    simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
  have e1 := hμle t _ hmem
  have e2 := hC _ hmem
  simp only [(hg t).smoothPeriodic.periodic x k, hq.periodic x k] at e1 e2
  rw [hvu, quad_smul]
  refine mul_pos (by positivity) ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have e3 : μ t / (C + 1) * ((‖v‖⁻¹ • v) ⬝ᵥ (q x).mulVec (‖v‖⁻¹ • v)) ≤ μ t / (C + 1) * C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans e2) (div_pos (hμ0 t) (by linarith)).le
  have e4 : μ t / (C + 1) * C < μ t := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith [hμ0 t]
  linarith
end NashSel
end P_TorD

section P_TorE
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ}
def cco (D : Matrix (Fin n) (Fin n) ℝ) : FreeIdx n → ℝ
  | Sum.inl i => D i i - ∑ k ∈ Finset.univ.erase i, D i k
  | Sum.inr (Sum.inl i) => D i i - ∑ k ∈ Finset.univ.erase i, D i k
  | Sum.inr (Sum.inr (Sum.inl p)) => D p.1.1 p.1.2
  | Sum.inr (Sum.inr (Sum.inr p)) => D p.1.1 p.1.2
lemma sum_lt_symm (f : Fin n → Fin n → ℝ) (hf : ∀ k l, f k l = f l k) :
    2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 =
      ∑ k, ∑ l, if k = l then 0 else f k l := by
  have h1 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 =
      ∑ k, ∑ l, if k < l then f k l else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun k l => if k < l then f k l else 0),
      ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun p : Fin n × Fin n => f p.1 p.2).symm
  have h2 : ∑ k, ∑ l, (if k < l then f k l else 0) = ∑ k, ∑ l, if l < k then f k l else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hf]
  rw [two_mul]
  nth_rw 2 [h1]
  rw [h1, h2, ← h2, ← h1, h1]
  nth_rw 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy k l with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]
lemma pair_decomp {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) (a b : Fin n) :
    ∑ p : {p : Fin n × Fin n // p.1 < p.2}, D p.1.1 p.1.2 *
      (((if p.1.1 = a then 1 else 0) + (if p.1.2 = a then 1 else 0)) *
        ((if p.1.1 = b then 1 else 0) + (if p.1.2 = b then 1 else 0))) =
      if a = b then ∑ k ∈ Finset.univ.erase a, D a k else D a b := by
  have hs : ∀ k l, D k l = D l k := fun k l => (hD.apply l k)
  have h := sum_lt_symm (fun k l => D k l * (((if k = a then 1 else 0) + (if l = a then 1 else 0)) *
    ((if k = b then 1 else 0) + (if l = b then (1 : ℝ) else 0)))) (fun k l => by rw [hs k l]; ring)
  have e : ∑ k, ∑ l, (if k = l then 0 else D k l * (((if k = a then 1 else 0) +
      (if l = a then 1 else 0)) * ((if k = b then 1 else 0) + (if l = b then (1 : ℝ) else 0)))) =
      2 * (if a = b then ∑ k ∈ Finset.univ.erase a, D a k else D a b) := by
    have s1 : ∀ k l, (if k = l then 0 else D k l * (((if k = a then 1 else 0) +
      (if l = a then 1 else 0)) * ((if k = b then 1 else 0) + (if l = b then (1 : ℝ) else 0)))) =
      (if k = a then (if k = b then (if k = l then 0 else D k l) else 0) else 0) +
      (if k = a then (if l = b then (if k = l then 0 else D k l) else 0) else 0) +
      (if l = a then (if k = b then (if k = l then 0 else D k l) else 0) else 0) +
      (if l = a then (if l = b then (if k = l then 0 else D k l) else 0) else 0) := by
      intro k l; split_ifs <;> ring
    simp only [s1, Finset.sum_add_distrib]
    by_cases hab : a = b
    · subst hab
      have hE : ∑ k ∈ Finset.univ.erase a, D a k = ∑ l, if a = l then 0 else D a l := by
        rw [← Finset.sum_erase (a := a) Finset.univ (f := fun l => if a = l then 0 else D a l) (by simp)]
        exact Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk).symm]
      have hE' : ∑ k ∈ Finset.univ.erase a, D a k = ∑ l, if l = a then 0 else D l a := by
        rw [hE]; exact Finset.sum_congr rfl fun k _ => by simp only [eq_comm (a := a), hs a k]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, ← hE, ← hE']
      ring
    · have hba : ¬ b = a := fun h => hab h.symm
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, if_neg hab, if_neg hba, hs b a]
      ring
  linarith
lemma free_decomp {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) (x : Fin n → ℝ) (a b : Fin n) :
    ∑ e : FreeIdx n, cco D e * (pderiv a (fun y => freeEmb₀ n y e) x *
      pderiv b (fun y => freeEmb₀ n y e) x) = D a b := by
  have hp := pair_decomp hD a b
  have h1 : ∑ i : Fin n, cco D (Sum.inl i) * (pderiv a (fun y => freeEmb₀ n y (Sum.inl i)) x *
        pderiv b (fun y => freeEmb₀ n y (Sum.inl i)) x) +
      ∑ i : Fin n, cco D (Sum.inr (Sum.inl i)) *
        (pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x *
        pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x) =
      if a = b then D a a - ∑ k ∈ Finset.univ.erase a, D a k else 0 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i : Fin n, cco D (Sum.inl i) * (pderiv a (fun y => freeEmb₀ n y (Sum.inl i)) x *
        pderiv b (fun y => freeEmb₀ n y (Sum.inl i)) x) + cco D (Sum.inr (Sum.inl i)) *
        (pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x *
        pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inl i))) x) =
        if a = i then (if b = i then D i i - ∑ k ∈ Finset.univ.erase i, D i k else 0) else 0 := by
      intro i
      simp only [freeEmb₀, cco, pderiv_cos_coord, pderiv_sin_coord]
      have := Real.sin_sq_add_cos_sq (x i)
      split_ifs <;> first
        | linear_combination (D i i - ∑ k ∈ Finset.univ.erase i, D i k) * this
        | ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [eq_comm (a := b)]
  have h2 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, cco D (Sum.inr (Sum.inr (Sum.inl p))) *
        (pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inr (Sum.inl p)))) x *
        pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inr (Sum.inl p)))) x) +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, cco D (Sum.inr (Sum.inr (Sum.inr p))) *
        (pderiv a (fun y => freeEmb₀ n y (Sum.inr (Sum.inr (Sum.inr p)))) x *
        pderiv b (fun y => freeEmb₀ n y (Sum.inr (Sum.inr (Sum.inr p)))) x) =
      if a = b then ∑ k ∈ Finset.univ.erase a, D a k else D a b := by
    rw [← Finset.sum_add_distrib, ← hp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [freeEmb₀, cco, pderiv_cos_coord_add, pderiv_sin_coord_add, eq_comm (a := a),
      eq_comm (a := b)]
    have := Real.sin_sq_add_cos_sq (x p.1.1 + x p.1.2)
    linear_combination (D p.1.1 p.1.2 * (((if p.1.1 = a then 1 else 0) +
      (if p.1.2 = a then 1 else 0)) * ((if p.1.1 = b then 1 else 0) +
      (if p.1.2 = b then 1 else 0)))) * this
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, h1, h2]
  split_ifs with h
  · subst h; ring
  · ring
end NashSel
end P_TorE

section P_TorG
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ}
noncomputable def amp (A : FreeIdx n → (Fin n → ℝ) → ℝ) (l : ℝ) (e : FreeIdx n × Bool)
    (x : Fin n → ℝ) : ℝ :=
  A e.1 x * (l⁻¹ * (if e.2 then Real.cos (l * freeEmb₀ n x e.1) else Real.sin (l * freeEmb₀ n x e.1)))
lemma amp_gram {A : FreeIdx n → (Fin n → ℝ) → ℝ} (hA : ∀ e, ContDiff ℝ ∞ (A e)) {l : ℝ}
    (hl : l ≠ 0) (x : Fin n → ℝ) (i j : Fin n) :
    ∑ e, pderiv i (amp A l e) x * pderiv j (amp A l e) x =
      ∑ e, A e x ^ 2 * (pderiv i (fun y => freeEmb₀ n y e) x * pderiv j (fun y => freeEmb₀ n y e) x) +
      l⁻¹ ^ 2 * ∑ e, pderiv i (A e) x * pderiv j (A e) x := by
  have ht : ∀ e, amp A l (e, true) = fun y => A e y * (l⁻¹ * Real.cos (l * freeEmb₀ n y e)) :=
    fun e => by funext y; simp [amp]
  have hf : ∀ e, amp A l (e, false) = fun y => A e y * (l⁻¹ * Real.sin (l * freeEmb₀ n y e)) :=
    fun e => by funext y; simp [amp]
  rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, ht, hf]
  exact pair_gram ((hA e).differentiable (by simp) x)
    ((freeEmb₀_contDiff n e).differentiable (by simp) x) hl i j
lemma block_algebra {h K : Matrix (Fin n) (Fin n) ℝ} (hh : h.IsSymm) (hK : K.IsSymm) {η : ℝ}
    {a : FreeIdx n → ℝ} (ha : ∀ e, a e = η + cco (h - K) e) (x : Fin n → ℝ) (i j : Fin n) :
    K i j + ∑ e, a e * (pderiv i (fun y => freeEmb₀ n y e) x *
        pderiv j (fun y => freeEmb₀ n y e) x) =
      h i j + η * ∑ e, pderiv i (fun y => freeEmb₀ n y e) x *
        pderiv j (fun y => freeEmb₀ n y e) x := by
  have hd : _ = h i j - K i j := free_decomp (hh.sub hK) x i j
  simp only [ha, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  ring
end NashSel
end P_TorG

section P_TorH
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
abbrev Idx (n : ℕ) := ((Fin n → Bool) × Fin n × Bool) ⊕ (FreeIdx n × Bool)
lemma cco_psOn {D : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, PSOn univ (fun t x => D t x i j)) (e : FreeIdx n) :
    PSOn univ (fun t x => cco (D t x) e) := by
  have h : ∀ i : Fin n, PSOn univ (fun t x => D t x i i - ∑ k ∈ Finset.univ.erase i, D t x i k) :=
    fun i => by
      have h1 := PSOn.sum isOpen_univ (Finset.univ.erase i) fun k _ => hD i k
      have h2 := h1.clm isOpen_univ (-ContinuousLinearMap.id ℝ ℝ)
      exact ((hD i i).add isOpen_univ h2).congr isOpen_univ fun t x _ => by simp [sub_eq_add_neg]
  rcases e with i | i | p | p
  · exact h i
  · exact h i
  · exact hD _ _
  · exact hD _ _
lemma cco_abs_le {D : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (h : ∀ i j, |D i j| ≤ δ) (hδ : 0 ≤ δ)
    (e : FreeIdx n) : |cco D e| ≤ (n + 1) * δ := by
  have h1 : ∀ i : Fin n, |D i i - ∑ k ∈ Finset.univ.erase i, D i k| ≤ (n + 1) * δ := fun i => by
    have h2 : |∑ k ∈ Finset.univ.erase i, D i k| ≤ n * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        fun _ _ _ => abs_nonneg _).trans ?_
      refine (Finset.sum_le_sum fun k _ => h i k).trans ?_
      simp
    have h3 := h i i
    exact (abs_sub _ _).trans (by linarith)
  have h4 : δ ≤ (n + 1) * δ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ]
  rcases e with i | i | p | p
  · exact h1 i
  · exact h1 i
  · exact (h _ _).trans h4
  · exact (h _ _).trans h4
lemma PSOn.cont_at {F : T → (Fin n → ℝ) → ℝ} (hF : PSOn univ F) (x : Fin n → ℝ) :
    Continuous fun t => F t x := by
  have := (hF.psn 0).continuousOn
  rw [univ_prod_univ, continuousOn_univ] at this
  exact this.comp (continuous_id.prodMk continuous_const)
lemma PSOn.pd {F : T → (Fin n → ℝ) → ℝ} (hF : PSOn univ F) (i : Fin n) :
    PSOn univ (fun t x => pderiv i (F t) x) :=
  (hF.fderiv isOpen_univ).clm isOpen_univ
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ))
lemma PSOn.sub {F G : T → (Fin n → ℝ) → ℝ} (hF : PSOn univ F) (hG : PSOn univ G) :
    PSOn univ (fun t x => F t x - G t x) :=
  (hF.add isOpen_univ (hG.clm isOpen_univ (-ContinuousLinearMap.id ℝ ℝ))).congr isOpen_univ
    fun t x _ => by simp [sub_eq_add_neg]
lemma PSOn.outer {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {F : T → (Fin n → ℝ) → ℝ}
    (hF : PSOn univ F) : PSOn univ (fun t x => φ (F t x)) :=
  PSOn.comp (Φ := fun _ => φ) isOpen_univ isOpen_univ (PSOn.of_const isOpen_univ hφ.contDiffOn) hF
    fun _ _ _ => trivial
set_option maxHeartbeats 800000 in
theorem block {h : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hh : ∀ t, IsPosDefSmoothMetric (h t)) (hP : ∀ i j, PSOn univ (fun t x => h t x i j))
    {η : T → ℝ} (hη : Continuous η) (hη0 : ∀ t, 0 < η t) :
    ∃ B : T → ℝ, Continuous B ∧ ∀ m : ℕ, 0 < m →
      ∃ E : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, (∀ t, IsPeriodic2Pi (E t)) ∧
        (∀ t x, (E t x).IsSymm) ∧ (∀ i j, PSOn univ (fun t x => E t x i j)) ∧
        ∀ l : T → ℝ, Continuous l → (∀ t, 0 < l t) →
          ∃ Y : T → Idx n → (Fin n → ℝ) → ℝ, (∀ e, PSOn univ (fun t x => Y t e x)) ∧
            (∀ t e, IsPeriodic2Pi (Y t e)) ∧ ∀ t, B t ≤ m → ∀ x i j,
              ∑ e, pderiv i (Y t e) x * pderiv j (Y t e) x = h t x i j +
                η t * ∑ e : FreeIdx n, pderiv i (fun y => freeEmb₀ n y e) x *
                  pderiv j (fun y => freeEmb₀ n y e) x + (l t)⁻¹ ^ 2 * E t x i j := by
  classical
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cut
  obtain ⟨S, hS, hSS⟩ := exists_sqrt n
  obtain ⟨φ, hφ, hφ2⟩ := exists_sqrt_ext
  obtain ⟨B₀, hB₀, hB₀0, hB⟩ := grid_error (fun t => (hh t).smoothPeriodic) hP h2
  have hsym : ∀ t x, (h t x).IsSymm := fun t x => by
    have := ((hh t).posDef x).1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨fun t => 2 * (n + 1) * B₀ t / η t, (continuous_const.mul hB₀).div hη fun t => (hη0 t).ne',
    fun m hm => ?_⟩
  set K : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun t x i j =>
    ∑ c, cutf χ m c x ^ 2 * (Real.cos (x i - cen m c x i) *
        h t (cen m c x) i j * Real.cos (x j - cen m c x j)) with hK
  have hcut : ∀ c, PSOn univ (fun (_ : T) (x : Fin n → ℝ) => cutf χ m c x) := fun c =>
    PSOn.of_const isOpen_univ (cutf_contDiff h1 m c).contDiffOn
  have hKP : ∀ i j, PSOn univ (fun t x => K t x i j) := by
    intro i j
    have hc : ∀ (a : Fin n) (p : Fin n → ℝ),
        PSOn univ (fun (_ : T) (x : Fin n → ℝ) => Real.cos (x a - p a)) := fun a p =>
      PSOn.of_const isOpen_univ
        (Real.contDiff_cos.comp ((contDiff_apply ℝ ℝ a).sub contDiff_const)).contDiffOn
    have q : ∀ c p, PSOn univ (fun t (x : Fin n → ℝ) => cutf χ m c x *
        (Real.cos (x i - p i) * h t p i j * Real.cos (x j - p j))) := fun c p =>
      (hcut c).mul isOpen_univ (((hc i p).mul isOpen_univ
        (PSOn.scalar ((hP i j).cont_at p))).mul isOpen_univ (hc j p))
    have q2 := fun c => glue_psOn h1 h4 m c (H := fun t p x => cutf χ m c x *
        (Real.cos (x i - p i) * h t p i j * Real.cos (x j - p j))) (q c)
    refine (PSOn.sum isOpen_univ Finset.univ fun c _ => q2 c).congr isOpen_univ fun t x _ => ?_
    exact Finset.sum_congr rfl fun c _ => by ring
  have hKs : ∀ t x, (K t x).IsSymm := fun t x => by
    ext i j
    simp only [hK, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(hsym t (cen m c x)).apply i j]; ring
  have hKp : ∀ t, IsPeriodic2Pi (K t) := fun t x k => by
    funext i j
    simp only [hK, cutf_shift h3, cen_shift hm, (hh t).smoothPeriodic.periodic _ k, Pi.add_apply,
      add_sub_add_right_eq_sub]
  set A : T → FreeIdx n → (Fin n → ℝ) → ℝ := fun t e x =>
    Real.sqrt (η t) * φ (1 + (η t)⁻¹ * cco (h t x - K t x) e) with hA
  have hAP : ∀ e, PSOn univ (fun t x => A t e x) := by
    intro e
    have q1 := cco_psOn (D := fun t x => h t x - K t x) (fun i j => (hP i j).sub (hKP i j)) e
    have q2 : PSOn univ (fun t (_ : Fin n → ℝ) => (η t)⁻¹) :=
      PSOn.scalar (hη.inv₀ fun t => (hη0 t).ne')
    have q3 : PSOn univ (fun (_ : T) (_ : Fin n → ℝ) => (1 : ℝ)) := PSOn.scalar continuous_const
    have q4 : PSOn univ (fun t (_ : Fin n → ℝ) => Real.sqrt (η t)) := PSOn.scalar hη.sqrt
    exact q4.mul isOpen_univ (PSOn.outer hφ (q3.add isOpen_univ (q2.mul isOpen_univ q1)))
  have hAp : ∀ t e, IsPeriodic2Pi (A t e) := fun t e x k => by
    simp only [hA, (hh t).smoothPeriodic.periodic x k, hKp t x k]
  have hA2 : ∀ t, 2 * (n + 1) * B₀ t / η t ≤ m → ∀ x e,
      A t e x ^ 2 = η t + cco (h t x - K t x) e := by
    intro t ht x e
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have b1 := cco_abs_le (D := h t x - K t x) (fun i j => hB t m hm x i j)
      (div_nonneg (hB₀0 t) hm'.le) e
    have b2 : (n + 1) * (B₀ t / m) ≤ η t / 2 := by
      rw [div_le_iff₀ (hη0 t)] at ht
      rw [← mul_div_assoc, div_le_iff₀ hm']; linarith
    have b3 := (abs_le.1 (b1.trans b2)).1
    have b4 : 1 / 2 ≤ 1 + (η t)⁻¹ * cco (h t x - K t x) e := by
      have := mul_le_mul_of_nonneg_left b3 (inv_pos.2 (hη0 t)).le
      have e1 : (η t)⁻¹ * -(η t / 2) = -(1 / 2) := by
        have := (hη0 t).ne'; field_simp
      linarith
    simp only [hA, mul_pow, Real.sq_sqrt (hη0 t).le, hφ2 _ b4]
    have := (hη0 t).ne'; field_simp
  refine ⟨fun t x i j => n * ∑ c, pderiv i (cutf χ m c) x * pderiv j (cutf χ m c) x +
    ∑ e, pderiv i (A t e) x * pderiv j (A t e) x, ?_, ?_, ?_, fun l hl hl0 => ?_⟩
  · intro t x k
    funext i j
    have r1 : ∀ c i, pderiv i (cutf χ m c) (x + periodicShift n k) = pderiv i (cutf χ m c) x :=
      fun c i => isPeriodic2Pi_pderiv (fun y l => cutf_shift h3 m c y l) i x k
    have r2 : ∀ e i, pderiv i (A t e) (x + periodicShift n k) = pderiv i (A t e) x :=
      fun e i => isPeriodic2Pi_pderiv (hAp t e) i x k
    simp only [r1, r2]
  · refine fun t x => Matrix.IsSymm.ext fun i j => ?_
    exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun c _ => mul_comm _ _))
      (Finset.sum_congr rfl fun c _ => mul_comm _ _)
  · intro i j
    have q1 := PSOn.sum isOpen_univ Finset.univ fun c _ =>
      ((hcut c).pd i).mul isOpen_univ ((hcut c).pd j)
    have q2 := PSOn.sum isOpen_univ Finset.univ fun e _ =>
      ((hAP e).pd i).mul isOpen_univ ((hAP e).pd j)
    have q3 : PSOn univ (fun (_ : T) (_ : Fin n → ℝ) => (n : ℝ)) := PSOn.scalar continuous_const
    exact (q3.mul isOpen_univ q1).add isOpen_univ q2
  · refine ⟨fun t => Sum.elim (osc χ m (l t) (fun p => S (h t p)))
      (amp (A t) (l t)), ?_, ?_, ?_⟩
    · have hc : ∀ p, Continuous fun t => h t p := fun p =>
        continuous_pi fun i => continuous_pi fun j => (hP i j).cont_at p
      have hsc : ∀ p a b, Continuous fun t => S (h t p) a b := fun p a b =>
        (continuous_apply_apply a b).comp
          (hS.comp_continuous (hc p) fun t => ((hh t).posDef p).posSemidef)
      rintro (e | ⟨e, b⟩)
      · exact osc_psOn h1 h4 m hl (fun t => (hl0 t).ne') (s := fun t p => S (h t p)) hsc e
      · have q1 : PSOn univ (fun t (_ : Fin n → ℝ) => (l t)⁻¹) :=
          PSOn.scalar (hl.inv₀ fun t => (hl0 t).ne')
        have q2 : PSOn univ (fun t (x : Fin n → ℝ) => l t * freeEmb₀ n x e) :=
          (PSOn.scalar hl).mul isOpen_univ
            (PSOn.of_const isOpen_univ (freeEmb₀_contDiff n e).contDiffOn)
        cases b
        · exact ((hAP e).mul isOpen_univ (q1.mul isOpen_univ
            (PSOn.outer Real.contDiff_sin q2))).congr isOpen_univ fun t x _ => by simp [amp]
        · exact ((hAP e).mul isOpen_univ (q1.mul isOpen_univ
            (PSOn.outer Real.contDiff_cos q2))).congr isOpen_univ fun t x _ => by simp [amp]
    · rintro t (e | ⟨e, b⟩)
      · have hs : IsPeriodic2Pi (fun p => S (h t p)) := fun x k =>
          congrArg S ((hh t).smoothPeriodic.periodic x k)
        exact osc_shift (s := fun p => S (h t p)) h3 hm (l t) hs e
      · intro x k
        have r := freeEmb₀_periodic n e x k
        simp only at r
        simp only [Sum.elim_inr, amp, hAp t e x k, r]
    · intro t ht x i j
      have o := osc_gram h1 h4 m (hl0 t).ne' (fun p => S (h t p)) x i j
      simp only [hSS _ ((hh t).posDef _).posSemidef] at o
      have o2 := amp_gram (fun e => contDiffOn_univ.1 ((hAP e).smooth t)) (hl0 t).ne' x i j
      have o3 := block_algebra (hsym t x) (hKs t x) (fun e => hA2 t ht x e) x i j
      have o4 : K t x i j = ∑ c, cutf χ m c x ^ 2 * (Real.cos (x i - cen m c x i) *
          h t (cen m c x) i j * Real.cos (x j - cen m c x j)) := rfl
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [o, o2, ← o4]
      linear_combination o3
end NashSel
end P_TorH

section P_AsmA
open Filter Topology Set NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff
namespace NashSel
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
lemma glue_param {G : ℕ → T → (Fin n → ℝ) → ℝ} (hG : ∀ m, 0 < m → PSOn univ (G m)) {w : T → ℝ}
    (hw : Continuous w) {m : T → ℕ} (hm : ∀ t, 0 < m t)
    (h : ∀ t₀, (∀ᶠ t in 𝓝 t₀, m t = m t₀) ∨ ∀ᶠ t in 𝓝 t₀, w t = 0) :
    PSOn univ (fun t x => w t * G (m t) t x) := by
  refine psOn_of_locally fun t₀ => ?_
  rcases h t₀ with h | h
  · have q : PSOn univ (fun t (_ : Fin n → ℝ) => w t) := PSOn.scalar hw
    refine ⟨_, h, fun t x => w t * G (m t₀) t x, q.mul isOpen_univ (hG _ (hm t₀)), fun t ht => ?_⟩
    have ht : m t = m t₀ := ht
    simp only [ht]
  · exact ⟨_, h, fun _ _ => 0, PSOn.scalar continuous_const, fun t ht => by
      have ht : w t = 0 := ht
      funext x; simp only [ht, zero_mul]⟩
noncomputable def mm (b : Bool) (s : ℝ) : ℕ := (if b then 2 * ⌊s⌋ + 1 else 2 * round s).toNat
lemma mm_cast (b : Bool) {s : ℝ} (hs : 1 / 2 < s) : (mm b s : ℝ) = 2 * ctr b s := by
  have h := abs_le.1 (abs_sub_ctr b s)
  have h1 : (((if b then 2 * ⌊s⌋ + 1 else 2 * round s : ℤ)) : ℝ) = 2 * ctr b s := by
    cases b
    · simp [ctr]
    · simp only [ctr, if_true]; push_cast; ring
  have h2 : 0 ≤ (if b then 2 * ⌊s⌋ + 1 else 2 * round s : ℤ) := by
    have : (0 : ℝ) ≤ ((if b then 2 * ⌊s⌋ + 1 else 2 * round s : ℤ) : ℝ) := by
      rw [h1]; linarith [h.2]
    exact_mod_cast this
  rw [← h1, mm]
  exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h2)
theorem block2 {h : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hh : ∀ t, IsPosDefSmoothMetric (h t)) (hP : ∀ i j, PSOn univ (fun t x => h t x i j))
    {η : T → ℝ} (hη : Continuous η) (hη0 : ∀ t, 0 < η t) :
    ∃ E : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, (∀ t, IsPeriodic2Pi (E t)) ∧
      (∀ t x, (E t x).IsSymm) ∧ (∀ i j, PSOn univ (fun t x => E t x i j)) ∧
      ∀ l : T → ℝ, Continuous l → (∀ t, 0 < l t) →
        ∃ Y : T → Bool × Idx n → (Fin n → ℝ) → ℝ, (∀ e, PSOn univ (fun t x => Y t e x)) ∧
          ∀ t x i j, ∑ e, pderiv i (Y t e) x * pderiv j (Y t e) x = h t x i j +
              η t * ∑ e : FreeIdx n, pderiv i (fun y => freeEmb₀ n y e) x *
                pderiv j (fun y => freeEmb₀ n y e) x + (l t)⁻¹ ^ 2 * E t x i j := by
  classical
  obtain ⟨χ, h1, h2, -, h4⟩ := exists_cut
  obtain ⟨B, hB, H⟩ := block hh hP hη hη0
  choose! E e1 e2 e3 H using H
  set s : T → ℝ := fun t => (|B t| + 2) / 2 with hsd
  have hs : Continuous s := (hB.abs.add continuous_const).div_const _
  have hs1 : ∀ t, 1 / 2 < s t := fun t => by simp only [hsd]; linarith [abs_nonneg (B t)]
  have hmB' : ∀ b t, |B t| + 1 ≤ mm b (s t) := fun b t => by
    rw [mm_cast b (hs1 t)]
    have := (abs_le.1 (abs_sub_ctr b (s t))).2
    simp only [hsd] at this ⊢; linarith
  have hm0 : ∀ b t, 0 < mm b (s t) := fun b t => by
    have : (0 : ℝ) < mm b (s t) := by linarith [hmB' b t, abs_nonneg (B t)]
    exact_mod_cast this
  have hmB : ∀ b t, B t ≤ mm b (s t) := fun b t => by linarith [hmB' b t, le_abs_self (B t)]
  have hloc : ∀ b t₀, (∀ᶠ t in 𝓝 t₀, mm b (s t) = mm b (s t₀)) ∨
      ∀ᶠ t in 𝓝 t₀, χ b (s t) = 0 := fun b t₀ => by
    rcases h4 b (s t₀) with h | h
    · refine Or.inl ((hs.continuousAt.eventually h).mono fun t ht => ?_)
      have : (mm b (s t) : ℝ) = mm b (s t₀) := by rw [mm_cast b (hs1 t), mm_cast b (hs1 t₀), ht]
      exact_mod_cast this
    · exact Or.inr (hs.continuousAt.eventually h)
  have hχ : ∀ b, Continuous fun t => χ b (s t) := fun b => (h1 b).continuous.comp hs
  refine ⟨fun t x i j => ∑ b, χ b (s t) ^ 2 * E (mm b (s t)) t x i j, ?_, ?_, ?_, fun l hl hl0 => ?_⟩
  · intro t x k
    funext i j
    exact Finset.sum_congr rfl fun b _ => by rw [e1 _ (hm0 b t) t x k]
  · refine fun t x => Matrix.IsSymm.ext fun i j => ?_
    exact Finset.sum_congr rfl fun b _ => by rw [(e2 _ (hm0 b t) t x).apply i j]
  · intro i j
    refine PSOn.sum isOpen_univ Finset.univ
      (F := fun b t x => χ b (s t) ^ 2 * E (mm b (s t)) t x i j) fun b _ => ?_
    refine glue_param (G := fun m t x => E m t x i j) (w := fun t => χ b (s t) ^ 2)
      (fun m hm => e3 m hm i j) ((hχ b).pow 2) (hm0 b) fun t₀ => ?_
    exact (hloc b t₀).imp id fun h => h.mono fun t ht => by simp only [ht]; norm_num
  · have H' := fun m hm => H m hm l hl hl0
    choose! Y y1 y2 y3 using H'
    refine ⟨fun t e x => χ e.1 (s t) * Y (mm e.1 (s t)) t e.2 x, fun e => ?_, fun t x i j => ?_⟩
    · exact glue_param (G := fun m t x => Y m t e.2 x) (w := fun t => χ e.1 (s t))
        (fun m hm => y1 m hm e.2) (hχ e.1) (hm0 e.1) (hloc e.1)
    · have hd : ∀ b (e : Idx n) (i : Fin n),
          pderiv i (fun y => χ b (s t) * Y (mm b (s t)) t e y) x =
            χ b (s t) * pderiv i (Y (mm b (s t)) t e) x := fun b e i =>
        pderiv_const_mul _ (((contDiffOn_univ.1 ((y1 _ (hm0 b t) e).smooth t)).differentiable
          (by simp) x).hasFDerivAt) i
      rw [Fintype.sum_prod_type]
      have hb : ∀ b, ∑ e : Idx n, pderiv i (fun y => χ b (s t) * Y (mm b (s t)) t e y) x *
          pderiv j (fun y => χ b (s t) * Y (mm b (s t)) t e y) x =
          χ b (s t) ^ 2 * (h t x i j + η t * ∑ e : FreeIdx n, pderiv i (fun y => freeEmb₀ n y e) x *
            pderiv j (fun y => freeEmb₀ n y e) x) +
            (l t)⁻¹ ^ 2 * (χ b (s t) ^ 2 * E (mm b (s t)) t x i j) := fun b => by
        have := y3 _ (hm0 b t) t (hmB b t) x i j
        simp only [hd]
        rw [show ∀ c : ℝ, c + _ = c + _ from fun c => rfl]
        calc _ = χ b (s t) ^ 2 * ∑ e : Idx n, pderiv i (Y (mm b (s t)) t e) x *
              pderiv j (Y (mm b (s t)) t e) x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
          _ = _ := by rw [this]; ring
      refine (Finset.sum_congr rfl fun b _ => hb b).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2, one_mul, ← Finset.mul_sum]
lemma hSize_smul (c : ℝ) (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    hSize n (fun x => c • h x) = c ^ 2 * hSize n h := by
  unfold hSize
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : (fun x => (((c • h x) i j : ℝ) : ℂ)) = fun x => (c : ℂ) * ((h x i j : ℝ) : ℂ) := by
    funext x; simp
  rw [e, stdFourierCoeff_const_mul, sobolevNormSq_smul]
  simp
lemma hSize_bound (hn : 0 < n) {h : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ t, IsPeriodic2Pi (h t)) (hP : ∀ i j, PSOn univ (fun t x => h t x i j)) :
    ∃ A : T → ℝ, Continuous A ∧ ∀ t, hSize n (h t) ≤ A t := by
  have key : ∀ i j, ∃ A : T → ℝ, Continuous A ∧ ∀ t, sobolevNormSq n (bLevel n)
      (stdFourierCoeff n (fun x => ((h t x i j : ℝ) : ℂ))) ≤ A t := by
    intro i j
    have q : PSOn univ (fun t x => ((h t x i j : ℝ) : ℂ)) := (hP i j).clm isOpen_univ Complex.ofRealCLM
    have qp : ∀ t, IsPeriodic2Pi (fun x => ((h t x i j : ℝ) : ℂ)) := fun t x k => by
      simp only [hp t x k]
    have c : ∀ K, ∃ s : T → ℝ, Continuous s ∧ ∀ t x,
        ‖(laplacian^[K] (fun x => ((h t x i j : ℝ) : ℂ))) x‖ ≤ s t := fun K => by
      have := ((q.laplacian_iter K).psn 0).continuousOn
      rw [univ_prod_univ, continuousOn_univ] at this
      exact sup_bound this.norm fun t x k => by
        simp only [laplacian_iterate_isPeriodic2Pi (qp t) K x k]
    obtain ⟨s0, c0, b0⟩ := c 0
    obtain ⟨s1, c1, b1⟩ := c (bLevel n + n)
    refine ⟨fun t => (∑' m : Fin n → ℤ, weight n (-(n : ℝ)) m) *
      (2 ^ (bLevel n + n) * (2 * (|s0 t| + |s1 t|))) ^ 2, ?_, fun t => ?_⟩
    · exact continuous_const.mul ((continuous_const.mul (continuous_const.mul
        (c0.abs.add c1.abs))).pow 2)
    · exact sob_le hn (contDiffOn_univ.1 (q.smooth t)) (qp t) _
        (fun θ _ => (b0 t θ).trans (by linarith [le_abs_self (s0 t), abs_nonneg (s1 t)]))
        (fun θ _ => (b1 t θ).trans (by linarith [le_abs_self (s1 t), abs_nonneg (s0 t)]))
  choose A cA hA using key
  exact ⟨fun t => ∑ i, ∑ j, A i j t, continuous_finsetSum _ fun i _ => continuous_finsetSum _
    fun j _ => cA i j, fun t => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hA i j t⟩
noncomputable def circ (e : Fin n × Bool) (y : Fin n → ℝ) : ℝ :=
  if e.2 then Real.cos (y e.1) else Real.sin (y e.1)
lemma circ_contDiff (e : Fin n × Bool) : ContDiff ℝ ∞ (circ e) := by
  rcases e with ⟨i, _ | _⟩
  · have e : circ (i, false) = fun y : Fin n → ℝ => Real.sin (y i) := by funext y; simp [circ]
    rw [e]; exact Real.contDiff_sin.comp (contDiff_apply ℝ ℝ i)
  · have e : circ (i, true) = fun y : Fin n → ℝ => Real.cos (y i) := by funext y; simp [circ]
    rw [e]; exact Real.contDiff_cos.comp (contDiff_apply ℝ ℝ i)
lemma circ_gram (x : Fin n → ℝ) (a b : Fin n) :
    ∑ e : Fin n × Bool, pderiv a (circ e) x * pderiv b (circ e) x = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
  have hc : ∀ i, circ (i, true) = fun y : Fin n → ℝ => Real.cos (y i) := fun i => by
    funext y; simp [circ]
  have hs : ∀ i, circ (i, false) = fun y : Fin n → ℝ => Real.sin (y i) := fun i => by
    funext y; simp [circ]
  rw [Fintype.sum_prod_type]
  have : ∀ i : Fin n, ∑ c, pderiv a (circ (i, c)) x * pderiv b (circ (i, c)) x =
      if a = i then (if b = i then 1 else 0) else 0 := fun i => by
    rw [Fintype.sum_bool, hc, hs, pderiv_cos_coord, pderiv_cos_coord, pderiv_sin_coord,
      pderiv_sin_coord]
    have := Real.sin_sq_add_cos_sq (x i)
    split_ifs <;> first | linear_combination this | ring
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.one_apply, eq_comm (a := b)]
lemma freeEmb_gram (x : Fin n → ℝ) (i j : Fin n) :
    ∑ e : FreeIdx n, pderiv i (fun y => freeEmb₀ n y e) x * pderiv j (fun y => freeEmb₀ n y e) x =
      pderiv i (freeEmb n) x ⬝ᵥ pderiv j (freeEmb n) x := by
  rw [dotProduct]
  simp only [pderiv_freeEmb_apply]
  exact ((Fintype.equivFin (FreeIdx n)).symm.sum_comp fun e => pderiv i (fun y => freeEmb₀ n y e) x *
    pderiv j (fun y => freeEmb₀ n y e) x).symm
theorem torus_sel (hn : 0 < n) {g : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ t, IsPosDefSmoothMetric (g t)) (hP : ∀ i j, PSOn univ (fun t x => g t x i j)) :
    ∃ (q : ℕ) (F : T → Fin q → (Fin n → ℝ) → ℝ), (∀ e, PSOn univ (fun t x => F t e x)) ∧
      (∀ t x i j, ∑ e, pderiv i (F t e) x * pderiv j (F t e) x = g t x i j) ∧
      ∀ t x y, (∀ e, F t e x = F t e y) →
        ∀ i, Real.cos (x i) = Real.cos (y i) ∧ Real.sin (x i) = Real.sin (y i) := by
  classical
  have hu := freeEmb_smoothPeriodic n
  obtain ⟨ε, hε, S, hS, hSP⟩ := gunther_cont (T := T) hn hu (freeEmb_isFree n)
  set Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x => Matrix.of fun i j =>
    (1 : Matrix (Fin n) (Fin n) ℝ) i j + 2 * (pderiv i (freeEmb n) x ⬝ᵥ pderiv j (freeEmb n) x) with hQd
  have hD : ∀ i j, SmoothPeriodic (fun x => pderiv i (freeEmb n) x ⬝ᵥ pderiv j (freeEmb n) x) :=
    fun i j => (hu.pderiv i).dotProduct (hu.pderiv j)
  have hQ : SmoothPeriodic Q := ⟨contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
      contDiff_const.add (contDiff_const.mul (hD i j).smooth), fun x k => by
    ext i j
    exact congrArg (fun r => (1 : Matrix (Fin n) (Fin n) ℝ) i j + 2 * r) ((hD i j).periodic x k)⟩
  have hQs : ∀ x, (Q x).IsSymm := fun x => Matrix.IsSymm.ext fun i j => by
    simp only [hQd, Matrix.of_apply, Matrix.one_apply, eq_comm (a := j),
      dotProduct_comm (pderiv j (freeEmb n) x)]
  obtain ⟨η, hη, hη0, hpos⟩ := exists_eta' hn hg hP hQ hQs
  have hQP : ∀ i j, PSOn univ (fun (_ : T) x => Q x i j) := fun i j =>
    PSOn.of_const isOpen_univ (contDiff_pi.1 (contDiff_pi.1 hQ.smooth i) j).contDiffOn
  have hηP : PSOn univ (fun t (_ : Fin n → ℝ) => η t) := PSOn.scalar hη
  have hhP : ∀ i j, PSOn univ (fun t x => (g t x - η t • Q x) i j) := fun i j =>
    ((hP i j).sub (hηP.mul isOpen_univ (hQP i j))).congr isOpen_univ fun t x _ => by simp
  have hh : ∀ t, IsPosDefSmoothMetric (fun x => g t x - η t • Q x) := fun t =>
    ⟨⟨contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiffOn_univ.1 ((hhP i j).smooth t),
      fun x k => by simp only [(hg t).smoothPeriodic.periodic x k, hQ.periodic x k]⟩, hpos t⟩
  obtain ⟨E, e1, e2, e3, HY⟩ := block2 hh hhP hη hη0
  have hη' : Continuous fun t => -(η t)⁻¹ := (hη.inv₀ fun t => (hη0 t).ne').neg
  have p1 : ∀ i j, PSOn univ (fun t x => ((-(η t)⁻¹) • E t x) i j) := fun i j =>
    ((PSOn.scalar hη' : PSOn univ (fun t (_ : Fin n → ℝ) => -(η t)⁻¹)).mul isOpen_univ
      (e3 i j)).congr isOpen_univ fun t x _ => by simp
  obtain ⟨A, hA, hAb⟩ := hSize_bound hn (h := fun t x => (-(η t)⁻¹) • E t x)
    (fun t x k => by simp only [e1 t x k]) p1
  set l : T → ℝ := fun t => 1 + |A t| / ε with hl
  have hl1 : ∀ t, 1 ≤ l t := fun t => by
    have : 0 ≤ |A t| / ε := by positivity
    simp only [hl]; linarith
  have hl0 : ∀ t, 0 < l t := fun t => one_pos.trans_le (hl1 t)
  have hlc : Continuous l := continuous_const.add (hA.abs.div_const _)
  have hl2 : Continuous fun t => (l t)⁻¹ ^ 2 := (hlc.inv₀ fun t => (hl0 t).ne').pow 2
  set H : T → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun t x =>
    ((l t)⁻¹ ^ 2) • ((-(η t)⁻¹) • E t x) with hH
  have hHP : ∀ i j, PSOn univ (fun t x => H t x i j) := fun i j =>
    ((PSOn.scalar hl2 : PSOn univ (fun t (_ : Fin n → ℝ) => (l t)⁻¹ ^ 2)).mul isOpen_univ
      (p1 i j)).congr isOpen_univ fun t x _ => by simp [hH]
  have hHs : ∀ t, SmoothPeriodic (H t) := fun t =>
    ⟨contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiffOn_univ.1 ((hHP i j).smooth t),
      fun x k => by simp only [hH, e1 t x k]⟩
  have hHy : ∀ t x, (H t x).IsSymm := fun t x => ((e2 t x).smul _).smul _
  have hHz : ∀ t, hSize n (H t) < ε := fun t => by
    have h1 : hSize n (H t) = ((l t)⁻¹ ^ 2) ^ 2 * hSize n (fun x => (-(η t)⁻¹) • E t x) :=
      hSize_smul _ _
    have h2 : hSize n (fun x => (-(η t)⁻¹) • E t x) < ε * l t := by
      refine ((hAb t).trans (le_abs_self _)).trans_lt ?_
      have : ε * l t = ε + |A t| := by simp only [hl]; field_simp
      linarith
    have h3 : 0 < ((l t)⁻¹ ^ 2) ^ 2 := by have := hl0 t; positivity
    have h4 : ((l t)⁻¹ ^ 2) ^ 2 * (ε * l t) ≤ ε := by
      have h5 : (l t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hl1 t)
      have h6 : 0 < (l t)⁻¹ := inv_pos.2 (hl0 t)
      have h7 : ((l t)⁻¹ ^ 2) ^ 2 * (ε * l t) = ε * (l t)⁻¹ ^ 3 := by
        have := (hl0 t).ne'; field_simp
      rw [h7]
      have := pow_le_one₀ (n := 3) h6.le h5
      nlinarith
    rw [h1]
    exact (mul_lt_mul_of_pos_left h2 h3).trans_le h4
  have hW := hSP H hHs hHy hHz hHP
  have hWs := fun t => (hS (H t) (hHs t) (hHy t) (hHz t)).1
  have hWg := fun t => (hS (H t) (hHs t) (hHy t) (hHz t)).2
  obtain ⟨Y, hY, hYg⟩ := HY l hlc hl0
  have hsq : PSOn univ (fun t (_ : Fin n → ℝ) => Real.sqrt (η t)) := PSOn.scalar hη.sqrt
  have hWk : ∀ k, PSOn univ (fun t x => (freeEmb n + S (H t)) x k) := fun k =>
    ((PSOn.of_const isOpen_univ (freeEmb_component_contDiff n k).contDiffOn).add isOpen_univ
      (hW.clm isOpen_univ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k))).congr
      isOpen_univ fun t x _ => by simp
  let ι := (Fin n × Bool) ⊕ Fin (freeDim n) ⊕ (Bool × Idx n)
  let F : T → ι → (Fin n → ℝ) → ℝ := fun t => Sum.elim (fun e x => Real.sqrt (η t) * circ e x)
    (Sum.elim (fun k x => Real.sqrt (η t) * (freeEmb n + S (H t)) x k) (Y t))
  have hF : ∀ e, PSOn univ (fun t x => F t e x) := by
    rintro (e | k | e)
    · exact hsq.mul isOpen_univ (PSOn.of_const isOpen_univ (circ_contDiff e).contDiffOn)
    · exact hsq.mul isOpen_univ (hWk k)
    · exact hY e
  have hFg : ∀ t x i j, ∑ e, pderiv i (F t e) x * pderiv j (F t e) x = g t x i j := by
    intro t x i j
    have d1 : ∀ e i, pderiv i (F t (Sum.inl e)) x = Real.sqrt (η t) * pderiv i (circ e) x := fun e i =>
      pderiv_const_mul _ (((circ_contDiff e).differentiable (by simp) x).hasFDerivAt) i
    have hdk : ∀ k, Differentiable ℝ (fun y => (freeEmb n + S (H t)) y k) := fun k =>
      (contDiffOn_univ.1 ((hWk k).smooth t)).differentiable (by simp)
    have d2 : ∀ k i, pderiv i (F t (Sum.inr (Sum.inl k))) x =
        Real.sqrt (η t) * pderiv i (freeEmb n + S (H t)) x k := fun k i => by
      rw [pderiv_pi_apply hdk]
      exact pderiv_const_mul _ ((hdk k x).hasFDerivAt) i
    have hs := Real.mul_self_sqrt (hη0 t).le
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [d1, d2]
    have s1 : ∑ e : Fin n × Bool, Real.sqrt (η t) * pderiv i (circ e) x *
        (Real.sqrt (η t) * pderiv j (circ e) x) = η t * (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      rw [← circ_gram x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by linear_combination (pderiv i (circ e) x * pderiv j (circ e) x) * hs
    have s2 : ∑ k, Real.sqrt (η t) * pderiv i (freeEmb n + S (H t)) x k *
        (Real.sqrt (η t) * pderiv j (freeEmb n + S (H t)) x k) =
        η t * (pderiv i (freeEmb n) x ⬝ᵥ pderiv j (freeEmb n) x + H t x i j) := by
      rw [← hWg t x i j, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        linear_combination (pderiv i (freeEmb n + S (H t)) x k * pderiv j (freeEmb n + S (H t)) x k) * hs
    have s3 : ∑ e, pderiv i (F t (Sum.inr (Sum.inr e))) x * pderiv j (F t (Sum.inr (Sum.inr e))) x = _ :=
      hYg t x i j
    rw [s1, s2, s3, freeEmb_gram]
    have hne := (hη0 t).ne'
    simp only [hH, hQd, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    field_simp
    ring
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun t k => F t (e.symm k), fun k => hF _, fun t x i j => ?_,
    fun t x y h i => ?_⟩
  · rw [← hFg t x i j]
    exact e.symm.sum_comp fun k => pderiv i (F t k) x * pderiv j (F t k) x
  · have hs := (Real.sqrt_pos.2 (hη0 t)).ne'
    have h1 : ∀ c, circ (i, c) x = circ (i, c) y := fun c => by
      have := h (e (Sum.inl (i, c)))
      simp only [e.symm_apply_apply] at this
      exact mul_left_cancel₀ hs this
    exact ⟨by simpa [circ] using h1 true, by simpa [circ] using h1 false⟩
end NashSel
end P_AsmA

section P_Man
namespace NashSel
open Bundle Filter Manifold Set OMA.S_mo_368355 Topology
open scoped ContDiff Manifold
universe u
lemma converges_of_psOn {T : Type*} [TopologicalSpace T] {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (E n)} (hU : IsOpen U) {F : T → E n → V} (hF : PSOn U F)
    {g : ℕ → T} {h : T} (hg : Tendsto g atTop (𝓝 h)) :
    SmoothConvergesOn U (fun k => F (g k)) (F h) := by
  intro k K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hG : ∀ x ∈ K, ∀ᶠ p : T × E n in 𝓝 (h, x),
      dist (iteratedFDeriv ℝ k (F h) p.2) (iteratedFDeriv ℝ k (F p.1) p.2) < ε := by
    intro x hx
    have hopen : univ ×ˢ U ∈ 𝓝 (h, x) := (isOpen_univ.prod hU).mem_nhds ⟨trivial, hKU hx⟩
    have h1 := (hF.cont k).continuousAt hopen
    have h2 : ContinuousAt (fun p : T × E n => iteratedFDeriv ℝ k (F h) p.2) (h, x) :=
      ContinuousAt.comp (f := fun p : T × E n => (h, p.2))
        (g := fun p : T × E n => iteratedFDeriv ℝ k (F p.1) p.2) h1 (by fun_prop)
    have h3 : Tendsto (fun p : T × E n => dist (iteratedFDeriv ℝ k (F h) p.2)
        (iteratedFDeriv ℝ k (F p.1) p.2)) (𝓝 (h, x)) (𝓝 0) := by
      have := Filter.Tendsto.dist h2 h1
      simpa using this
    exact h3.eventually_lt_const hε
  exact hg.eventually (hK.eventually_forall_of_forall_eventually (x₀ := h)
    (P := fun t y => dist (iteratedFDeriv ℝ k (F h) y) (iteratedFDeriv ℝ k (F t) y) < ε) hG)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma metric_coord_smooth {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : ContMDiffRiemannianMetric I ∞ F (TangentSpace I : M → Type _)) (p : M)
    (a b : F) :
    ContDiffOn ℝ ∞ (fun z => g.inner ((extChartAt I p).symm z)
      (mfderiv 𝓘(ℝ, F) I (extChartAt I p).symm z a)
      (mfderiv 𝓘(ℝ, F) I (extChartAt I p).symm z b)) (extChartAt I p).target := by
  have h1 : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      (fun x => (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p ⟨x, g.inner x⟩).2)
      (chartAt H p).source := fun x hx => by
    refine ((Bundle.Trivialization.contMDiffAt_section_iff _ ?_).1 (g.contMDiff x)).contMDiffWithinAt
    simpa [hom_trivializationAt_baseSet] using hx
  have h3 := (h1.comp (contMDiffOn_extChartAt_symm p) fun z hz => by
    simpa using (extChartAt I p).map_target hz).contDiffOn
  refine ((h3.clm_apply (contDiffOn_const (c := a))).clm_apply (contDiffOn_const (c := b))).congr
    fun z hz => ?_
  have hx : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    simpa using (extChartAt I p).map_target hz
  have hb : (extChartAt I p).symm z ∈ (trivializationAt F (TangentSpace I) p).baseSet := by
    simpa using hx
  have hs : (trivializationAt F (TangentSpace I) p).symmL ℝ ((extChartAt I p).symm z) =
      mfderiv 𝓘(ℝ, F) I (extChartAt I p).symm z := by
    rw [TangentBundle.symmL_trivializationAt hx, (extChartAt I p).right_inv hz, I.range_eq_univ,
      mfderivWithin_univ]
  have hsa : ∀ v : F, (trivializationAt F (TangentSpace I) p).symm ((extChartAt I p).symm z) v =
      mfderiv 𝓘(ℝ, F) I (extChartAt I p).symm z v := fun v =>
    ((Bundle.Trivialization.symmL_apply (R := ℝ) _ hb v).symm.trans (DFunLike.congr_fun hs v))
  simp only [Function.comp]
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hb hb (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  exact (congrArg₂ (fun v w => g.inner ((extChartAt I p).symm z) v w) (hsa a) (hsa b)).symm
section
variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E d) M]
  [IsManifold (𝓡 d) ∞ M]
lemma chartCoefficient_contDiffOn (g : SmoothMetric (d := d) (M := M)) (p : M) (i j : Fin d) :
    ContDiffOn ℝ ∞ (chartCoefficient g p i j) (extChartAt (𝓡 d) p).target :=
  metric_coord_smooth g p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem exists_metric_topology : ∃ τ : TopologicalSpace (SmoothMetric (d := d) (M := M)),
    (∀ (p : M) (i j : Fin d), @PSOn _ τ _ _ _ _ _ _ (extChartAt (𝓡 d) p).target
      (fun g : SmoothMetric (d := d) (M := M) => chartCoefficient g p i j)) ∧
    ∀ (g : ℕ → SmoothMetric (d := d) (M := M)) (h : SmoothMetric (d := d) (M := M)),
      MetricsConverge g h → Tendsto g atTop (@nhds _ τ h) := by
  have hc : ∀ (g : SmoothMetric (d := d) (M := M)) (p : M) (i j : Fin d) (k : ℕ),
      ContinuousOn (iteratedFDeriv ℝ k (chartCoefficient g p i j)) (extChartAt (𝓡 d) p).target :=
    fun g p i j k x hx => (((chartCoefficient_contDiffOn g p i j).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hx)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  let Φ : SmoothMetric (d := d) (M := M) → ∀ q : M × Fin d × Fin d × ℕ,
      C((extChartAt (𝓡 d) q.1).target, ContinuousMultilinearMap ℝ (fun _ : Fin q.2.2.2 => E d) ℝ) :=
    fun g q => ⟨fun z => iteratedFDeriv ℝ q.2.2.2 (chartCoefficient g q.1 q.2.1 q.2.2.1) z,
      continuousOn_iff_continuous_domRestrict.1 (hc g q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
  let τ : TopologicalSpace (SmoothMetric (d := d) (M := M)) := TopologicalSpace.induced Φ inferInstance
  refine ⟨τ, fun p i j => ⟨fun g => chartCoefficient_contDiffOn g p i j, fun k => ?_⟩, fun g h hgh => ?_⟩
  · have hl : LocallyCompactSpace (extChartAt (𝓡 d) p).target :=
      (isOpen_extChartAt_target p).locallyCompactSpace
    have hΦ0 : Continuous Φ := continuous_induced_dom
    have hΦ : Continuous fun g => Φ g (p, i, j, k) := continuous_pi_iff.1 hΦ0 (p, i, j, k)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun q : ((univ : Set (SmoothMetric (d := d) (M := M))) ×ˢ
        (extChartAt (𝓡 d) p).target : Set _) =>
        Φ q.1.1 (p, i, j, k) ⟨q.1.2, q.2.2⟩ :=
      (hΦ.comp (continuous_fst.comp continuous_subtype_val)).eval
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact h1
  · rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    rintro ⟨p, i, j, k⟩
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    have hK' := hK.image continuous_subtype_val
    have := hgh p i j k (Subtype.val '' K) (by rintro _ ⟨x, -, rfl⟩; exact x.2) hK'
    intro s hs
    filter_upwards [this s hs] with m hm x hx
    exact hm x ⟨x, hx, rfl⟩
omit [IsManifold (𝓡 d) ∞ M] in
theorem mapsConverge_of_psOn {T : Type*} [TopologicalSpace T] {q : ℕ} {F : T → M → E q}
    (hF : ∀ p : M, PSOn (extChartAt (𝓡 d) p).target (fun t => F t ∘ (extChartAt (𝓡 d) p).symm))
    {g : ℕ → T} {h : T} (hg : Tendsto g atTop (𝓝 h)) :
    MapsConverge (d := d) (F ∘ g) (F h) := fun p =>
  converges_of_psOn (isOpen_extChartAt_target p) (hF p) hg
theorem exists_emb [CompactSpace M] [T2Space M] [Nonempty M] :
    ∃ (n : ℕ) (u : M → Fin n → ℝ) (ι : Type u) (_ : Fintype ι) (c : ι → M)
      (O : ι → Set (Fin n → ℝ)) (ρ : ι → (Fin n → ℝ) → E d), 0 < n ∧
      ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ u ∧ Function.Injective u ∧
      (∀ x, u x ∈ NashEmbedding.openCube n) ∧ (∀ i, IsOpen (O i)) ∧
      (∀ i, ContDiffOn ℝ ∞ (ρ i) (O i)) ∧
      (∀ i, MapsTo (ρ i) (O i) (extChartAt (𝓡 d) (c i)).target) ∧
      (∀ i x, u x ∈ O i → x ∈ (extChartAt (𝓡 d) (c i)).source ∧
        ρ i (u x) = extChartAt (𝓡 d) (c i) x) ∧ ∀ x, ∃ i, u x ∈ O i := by
  classical
  obtain ⟨ι, f, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 d) (isClosed_univ (X := M))
    (U := fun _ => univ) (fun x _ => univ_mem)
  have hfin : Fintype ι := f.fintype
  have hne : Nonempty ι := ⟨f.ind (Classical.arbitrary M) trivial⟩
  let Φ : M → ι → E d × ℝ := fun x i => (f i x • extChartAt (𝓡 d) (f.c i) x, f i x)
  have hΦ : ContMDiff (𝓡 d) 𝓘(ℝ, ι → E d × ℝ) ∞ Φ := contMDiff_pi_space.2 fun i =>
    ((f i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f i).contMDiff
  set n := Module.finrank ℝ (ι → E d × ℝ) with hn
  have hn0 : 0 < n := Module.finrank_pos
  let eV : (ι → E d × ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  obtain ⟨C, hC⟩ := (isCompact_range (eV.continuous.comp hΦ.continuous)).isBounded.exists_norm_le
  have hC0 : 0 < |C| + 1 := by positivity
  set ε := Real.pi / (|C| + 1) with hε
  have hε0 : 0 < ε := div_pos Real.pi_pos hC0
  let u : M → Fin n → ℝ := fun x => ε • eV (Φ x)
  let pr : ι → (Fin n → ℝ) → E d × ℝ := fun i y => eV.symm (ε⁻¹ • y) i
  have hpr : ∀ i, ContDiff ℝ ∞ (pr i) := fun i =>
    (contDiff_apply ℝ (E d × ℝ) i).comp (eV.symm.contDiff.comp (contDiff_id.const_smul ε⁻¹))
  have hpru : ∀ i x, pr i (u x) = Φ x i := fun i x => by simp [pr, u, hε0.ne']
  let ρ : ι → (Fin n → ℝ) → E d := fun i y => (pr i y).2⁻¹ • (pr i y).1
  have hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) {y | 0 < (pr i y).2} := fun i =>
    (((contDiff_snd.comp (hpr i)).contDiffOn).inv fun y hy => ne_of_gt hy).smul
      (contDiff_fst.comp (hpr i)).contDiffOn
  have ho : ∀ i, IsOpen {y | 0 < (pr i y).2} := fun i =>
    isOpen_lt continuous_const (continuous_snd.comp (hpr i).continuous)
  have hsrc : ∀ i x, 0 < (Φ x i).2 → x ∈ (extChartAt (𝓡 d) (f.c i)).source ∧
      ρ i (u x) = extChartAt (𝓡 d) (f.c i) x := by
    intro i x hx
    have hx' : f i x ≠ 0 := ne_of_gt hx
    refine ⟨by simpa using (f i).support_subset_source hx', ?_⟩
    simp only [ρ, hpru, Φ]
    rw [inv_smul_smul₀ hx']
  refine ⟨n, u, ι, hfin, f.c, fun i => {y | 0 < (pr i y).2} ∩ ρ i ⁻¹' (extChartAt (𝓡 d) (f.c i)).target,
    ρ, hn0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((eV.contDiff.const_smul ε)).comp_contMDiff hΦ
  · intro x y hxy
    have h1 : ∀ i, Φ x i = Φ y i := fun i => by rw [← hpru, ← hpru, hxy]
    have hi := f.apply_ind x trivial
    have h2 := h1 (f.ind x trivial)
    have hx0 : 0 < (Φ x (f.ind x trivial)).2 := by simp [Φ, hi]
    have hy0 : 0 < (Φ y (f.ind x trivial)).2 := by rw [← h2]; exact hx0
    have a := hsrc _ _ hx0
    have b := hsrc _ _ hy0
    exact (extChartAt (𝓡 d) (f.c (f.ind x trivial))).injOn a.1 b.1 (by rw [← a.2, ← b.2, hxy])
  · intro x j
    have h1 : |eV (Φ x) j| ≤ |C| :=
      ((norm_le_pi_norm (eV (Φ x)) j).trans (hC _ ⟨x, rfl⟩)).trans (le_abs_self C)
    have h2 : |u x j| = ε * |eV (Φ x) j| := by simp [u, abs_mul, abs_of_pos hε0]
    rw [h2, hε, div_mul_eq_mul_div, div_lt_iff₀ hC0]
    nlinarith [Real.pi_pos]
  · exact fun i => (hρ i).continuousOn.isOpen_inter_preimage (ho i) (isOpen_extChartAt_target _)
  · exact fun i => (hρ i).mono inter_subset_left
  · exact fun i y hy => hy.2
  · intro i x hx
    exact hsrc i x (by have := hx.1; simpa [hpru] using this)
  · intro x
    have hx0 : 0 < (Φ x (f.ind x trivial)).2 := by simp [Φ, f.apply_ind x trivial]
    have a := hsrc _ _ hx0
    exact ⟨f.ind x trivial, by simpa [hpru] using hx0, by
      change ρ (f.ind x trivial) (u x) ∈ (extChartAt (𝓡 d) (f.c (f.ind x trivial))).target
      rw [a.2]; exact (extChartAt (𝓡 d) _).map_source a.1⟩
section Ambient
variable {n : ℕ} {T : Type*} [TopologicalSpace T]
lemma PSOn.union {E' V : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U₁ U₂ : Set E'} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) {F : T → E' → V}
    (a : PSOn U₁ F) (b : PSOn U₂ F) : PSOn (U₁ ∪ U₂) F := by
  refine ⟨fun t x hx => ?_, fun k q hq => ?_⟩
  · rcases hx with hx | hx
    · exact (a.contDiffAt h₁ t hx).contDiffWithinAt
    · exact (b.contDiffAt h₂ t hx).contDiffWithinAt
  · rcases hq.2 with hx | hx
    · exact ((a.cont k).continuousAt ((isOpen_univ.prod h₁).mem_nhds ⟨trivial, hx⟩)).continuousWithinAt
    · exact ((b.cont k).continuousAt ((isOpen_univ.prod h₂).mem_nhds ⟨trivial, hx⟩)).continuousWithinAt
lemma PSOn.cutoff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {O : Set E'} (hO : IsOpen O)
    {ζ : E' → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hs : tsupport ζ ⊆ O) {F : T → E' → ℝ} (hF : PSOn O F) :
    PSOn univ (fun t x => ζ x * F t x) := by
  have h1 : PSOn O (fun t x => ζ x * F t x) := (PSOn.of_const hO hζ.contDiffOn).mul hO hF
  have ho : IsOpen (tsupport ζ)ᶜ := (isClosed_tsupport ζ).isOpen_compl
  have h2 : PSOn (tsupport ζ)ᶜ (fun t x => ζ x * F t x) :=
    (PSOn.scalar (T := T) (a := fun _ => (0 : ℝ)) continuous_const).congr ho fun t x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  refine (h1.union hO ho h2).mono fun x _ => ?_
  by_cases hx : x ∈ tsupport ζ
  · exact Or.inl (hs hx)
  · exact Or.inr hx
lemma psOn_univ_of_local {E' V : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : T → E' → V}
    (h : ∀ x, ∃ O, IsOpen O ∧ x ∈ O ∧ PSOn O F) : PSOn univ F := by
  refine ⟨fun t x _ => ?_, fun k q _ => ?_⟩
  · obtain ⟨O, hO, hx, hF⟩ := h x
    exact (hF.contDiffAt hO t hx).contDiffWithinAt
  · obtain ⟨O, hO, hx, hF⟩ := h q.2
    exact ((hF.cont k).continuousAt
      ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hx⟩)).continuousWithinAt
open NashEmbedding NashEmbedding.Sobolev in
lemma periodicExtR_psOn {φ : T → (Fin n → ℝ) → ℝ} (h : PSOn univ φ)
    (hs : ∀ t x, φ t x ≠ 0 → x ∈ openCube n) : PSOn univ (fun t => periodicExtR n (φ t)) := by
  classical
  refine psOn_univ_of_local fun x₀ => ⟨Metric.ball x₀ 1, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos, ?_⟩
  have hpi := Real.pi_pos
  set N : ℤ := ⌈(Real.pi + ‖x₀‖ + 1) / (2 * Real.pi)⌉ with hN
  set K : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N) N with hK
  have hz : ∀ t, ∀ x ∈ Metric.ball x₀ 1, ∀ k ∉ K, φ t (x + periodicShift n k) = 0 := by
    intro t x hx k hk
    by_contra hne
    refine hk (Fintype.mem_piFinset.2 fun i => ?_)
    have h1 : |x i + 2 * Real.pi * (k i : ℝ)| < Real.pi := hs t _ hne i
    have h2 : |x i| ≤ ‖x₀‖ + 1 := by
      have a1 : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
      have a2 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by simpa using norm_add_le x₀ (x - x₀)
      have a3 : ‖x - x₀‖ < 1 := by rw [← dist_eq_norm]; exact hx
      linarith
    have h3 : |(k i : ℝ)| ≤ (Real.pi + ‖x₀‖ + 1) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : |(k i : ℝ)| * (2 * Real.pi) = |2 * Real.pi * (k i : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; ring
      rw [h4]
      have h5 : |2 * Real.pi * (k i : ℝ)| ≤ |x i + 2 * Real.pi * (k i : ℝ)| + |x i| := by
        have := abs_sub (x i + 2 * Real.pi * (k i : ℝ)) (x i)
        simpa using this
      linarith
    have h6 := (abs_le.1 (h3.trans (Int.le_ceil _)))
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩
  have hsum : PSOn (Metric.ball x₀ 1) (fun t x => ∑ k ∈ K, φ t (x + periodicShift n k)) :=
    PSOn.sum Metric.isOpen_ball K (F := fun k t x => φ t (x + periodicShift n k)) fun k _ =>
      PSOn.comp Metric.isOpen_ball isOpen_univ h
        (PSOn.of_const Metric.isOpen_ball (contDiff_id.add contDiff_const).contDiffOn)
        (fun _ _ _ => trivial)
  refine hsum.congr Metric.isOpen_ball fun t x hx => ?_
  simp only [periodicExtR, periodicExtension]
  rw [tsum_eq_sum (s := K) fun k hk => by rw [hz t x hx k hk]; simp]
  simp
noncomputable def locMat (g : SmoothMetric (d := d) (M := M)) (c : M) (u : M → Fin n → ℝ)
    (ρ : (Fin n → ℝ) → E d) (y : Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ ρ y (Pi.single a 1) i * chartCoefficient g c i j (ρ y) *
      fderiv ℝ ρ y (Pi.single b 1) j +
    ∑ k, fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y (Pi.single a 1) k *
      fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y (Pi.single b 1) k
lemma coef_apply (g : SmoothMetric (d := d) (M := M)) (c : M) (z a b : E d) :
    ∑ i, ∑ j, a i * chartCoefficient g c i j z * b j =
      g.inner ((extChartAt (𝓡 d) c).symm z)
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm z a)
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm z b) := by
  let G : E d →L[ℝ] E d →L[ℝ] ℝ := g.inner ((extChartAt (𝓡 d) c).symm z)
  let D : E d →L[ℝ] E d := mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm z
  have hs : ∀ a : E d, a = ∑ i, a i • EuclideanSpace.single i (1 : ℝ) := fun a => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  change ∑ i, ∑ j, a i * G (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)) * b j =
    G (D a) (D b)
  conv_rhs => rw [hs a, hs b]
  simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
open Matrix in
lemma locMat_quad (g : SmoothMetric (d := d) (M := M)) (c : M) (u : M → Fin n → ℝ)
    (ρ : (Fin n → ℝ) → E d) (y v w : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.of (locMat g c u ρ y)).mulVec w =
      g.inner ((extChartAt (𝓡 d) c).symm (ρ y))
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm (ρ y) (fderiv ℝ ρ y v))
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm (ρ y) (fderiv ℝ ρ y w)) +
      fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y v ⬝ᵥ
        fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y w := by
  set R := fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y with hR
  set J := fderiv ℝ ρ y with hJ
  let A : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun a i => J (Pi.single a 1) i
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i => R (Pi.single a 1) i
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => chartCoefficient g c i j (ρ y)
  have hs : ∀ v : Fin n → ℝ, v = ∑ a, v a • Pi.single a (1 : ℝ) := fun v => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hA : ∀ v, v ᵥ* A = fun i => J v i := fun v => by
    ext i
    conv_rhs => rw [hs v]
    simp [Matrix.vecMul, dotProduct, A, map_sum]
  have hB : ∀ v, v ᵥ* B = R v := fun v => by
    ext i
    conv_rhs => rw [hs v]
    simp [Matrix.vecMul, dotProduct, B, map_sum, Finset.sum_apply]
  have hM : Matrix.of (locMat g c u ρ y) = A * C * Aᵀ + B * Bᵀ := by
    ext a b
    simp only [Matrix.of_apply, locMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, A, B, C]
    rw [Finset.sum_comm]
  have hq : ∀ (m : ℕ) (P : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ),
      v ⬝ᵥ (P * Q * Pᵀ).mulVec w = (v ᵥ* P) ⬝ᵥ Q.mulVec (w ᵥ* P) := fun m P Q => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      Matrix.mulVec_transpose]
  have hq1 := hq n B 1
  rw [Matrix.mul_one, Matrix.one_mulVec, hB, hB] at hq1
  rw [hM, Matrix.add_mulVec, dotProduct_add, hq d A C, hq1, hA, hA, ← coef_apply g c (ρ y)]
  congr 1
  simp only [dotProduct, Matrix.mulVec, C, Matrix.of_apply, Finset.mul_sum, mul_assoc]
lemma locMat_symm (g : SmoothMetric (d := d) (M := M)) (c : M) (u : M → Fin n → ℝ)
    (ρ : (Fin n → ℝ) → E d) (y : Fin n → ℝ) (a b : Fin n) :
    locMat g c u ρ y a b = locMat g c u ρ y b a := by
  have hc : ∀ i j, chartCoefficient g c i j (ρ y) = chartCoefficient g c j i (ρ y) := fun i j =>
    g.symm _ _ _
  unfold locMat
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hc]; ring
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
noncomputable def dU (u : M → Fin n → ℝ) (x : M) (v : TangentSpace (𝓡 d) x) : Fin n → ℝ :=
  mfderiv (𝓡 d) 𝓘(ℝ, Fin n → ℝ) u x v
lemma rem_apply {O : Set (Fin n → ℝ)} (hO : IsOpen O) {c : M} {u : M → Fin n → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ u) {ρ : (Fin n → ℝ) → E d} (hρ : ContDiffOn ℝ ∞ ρ O)
    (hm : MapsTo ρ O (extChartAt (𝓡 d) c).target) {y : Fin n → ℝ} (hy : y ∈ O) (v : Fin n → ℝ) :
    fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y v = v -
      dU u ((extChartAt (𝓡 d) c).symm (ρ y))
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm (ρ y) (fderiv ℝ ρ y v)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (𝓡 d) ρ y (fderiv ℝ ρ y) :=
    (((hρ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt
  have h2 := (((contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓡 d) c).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds (hm hy))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (hu.mdifferentiableAt (x := (extChartAt (𝓡 d) c).symm (ρ y)) (by simp)).hasMFDerivAt
  have h4 := (h3.comp y (h2.comp y h1)).hasFDerivAt
  have h5 := (hasFDerivAt_id y).sub h4
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L v) h5.fderiv
lemma locMat_psOn {O : Set (Fin n → ℝ)} (hO : IsOpen O) {c : M} {u : M → Fin n → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ u) {ρ : (Fin n → ℝ) → E d} (hρ : ContDiffOn ℝ ∞ ρ O)
    (hm : MapsTo ρ O (extChartAt (𝓡 d) c).target) {g : T → SmoothMetric (d := d) (M := M)}
    (hg : ∀ i j, PSOn (extChartAt (𝓡 d) c).target (fun t => chartCoefficient (g t) c i j))
    (a b : Fin n) : PSOn O (fun t y => locMat (g t) c u ρ y a b) := by
  have hr : ContDiffOn ℝ ∞ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) O := by
    refine contDiffOn_id.sub ?_
    have h1 : ContDiffOn ℝ ∞ (fun z => u ((extChartAt (𝓡 d) c).symm z)) (extChartAt (𝓡 d) c).target :=
      (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
    exact h1.comp hρ hm
  have hd : ∀ (a : Fin n) (i : Fin d), PSOn O (fun (_ : T) y => fderiv ℝ ρ y (Pi.single a 1) i) :=
    fun a i => PSOn.of_const hO (((EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hρ.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const)))
  have hd' : ∀ (a k : Fin n), PSOn O (fun (_ : T) y =>
      fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y (Pi.single a 1) k) :=
    fun a k => PSOn.of_const hO ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
      k).contDiff.comp_contDiffOn ((hr.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const))
  refine PSOn.add hO ?_ ?_
  · refine PSOn.sum hO _ (F := fun i t y => ∑ j, fderiv ℝ ρ y (Pi.single a 1) i *
      chartCoefficient (g t) c i j (ρ y) * fderiv ℝ ρ y (Pi.single b 1) j) fun i _ => ?_
    refine PSOn.sum hO _ (F := fun j t y => fderiv ℝ ρ y (Pi.single a 1) i *
      chartCoefficient (g t) c i j (ρ y) * fderiv ℝ ρ y (Pi.single b 1) j) fun j _ => ?_
    exact ((hd a i).mul hO (PSOn.comp hO (isOpen_extChartAt_target c) (hg i j)
      (PSOn.of_const hO hρ) fun _ => hm)).mul hO (hd b j)
  · exact PSOn.sum hO _ (F := fun k (_ : T) y =>
      fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y (Pi.single a 1) k *
      fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y (Pi.single b 1) k)
      fun k _ => (hd' a k).mul hO (hd' b k)
open Matrix in
lemma locMat_pull {O : Set (Fin n → ℝ)} (hO : IsOpen O) {c : M} {u : M → Fin n → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ u) {ρ : (Fin n → ℝ) → E d} (hρ : ContDiffOn ℝ ∞ ρ O)
    (hm : MapsTo ρ O (extChartAt (𝓡 d) c).target)
    (hl : ∀ x, u x ∈ O → x ∈ (extChartAt (𝓡 d) c).source ∧ ρ (u x) = extChartAt (𝓡 d) c x)
    (g : SmoothMetric (d := d) (M := M)) {x : M} (hx : u x ∈ O) (v w : TangentSpace (𝓡 d) x) :
    dU u x v ⬝ᵥ (Matrix.of (locMat g c u ρ (u x))).mulVec (dU u x w) = g.inner x v w := by
  have hsx : (extChartAt (𝓡 d) c).symm (ρ (u x)) = x := by
    rw [(hl x hx).2, (extChartAt (𝓡 d) c).left_inv (hl x hx).1]
  have h1 := (hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (𝓡 d) ρ (u x) (fderiv ℝ ρ (u x)) :=
    (((hρ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt
  have h3 := (((contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓡 d) c).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds (hm hx))).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := h3.comp x (h2.comp x h1)
  have hev : ((extChartAt (𝓡 d) c).symm ∘ ρ ∘ u) =ᶠ[𝓝 x] id := by
    filter_upwards [(hO.preimage hu.continuous).mem_nhds hx] with x' hx'
    simp only [Function.comp, id]
    rw [(hl x' hx').2, (extChartAt (𝓡 d) c).left_inv (hl x' hx').1]
  have h5 := hasMFDerivAt_unique h4 ((hasMFDerivAt_id x).congr_of_eventuallyEq hev)
  have h6 : ∀ a : E d, (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm (ρ (u x))
      (fderiv ℝ ρ (u x) (dU u x a)) : E d) = a := fun a =>
    congrArg (fun L : E d →L[ℝ] E d => L a) h5
  have h7 : ∀ x', x' = x → ∀ a b : E d,
      (g.inner x' : E d →L[ℝ] E d →L[ℝ] ℝ) a b = (g.inner x : E d →L[ℝ] E d →L[ℝ] ℝ) a b := by
    rintro _ rfl a b; rfl
  have h8 : ∀ x', x' = x → ∀ a : E d, dU u x' a = dU u x a := by rintro _ rfl a; rfl
  have h9 : ∀ a : E d, fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) (u x)
      (dU u x a) = 0 := fun a => by
    rw [rem_apply hO hu hρ hm hx]
    refine sub_eq_zero.2 ?_
    refine ((h8 _ hsx _).trans ?_).symm
    exact congrArg (fun z : E d => dU u x z) (h6 a)
  rw [locMat_quad, h9 v, zero_dotProduct, add_zero]
  refine (h7 _ hsx _ _).trans ?_
  exact congrArg₂ (fun a b : E d => (g.inner x : E d →L[ℝ] E d →L[ℝ] ℝ) a b) (h6 v) (h6 w)
open Matrix in
lemma locMat_pos {O : Set (Fin n → ℝ)} (hO : IsOpen O) {c : M} {u : M → Fin n → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ u) {ρ : (Fin n → ℝ) → E d} (hρ : ContDiffOn ℝ ∞ ρ O)
    (hm : MapsTo ρ O (extChartAt (𝓡 d) c).target) (g : SmoothMetric (d := d) (M := M))
    {y : Fin n → ℝ} (hy : y ∈ O) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (Matrix.of (locMat g c u ρ y)).mulVec v := by
  have hself : ∀ r : Fin n → ℝ, 0 ≤ r ⬝ᵥ r := fun r => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [locMat_quad]
  by_cases h0 : mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) c).symm (ρ y) (fderiv ℝ ρ y v) = 0
  · have h1 : fderiv ℝ (fun y => y - u ((extChartAt (𝓡 d) c).symm (ρ y))) y v = v := by
      rw [rem_apply hO hu hρ hm hy, h0]
      have : dU u ((extChartAt (𝓡 d) c).symm (ρ y)) (0 : TangentSpace (𝓡 d) _) = 0 :=
        (mfderiv (𝓡 d) 𝓘(ℝ, Fin n → ℝ) u ((extChartAt (𝓡 d) c).symm (ρ y))).map_zero
      rw [this, sub_zero]
    have h2 : 0 < v ⬝ᵥ v := (hself v).lt_of_ne fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    have h3 : g.inner ((extChartAt (𝓡 d) c).symm (ρ y)) 0 0 = 0 :=
      (g.inner ((extChartAt (𝓡 d) c).symm (ρ y)) 0).map_zero
    rw [h1, h0, h3, zero_add]
    exact h2
  · exact add_pos_of_pos_of_nonneg (g.pos _ _ h0) (hself _)
universe w
open Matrix NashEmbedding in
theorem exists_ambient [CompactSpace M] [T2Space M] [Nonempty M] :
    ∃ (n : ℕ) (u : M → Fin n → ℝ)
      (G : SmoothMetric (d := d) (M := M) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ), 0 < n ∧
      ContMDiff (𝓡 d) 𝓘(ℝ, Fin n → ℝ) ∞ u ∧ Function.Injective u ∧ (∀ x, u x ∈ openCube n) ∧
      (∀ g, IsPosDefSmoothMetric (G g)) ∧
      (∀ g x (v w : TangentSpace (𝓡 d) x),
        dU u x v ⬝ᵥ (G g (u x)).mulVec (dU u x w) = g.inner x v w) ∧
      ∀ (T : Type w) [TopologicalSpace T] (g : T → SmoothMetric (d := d) (M := M)),
        (∀ p i j, PSOn (extChartAt (𝓡 d) p).target (fun t => chartCoefficient (g t) p i j)) →
        ∀ i j, PSOn univ (fun t x => G (g t) x i j) := by
  classical
  obtain ⟨n, u, ι, _, c, O, ρ, hn, hu, huinj, hcube, hO, hρ, hm, hl, hcov⟩ :=
    exists_emb (d := d) (M := M)
  have hCo : IsOpen (openCube n) := by
    have : openCube n = ⋂ j : Fin n, {x : Fin n → ℝ | |x j| < Real.pi} := by
      ext x; simp [openCube]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt ((continuous_apply j).abs) continuous_const
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin n → ℝ)
    (isCompact_range hu.continuous).isClosed (fun i => O i ∩ openCube n)
    (fun i => (hO i).inter hCo) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := hcov x
      exact mem_iUnion.2 ⟨i, hi, hcube x⟩)
  let ζ : ι → (Fin n → ℝ) → ℝ := fun i => f i
  have hζs : ∀ i, ContDiff ℝ ∞ (ζ i) := fun i => (f i).contMDiff.contDiff
  have hζ0 : ∀ i y, 0 ≤ ζ i y := fun i y => f.nonneg i y
  have hζ1 : ∀ y, ∑ i, ζ i y ≤ 1 := fun y => by
    have := f.sum_le_one y; rwa [finsum_eq_sum_of_fintype] at this
  have hζK : ∀ x, ∑ i, ζ i (u x) = 1 := fun x => by
    have := f.sum_eq_one (x := u x) ⟨x, rfl⟩; rwa [finsum_eq_sum_of_fintype] at this
  have hζO : ∀ i y, ζ i y ≠ 0 → y ∈ O i ∧ y ∈ openCube n := fun i y hy =>
    hf i (subset_tsupport _ hy)
  let L : SmoothMetric (d := d) (M := M) → ι → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun g i y => Matrix.of (locMat g (c i) u (ρ i) y)
  let G₀ : SmoothMetric (d := d) (M := M) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun g y => 1 + ∑ i, ζ i y • (L g i y - 1)
  have hG1 : ∀ g y a b, (G₀ g y - 1) a b = ∑ i, ζ i y * (L g i y a b + -(1 : Matrix _ _ ℝ) a b) := by
    intro g y a b
    have h : G₀ g y - 1 = ∑ i, ζ i y • (L g i y - 1) := add_sub_cancel_left _ _
    rw [h, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, sub_eq_add_neg]
  have hsupp : ∀ g y, G₀ g y - 1 ≠ 0 → y ∈ openCube n := by
    intro g y hy
    by_contra hc
    refine hy ?_
    ext a b
    rw [hG1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ζ i y = 0 := by_contra fun h => hc (hζO i y h).2
    rw [this, zero_mul]
  have hP1 : ∀ (T : Type w) [TopologicalSpace T] (g : T → SmoothMetric (d := d) (M := M)),
      (∀ p i j, PSOn (extChartAt (𝓡 d) p).target (fun t => chartCoefficient (g t) p i j)) →
      ∀ a b, PSOn univ (fun t y => (G₀ (g t) y - 1) a b) := by
    intro T _ g hg a b
    simp only [hG1]
    refine PSOn.sum isOpen_univ _
      (F := fun i t y => ζ i y * (L (g t) i y a b + -(1 : Matrix _ _ ℝ) a b)) fun i _ => ?_
    refine PSOn.cutoff (hO i) (hζs i) (fun y hy => (hf i hy).1) ?_
    exact (locMat_psOn (hO i) hu (hρ i) (hm i) (hg (c i)) a b).add (hO i)
      (PSOn.scalar (a := fun _ => -(1 : Matrix (Fin n) (Fin n) ℝ) a b) continuous_const)
  have hquad : ∀ g y v w, v ⬝ᵥ (G₀ g y).mulVec w =
      (1 - ∑ i, ζ i y) * (v ⬝ᵥ w) + ∑ i, ζ i y * (v ⬝ᵥ (L g i y).mulVec w) := by
    intro g y v w
    simp only [G₀, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.sum_mulVec,
      dotProduct_sum, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_mul, one_mul, Finset.sum_mul]
    ring
  have hsm : ∀ g, ContDiff ℝ ∞ (G₀ g) := by
    intro g
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    have h1 := (hP1 PUnit (fun _ => g) (fun p i j => PSOn.of_const (isOpen_extChartAt_target p)
      (chartCoefficient_contDiffOn g p i j)) a b).smooth PUnit.unit
    have h2 := (contDiffOn_univ.1 h1).add (contDiff_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) a b))
    have h3 : (fun y => G₀ g y a b) =
        fun y => (G₀ g y - 1) a b + (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
      funext y; rw [Matrix.sub_apply, sub_add_cancel]
    have h4 : ContDiff ℝ ∞ (fun y => G₀ g y a b) := by rw [h3]; exact h2
    exact h4
  have hcpt : ∀ g, HasCompactSupport fun y => G₀ g y - 1 := fun g => by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin n → ℝ) Real.pi) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j => (hsupp g y hy j).le
  have hpd : ∀ g y, (G₀ g y).PosDef := by
    intro g y
    refine posDef_of_isSymm_of_quadForm_pos ?_ fun v hv => ?_
    · ext a b
      have h1 := hG1 g y a b
      have h2 := hG1 g y b a
      have h3 : ∑ i, ζ i y * (L g i y a b + -(1 : Matrix _ _ ℝ) a b) =
          ∑ i, ζ i y * (L g i y b a + -(1 : Matrix _ _ ℝ) b a) :=
        Finset.sum_congr rfl fun i _ => by
          simp only [L, Matrix.of_apply]
          rw [locMat_symm, Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
      rw [Matrix.sub_apply] at h1 h2
      have h4 : (1 : Matrix (Fin n) (Fin n) ℝ) a b = (1 : Matrix (Fin n) (Fin n) ℝ) b a := by
        rw [Matrix.one_apply, Matrix.one_apply]; simp only [eq_comm]
      rw [Matrix.transpose_apply]
      linarith
    · rw [hquad]
      have hvv : 0 < v ⬝ᵥ v := (Finset.sum_nonneg fun i _ => mul_self_nonneg _ :
        (0 : ℝ) ≤ v ⬝ᵥ v).lt_of_ne fun h => hv (dotProduct_self_eq_zero.1 h.symm)
      have hterm : ∀ i, 0 ≤ ζ i y * (v ⬝ᵥ (L g i y).mulVec v) := fun i => by
        rcases eq_or_ne (ζ i y) 0 with h | h
        · rw [h, zero_mul]
        · exact mul_nonneg (hζ0 i y) (locMat_pos (hO i) hu (hρ i) (hm i) g (hζO i y h).1 hv).le
      rcases (hζ1 y).lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hvv)
          (Finset.sum_nonneg fun i _ => hterm i)
      · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
        rw [h, sub_self, zero_mul, zero_add]
        exact Finset.sum_pos' (fun i _ => hterm i) ⟨i, Finset.mem_univ i,
          mul_pos ((hζ0 i y).lt_of_ne (Ne.symm hi))
            (locMat_pos (hO i) hu (hρ i) (hm i) g (hζO i y hi).1 hv)⟩
  refine ⟨n, u, fun g => periodicMatrixExt n (G₀ g), hn, hu, huinj, hcube,
    fun g => ⟨periodicMatrixExt_smoothPeriodic (hsm g) (hcpt g),
      periodicMatrixExt_posDef (hsupp g) (hpd g)⟩, fun g x v w => ?_, fun T _ g hg a b => ?_⟩
  · change dU u x v ⬝ᵥ (periodicMatrixExt n (G₀ g) (u x)).mulVec (dU u x w) = _
    rw [periodicMatrixExt_eq_of_mem (hsupp g) fun j => (hcube x j).le, hquad, hζK, sub_self, zero_mul,
      zero_add]
    calc ∑ i, ζ i (u x) * (dU u x v ⬝ᵥ (L g i (u x)).mulVec (dU u x w))
        = ∑ i, ζ i (u x) * g.inner x v w := Finset.sum_congr rfl fun i _ => by
          rcases eq_or_ne (ζ i (u x)) 0 with h | h
          · rw [h, zero_mul, zero_mul]
          · rw [locMat_pull (hO i) hu (hρ i) (hm i) (hl i) g (hζO i _ h).1]
      _ = g.inner x v w := by rw [← Finset.sum_mul, hζK, one_mul]
  · have h1 := periodicExtR_psOn (hP1 T g hg a b) fun t y hy =>
      hsupp (g t) y fun h => hy (by rw [h]; rfl)
    exact (PSOn.add isOpen_univ (PSOn.scalar (a := fun _ : T => (1 : Matrix (Fin n) (Fin n) ℝ) a b)
      continuous_const) h1)
end Ambient
end
end NashSel
end P_Man

section P_Imm
-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/AtiyahSinger/Geometry/CompactEuclideanEmbedding.lean#L61
noncomputable section
namespace AtiyahSinger
open Manifold Set Topology
open scoped ContDiff
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
theorem isImmersion_of_injective_mfderiv
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  classical
  let C := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ E))
  have hlocal : IsImmersionOfComplement C 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
    intro x
    let φ := chartAt E x
    let ψ := chartAt F (f x)
    let a : E := φ x
    let g : E → F := ψ ∘ f ∘ φ.symm
    let Ω : Set E := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)
    have hΩ : IsOpen Ω :=
      φ.isOpen_inter_preimage_symm (ψ.open_source.preimage f.contMDiff.continuous)
    have haΩ : a ∈ Ω := by
      simp [Ω, a, φ, ψ]
    have hg : ContDiffOn ℝ ∞ g Ω := by
      apply ContMDiffOn.contDiffOn
      apply (contMDiffOn_chart (I := 𝓘(ℝ, F)) (x := f x)).comp
      · exact f.contMDiff.comp_contMDiffOn
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).mono (fun y hy ↦ hy.1))
      · intro y hy
        exact hy.2
    have hga : ContDiffAt ℝ ∞ g a := hg.contDiffAt (hΩ.mem_nhds haΩ)
    let L : E →L[ℝ] F := fderiv ℝ g a
    have hL : Function.Injective L := by
      have hd := (f.contMDiff x).mdifferentiableAt (by simp)
      have heq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) = L := by
        simp only [mfderiv, hd, ↓reduceIte, writtenInExtChartAt, mfld_simps,
          fderivWithin_univ]
        rfl
      exact heq ▸ hf x
    obtain ⟨D, hD⟩ := Submodule.exists_isCompl L.range
    let e : (E × D) ≃L[ℝ] F :=
      L.coprodSubtypeLEquivOfIsCompl hD (LinearMap.ker_eq_bot.mpr hL)
    have he (z : E × D) : e z = L z.1 + z.2.val := rfl
    let h : E × D → F := fun z ↦ g z.1 + z.2.val
    let W : Set (E × D) := Ω ×ˢ Set.univ
    have hW : IsOpen W := hΩ.prod isOpen_univ
    have haW : (a, (0 : D)) ∈ W := ⟨haΩ, trivial⟩
    have hh : ContDiffOn ℝ ∞ h W := by
      exact (hg.comp contDiff_fst.contDiffOn (fun z (hz : z ∈ W) ↦ hz.1)).add
        ((D.subtypeL.contDiff.comp contDiff_snd).contDiffOn)
    have hha : ContDiffAt ℝ ∞ h (a, (0 : D)) := hh.contDiffAt (hW.mem_nhds haW)
    have hhd : HasFDerivAt h (e : E × D →L[ℝ] F) (a, 0) := by
      have hd := ((hga.differentiableAt (by simp)).hasFDerivAt.comp (a, (0 : D))
          (hasFDerivAt_fst (p := (a, (0 : D))))).add
        (D.subtypeL.hasFDerivAt.comp (a, (0 : D)) (hasFDerivAt_snd (p := (a, (0 : D)))))
      have he' : (e : E × D →L[ℝ] F) = L.comp (ContinuousLinearMap.fst ℝ E D) +
          D.subtypeL.comp (ContinuousLinearMap.snd ℝ E D) := ContinuousLinearMap.ext fun z => he z
      rw [he']; exact hd
    let W' : Set (E × D) := W ∩ {z | (fderiv ℝ h z).IsInvertible}
    have hW' : IsOpen W' :=
      (hh.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
        ContinuousLinearEquiv.isOpen
    have haW' : (a, (0 : D)) ∈ W' := by
      refine ⟨haW, ?_⟩
      exact ⟨e, hhd.fderiv.symm⟩
    let H₀ : OpenPartialHomeomorph (E × D) F :=
      hha.toOpenPartialHomeomorph h hhd (by simp)
    let H : OpenPartialHomeomorph (E × D) F := H₀.restr W'
    have hHsource : H.source ⊆ W' := by
      intro z hz
      exact hW'.interior_eq ▸ hz.2
    have haH : (a, (0 : D)) ∈ H.source := by
      exact ⟨hha.mem_toOpenPartialHomeomorph_source hhd (by simp),
        (by simpa only [hW'.interior_eq] using haW')⟩
    have hH (z : E × D) : H z = h z := rfl
    have hHcd : ContDiffOn ℝ ∞ H H.source := by
      exact hh.mono (fun z hz ↦ (hHsource hz).1)
    have hHinv : ContDiffOn ℝ ∞ H.symm H.target := by
      intro y hy
      have hp := hHsource (H.map_target hy)
      have hhp : ContDiffAt ℝ ∞ h (H.symm y) := hh.contDiffAt (hW.mem_nhds hp.1)
      obtain ⟨d, hd⟩ := hp.2
      have hd' : HasFDerivAt H (d : E × D →L[ℝ] F) (H.symm y) := by
        change HasFDerivAt h _ _
        rw [hd]
        exact (hhp.differentiableAt (by simp)).hasFDerivAt
      exact (H.contDiffAt_symm hy hd' hhp).contDiffWithinAt
    let χ : OpenPartialHomeomorph N F :=
      ψ.trans (H.symm.trans e.toHomeomorph.toOpenPartialHomeomorph)
    have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ N := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · apply e.contDiff.contMDiff.comp_contMDiffOn
        apply (contMDiffOn_iff_contDiffOn.mpr hHinv).comp
          ((contMDiffOn_chart (I := 𝓘(ℝ, F)) (x := f x)).mono (fun z (hz : z ∈ χ.source) ↦ hz.1))
        intro z hz
        exact hz.2.1
      · apply (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (x := f x)).comp
        · exact (contMDiffOn_iff_contDiffOn.mpr hHcd).comp
            e.symm.contDiff.contMDiff.contMDiffOn (fun z hz ↦ hz.1.2)
        · intro z hz
          exact hz.2
    let U : Set E := (fun u : E ↦ (u, (0 : D))) ⁻¹' H.source
    have hU : IsOpen U := H.open_source.preimage (continuous_id.prodMk continuous_const)
    let V : Set M := φ.source ∩ φ ⁻¹' U
    have hV : IsOpen V := φ.isOpen_inter_preimage hU
    let θ := φ.restr V
    have hxθ : x ∈ θ.source := by
      have hxV : x ∈ V := ⟨mem_chart_source E x, haH⟩
      change x ∈ φ.source ∩ interior V
      refine ⟨mem_chart_source E x, ?_⟩
      simpa only [hV.interior_eq] using hxV
    have hfxχ : f x ∈ χ.source := by
      refine ⟨mem_chart_source F (f x), ?_⟩
      refine ⟨?_, trivial⟩
      have heqa : h (a, (0 : D)) = ψ (f x) := by simp [h, g, a, φ]
      change ψ (f x) ∈ H.target
      rw [← heqa]
      exact H.map_source haH
    have hθ : θ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
      restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E))
        (IsManifold.chart_mem_maximalAtlas x) hV
    have hi : IsImmersionAtOfComplement D 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
      apply IsImmersionAtOfComplement.mk_of_continuousAt f.contMDiff.continuous.continuousAt e
        θ χ hxθ hfxχ hθ hχ
      intro u hu
      have hu' : u ∈ θ.target := by simpa only [mfld_simps] using hu
      have huθ : θ.symm u ∈ θ.source := θ.map_target hu'
      have huH : (u, (0 : D)) ∈ H.source := by
        have hv : θ.symm u ∈ V := hV.interior_eq ▸ huθ.2
        have heu : φ (θ.symm u) = u := θ.right_inv hu'
        exact heu ▸ hv.2
      change e (H.symm (ψ (f (φ.symm u)))) = e (u, 0)
      apply congrArg e
      simpa only [hH, h, g, Function.comp_apply, Submodule.coe_zero, add_zero] using H.left_inv huH
    have hdim : Module.finrank ℝ D = Module.finrank ℝ F - Module.finrank ℝ E := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hD
      rw [LinearMap.finrank_range_of_inj hL] at hadd
      omega
    have heC : D ≃L[ℝ] C := ContinuousLinearEquiv.ofFinrankEq (by simpa [C] using hdim)
    exact hi.trans_F heC
  exact hlocal.isImmersion
end AtiyahSinger
end
end P_Imm

section P_Fin
namespace NashSel
open Bundle Filter Manifold Set OMA.S_mo_368355 Topology NashEmbedding NashEmbedding.Sobolev Matrix
open scoped ContDiff Manifold
universe u
lemma fderiv_eq_sum {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x a : Fin n → ℝ) :
    fderiv ℝ f x a = ∑ i, a i * pderiv i f x := by
  have h : a = ∑ i, a i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul, pderiv]
lemma gram_quad {n q : ℕ} {f : Fin q → (Fin n → ℝ) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (h : ∀ i j, ∑ e, pderiv i (f e) x * pderiv j (f e) x = G i j)
    (a b : Fin n → ℝ) : ∑ e, fderiv ℝ (f e) x a * fderiv ℝ (f e) x b = a ⬝ᵥ G.mulVec b := by
  calc _ = ∑ e, ∑ i, ∑ j, (a i * b j) * (pderiv i (f e) x * pderiv j (f e) x) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [fderiv_eq_sum, fderiv_eq_sum, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ e, (a i * b j) * (pderiv i (f e) x * pderiv j (f e) x) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        simp only [dotProduct, Matrix.mulVec, ← h, ← Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
lemma eq_of_cos_sin {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| < Real.pi) (h1 : Real.cos a = Real.cos b)
    (h2 : Real.sin a = Real.sin b) : a = b := by
  have h3 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, h1, h2]; linarith [Real.sin_sq_add_cos_sq b]
  have ha' := abs_lt.1 ha
  have hb' := abs_lt.1 hb
  linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h3]
theorem sol (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (E d) M] [IsManifold (𝓡 d) ∞ M] :
    ∃ (n : ℕ) (F : SmoothMetric (d := d) (M := M) → M → E n),
      (∀ g, IsIsometricEmbedding g (F g)) ∧
      ∀ g h, MetricsConverge g h → MapsConverge (d := d) (F ∘ g) (F h) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, fun _ _ => 0, fun g => ⟨⟨?_, Topology.IsEmbedding.of_subsingleton _⟩,
      fun p => hM.elim p⟩, fun g h _ p => hM.elim p⟩
    exact AtiyahSinger.isImmersion_of_injective_mfderiv (E := E d) (F := E 0) (M := M) (N := E 0)
      ⟨fun _ => 0, contMDiff_const⟩ fun x => hM.elim x
  obtain ⟨n, u, G, hn, hu, hinj, hcube, hG, hpull, hGP⟩ := exists_ambient (d := d) (M := M)
  obtain ⟨τ, hτ1, hτ2⟩ := exists_metric_topology (d := d) (M := M)
  letI := τ
  obtain ⟨q, F, hF, hFg, hFi⟩ := torus_sel hn (g := fun t => G t) hG (hGP _ (fun t => t) hτ1)
  let Φ : SmoothMetric (d := d) (M := M) → (Fin n → ℝ) → E q := fun g x =>
    WithLp.toLp 2 (fun e => F g e x)
  have hΦ : PSOn univ Φ := (PSOn.pi isOpen_univ (F := fun g x e => F g e x) hF).clm isOpen_univ
    ((EuclideanSpace.equiv (Fin q) ℝ).symm : (Fin q → ℝ) →L[ℝ] E q)
  have hΦs : ∀ g, ContDiff ℝ ∞ (Φ g) := fun g => contDiffOn_univ.1 (hΦ.smooth g)
  have hsm : ∀ g, ContMDiff (𝓡 d) (𝓡 q) ∞ (fun x => Φ g (u x)) := fun g =>
    (hΦs g).contMDiff.comp hu
  have hD : ∀ g (p : M) (v : TangentSpace (𝓡 d) p),
      mfderiv (𝓡 d) (𝓡 q) (fun x => Φ g (u x)) p v = fderiv ℝ (Φ g) (u p) (dU u p v) := by
    intro g p v
    have h1 := (hu.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (𝓡 q) (Φ g) (u p) (fderiv ℝ (Φ g) (u p)) :=
      (((hΦs g).differentiable (by simp) (u p)).hasFDerivAt).hasMFDerivAt
    have h3 := (h2.comp p h1).mfderiv
    exact congrArg (fun L => L v) h3
  have hC : ∀ g z a (e : Fin q), (fderiv ℝ (Φ g) z a) e = fderiv ℝ (F g e) z a := by
    intro g z a e
    have h1 := ((hΦs g).differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt (F g e) ((EuclideanSpace.proj e : E q →L[ℝ] ℝ).comp (fderiv ℝ (Φ g) z)) z :=
      (EuclideanSpace.proj e : E q →L[ℝ] ℝ).hasFDerivAt.comp z h1
    rw [h2.fderiv]; rfl
  have hiso : ∀ g (p : M) (v w : TangentSpace (𝓡 d) p),
      inner ℝ (fderiv ℝ (Φ g) (u p) (dU u p v)) (fderiv ℝ (Φ g) (u p) (dU u p w)) =
        g.inner p v w := by
    intro g p v w
    rw [PiLp.inner_apply]
    simp only [hC]
    rw [← hpull g p v w, ← gram_quad (hFg g (u p))]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have hdi : ∀ g (p : M), Function.Injective (mfderiv (𝓡 d) (𝓡 q) (fun x => Φ g (u x)) p) := by
    intro g p
    refine (injective_iff_map_eq_zero (mfderiv (𝓡 d) (𝓡 q) (fun x => Φ g (u x)) p)).2 fun v hv => ?_
    by_contra h0
    have h1 := g.pos p v h0
    have h2 : fderiv ℝ (Φ g) (u p) (dU u p v) = 0 := (hD g p v).symm.trans hv
    rw [← hiso g p v v, h2, inner_zero_left] at h1
    exact lt_irrefl _ h1
  have hin : ∀ g, Function.Injective (fun x => Φ g (u x)) := by
    intro g x y hxy
    refine hinj (funext fun i => ?_)
    have h1 := hFi g (u x) (u y) (fun e => congrArg (fun z : E q => z e) hxy) i
    exact eq_of_cos_sin (hcube x i) (hcube y i) h1.1 h1.2
  refine ⟨q, fun g x => Φ g (u x), fun g => ⟨⟨?_, ?_⟩, fun p v w => ?_⟩, fun g h hgh => ?_⟩
  · exact AtiyahSinger.isImmersion_of_injective_mfderiv (E := E d) (F := E q) (M := M) (N := E q)
      ⟨fun x => Φ g (u x), hsm g⟩ (hdi g)
  · exact ((hsm g).continuous.isClosedEmbedding (hin g)).isEmbedding
  · change inner ℝ (mfderiv (𝓡 d) (𝓡 q) (fun x => Φ g (u x)) p v)
      (mfderiv (𝓡 d) (𝓡 q) (fun x => Φ g (u x)) p w) = _
    rw [hD, hD]
    exact hiso g p v w
  · refine mapsConverge_of_psOn (F := fun g x => Φ g (u x)) (fun p => ?_) (hτ2 g h hgh)
    have hc : ContDiffOn ℝ ∞ (fun z => u ((extChartAt (𝓡 d) p).symm z)) (extChartAt (𝓡 d) p).target :=
      (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
    have hq : PSOn (extChartAt (𝓡 d) p).target
        (fun (_ : SmoothMetric (d := d) (M := M)) z => u ((extChartAt (𝓡 d) p).symm z)) :=
      PSOn.of_const (isOpen_extChartAt_target p) hc
    have hr := PSOn.comp (Φ := Φ) (F := fun _ z => u ((extChartAt (𝓡 d) p).symm z))
      (isOpen_extChartAt_target p) isOpen_univ hΦ hq fun _ _ _ => trivial
    exact hr
end NashSel
end P_Fin

theorem OMA.solution : type_of% @OMA.S_mo_368355.main := @NashSel.sol
