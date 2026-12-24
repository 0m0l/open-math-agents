import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Step `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R1.H1.R1.H1`:
Uniqueness of smooth `H^∞` solutions to 3D Navier-Stokes on `ℝ³ × [0, T)` with zero initial data.
Proved via the vorticity equation (eliminating pressure without spatial decay assumptions),
compactly supported cutoff vorticity energy + Grönwall inequality (`curl v = 0`), and
`div v = 0 ∧ curl v = 0 ∧ v ∈ L²(ℝ³) ⟹ v = 0`.
Credit: @brunopjacob
-/

namespace OMA.P_NS_R3_ZeroData

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology Metric
open scoped Laplacian ENNReal NNReal BigOperators RealInnerProductSpace

noncomputable section

abbrev E3 := ℝ³

def e (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk3_zero (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] lemma mk3_one (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] lemma mk3_two (a b c : ℝ) : mk3 a b c 2 = c := rfl

lemma mk3_eta (x : E3) : mk3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma e3_eq_sum (x : E3) : x = ∑ i : Fin 3, x i • e i := by
  ext j
  change x j = ∑ i : Fin 3, x i * (EuclideanSpace.single i (1 : ℝ) j)
  fin_cases j <;> simp [Fin.sum_univ_three, PiLp.single_apply]

lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

lemma add_nat_le_infty (a b : ℕ) : (a : WithTop ℕ∞) + (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  have h : (a : WithTop ℕ∞) + (b : WithTop ℕ∞) = ((a + b : ℕ) : WithTop ℕ∞) := by norm_cast
  rw [h]; exact le_infty (a + b)

-- Section 1: Partial derivatives and coordinate calculus on R^3

def comp (k : Fin 3) (u : E3 → E3) (x : E3) : ℝ := u x k

def pderiv (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (e i)

def projE3 (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

@[simp] lemma projE3_apply (k : Fin 3) (x : E3) : projE3 k x = x k := rfl

lemma contDiff_comp {n : WithTop ℕ∞} {u : E3 → E3} (hu : ContDiff ℝ n u) (k : Fin 3) :
    ContDiff ℝ n (comp k u) :=
  (projE3 k).contDiff.comp hu

lemma contDiff_pderiv {n : ℕ} {f : E3 → ℝ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (n : WithTop ℕ∞) (pderiv i f) := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp h1

lemma contDiff_pderiv_infty {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (pderiv i f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp h1

lemma pderiv_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simp only [pderiv, fderiv_fun_add hf hg, ContinuousLinearMap.coe_add', Pi.add_apply]

lemma pderiv_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simp only [pderiv, fderiv_fun_sub hf hg, ContinuousLinearMap.coe_sub', Pi.sub_apply]

lemma pderiv_const_mul {f : E3 → ℝ} {x : E3} (c : ℝ) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  simp only [pderiv, fderiv_const_mul hf, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]

lemma pderiv_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  simp only [pderiv, fderiv_fun_mul hf hg, ContinuousLinearMap.coe_add', Pi.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

lemma pderiv_sq {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pderiv i (fun y => f y ^ 2) x = 2 * f x * pderiv i f x := by
  have heq : (fun y => f y ^ 2) = fun y => f y * f y := by ext y; ring
  rw [heq, pderiv_mul hf hf]; ring

lemma pderiv_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 3) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  simp only [pderiv, fderiv_fun_sum hf, ContinuousLinearMap.coe_sum', Finset.sum_apply]

lemma pderiv_zero_fun (i : Fin 3) (x : E3) : pderiv i (fun _ : E3 => (0 : ℝ)) x = 0 := by
  simp [pderiv]

lemma hasCompactSupport_of_vanish_of_zero {φ g : E3 → ℝ} (hφ : HasCompactSupport φ)
    (h0 : ∀ x, φ x = 0 → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hφ.isCompact fun x hx =>
    subset_tsupport φ (fun hφx => hx (h0 x hφx))

lemma hasCompactSupport_pderiv {f : E3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (pderiv i f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx => by
    by_contra hnot
    have hz : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hx (by simp [pderiv, hz.fderiv_eq])

lemma hasDerivAt_line_pderiv {f : E3 → ℝ} {x : E3} {i : Fin 3} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • e i)) :
    HasDerivAt (fun s : ℝ => f (x + s • e i)) (pderiv i f (x + t • e i)) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • e i) ((1 : ℝ) • e i) t :=
      (hasDerivAt_id t).smul_const (e i)
    simpa using h1.const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

lemma pderiv_comm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E3) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have h1 : pderiv i (pderiv j f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have hfd : HasFDerivAt (pderiv j f)
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact congrArg (fun L => L (e i)) hfd.fderiv
  have h2 : pderiv j (pderiv i f) x = fderiv ℝ (fderiv ℝ f) x (e j) (e i) := by
    have hfd : HasFDerivAt (pderiv i f)
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact congrArg (fun L => L (e j)) hfd.fderiv
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (e i) (e j)

lemma pderiv_comp_eq_fderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (i k : Fin 3) :
    pderiv i (comp k u) x = (fderiv ℝ u x (e i)) k := by
  have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u x)) x :=
    (projE3 k).hasFDerivAt.comp x hu.hasFDerivAt
  simpa [pderiv, projE3] using congrArg (fun L => L (e i)) hfd.fderiv

lemma fderiv_apply_comp {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (w : E3) (k : Fin 3) :
    (fderiv ℝ u x w) k = ∑ j : Fin 3, w j * pderiv j (comp k u) x := by
  conv_lhs => rw [e3_eq_sum w]
  rw [map_sum]
  simp only [map_smul, pderiv_comp_eq_fderiv hu]
  change (∑ j : Fin 3, w j • fderiv ℝ u x (e j)) k = _
  simp [Fin.sum_univ_three]

lemma divergence_eq_sum_pderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) :
    ∇⬝ u x = ∑ j : Fin 3, pderiv j (comp j u) x := by
  unfold divergence
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbj : b j = e j := by simp [b, e]
  have hrep : ∀ v : E3, b.repr v j = v j := fun v => by simp [b]
  rw [hbj, hrep, ContinuousLinearMap.coe_coe, pderiv_comp_eq_fderiv hu]

lemma gradient_apply_eq_pderiv {p : E3 → ℝ} {x : E3} (k : Fin 3) :
    gradient p x k = pderiv k p x := by
  have h1 : inner ℝ (gradient p x) (e k) = fderiv ℝ p x (e k) := inner_gradient_left
  have h2 : inner ℝ (gradient p x) (e k) = gradient p x k := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases k <;> simp [e, PiLp.single_apply]
  rw [← h2, h1]; rfl

lemma laplacian_apply_eq_sum_pderiv2 {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3) (k : Fin 3) :
    (Δ u x) k = ∑ j : Fin 3, pderiv j (pderiv j (comp k u)) x := by
  have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hval := congrFun hlap x
  rw [hval]
  change (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
    EuclideanSpace.basisFun (Fin 3) ℝ j]) k = _
  have hsum : (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
      EuclideanSpace.basisFun (Fin 3) ℝ j]) k =
      ∑ j : Fin 3, (iteratedFDeriv ℝ 2 u x ![e j, e j]) k := by
    simp [e, Fin.sum_univ_three]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have hcomp_eq : pderiv j (comp k u) = fun y => (projE3 k) ((fderiv ℝ u y) (e j)) := by
    ext y; exact pderiv_comp_eq_fderiv (hu.differentiable (by simp) y) j k
  rw [hcomp_eq]
  have hL : HasFDerivAt (fun y => projE3 k ((ContinuousLinearMap.apply ℝ E3 (e j)) (fderiv ℝ u y)))
      (((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).hasFDerivAt.comp x hu1.hasFDerivAt
  simpa [pderiv, projE3] using (congrArg (fun L => L (e j)) hL.fderiv).symm

-- Iterated partial derivative norm bound via iteratedFDeriv

lemma pderiv_iteratedFDeriv_comp {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (m : ℕ)
    (v : Fin m → E3) (i k : Fin 3) (x : E3) :
    pderiv i (fun y => (iteratedFDeriv ℝ m u y v) k) x =
      (iteratedFDeriv ℝ (m + 1) u x (Fin.cons (e i) v)) k := by
  let evalV : ContinuousMultilinearMap ℝ (fun _ : Fin m => E3) E3 →L[ℝ] ℝ :=
    (projE3 k).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E3) E3 v)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m u) x :=
    (hu.iteratedFDeriv_right (i := m) (m := (1 : ℕ)) (add_nat_le_infty 1 m)).differentiable (by simp) x
  have hfd : HasFDerivAt (fun y => evalV (iteratedFDeriv ℝ m u y))
      (evalV.comp (fderiv ℝ (iteratedFDeriv ℝ m u) x)) x :=
    evalV.hasFDerivAt.comp x hdiff.hasFDerivAt
  have heq := congrArg (fun L => L (e i)) hfd.fderiv
  change pderiv i (fun y => (iteratedFDeriv ℝ m u y v) k) x =
    ((fderiv ℝ (iteratedFDeriv ℝ m u) x (e i)) v) k at heq
  rw [heq, iteratedFDeriv_succ_apply_left]
  simp [Fin.cons_zero, Fin.tail_cons]

lemma abs_iteratedFDeriv_comp_le {u : E3 → E3} {m : ℕ} {v : Fin m → E3}
    (hv : ∀ r : Fin m, ‖v r‖ = 1) (k : Fin 3) (x : E3) :
    |(iteratedFDeriv ℝ m u x v) k| ≤ ‖iteratedFDeriv ℝ m u x‖ := by
  calc |(iteratedFDeriv ℝ m u x v) k|
      = ‖(iteratedFDeriv ℝ m u x v) k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ m u x v‖ := PiLp.norm_apply_le _ k
    _ ≤ ‖iteratedFDeriv ℝ m u x‖ * ∏ r : Fin m, ‖v r‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ m u x‖ := by simp [hv]

-- Space-time smoothness and commutation on univ ×ˢ Ico 0 T

lemma contDiff_slice_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {g : E3 → ℝ → F} (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => g x t) :=
  contDiffOn_univ.mp <| hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ => ⟨trivial, ht⟩)

lemma contDiffAt_uncurry_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {G : E3 × ℝ → F} (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ G (x, t) :=
  hg.contDiffAt <| Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩)
    (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)

lemma hasDerivAt_pderiv_comm {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin 3) :
    HasDerivAt (fun s => pderiv i (fun y => G (y, s)) x)
      (pderiv i (fun y => deriv (fun s => G (y, s)) t) x) t := by
  have hca : ContDiffAt ℝ ∞ G (x, t) := contDiffAt_uncurry_Ioo hg x ht
  have hcd_fderiv : ContDiffAt ℝ ∞ (fderiv ℝ G) (x, t) := hca.fderiv_right (m := ∞) (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (e i, 0) =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, 0) (0, 1) :=
    hca.isSymmSndFDerivAt (by simp; exact le_infty 2) (0, 1) (e i, 0)
  have hp_eq : ∀ᶠ s in 𝓝 t, pderiv i (fun y => G (y, s)) x = fderiv ℝ G (x, s) (e i, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hcs : DifferentiableAt ℝ G (x, s) :=
      (contDiffAt_uncurry_Ioo hg x hs).differentiableAt (by simp)
    have hlin : HasFDerivAt (fun y : E3 => (y, s))
        ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hcomp := hcs.hasFDerivAt.comp x hlin
    have h := congrArg (fun L => L (e i)) hcomp.fderiv
    simpa [pderiv, Function.comp_def] using h
  have ht_eq : (fun y => deriv (fun s => G (y, s)) t) = fun y => fderiv ℝ G (y, t) (0, 1) := by
    ext y
    have hcy : DifferentiableAt ℝ G (y, t) :=
      (contDiffAt_uncurry_Ioo hg y ht).differentiableAt (by simp)
    have hcomp := hcy.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    exact hcomp.deriv
  have h1 : HasDerivAt (fun s => fderiv ℝ G (x, s) (e i, 0))
      (fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (e i, 0)) t := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ G) (x, t) := hcd_fderiv.differentiableAt (by simp)
    have hmap := (ContinuousLinearMap.apply ℝ ℝ (e i, 0)).hasFDerivAt.comp (x, t) hdiff_fd.hasFDerivAt
    exact hmap.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h2 : pderiv i (fun y => deriv (fun s => G (y, s)) t) x =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, 0) (0, 1) := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ G) (x, t) := hcd_fderiv.differentiableAt (by simp)
    have hlin : HasFDerivAt (fun y : E3 => (y, t))
        ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hmap := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, t) hdiff_fd.hasFDerivAt).comp x hlin
    have hcongr : fderiv ℝ (fun y => deriv (fun s => G (y, s)) t) x =
        fderiv ℝ (fun y => fderiv ℝ G (y, t) (0, 1)) x := by rw [ht_eq]
    have h := congrArg (fun L => L (e i)) hmap.fderiv
    rw [pderiv, hcongr]
    simpa [Function.comp_def] using h
  rw [h2, ← hsymm]
  exact h1.congr_of_eventuallyEq hp_eq

lemma contDiffOn_pderiv_uncurry {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv i (fun y => G (y, q.2)) q.1) (univ ×ˢ Ico 0 T) := by
  have hud : UniqueDiffOn ℝ (univ ×ˢ Ico 0 T : Set (E3 × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ G (univ ×ˢ Ico 0 T)) (univ ×ˢ Ico 0 T) :=
    hg.fderivWithin hud (by simp)
  let ev : ((E3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i, 0)
  have hcd : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => fderivWithin ℝ G (univ ×ˢ Ico 0 T) q (e i, 0))
      (univ ×ˢ Ico 0 T) :=
    ev.contDiff.comp_contDiffOn hfd
  refine hcd.congr fun q hq => ?_
  have hdg : DifferentiableWithinAt ℝ G (univ ×ˢ Ico 0 T) q :=
    hg.differentiableOn (by simp) q hq
  have h1 : HasFDerivWithinAt (fun y : E3 => (y, q.2))
      ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) univ q.1 :=
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).hasFDerivWithinAt
  have h2 := hdg.hasFDerivWithinAt.comp q.1 h1
    (fun y _ => show (y, q.2) ∈ univ ×ˢ Ico 0 T from ⟨trivial, hq.2⟩)
  have h3 := (hasFDerivWithinAt_univ.mp h2).fderiv
  have h4 := congrArg (fun L => L (e i)) h3
  simpa [pderiv, Function.comp_def] using h4

-- Section 2: Measure-preserving splitting of R^3, compact-support IBP, and H^3 -> L^infty

def prod3Equiv : (ℝ × (ℝ × ℝ)) ≃ᵐ E3 where
  toFun p := mk3 p.1 p.2.1 p.2.2
  invFun x := (x 0, (x 1, x 2))
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv x := mk3_eta x
  measurable_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]; intro i; fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable.prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable))

lemma prod3Equiv_measurePreserving :
    MeasurePreserving prod3Equiv (volume.prod (volume.prod volume)) (volume : Measure E3) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume.prod volume) (volume : Measure (Fin 2 → ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      ((volume : Measure ℝ).prod (volume.prod volume))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (Fin 3 → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h4 : MeasurePreserving (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure E3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hcomp := h4.comp (h3.comp h2)
  convert hcomp using 1
  ext ⟨a, b, c⟩ i; fin_cases i <;> rfl

def swap0Linear (i : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun j => x (Equiv.swap (0 : Fin 3) i j))
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl

def swap0 (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (swap0Linear i) (swap0Linear i)
      (by ext x j; simp [swap0Linear])
      (by ext x j; simp [swap0Linear])
    norm_map' := fun x => by
      change ‖swap0Linear i x‖ = ‖x‖
      have hs12 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have hs21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      have hsq : ‖swap0Linear i x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        fin_cases i <;> simp [swap0Linear, Fin.sum_univ_three, hs12, hs21] <;> ring
      nlinarith [norm_nonneg (swap0Linear i x), norm_nonneg x] }

lemma swap0_e0 (i : Fin 3) : swap0 i (e 0) = e i := by
  ext j
  change (e 0) (Equiv.swap (0 : Fin 3) i j) = (e i) j
  fin_cases i <;> fin_cases j <;> simp [e, PiLp.single_apply] <;> decide

lemma integral_deriv_eq_zero_of_compactSupport {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) : ∫ s : ℝ, deriv h s = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 1
  have hsupp : Function.support (deriv h) ⊆ Ioc (-M) M := by
    intro s hs'
    have hts : s ∈ tsupport h := by
      by_contra hnot
      have hz : h =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hd0 : deriv h s = 0 := by rw [hz.deriv_eq]; simp
      exact hs' hd0
    have hball : s ∈ closedBall (0 : ℝ) R := hR hts
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  have hleft : h (-M) = 0 := by
    by_contra hne
    have hball : -M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left R 0]
  have hright : h M = 0 := by
    by_contra hne
    have hball : M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left R 0]
  have hint_eq : ∫ s : ℝ, deriv h s = ∫ s in (-M)..M, deriv h s := by
    rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 0])]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs' =>
      Function.notMem_support.mp fun hm => hs' (hsupp hm)).symm
  rw [hint_eq, intervalIntegral.integral_deriv_eq_sub
    (fun s _ => hc.differentiable (by simp) s)
    ((hc.continuous_deriv (by simp)).intervalIntegrable (-M) M), hright, hleft, sub_self]

lemma integral_pderiv_eq_zero {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (i : Fin 3) : ∫ x : E3, pderiv i f x = 0 := by
  let g : E3 → ℝ := fun y => f (swap0 i y)
  have hg_cd : ContDiff ℝ 1 g := hf.comp (swap0 i).contDiff
  have hg_cs : HasCompactSupport g := hs.comp_homeomorph (swap0 i).toHomeomorph
  have hp_eq : ∀ y : E3, pderiv 0 g y = pderiv i f (swap0 i y) := fun y => by
    have hfd : HasFDerivAt g ((fderiv ℝ f (swap0 i y)).comp (swap0 i).toContinuousLinearMap) y :=
      (hf.differentiable (by simp) (swap0 i y)).hasFDerivAt.comp y (swap0 i).toContinuousLinearMap.hasFDerivAt
    have h := congrArg (fun L => L (e 0)) hfd.fderiv
    simpa [pderiv, swap0_e0] using h
  have h1 : ∫ x : E3, pderiv i f x = ∫ y : E3, pderiv 0 g y := by
    rw [← (swap0 i).measurePreserving.integral_comp (swap0 i).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (pderiv i f)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => (hp_eq y).symm)
  rw [h1]
  have h2 : ∫ y : E3, pderiv 0 g y = ∫ p : ℝ × (ℝ × ℝ), pderiv 0 g (prod3Equiv p) ∂(volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (pderiv 0 g)).symm
  rw [h2]
  have hp0_cont : Continuous (pderiv 0 g) := (contDiff_pderiv (n := 0) hg_cd 0).continuous
  have hp0_cs : HasCompactSupport (pderiv 0 g) := hasCompactSupport_pderiv hg_cs 0
  have hint_g : Integrable (pderiv 0 g) volume := hp0_cont.integrable_of_hasCompactSupport hp0_cs
  have hint_p : Integrable (fun p : ℝ × (ℝ × ℝ) => pderiv 0 g (prod3Equiv p))
      (volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integrable_comp_emb prod3Equiv.measurableEmbedding).mpr hint_g
  rw [MeasureTheory.integral_prod_symm (fun p : ℝ × (ℝ × ℝ) => pderiv 0 g (prod3Equiv p)) hint_p]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  let h : ℝ → ℝ := fun s => g (mk3 s q.1 q.2)
  have hline : ∀ s : ℝ, mk3 s q.1 q.2 = mk3 0 q.1 q.2 + s • e 0 := fun s => by
    ext j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
  have hh_cd : ContDiff ℝ 1 h := hg_cd.comp (by
    have heq : (fun s : ℝ => mk3 s q.1 q.2) = fun s => mk3 0 q.1 q.2 + s • e 0 := funext hline
    rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
  have hh_cs : HasCompactSupport h := by
    obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : E3)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun s hs' => ?_
    have hmem : mk3 s q.1 q.2 ∈ closedBall (0 : E3) R := hR (subset_tsupport g hs')
    rw [mem_closedBall, dist_zero_right] at hmem ⊢
    calc ‖s‖ = ‖(mk3 s q.1 q.2) 0‖ := rfl
      _ ≤ ‖mk3 s q.1 q.2‖ := PiLp.norm_apply_le _ 0
      _ ≤ R := hmem
  have hderiv_eq : ∀ s : ℝ, pderiv 0 g (prod3Equiv (s, q)) = deriv h s := fun s => by
    have hfd := hasDerivAt_line_pderiv (x := mk3 0 q.1 q.2) (i := 0) (t := s)
      (hg_cd.differentiable (by simp) (mk3 0 q.1 q.2 + s • e 0))
    have hcon : (fun r : ℝ => g (mk3 0 q.1 q.2 + r • e 0)) = h := by
      ext r; change g (mk3 0 q.1 q.2 + r • e 0) = g (mk3 r q.1 q.2); rw [← hline r]
    rw [hcon] at hfd
    have heq2 : prod3Equiv (s, q) = mk3 0 q.1 q.2 + s • e 0 := hline s
    rw [heq2, hfd.deriv]
  simp_rw [hderiv_eq]
  exact integral_deriv_eq_zero_of_compactSupport hh_cd hh_cs

lemma integral_mul_pderiv_eq_neg {f g : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport (fun x => f x * g x)) (i : Fin 3) :
    ∫ x : E3, f x * pderiv i g x = -∫ x : E3, pderiv i f x * g x := by
  have h0 : ∫ x : E3, pderiv i (fun y => f y * g y) x = 0 :=
    integral_pderiv_eq_zero (hf.mul hg) hcs i
  have hpeq : ∀ x : E3, pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x :=
    fun x => pderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x) i
  simp_rw [hpeq] at h0
  have hcs1 : HasCompactSupport (fun x => pderiv i f x * g x) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hz : (fun y => f y * g y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      by_cases hgx : g x = 0
      · exact hx (by simp [hgx])
      · have hgn : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg.continuous.continuousAt.eventually_ne hgx
        have hfz : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [hz, hgn] with y hy hgy
          exact (mul_eq_zero.mp hy).resolve_right hgy
        have hpf0 : pderiv i f x = 0 := by simp [pderiv, hfz.fderiv_eq]
        exact hx (by simp [hpf0])
  have hcs2 : HasCompactSupport (fun x => f x * pderiv i g x) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hz : (fun y => f y * g y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      by_cases hfx : f x = 0
      · exact hx (by simp [hfx])
      · have hfn : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuous.continuousAt.eventually_ne hfx
        have hgz : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [hz, hfn] with y hy hfy
          exact (mul_eq_zero.mp hy).resolve_left hfy
        have hpg0 : pderiv i g x = 0 := by simp [pderiv, hgz.fderiv_eq]
        exact hx (by simp [hpg0])
  have hint1 : Integrable (fun x => pderiv i f x * g x) volume :=
    ((contDiff_pderiv (n := 0) hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hcs1
  have hint2 : Integrable (fun x => f x * pderiv i g x) volume :=
    (hf.continuous.mul (contDiff_pderiv (n := 0) hg i).continuous).integrable_of_hasCompactSupport hcs2
  rw [integral_add hint1 hint2] at h0
  linarith

-- 1D and 3D unit-cube Sobolev embedding H^3(R^3) -> L^infty(R^3)

lemma sq_le_two_mul_integral_unit_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    g t ^ 2 ≤ 2 * ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2) := by
  have hcont_g : Continuous g := hg.continuous
  have hcont_dg : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hcont_g2 : Continuous (fun s => g s ^ 2) := hcont_g.pow 2
  have hcont_dg2 : Continuous (fun s => deriv g s ^ 2) := hcont_dg.pow 2
  have hpt : ∀ a ∈ Icc t (t + 1),
      g t ^ 2 ≤ g a ^ 2 + ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2) := fun a ha => by
    have hftc : ∫ s in t..a, 2 * g s * deriv g s = g a ^ 2 - g t ^ 2 := by
      have hderiv : ∀ s ∈ uIcc t a, HasDerivAt (fun r => g r ^ 2) (2 * g s * deriv g s) s := fun s _ => by
        have h := ((hg.differentiable (by simp) s).hasDerivAt).fun_pow 2
        exact h.congr_deriv (by ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.mul hcont_g).mul hcont_dg).intervalIntegrable t a)
    have hle1 : ∫ s in t..a, -(2 * g s * deriv g s) ≤ ∫ s in t..a, (g s ^ 2 + deriv g s ^ 2) := by
      refine intervalIntegral.integral_mono_on ha.1
        (((continuous_const.mul hcont_g).mul hcont_dg).neg.intervalIntegrable t a)
        ((hcont_g2.add hcont_dg2).intervalIntegrable t a) fun s _ => ?_
      nlinarith [sq_nonneg (g s + deriv g s)]
    have hle2 : ∫ s in t..a, (g s ^ 2 + deriv g s ^ 2) ≤
        ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2) := by
      rw [intervalIntegral.integral_of_le ha.1, intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        ((hcont_g2.add hcont_dg2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun s => by positivity)
        (Filter.Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans ha.2⟩)
    rw [intervalIntegral.integral_neg, hftc] at hle1
    linarith
  have hint_const : ∫ _a in t..(t + 1), g t ^ 2 = g t ^ 2 := by simp
  have hint_rhs : ∫ a in t..(t + 1), (g a ^ 2 + ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2)) =
      (∫ a in t..(t + 1), g a ^ 2) + ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2) := by
    rw [intervalIntegral.integral_add (hcont_g2.intervalIntegrable t (t + 1)) intervalIntegrable_const]
    simp
  have hmono : ∫ _a in t..(t + 1), g t ^ 2 ≤
      ∫ a in t..(t + 1), (g a ^ 2 + ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2)) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hcont_g2.intervalIntegrable t (t + 1)).add intervalIntegrable_const) hpt
  rw [hint_const, hint_rhs] at hmono
  have hga_le : ∫ a in t..(t + 1), g a ^ 2 ≤ ∫ s in t..(t + 1), (g s ^ 2 + deriv g s ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hcont_g2.intervalIntegrable t (t + 1))
      ((hcont_g2.add hcont_dg2).intervalIntegrable t (t + 1))
      fun s _ => le_add_of_nonneg_right (sq_nonneg _)
  linarith

lemma triple_intervalIntegral_eq_setIntegral_cube (G : E3 → ℝ) (hG : Continuous G) (x : E3) :
    ∫ s0 in (x 0)..(x 0 + 1), ∫ s1 in (x 1)..(x 1 + 1), ∫ s2 in (x 2)..(x 2 + 1), G (mk3 s0 s1 s2) =
      ∫ y in {y : E3 | y 0 ∈ Ioc (x 0) (x 0 + 1) ∧ y 1 ∈ Ioc (x 1) (x 1 + 1) ∧ y 2 ∈ Ioc (x 2) (x 2 + 1)}, G y := by
  let Q : Set E3 := {y : E3 | y 0 ∈ Ioc (x 0) (x 0 + 1) ∧ y 1 ∈ Ioc (x 1) (x 1 + 1) ∧ y 2 ∈ Ioc (x 2) (x 2 + 1)}
  have hG_comp : Continuous (fun p : ℝ × (ℝ × ℝ) => G (prod3Equiv p)) :=
    hG.comp (by
      have heq : (prod3Equiv : ℝ × (ℝ × ℝ) → E3) = fun p => p.1 • e 0 + p.2.1 • e 1 + p.2.2 • e 2 := by
        ext ⟨a, b, c⟩ j; fin_cases j <;> simp [prod3Equiv, mk3, e, PiLp.single_apply]
      rw [heq]
      exact ((continuous_fst.smul continuous_const).add ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const))
  have hpre : prod3Equiv ⁻¹' Q = Ioc (x 0) (x 0 + 1) ×ˢ (Ioc (x 1) (x 1 + 1) ×ˢ Ioc (x 2) (x 2 + 1)) := by
    ext ⟨a, b, c⟩; exact Iff.rfl
  have hint_box : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => G (prod3Equiv p))
      (Ioc (x 0) (x 0 + 1) ×ˢ (Ioc (x 1) (x 1 + 1) ×ˢ Ioc (x 2) (x 2 + 1)))
      (volume.prod (volume.prod volume)) :=
    (hG_comp.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have h1 : ∫ y in Q, G y =
      ∫ p in (Ioc (x 0) (x 0 + 1) ×ˢ (Ioc (x 1) (x 1 + 1) ×ˢ Ioc (x 2) (x 2 + 1))),
        G (prod3Equiv p) ∂(volume.prod (volume.prod volume)) := by
    rw [← hpre]
    exact (prod3Equiv_measurePreserving.setIntegral_preimage_emb prod3Equiv.measurableEmbedding G Q).symm
  rw [h1, ← Measure.prod_restrict, ← Measure.prod_restrict]
  have hint_box' : Integrable (fun p : ℝ × (ℝ × ℝ) => G (prod3Equiv p))
      ((volume.restrict (Ioc (x 0) (x 0 + 1))).prod
        ((volume.restrict (Ioc (x 1) (x 1 + 1))).prod (volume.restrict (Ioc (x 2) (x 2 + 1))))) := by
    rwa [Measure.prod_restrict, Measure.prod_restrict]
  rw [MeasureTheory.integral_prod _ hint_box']
  simp_rw [intervalIntegral.integral_of_le (show x 0 ≤ x 0 + 1 by linarith),
    intervalIntegral.integral_of_le (show x 1 ≤ x 1 + 1 by linarith),
    intervalIntegral.integral_of_le (show x 2 ≤ x 2 + 1 by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s0 _ => ?_
  have hint_yz : IntegrableOn (fun q : ℝ × ℝ => G (prod3Equiv (s0, q)))
      (Ioc (x 1) (x 1 + 1) ×ˢ Ioc (x 2) (x 2 + 1)) (volume.prod volume) :=
    ((hG_comp.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_yz' : Integrable (fun q : ℝ × ℝ => G (prod3Equiv (s0, q)))
      ((volume.restrict (Ioc (x 1) (x 1 + 1))).prod (volume.restrict (Ioc (x 2) (x 2 + 1)))) := by
    rwa [Measure.prod_restrict]
  rw [MeasureTheory.integral_prod _ hint_yz']
  rfl

lemma continuous_inner_intervalIntegral (G : E3 → ℝ) (hG : Continuous G) (s0 a b : ℝ) :
    Continuous (fun s1 : ℝ => ∫ s2 in a..b, G (mk3 s0 s1 s2)) := by
  have hjoint : Continuous (fun q : ℝ × ℝ => G (mk3 s0 q.1 q.2)) := by
    have heq : (fun q : ℝ × ℝ => mk3 s0 q.1 q.2) = fun q => mk3 s0 0 0 + q.1 • e 1 + q.2 • e 2 := by
      ext ⟨u, v⟩ j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
    exact hG.comp (by rw [heq]; exact (continuous_const.add (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint a b

lemma continuous_outer_intervalIntegral (G : E3 → ℝ) (hG : Continuous G) (a1 b1 a2 b2 : ℝ) :
    Continuous (fun s0 : ℝ => ∫ s1 in a1..b1, ∫ s2 in a2..b2, G (mk3 s0 s1 s2)) := by
  have hjoint : Continuous (fun p : (ℝ × ℝ) × ℝ => G (mk3 p.1.1 p.1.2 p.2)) := by
    have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
        fun p => p.1.1 • e 0 + p.1.2 • e 1 + p.2 • e 2 := by
      ext ⟨⟨u, v⟩, w⟩ j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
    exact hG.comp (by
      rw [heq]
      exact (((continuous_fst.comp continuous_fst).smul continuous_const).add
        ((continuous_snd.comp continuous_fst).smul continuous_const)).add (continuous_snd.smul continuous_const))
  have h1 : Continuous (fun q : ℝ × ℝ => ∫ s2 in a2..b2, G (mk3 q.1 q.2 s2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint a2 b2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 a1 b1

lemma sq_le_eight_mul_integral_H3 {f : E3 → ℝ} (hf : ContDiff ℝ 3 f)
    (hint : Integrable (fun y : E3 =>
      f y ^ 2 + pderiv 0 f y ^ 2 + pderiv 1 f y ^ 2 + pderiv 1 (pderiv 0 f) y ^ 2 +
      pderiv 2 f y ^ 2 + pderiv 2 (pderiv 0 f) y ^ 2 + pderiv 2 (pderiv 1 f) y ^ 2 +
      pderiv 2 (pderiv 1 (pderiv 0 f)) y ^ 2) volume)
    (x : E3) :
    f x ^ 2 ≤ 8 * ∫ y : E3,
      (f y ^ 2 + pderiv 0 f y ^ 2 + pderiv 1 f y ^ 2 + pderiv 1 (pderiv 0 f) y ^ 2 +
       pderiv 2 f y ^ 2 + pderiv 2 (pderiv 0 f) y ^ 2 + pderiv 2 (pderiv 1 f) y ^ 2 +
       pderiv 2 (pderiv 1 (pderiv 0 f)) y ^ 2) := by
  have h1D : ∀ (h : E3 → ℝ), ContDiff ℝ 1 h → ∀ (i : Fin 3) (y : E3),
      h y ^ 2 ≤ 2 * ∫ s in (y i)..(y i + 1),
        (h (y + (s - y i) • e i) ^ 2 + pderiv i h (y + (s - y i) • e i) ^ 2) := fun h hh i y => by
    let g : ℝ → ℝ := fun s => h (y + (s - y i) • e i)
    have hg : ContDiff ℝ 1 g := hh.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
    have hgy : g (y i) = h y := by simp [g]
    have hdg : ∀ s : ℝ, deriv g s = pderiv i h (y + (s - y i) • e i) := fun s => by
      have hlin : HasDerivAt (fun r : ℝ => y + (r - y i) • e i) (e i) s := by
        have h1 : HasDerivAt (fun r : ℝ => (r - y i) • e i) ((1 : ℝ) • e i) s :=
          ((hasDerivAt_id s).sub_const (y i)).smul_const (e i)
        simpa using h1.const_add y
      exact ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hlin).deriv
    have hbound := sq_le_two_mul_integral_unit_Icc hg (y i)
    rw [hgy] at hbound
    simpa only [g, hdg] using hbound
  have hmk0 : ∀ a b c s : ℝ, mk3 a b c + (s - a) • e 0 = mk3 s b c := fun a b c s => by
    ext j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
  have hmk1 : ∀ a b c s : ℝ, mk3 a b c + (s - b) • e 1 = mk3 a s c := fun a b c s => by
    ext j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
  have hmk2 : ∀ a b c s : ℝ, mk3 a b c + (s - c) • e 2 = mk3 a b s := fun a b c s => by
    ext j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
  have hf1 : ContDiff ℝ 2 (pderiv 0 f) := contDiff_pderiv (n := 2) hf 0
  have hf2 : ContDiff ℝ 2 (pderiv 1 f) := contDiff_pderiv (n := 2) hf 1
  have hf12 : ContDiff ℝ 1 (pderiv 1 (pderiv 0 f)) := contDiff_pderiv (n := 1) hf1 1
  have hf3 : ContDiff ℝ 2 (pderiv 2 f) := contDiff_pderiv (n := 2) hf 2
  have hf13 : ContDiff ℝ 1 (pderiv 2 (pderiv 0 f)) := contDiff_pderiv (n := 1) hf1 2
  have hf23 : ContDiff ℝ 1 (pderiv 2 (pderiv 1 f)) := contDiff_pderiv (n := 1) hf2 2
  have hf123 : ContDiff ℝ 0 (pderiv 2 (pderiv 1 (pderiv 0 f))) := contDiff_pderiv (n := 0) hf12 2
  let G : E3 → ℝ := fun y =>
    f y ^ 2 + pderiv 0 f y ^ 2 + pderiv 1 f y ^ 2 + pderiv 1 (pderiv 0 f) y ^ 2 +
    pderiv 2 f y ^ 2 + pderiv 2 (pderiv 0 f) y ^ 2 + pderiv 2 (pderiv 1 f) y ^ 2 +
    pderiv 2 (pderiv 1 (pderiv 0 f)) y ^ 2
  have hG_cont : Continuous G :=
    (((((((hf.continuous.pow 2).add (hf1.continuous.pow 2)).add (hf2.continuous.pow 2)).add
      (hf12.continuous.pow 2)).add (hf3.continuous.pow 2)).add (hf13.continuous.pow 2)).add
      (hf23.continuous.pow 2)).add (hf123.continuous.pow 2)
  have step0 : f x ^ 2 ≤ 2 * ∫ s0 in (x 0)..(x 0 + 1),
      (f (mk3 s0 (x 1) (x 2)) ^ 2 + pderiv 0 f (mk3 s0 (x 1) (x 2)) ^ 2) := by
    have h := h1D f (hf.of_le (by norm_num)) 0 (mk3 (x 0) (x 1) (x 2))
    simp only [mk3_zero, hmk0] at h
    rwa [mk3_eta] at h
  have hcm1 : ∀ s0 : ℝ, Continuous (fun s1 => mk3 s0 s1 (x 2)) := fun s0 => by
    have : (fun s1 => mk3 s0 s1 (x 2)) = fun s1 => mk3 s0 0 (x 2) + s1 • e 1 := by
      ext s1 j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
    rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
  have hcm2 : ∀ s0 s1 : ℝ, Continuous (fun s2 => mk3 s0 s1 s2) := fun s0 s1 => by
    have : (fun s2 => mk3 s0 s1 s2) = fun s2 => mk3 s0 s1 0 + s2 • e 2 := by
      ext s2 j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
    rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
  have step1 : ∀ s0 : ℝ, f (mk3 s0 (x 1) (x 2)) ^ 2 + pderiv 0 f (mk3 s0 (x 1) (x 2)) ^ 2 ≤
      2 * ∫ s1 in (x 1)..(x 1 + 1),
        (f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 +
         pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2) := fun s0 => by
    have ha := h1D f (hf.of_le (by norm_num)) 1 (mk3 s0 (x 1) (x 2))
    have hb := h1D (pderiv 0 f) (hf1.of_le (by norm_num)) 1 (mk3 s0 (x 1) (x 2))
    simp only [mk3_one, hmk1] at ha hb
    have iA : IntervalIntegrable (fun s1 => f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2) volume (x 1) (x 1 + 1) :=
      (((hf.continuous.comp (hcm1 s0)).pow 2).add ((hf2.continuous.comp (hcm1 s0)).pow 2)).intervalIntegrable _ _
    have iB : IntervalIntegrable (fun s1 => pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2) volume (x 1) (x 1 + 1) :=
      (((hf1.continuous.comp (hcm1 s0)).pow 2).add ((hf12.continuous.comp (hcm1 s0)).pow 2)).intervalIntegrable _ _
    have hadd := intervalIntegral.integral_add iA iB
    have hcongr : (∫ s1 in (x 1)..(x 1 + 1),
        ((f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2) +
         (pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2))) =
        ∫ s1 in (x 1)..(x 1 + 1),
        (f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 +
         pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2) :=
      intervalIntegral.integral_congr fun _ _ => by ring
    linarith
  have step2 : ∀ s0 s1 : ℝ,
      f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 +
      pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2 ≤
      2 * ∫ s2 in (x 2)..(x 2 + 1), G (mk3 s0 s1 s2) := fun s0 s1 => by
    have h0 := h1D f (hf.of_le (by norm_num)) 2 (mk3 s0 s1 (x 2))
    have h1 := h1D (pderiv 0 f) (hf1.of_le (by norm_num)) 2 (mk3 s0 s1 (x 2))
    have h2 := h1D (pderiv 1 f) (hf2.of_le (by norm_num)) 2 (mk3 s0 s1 (x 2))
    have h12 := h1D (pderiv 1 (pderiv 0 f)) hf12 2 (mk3 s0 s1 (x 2))
    simp only [mk3_two, hmk2] at h0 h1 h2 h12
    have ic : ∀ (k : E3 → ℝ), Continuous k → IntervalIntegrable (fun s2 => k (mk3 s0 s1 s2) ^ 2) volume (x 2) (x 2 + 1) :=
      fun k hk => ((hk.comp (hcm2 s0 s1)).pow 2).intervalIntegrable _ _
    have i0 := (ic _ hf.continuous).add (ic _ hf3.continuous)
    have i1 := (ic _ hf1.continuous).add (ic _ hf13.continuous)
    have i2 := (ic _ hf2.continuous).add (ic _ hf23.continuous)
    have i12 := (ic _ hf12.continuous).add (ic _ hf123.continuous)
    have hsum_eq : (∫ s2 in (x 2)..(x 2 + 1), (f (mk3 s0 s1 s2) ^ 2 + pderiv 2 f (mk3 s0 s1 s2) ^ 2)) +
        (∫ s2 in (x 2)..(x 2 + 1), (pderiv 0 f (mk3 s0 s1 s2) ^ 2 + pderiv 2 (pderiv 0 f) (mk3 s0 s1 s2) ^ 2)) +
        (∫ s2 in (x 2)..(x 2 + 1), (pderiv 1 f (mk3 s0 s1 s2) ^ 2 + pderiv 2 (pderiv 1 f) (mk3 s0 s1 s2) ^ 2)) +
        (∫ s2 in (x 2)..(x 2 + 1), (pderiv 1 (pderiv 0 f) (mk3 s0 s1 s2) ^ 2 + pderiv 2 (pderiv 1 (pderiv 0 f)) (mk3 s0 s1 s2) ^ 2)) =
        ∫ s2 in (x 2)..(x 2 + 1), G (mk3 s0 s1 s2) := by
      rw [← intervalIntegral.integral_add i0 i1, ← intervalIntegral.integral_add (i0.add i1) i2,
        ← intervalIntegral.integral_add ((i0.add i1).add i2) i12]
      refine intervalIntegral.integral_congr fun s2 _ => ?_
      dsimp only [G]; ring
    linarith
  have hinner1 : ∀ s0 : ℝ,
      ∫ s1 in (x 1)..(x 1 + 1),
        (f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 +
         pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2) ≤
      2 * ∫ s1 in (x 1)..(x 1 + 1), ∫ s2 in (x 2)..(x 2 + 1), G (mk3 s0 s1 s2) := fun s0 => by
    have hcontL : Continuous (fun s1 =>
        f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 0 f (mk3 s0 s1 (x 2)) ^ 2 +
        pderiv 1 f (mk3 s0 s1 (x 2)) ^ 2 + pderiv 1 (pderiv 0 f) (mk3 s0 s1 (x 2)) ^ 2) :=
      ((((hf.continuous.comp (hcm1 s0)).pow 2).add ((hf1.continuous.comp (hcm1 s0)).pow 2)).add
        ((hf2.continuous.comp (hcm1 s0)).pow 2)).add ((hf12.continuous.comp (hcm1 s0)).pow 2)
    have hcontR := continuous_inner_intervalIntegral G hG_cont s0 (x 2) (x 2 + 1)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcontL.intervalIntegrable _ _) ((continuous_const.mul hcontR).intervalIntegrable _ _)
      fun s1 _ => step2 s0 s1
  have hcont0L : Continuous (fun s0 => f (mk3 s0 (x 1) (x 2)) ^ 2 + pderiv 0 f (mk3 s0 (x 1) (x 2)) ^ 2) := by
    have hcm0 : Continuous (fun s0 => mk3 s0 (x 1) (x 2)) := by
      have : (fun s0 => mk3 s0 (x 1) (x 2)) = fun s0 => mk3 0 (x 1) (x 2) + s0 • e 0 := by
        ext s0 j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
      rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
    exact ((hf.continuous.comp hcm0).pow 2).add ((hf1.continuous.comp hcm0).pow 2)
  have hcont0R := continuous_outer_intervalIntegral G hG_cont (x 1) (x 1 + 1) (x 2) (x 2 + 1)
  have houter : ∫ s0 in (x 0)..(x 0 + 1), (f (mk3 s0 (x 1) (x 2)) ^ 2 + pderiv 0 f (mk3 s0 (x 1) (x 2)) ^ 2) ≤
      4 * ∫ s0 in (x 0)..(x 0 + 1), ∫ s1 in (x 1)..(x 1 + 1), ∫ s2 in (x 2)..(x 2 + 1), G (mk3 s0 s1 s2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont0L.intervalIntegrable _ _) ((continuous_const.mul hcont0R).intervalIntegrable _ _)
      fun s0 _ => ?_
    linarith [step1 s0, hinner1 s0]
  have htriple : f x ^ 2 ≤ 8 * ∫ y in {y : E3 | y 0 ∈ Ioc (x 0) (x 0 + 1) ∧ y 1 ∈ Ioc (x 1) (x 1 + 1) ∧ y 2 ∈ Ioc (x 2) (x 2 + 1)}, G y := by
    rw [← triple_intervalIntegral_eq_setIntegral_cube G hG_cont x]
    linarith [step0, houter]
  have hQ_le : ∫ y in {y : E3 | y 0 ∈ Ioc (x 0) (x 0 + 1) ∧ y 1 ∈ Ioc (x 1) (x 1 + 1) ∧ y 2 ∈ Ioc (x 2) (x 2 + 1)}, G y ≤
      ∫ y : E3, G y :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun y => by dsimp only [G]; positivity)
  linarith

-- L^2 bound conversion and 8-term integral helper

lemma integral_sq_le_of_eLpNorm_le {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (hf : Continuous f) {C : ℝ} (hC : eLpNorm f 2 volume ≤ ENNReal.ofReal C) :
    Integrable (fun x : E3 => ‖f x‖ ^ 2) volume ∧ ∫ x : E3, ‖f x‖ ^ 2 ≤ (max C 0) ^ 2 := by
  have hfin : eLpNorm f 2 volume < (⊤ : ℝ≥0∞) := lt_of_le_of_lt hC ENNReal.ofReal_lt_top
  have hmem : MemLp f 2 volume := ⟨hf.aestronglyMeasurable, hfin⟩
  have hint : Integrable (fun x : E3 => ‖f x‖ ^ 2) volume := hmem.norm.integrable_sq
  refine ⟨hint, ?_⟩
  have hle_max : eLpNorm f 2 volume ≤ ENNReal.ofReal (max C 0) :=
    hC.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  have hlint_eq : ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, ← ENNReal.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
  have hlint_le : ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2) ≤ ENNReal.ofReal ((max C 0) ^ 2) := by
    rw [hlint_eq]
    calc (eLpNorm f 2 volume) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (max C 0)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle_max (by norm_num)
      _ = ENNReal.ofReal ((max C 0) ^ (2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (le_max_right C 0) (by norm_num)
      _ = ENNReal.ofReal ((max C 0) ^ 2) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have heq_int : ∫ x : E3, ‖f x‖ ^ 2 = (∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      hint.aestronglyMeasurable
  rw [heq_int]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hto

lemma integrable_and_le_of_sq_le {f : E3 → ℝ} (hf : Continuous f) {g : E3 → ℝ}
    (hg : Integrable g volume) (hle : ∀ x, f x ^ 2 ≤ g x) :
    Integrable (fun x => f x ^ 2) volume ∧ ∫ x, f x ^ 2 ≤ ∫ x, g x := by
  have hint : Integrable (fun x => f x ^ 2) volume :=
    hg.mono' (hf.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle x)
  exact ⟨hint, integral_mono hint hg hle⟩

lemma integrable_add8_le {f0 f1 f2 f3 f4 f5 f6 f7 : E3 → ℝ} {B : ℝ}
    (h0 : Integrable f0 volume ∧ ∫ x, f0 x ≤ B) (h1 : Integrable f1 volume ∧ ∫ x, f1 x ≤ B)
    (h2 : Integrable f2 volume ∧ ∫ x, f2 x ≤ B) (h3 : Integrable f3 volume ∧ ∫ x, f3 x ≤ B)
    (h4 : Integrable f4 volume ∧ ∫ x, f4 x ≤ B) (h5 : Integrable f5 volume ∧ ∫ x, f5 x ≤ B)
    (h6 : Integrable f6 volume ∧ ∫ x, f6 x ≤ B) (h7 : Integrable f7 volume ∧ ∫ x, f7 x ≤ B) :
    Integrable (fun y => f0 y + f1 y + f2 y + f3 y + f4 y + f5 y + f6 y + f7 y) volume ∧
      ∫ y, (f0 y + f1 y + f2 y + f3 y + f4 y + f5 y + f6 y + f7 y) ≤ 8 * B := by
  have s1 : Integrable (fun y => f0 y + f1 y) volume := h0.1.add h1.1
  have s2 : Integrable (fun y => f0 y + f1 y + f2 y) volume := s1.add h2.1
  have s3 : Integrable (fun y => f0 y + f1 y + f2 y + f3 y) volume := s2.add h3.1
  have s4 : Integrable (fun y => f0 y + f1 y + f2 y + f3 y + f4 y) volume := s3.add h4.1
  have s5 : Integrable (fun y => f0 y + f1 y + f2 y + f3 y + f4 y + f5 y) volume := s4.add h5.1
  have s6 : Integrable (fun y => f0 y + f1 y + f2 y + f3 y + f4 y + f5 y + f6 y) volume := s5.add h6.1
  have s7 : Integrable (fun y => f0 y + f1 y + f2 y + f3 y + f4 y + f5 y + f6 y + f7 y) volume := s6.add h7.1
  refine ⟨s7, ?_⟩
  rw [integral_add s6 h7.1, integral_add s5 h6.1, integral_add s4 h5.1, integral_add s3 h4.1,
    integral_add s2 h3.1, integral_add s1 h2.1, integral_add h0.1 h1.1]
  linarith [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2]

-- Uniform L^infty bounds for u and Du from H^0..H^4 L^2 bounds

lemma sup_bound_from_H4 {u : E3 → E3} (hu : ContDiff ℝ ∞ u) {B : ℝ}
    (hHm : ∀ m : ℕ, m ≤ 4 → Integrable (fun x => ‖iteratedFDeriv ℝ m u x‖ ^ 2) volume ∧
      ∫ x, ‖iteratedFDeriv ℝ m u x‖ ^ 2 ≤ B) :
    (∀ k : Fin 3, ∀ x : E3, |u x k| ≤ Real.sqrt (64 * B)) ∧
    (∀ i k : Fin 3, ∀ x : E3, |pderiv i (comp k u) x| ≤ Real.sqrt (64 * B)) := by
  have h0_eq : ∀ (k : Fin 3), comp k u = fun y => (iteratedFDeriv ℝ 0 u y ![]) k := fun k => by
    ext y; simp [comp, iteratedFDeriv_zero_apply]
  have h1_eq : ∀ (i k : Fin 3), pderiv i (comp k u) = fun y => (iteratedFDeriv ℝ 1 u y (Fin.cons (e i) ![])) k := fun i k => by
    ext y; rw [h0_eq k]; exact pderiv_iteratedFDeriv_comp hu 0 ![] i k y
  have h2_eq : ∀ (i j k : Fin 3), pderiv i (pderiv j (comp k u)) =
      fun y => (iteratedFDeriv ℝ 2 u y (Fin.cons (e i) (Fin.cons (e j) ![]))) k := fun i j k => by
    ext y; rw [h1_eq j k]; exact pderiv_iteratedFDeriv_comp hu 1 _ i k y
  have h3_eq : ∀ (i j l k : Fin 3), pderiv i (pderiv j (pderiv l (comp k u))) =
      fun y => (iteratedFDeriv ℝ 3 u y (Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e l) ![])))) k := fun i j l k => by
    ext y; rw [h2_eq j l k]; exact pderiv_iteratedFDeriv_comp hu 2 _ i k y
  have h4_eq : ∀ (i j l r k : Fin 3), pderiv i (pderiv j (pderiv l (pderiv r (comp k u)))) =
      fun y => (iteratedFDeriv ℝ 4 u y (Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e l) (Fin.cons (e r) ![]))))) k := fun i j l r k => by
    ext y; rw [h3_eq j l r k]; exact pderiv_iteratedFDeriv_comp hu 3 _ i k y
  have h0_le : ∀ (k : Fin 3) (x : E3), comp k u x ^ 2 ≤ ‖iteratedFDeriv ℝ 0 u x‖ ^ 2 := fun k x => by
    rw [h0_eq k]
    have h := abs_iteratedFDeriv_comp_le (u := u) (m := 0) (v := ![]) (fun r => Fin.elim0 r) k x
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
  have h1_le : ∀ (i k : Fin 3) (x : E3), pderiv i (comp k u) x ^ 2 ≤ ‖iteratedFDeriv ℝ 1 u x‖ ^ 2 := fun i k x => by
    rw [h1_eq i k]
    have hv : ∀ r : Fin 1, ‖(Fin.cons (e i) ![] : Fin 1 → E3) r‖ = 1 := fun r => by fin_cases r; exact norm_e i
    have h := abs_iteratedFDeriv_comp_le (u := u) (m := 1) hv k x
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
  have h2_le : ∀ (i j k : Fin 3) (x : E3), pderiv i (pderiv j (comp k u)) x ^ 2 ≤ ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 := fun i j k x => by
    rw [h2_eq i j k]
    have hv : ∀ r : Fin 2, ‖(Fin.cons (e i) (Fin.cons (e j) ![]) : Fin 2 → E3) r‖ = 1 := fun r => by
      fin_cases r; exact norm_e i; exact norm_e j
    have h := abs_iteratedFDeriv_comp_le (u := u) (m := 2) hv k x
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
  have h3_le : ∀ (i j l k : Fin 3) (x : E3),
      pderiv i (pderiv j (pderiv l (comp k u))) x ^ 2 ≤ ‖iteratedFDeriv ℝ 3 u x‖ ^ 2 := fun i j l k x => by
    rw [h3_eq i j l k]
    have hv : ∀ r : Fin 3, ‖(Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e l) ![])) : Fin 3 → E3) r‖ = 1 := fun r => by
      fin_cases r; exact norm_e i; exact norm_e j; exact norm_e l
    have h := abs_iteratedFDeriv_comp_le (u := u) (m := 3) hv k x
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
  have h4_le : ∀ (i j l r k : Fin 3) (x : E3),
      pderiv i (pderiv j (pderiv l (pderiv r (comp k u)))) x ^ 2 ≤ ‖iteratedFDeriv ℝ 4 u x‖ ^ 2 := fun i j l r k x => by
    rw [h4_eq i j l r k]
    have hv : ∀ s : Fin 4, ‖(Fin.cons (e i) (Fin.cons (e j) (Fin.cons (e l) (Fin.cons (e r) ![]))) : Fin 4 → E3) s‖ = 1 := fun s => by
      fin_cases s; exact norm_e i; exact norm_e j; exact norm_e l; exact norm_e r
    have h := abs_iteratedFDeriv_comp_le (u := u) (m := 4) hv k x
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
  have mkB : ∀ (g : E3 → ℝ) (m : ℕ) (hm : m ≤ 4), Continuous g →
      (∀ x, g x ^ 2 ≤ ‖iteratedFDeriv ℝ m u x‖ ^ 2) →
      Integrable (fun x => g x ^ 2) volume ∧ ∫ x, g x ^ 2 ≤ B := fun g m hm hcg hgle => by
    have ⟨hi, hl⟩ := integrable_and_le_of_sq_le hcg (hHm m hm).1 hgle
    exact ⟨hi, hl.trans (hHm m hm).2⟩
  constructor
  · intro k x
    have hf : ContDiff ℝ ∞ (comp k u) := contDiff_comp hu k
    have ⟨hint_sum, hsum_le⟩ := integrable_add8_le
      (mkB _ 0 (by omega) hf.continuous (h0_le k))
      (mkB _ 1 (by omega) (contDiff_pderiv_infty hf 0).continuous (h1_le 0 k))
      (mkB _ 1 (by omega) (contDiff_pderiv_infty hf 1).continuous (h1_le 1 k))
      (mkB _ 2 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 1).continuous (h2_le 1 0 k))
      (mkB _ 1 (by omega) (contDiff_pderiv_infty hf 2).continuous (h1_le 2 k))
      (mkB _ 2 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 2).continuous (h2_le 2 0 k))
      (mkB _ 2 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty hf 1) 2).continuous (h2_le 2 1 k))
      (mkB _ 3 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 1) 2).continuous (h3_le 2 1 0 k))
    have hsq := sq_le_eight_mul_integral_H3 (hf.of_le (le_infty 3)) hint_sum x
    have hsq_le : comp k u x ^ 2 ≤ 64 * B := by linarith
    dsimp only [comp] at hsq_le
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
  · intro i k x
    have hf : ContDiff ℝ ∞ (pderiv i (comp k u)) := contDiff_pderiv_infty (contDiff_comp hu k) i
    have ⟨hint_sum, hsum_le⟩ := integrable_add8_le
      (mkB _ 1 (by omega) hf.continuous (h1_le i k))
      (mkB _ 2 (by omega) (contDiff_pderiv_infty hf 0).continuous (h2_le 0 i k))
      (mkB _ 2 (by omega) (contDiff_pderiv_infty hf 1).continuous (h2_le 1 i k))
      (mkB _ 3 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 1).continuous (h3_le 1 0 i k))
      (mkB _ 2 (by omega) (contDiff_pderiv_infty hf 2).continuous (h2_le 2 i k))
      (mkB _ 3 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 2).continuous (h3_le 2 0 i k))
      (mkB _ 3 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty hf 1) 2).continuous (h3_le 2 1 i k))
      (mkB _ 4 (by omega) (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty hf 0) 1) 2).continuous (h4_le 2 1 0 i k))
    have hsq := sq_le_eight_mul_integral_H3 (hf.of_le (le_infty 3)) hint_sum x
    have hsq_le : pderiv i (comp k u) x ^ 2 ≤ 64 * B := by linarith
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le

-- Section 3: Vorticity PDE, smooth compact cutoff, cutoff energy Gronwall, and curl = 0

def curl (u : E3 → E3) (x : E3) : E3 :=
  mk3 (pderiv 1 (comp 2 u) x - pderiv 2 (comp 1 u) x)
      (pderiv 2 (comp 0 u) x - pderiv 0 (comp 2 u) x)
      (pderiv 0 (comp 1 u) x - pderiv 1 (comp 0 u) x)

lemma contDiff_curl_comp {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (a : Fin 3) :
    ContDiff ℝ ∞ (comp a (curl u)) := by
  fin_cases a
  · exact (contDiff_pderiv_infty (contDiff_comp hu 2) 1).sub (contDiff_pderiv_infty (contDiff_comp hu 1) 2)
  · exact (contDiff_pderiv_infty (contDiff_comp hu 0) 2).sub (contDiff_pderiv_infty (contDiff_comp hu 2) 0)
  · exact (contDiff_pderiv_infty (contDiff_comp hu 1) 0).sub (contDiff_pderiv_infty (contDiff_comp hu 0) 1)

lemma contDiffOn_curl_uncurry {T : ℝ} {v : E3 → ℝ → E3}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (a : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => curl (v · q.2) q.1 a) (univ ×ˢ Ico 0 T) := by
  have hc : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hv
  fin_cases a
  · exact (contDiffOn_pderiv_uncurry (hc 2) 1).sub (contDiffOn_pderiv_uncurry (hc 1) 2)
  · exact (contDiffOn_pderiv_uncurry (hc 0) 2).sub (contDiffOn_pderiv_uncurry (hc 2) 0)
  · exact (contDiffOn_pderiv_uncurry (hc 1) 0).sub (contDiffOn_pderiv_uncurry (hc 0) 1)

lemma vorticity_pde {T : ℝ} {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) (a : Fin 3) :
    HasDerivAt (fun s => curl (v · s) x a)
      (∑ j : Fin 3, pderiv j (pderiv j (comp a (curl (v · t)))) x -
       ∑ j : Fin 3, v x t j * pderiv j (comp a (curl (v · t))) x +
       ∑ j : Fin 3, curl (v · t) x j * pderiv j (comp a (v · t)) x) t := by
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ht_ico
  have hp_s : ContDiff ℝ ∞ (p · t) := contDiff_slice_space hp ht_ico
  have hvc : ∀ k : Fin 3, ContDiff ℝ ∞ (comp k (v · t)) := fun k => contDiff_comp hv_s k
  have hvc_un : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hv
  have hdt : ∀ (k : Fin 3) (y : E3),
      deriv (fun s => v y s k) t =
        (∑ j : Fin 3, pderiv j (pderiv j (comp k (v · t))) y) - pderiv k (p · t) y -
        ∑ j : Fin 3, comp j (v · t) y * pderiv j (comp k (v · t)) y := fun k y => by
    have hns_y := congrArg (fun w : E3 => w k) (hns y t ht_ico)
    have hdw : derivWithin (v y ·) (Ici 0) t = deriv (v y ·) t :=
      derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)
    have hdt_k : (deriv (v y ·) t) k = deriv (fun s => v y s k) t := by
      have hdiff_t : DifferentiableAt ℝ (v y ·) t :=
        ((contDiffAt_uncurry_Ioo hv y ht).differentiableAt (by simp)).comp t
          ((differentiableAt_const y).prodMk differentiableAt_id)
      exact ((projE3 k).hasFDerivAt.comp_hasDerivAt t hdiff_t.hasDerivAt).deriv.symm
    rw [hdw] at hns_y
    change (deriv (v y ·) t) k + (fderiv ℝ (v · t) y (v y t)) k =
      (Δ (v · t) y) k - gradient (p · t) y k at hns_y
    rw [hdt_k, fderiv_apply_comp (hv_s.differentiable (by simp) y) (v y t) k,
      laplacian_apply_eq_sum_pderiv2 (hv_s.of_le (le_infty 2)) y k,
      gradient_apply_eq_pderiv k] at hns_y
    dsimp only [comp]; linarith
  have hp_dt : ∀ (i k : Fin 3),
      pderiv i (fun y => deriv (fun s => v y s k) t) x =
        (∑ j : Fin 3, pderiv i (pderiv j (pderiv j (comp k (v · t)))) x) -
        pderiv i (pderiv k (p · t)) x -
        ∑ j : Fin 3, (pderiv i (comp j (v · t)) x * pderiv j (comp k (v · t)) x +
          comp j (v · t) x * pderiv i (pderiv j (comp k (v · t))) x) := fun i k => by
    have hfn : (fun y => deriv (fun s => v y s k) t) =
        fun y => ((∑ j : Fin 3, pderiv j (pderiv j (comp k (v · t))) y) - pderiv k (p · t) y) -
          ∑ j : Fin 3, comp j (v · t) y * pderiv j (comp k (v · t)) y := funext (hdt k)
    rw [hfn]
    have hd_lap : DifferentiableAt ℝ (fun y => ∑ j : Fin 3, pderiv j (pderiv j (comp k (v · t))) y) x :=
      DifferentiableAt.fun_sum fun j _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (hvc k) j) j).differentiable (by simp) x
    have hd_p : DifferentiableAt ℝ (pderiv k (p · t)) x :=
      (contDiff_pderiv_infty hp_s k).differentiable (by simp) x
    have hd_lp : DifferentiableAt ℝ (fun y => (∑ j : Fin 3, pderiv j (pderiv j (comp k (v · t))) y) - pderiv k (p · t) y) x :=
      hd_lap.sub hd_p
    have hd_nl : DifferentiableAt ℝ (fun y => ∑ j : Fin 3, comp j (v · t) y * pderiv j (comp k (v · t)) y) x :=
      DifferentiableAt.fun_sum fun j _ =>
        ((hvc j).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (hvc k) j).differentiable (by simp) x)
    rw [pderiv_sub hd_lp hd_nl, pderiv_sub hd_lap hd_p,
      pderiv_sum Finset.univ (fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (hvc k) j) j).differentiable (by simp) x),
      pderiv_sum Finset.univ (fun j _ => ((hvc j).differentiable (by simp) x).fun_mul
        ((contDiff_pderiv_infty (hvc k) j).differentiable (by simp) x))]
    congr 1
    refine Finset.sum_congr rfl fun j _ =>
      pderiv_mul ((hvc j).differentiable (by simp) x)
        ((contDiff_pderiv_infty (hvc k) j).differentiable (by simp) x) i
  have hdiv_x : pderiv 0 (comp 0 (v · t)) x + pderiv 1 (comp 1 (v · t)) x + pderiv 2 (comp 2 (v · t)) x = 0 := by
    have h := hdiv x t ht_ico
    rw [divergence_eq_sum_pderiv (hv_s.differentiable (by simp) x), Fin.sum_univ_three] at h
    exact h
  have hc2p : ∀ i k : Fin 3, pderiv i (pderiv k (p · t)) x = pderiv k (pderiv i (p · t)) x :=
    fun i k => pderiv_comm (hp_s.of_le (le_infty 2)) i k x
  have hc2v : ∀ i j k : Fin 3, pderiv i (pderiv j (comp k (v · t))) x = pderiv j (pderiv i (comp k (v · t))) x :=
    fun i j k => pderiv_comm ((hvc k).of_le (le_infty 2)) i j x
  have hc3v : ∀ i j k : Fin 3,
      pderiv i (pderiv j (pderiv j (comp k (v · t)))) x = pderiv j (pderiv j (pderiv i (comp k (v · t)))) x := fun i j k => by
    have h1 := pderiv_comm ((contDiff_pderiv_infty (hvc k) j).of_le (le_infty 2)) i j x
    have h2 : pderiv i (pderiv j (comp k (v · t))) = pderiv j (pderiv i (comp k (v · t))) :=
      funext fun y => pderiv_comm ((hvc k).of_le (le_infty 2)) i j y
    rw [h1, h2]
  have hd_pair : ∀ (i k : Fin 3),
      HasDerivAt (fun s => pderiv i (comp k (v · s)) x) (pderiv i (fun y => deriv (fun s => v y s k) t) x) t :=
    fun i k => hasDerivAt_pderiv_comm (hvc_un k) x ht i
  have hpair_rhs : ∀ (b c : Fin 3),
      pderiv b (fun y => deriv (fun s => v y s c) t) x - pderiv c (fun y => deriv (fun s => v y s b) t) x =
      (∑ j : Fin 3, pderiv j (pderiv j (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y)) x) -
      (∑ j : Fin 3, v x t j * pderiv j (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y) x) +
      (- ∑ j : Fin 3, (pderiv b (comp j (v · t)) x * pderiv j (comp c (v · t)) x -
          pderiv c (comp j (v · t)) x * pderiv j (comp b (v · t)) x)) := fun b c => by
    rw [hp_dt b c, hp_dt c b, hc2p b c]
    have hlap_sub : ∀ j : Fin 3,
        pderiv j (pderiv j (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y)) x =
        pderiv b (pderiv j (pderiv j (comp c (v · t)))) x - pderiv c (pderiv j (pderiv j (comp b (v · t)))) x := fun j => by
      have h1 : pderiv j (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y) =
          fun y => pderiv j (pderiv b (comp c (v · t))) y - pderiv j (pderiv c (comp b (v · t))) y :=
        funext fun y => pderiv_sub ((contDiff_pderiv_infty (hvc c) b).differentiable (by simp) y)
          ((contDiff_pderiv_infty (hvc b) c).differentiable (by simp) y) j
      rw [h1, pderiv_sub ((contDiff_pderiv_infty (contDiff_pderiv_infty (hvc c) b) j).differentiable (by simp) x)
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (hvc b) c) j).differentiable (by simp) x),
        ← hc3v b j c, ← hc3v c j b]
    have hadv_sub : ∀ j : Fin 3,
        pderiv j (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y) x =
        pderiv b (pderiv j (comp c (v · t))) x - pderiv c (pderiv j (comp b (v · t))) x := fun j => by
      rw [pderiv_sub ((contDiff_pderiv_infty (hvc c) b).differentiable (by simp) x)
        ((contDiff_pderiv_infty (hvc b) c).differentiable (by simp) x), hc2v j b c, hc2v j c b]
    simp_rw [hlap_sub, hadv_sub]
    simp only [Fin.sum_univ_three, comp]
    ring
  fin_cases a
  · have hda := (hd_pair 1 2).sub (hd_pair 2 1)
    refine hda.congr_deriv ?_
    symm; rw [hpair_rhs 1 2]
    have hstretch : -(∑ j : Fin 3, (pderiv 1 (comp j (v · t)) x * pderiv j (comp 2 (v · t)) x -
        pderiv 2 (comp j (v · t)) x * pderiv j (comp 1 (v · t)) x)) =
        ∑ j : Fin 3, curl (v · t) x j * pderiv j (comp 0 (v · t)) x := by
      simp only [Fin.sum_univ_three, curl, mk3_zero, mk3_one, mk3_two]
      linear_combination -(pderiv 1 (comp 2 (v · t)) x - pderiv 2 (comp 1 (v · t)) x) * hdiv_x
    rw [hstretch]; rfl
  · have hda := (hd_pair 2 0).sub (hd_pair 0 2)
    refine hda.congr_deriv ?_
    symm; rw [hpair_rhs 2 0]
    have hstretch : -(∑ j : Fin 3, (pderiv 2 (comp j (v · t)) x * pderiv j (comp 0 (v · t)) x -
        pderiv 0 (comp j (v · t)) x * pderiv j (comp 2 (v · t)) x)) =
        ∑ j : Fin 3, curl (v · t) x j * pderiv j (comp 1 (v · t)) x := by
      simp only [Fin.sum_univ_three, curl, mk3_zero, mk3_one, mk3_two]
      linear_combination -(pderiv 2 (comp 0 (v · t)) x - pderiv 0 (comp 2 (v · t)) x) * hdiv_x
    rw [hstretch]; rfl
  · have hda := (hd_pair 0 1).sub (hd_pair 1 0)
    refine hda.congr_deriv ?_
    symm; rw [hpair_rhs 0 1]
    have hstretch : -(∑ j : Fin 3, (pderiv 0 (comp j (v · t)) x * pderiv j (comp 1 (v · t)) x -
        pderiv 1 (comp j (v · t)) x * pderiv j (comp 0 (v · t)) x)) =
        ∑ j : Fin 3, curl (v · t) x j * pderiv j (comp 2 (v · t)) x := by
      simp only [Fin.sum_univ_three, curl, mk3_zero, mk3_one, mk3_two]
      linear_combination -(pderiv 0 (comp 1 (v · t)) x - pderiv 1 (comp 0 (v · t)) x) * hdiv_x
    rw [hstretch]; rfl

-- Smooth radial cutoff family

lemma exists_smooth_cutoff :
    ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ φ : E3 → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ R → φ x = 1) ∧
        (∀ x, 2 * R < ‖x‖ → φ x = 0) ∧
        (∀ i : Fin 3, ∀ x, |pderiv i φ x| ≤ Cφ / R) := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ (b : E3 → ℝ) := b.contDiff
  have hb_cs : HasCompactSupport (b : E3 → ℝ) := b.hasCompactSupport
  have hfd_cont : Continuous (fun x : E3 => ‖fderiv ℝ (b : E3 → ℝ) x‖) :=
    (hb_cd.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := hb_cs.isCompact.exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  let φ : E3 → ℝ := fun x => b (R⁻¹ • x)
  have hφ_cd : ContDiff ℝ ∞ φ := hb_cd.comp (contDiff_id.const_smul R⁻¹)
  have hφ_out : ∀ x : E3, 2 * R < ‖x‖ → φ x = 0 := fun x hx => by
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    exact (le_div_iff₀ hR_pos).mpr hx.le
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R)) fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hx (hφ_out x hgt)
  refine ⟨φ, hφ_cd, hφ_cs, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_, hφ_out, fun i x => ?_⟩
  · apply b.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    rw [inv_mul_le_iff₀ hR_pos, mul_one]; exact hx
  · have hfd : HasFDerivAt φ ((fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
      (hb_cd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul R⁻¹)
    have hpd : pderiv i φ x = R⁻¹ * fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) (e i) := by
      simpa [pderiv, map_smul, smul_eq_mul] using congrArg (fun L => L (e i)) hfd.fderiv
    rw [hpd, abs_mul, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hR_pos.le
    by_cases hmem : R⁻¹ • x ∈ tsupport (b : E3 → ℝ)
    · calc |fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) (e i)|
          = ‖fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) (e i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x)‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x)‖ := by rw [norm_e, mul_one]
        _ ≤ C := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC (R⁻¹ • x) hmem
        _ ≤ max C 1 := le_max_left C 1
    · have hz : (b : E3 → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hmem
      have hf0 : fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) = 0 := by rw [hz.fderiv_eq]; simp
      simp [hf0, le_trans zero_le_one (le_max_right C 1)]

-- 1D linear Gronwall inequality

lemma gronwall_linear {T' α β : ℝ} (hT' : 0 ≤ T') (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {E : ℝ → ℝ} (hEc : ContinuousOn E (Icc 0 T')) (hE0 : E 0 = 0)
    (hEd : ∀ t ∈ Ioo 0 T', ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ α * E t + β) :
    ∀ t ∈ Icc 0 T', E t ≤ β * T' * Real.exp (α * T') := by
  let h : ℝ → ℝ := fun t => Real.exp (-α * t) * E t - β * t
  have hhc : ContinuousOn h (Icc 0 T') :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hEc).sub
      (continuous_const.mul continuous_id).continuousOn
  have hhd : ∀ t ∈ Ioo 0 T', ∃ dh : ℝ, HasDerivAt h dh t ∧ dh ≤ 0 := by
    intro t ht
    obtain ⟨d, hderiv, hle⟩ := hEd t ht
    have hexp : HasDerivAt (fun s => Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t := by
      simpa using (hasDerivAt_id t |>.const_mul (-α)).exp
    have hprod := (hexp.mul hderiv).sub ((hasDerivAt_id t).const_mul β)
    refine ⟨Real.exp (-α * t) * (d - α * E t) - β, hprod.congr_deriv (by ring), ?_⟩
    · have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
      nlinarith
  have hanti : AntitoneOn h (Icc 0 T') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T') hhc ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_, hd, _⟩ := hhd t ht
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨dh, hd, hle⟩ := hhd t ht
      rwa [hd.deriv]
  intro t ht
  have hle0 : h t ≤ h 0 := hanti ⟨le_rfl, hT'⟩ ht ht.1
  have hh0 : h 0 = 0 := by simp [h, hE0]
  rw [hh0] at hle0
  dsimp only [h] at hle0
  have hmul : E t ≤ β * t * Real.exp (α * t) := by
    have h1 : Real.exp (-α * t) * E t ≤ β * t := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (α * t)).le
    have hexp1 : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : Real.exp (-α * t) * E t * Real.exp (α * t) = E t := by
      calc Real.exp (-α * t) * E t * Real.exp (α * t)
          = E t * (Real.exp (-α * t) * Real.exp (α * t)) := by ring
        _ = E t := by rw [hexp1, mul_one]
    linarith
  have ht_le : β * t ≤ β * T' := mul_le_mul_of_nonneg_left ht.2 hβ
  have hexp_mono : Real.exp (α * t) ≤ Real.exp (α * T') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hα)
  calc E t ≤ β * t * Real.exp (α * t) := hmul
    _ ≤ β * T' * Real.exp (α * T') :=
        mul_le_mul ht_le hexp_mono (Real.exp_pos _).le (mul_nonneg hβ hT')

-- Vanishing of a continuous nonnegative function whose cutoff integral is O(1/R)

lemma eq_zero_of_cutoff_integral_le {f : E3 → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : 0 ≤ C)
    (hcut : ∀ R : ℝ, 1 ≤ R → ∃ φ : E3 → ℝ,
      Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ R → φ x = 1) ∧
      ∫ x : E3, φ x ^ 2 * f x ≤ C / R) :
    ∀ x : E3, f x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hnn x₀) (Ne.symm hne)
  obtain ⟨r, hr_pos, hr_ge⟩ : ∃ r > (0 : ℝ), ∀ y ∈ closedBall x₀ r, f x₀ / 2 ≤ f y := by
    have hev : ∀ᶠ y in 𝓝 x₀, f x₀ / 2 < f y :=
      hf.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, by linarith, fun y hy => (hδ (lt_of_le_of_lt hy (by linarith))).le⟩
  have hvol_pos : 0 < (volume (closedBall x₀ r)).toReal := by
    have h1 : 0 < volume (ball x₀ r) := Metric.measure_ball_pos volume x₀ hr_pos
    have h2 : 0 < volume (closedBall x₀ r) := lt_of_lt_of_le h1 (measure_mono ball_subset_closedBall)
    have h3 : volume (closedBall x₀ r) ≠ (⊤ : ℝ≥0∞) := measure_closedBall_lt_top.ne
    exact ENNReal.toReal_pos h2.ne' h3
  set c : ℝ := (f x₀ / 2) * (volume (closedBall x₀ r)).toReal
  have hc_pos : 0 < c := mul_pos (by linarith) hvol_pos
  set R : ℝ := max (max 1 (‖x₀‖ + r)) (C / c + 1)
  have hR1 : 1 ≤ R := le_trans (le_max_left 1 (‖x₀‖ + r)) (le_max_left _ _)
  have hR_ball : ‖x₀‖ + r ≤ R := le_trans (le_max_right 1 (‖x₀‖ + r)) (le_max_left _ _)
  have hR_gt : C / c < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR_pos : 0 < R := by linarith
  obtain ⟨φ, hφc, hφcs, _hφnn, hφ1, hφint⟩ := hcut R hR1
  have hint_full : Integrable (fun y => φ y ^ 2 * f y) volume :=
    ((hφc.pow 2).mul hf).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_of_zero hφcs fun y hy => by simp [hy])
  have hlow : c ≤ ∫ y : E3, φ y ^ 2 * f y := by
    calc c = (volume (closedBall x₀ r)).toReal * (f x₀ / 2) := mul_comm _ _
      _ = ∫ _y in closedBall x₀ r, (f x₀ / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ ∫ y in closedBall x₀ r, φ y ^ 2 * f y := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            hint_full.integrableOn measurableSet_closedBall fun y hy => ?_
          have hyR : ‖y‖ ≤ R := by
            have hdist : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
            have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
            linarith
          rw [hφ1 y hyR, one_pow, one_mul]
          exact hr_ge y hy
      _ ≤ ∫ y : E3, φ y ^ 2 * f y :=
          setIntegral_le_integral hint_full (Filter.Eventually.of_forall fun y =>
            mul_nonneg (sq_nonneg _) (hnn y))
  have hcontra : c ≤ C / R := hlow.trans hφint
  have hlt : C / R < c := (div_lt_iff₀ hR_pos).mpr ((div_lt_iff₀ hc_pos).mp hR_gt |>.trans_eq (mul_comm R c))
  linarith

-- Main theorem for fixed horizon T' < T: curl(v) = 0 on [0, T']

def vortRhs (v : E3 → ℝ → E3) (a : Fin 3) (x : E3) (t : ℝ) : ℝ :=
  (∑ j : Fin 3, pderiv j (pderiv j (comp a (curl (v · t)))) x) -
  (∑ j : Fin 3, v x t j * pderiv j (comp a (curl (v · t))) x) +
  (∑ j : Fin 3, curl (v · t) x j * pderiv j (comp a (v · t)) x)

set_option maxHeartbeats 800000 in
lemma curl_eq_zero_on_Icc {T T' : ℝ} (hT'0 : 0 < T') (hT'T : T' < T)
    {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv0 : ∀ x, v x 0 = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T₁ < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T₁,
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∀ t ∈ Icc 0 T', ∀ x : E3, curl (v · t) x = 0 := by
  choose Cm hCm using fun m : Fin 5 => hHm m.val T' hT'T
  set B : ℝ := ∑ m : Fin 5, (max (Cm m) 0) ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHm_B : ∀ t ∈ Icc 0 T', ∀ m : ℕ, m ≤ 4 →
      Integrable (fun x : E3 => ‖iteratedFDeriv ℝ m (v · t) x‖ ^ 2) volume ∧
      ∫ x : E3, ‖iteratedFDeriv ℝ m (v · t) x‖ ^ 2 ≤ B := fun t ht m hm => by
    have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩
    have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ht_ico
    have hcont : Continuous (iteratedFDeriv ℝ m (v · t)) :=
      (contDiff_infty.mp hv_s m).continuous_iteratedFDeriv le_rfl
    have ⟨hint, hle⟩ := integral_sq_le_of_eLpNorm_le hcont (hCm ⟨m, by omega⟩ t ht)
    refine ⟨hint, hle.trans ?_⟩
    exact Finset.single_le_sum (f := fun j : Fin 5 => (max (Cm j) 0) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨m, by omega⟩ : Fin 5))
  set M : ℝ := Real.sqrt (64 * B)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hsup : ∀ t ∈ Icc 0 T',
      (∀ k : Fin 3, ∀ x : E3, |v x t k| ≤ M) ∧
      (∀ i k : Fin 3, ∀ x : E3, |pderiv i (comp k (v · t)) x| ≤ M) := fun t ht =>
    sup_bound_from_H4 (contDiff_slice_space hv ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩) (hHm_B t ht)
  have hcurl_L2 : ∀ t ∈ Icc 0 T', ∀ a : Fin 3,
      Integrable (fun x : E3 => curl (v · t) x a ^ 2) volume ∧
      ∫ x : E3, curl (v · t) x a ^ 2 ≤ 4 * B := fun t ht a => by
    have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩
    have h1_le : ∀ (i k : Fin 3) (x : E3), pderiv i (comp k (v · t)) x ^ 2 ≤ ‖iteratedFDeriv ℝ 1 (v · t) x‖ ^ 2 := fun i k x => by
      have h0 : comp k (v · t) = fun y => (iteratedFDeriv ℝ 0 (v · t) y ![]) k := by
        ext y; simp [comp, iteratedFDeriv_zero_apply]
      have heq : pderiv i (comp k (v · t)) x = (iteratedFDeriv ℝ 1 (v · t) x (Fin.cons (e i) ![])) k := by
        rw [h0]; exact pderiv_iteratedFDeriv_comp hv_s 0 ![] i k x
      have hv1 : ∀ r : Fin 1, ‖(Fin.cons (e i) ![] : Fin 1 → E3) r‖ = 1 := fun r => by fin_cases r; exact norm_e i
      have h := abs_iteratedFDeriv_comp_le (u := (v · t)) (m := 1) hv1 k x
      rw [← heq] at h
      simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
    have hpt : ∀ x : E3, curl (v · t) x a ^ 2 ≤ 4 * ‖iteratedFDeriv ℝ 1 (v · t) x‖ ^ 2 := fun x => by
      fin_cases a
      · change (pderiv 1 (comp 2 (v · t)) x - pderiv 2 (comp 1 (v · t)) x) ^ 2 ≤ _
        nlinarith [sq_nonneg (pderiv 1 (comp 2 (v · t)) x + pderiv 2 (comp 1 (v · t)) x),
          h1_le 1 2 x, h1_le 2 1 x]
      · change (pderiv 2 (comp 0 (v · t)) x - pderiv 0 (comp 2 (v · t)) x) ^ 2 ≤ _
        nlinarith [sq_nonneg (pderiv 2 (comp 0 (v · t)) x + pderiv 0 (comp 2 (v · t)) x),
          h1_le 2 0 x, h1_le 0 2 x]
      · change (pderiv 0 (comp 1 (v · t)) x - pderiv 1 (comp 0 (v · t)) x) ^ 2 ≤ _
        nlinarith [sq_nonneg (pderiv 0 (comp 1 (v · t)) x + pderiv 1 (comp 0 (v · t)) x),
          h1_le 0 1 x, h1_le 1 0 x]
    have ⟨hint1, hle1⟩ := hHm_B t ht 1 (by omega)
    have ⟨hint_c, hle_c⟩ := integrable_and_le_of_sq_le (contDiff_curl_comp hv_s a).continuous
      (hint1.const_mul 4) hpt
    rw [integral_const_mul] at hle_c
    exact ⟨hint_c, hle_c.trans (by linarith)⟩
  obtain ⟨Cφ, hCφ_pos, hcut_fam⟩ := exists_smooth_cutoff
  set K : ℝ := 72 * Cφ ^ 2 * B + 72 * Cφ * M * B
  have hK_nn : 0 ≤ K := by positivity
  have hER_bound : ∀ R : ℝ, 1 ≤ R → ∃ φ : E3 → ℝ,
      Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ R → φ x = 1) ∧
      ∀ t ∈ Icc 0 T',
        ∫ x : E3, φ x ^ 2 * (∑ a : Fin 3, curl (v · t) x a ^ 2) ≤
          (K * T' * Real.exp (6 * M * T')) / R := by
    intro R hR1
    have hR_pos : 0 < R := by linarith
    have hCR_nn : 0 ≤ Cφ / R := div_nonneg hCφ_pos.le hR_pos.le
    obtain ⟨φ, hφ_cd, hφ_cs, hφ_01, hφ_1, hφ_out, hφ_grad⟩ := hcut_fam R hR1
    refine ⟨φ, hφ_cd.continuous, hφ_cs, fun x => (hφ_01 x).1, hφ_1, ?_⟩
    let E : ℝ → ℝ := fun t => ∫ x : E3, φ x ^ 2 * ∑ a : Fin 3, curl (v · t) x a ^ 2
    have hω_cd : ∀ a : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => curl (v · q.2) q.1 a) (univ ×ˢ Ico 0 T) :=
      fun a => contDiffOn_curl_uncurry hv a
    have hrhs_cont : ∀ a : Fin 3, ContinuousOn (fun q : E3 × ℝ => vortRhs v a q.1 q.2) (univ ×ˢ Ico 0 T) := fun a => by
      have hcd1 : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv j (comp a (curl (v · q.2))) q.1) (univ ×ˢ Ico 0 T) :=
        fun j => contDiffOn_pderiv_uncurry (hω_cd a) j
      have hcd2 : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv j (pderiv j (comp a (curl (v · q.2)))) q.1) (univ ×ˢ Ico 0 T) :=
        fun j => contDiffOn_pderiv_uncurry (hcd1 j) j
      have hvc_un : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
        fun k => (projE3 k).contDiff.comp_contDiffOn hv
      have hcd_dv : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv j (comp a (v · q.2)) q.1) (univ ×ˢ Ico 0 T) :=
        fun j => contDiffOn_pderiv_uncurry (hvc_un a) j
      have hc_lap : ContinuousOn (fun q : E3 × ℝ => ∑ j : Fin 3, pderiv j (pderiv j (comp a (curl (v · q.2)))) q.1) (univ ×ˢ Ico 0 T) :=
        continuousOn_finsetSum _ fun j _ => (hcd2 j).continuousOn
      have hc_adv : ContinuousOn (fun q : E3 × ℝ => ∑ j : Fin 3, v q.1 q.2 j * pderiv j (comp a (curl (v · q.2))) q.1) (univ ×ˢ Ico 0 T) :=
        continuousOn_finsetSum _ fun j _ => (hvc_un j).continuousOn.mul (hcd1 j).continuousOn
      have hc_str : ContinuousOn (fun q : E3 × ℝ => ∑ j : Fin 3, curl (v · q.2) q.1 j * pderiv j (comp a (v · q.2)) q.1) (univ ×ˢ Ico 0 T) :=
        continuousOn_finsetSum _ fun j _ => (hω_cd j).continuousOn.mul (hcd_dv j).continuousOn
      exact (hc_lap.sub hc_adv).add hc_str
    have hcomp_set : IsCompact (closedBall (0 : E3) (2 * R) ×ˢ Icc 0 T') :=
      (isCompact_closedBall (0 : E3) (2 * R)).prod isCompact_Icc
    have hsub_ico : (closedBall (0 : E3) (2 * R) ×ˢ Icc 0 T' : Set (E3 × ℝ)) ⊆ univ ×ˢ Ico 0 T :=
      Set.prod_mono (subset_univ _) (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT'T⟩)
    let F : ℝ → E3 → ℝ := fun t x => φ x ^ 2 * ∑ a : Fin 3, curl (v · t) x a ^ 2
    let F' : ℝ → E3 → ℝ := fun t x => 2 * φ x ^ 2 * ∑ a : Fin 3, curl (v · t) x a * vortRhs v a x t
    have hF_cont : ContinuousOn (fun q : E3 × ℝ => F q.2 q.1) (closedBall (0 : E3) (2 * R) ×ˢ Icc 0 T') := by
      have h1 : ContinuousOn (fun q : E3 × ℝ => φ q.1 ^ 2) (univ ×ˢ Ico 0 T) :=
        ((hφ_cd.continuous.comp continuous_fst).pow 2).continuousOn
      have h2 : ContinuousOn (fun q : E3 × ℝ => ∑ a : Fin 3, curl (v · q.2) q.1 a ^ 2) (univ ×ˢ Ico 0 T) :=
        continuousOn_finsetSum _ fun a _ => (hω_cd a).continuousOn.pow 2
      exact (h1.mul h2).mono hsub_ico
    have hF'_cont : ContinuousOn (fun q : E3 × ℝ => F' q.2 q.1) (closedBall (0 : E3) (2 * R) ×ˢ Icc 0 T') := by
      have h1 : ContinuousOn (fun q : E3 × ℝ => 2 * φ q.1 ^ 2) (univ ×ˢ Ico 0 T) :=
        (continuous_const.mul ((hφ_cd.continuous.comp continuous_fst).pow 2)).continuousOn
      have h2 : ContinuousOn (fun q : E3 × ℝ => ∑ a : Fin 3, curl (v · q.2) q.1 a * vortRhs v a q.1 q.2) (univ ×ˢ Ico 0 T) :=
        continuousOn_finsetSum _ fun a _ => (hω_cd a).continuousOn.mul (hrhs_cont a)
      exact (h1.mul h2).mono hsub_ico
    obtain ⟨BF, hBF⟩ := hcomp_set.exists_bound_of_continuousOn hF_cont
    obtain ⟨BF', hBF'⟩ := hcomp_set.exists_bound_of_continuousOn hF'_cont
    let bndF : E3 → ℝ := (closedBall (0 : E3) (2 * R)).indicator (fun _ => max BF 0)
    let bndF' : E3 → ℝ := (closedBall (0 : E3) (2 * R)).indicator (fun _ => max BF' 0)
    have hbndF_int : Integrable bndF volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hbndF'_int : Integrable bndF' volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have hF_le_bnd : ∀ t ∈ Icc 0 T', ∀ x : E3, ‖F t x‖ ≤ bndF x := fun t ht x => by
      by_cases hx : x ∈ closedBall (0 : E3) (2 * R)
      · simp only [bndF, indicator_of_mem hx]
        exact (hBF (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
      · simp only [bndF, indicator_of_notMem hx]
        have hgt : 2 * R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
        simp [F, hφ_out x hgt]
    have hF'_le_bnd : ∀ t ∈ Icc 0 T', ∀ x : E3, ‖F' t x‖ ≤ bndF' x := fun t ht x => by
      by_cases hx : x ∈ closedBall (0 : E3) (2 * R)
      · simp only [bndF', indicator_of_mem hx]
        exact (hBF' (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
      · simp only [bndF', indicator_of_notMem hx]
        have hgt : 2 * R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
        simp [F', hφ_out x hgt]
    have hEc : ContinuousOn E (Icc 0 T') := by
      refine continuousOn_of_dominated (bound := bndF) ?_ ?_ hbndF_int ?_
      · intro t ht
        have hv_s := contDiff_slice_space hv ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩
        exact ((hφ_cd.continuous.pow 2).mul
          (continuous_finsetSum _ fun a _ => (contDiff_curl_comp hv_s a).continuous.pow 2)).aestronglyMeasurable
      · exact fun t ht => Filter.Eventually.of_forall (hF_le_bnd t ht)
      · refine Filter.Eventually.of_forall fun x => ?_
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun a _ => ?_)
        exact ((hω_cd a).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun t ht => ⟨trivial, ht.1, lt_of_le_of_lt ht.2 hT'T⟩).pow 2
    have hE0 : E 0 = 0 := by
      have hv0_eq : (v · 0) = fun _ => 0 := funext hv0
      have hcomp0 : ∀ k : Fin 3, comp k (fun _ : E3 => (0 : E3)) = fun _ => (0 : ℝ) := fun _ => rfl
      have hcurl0 : ∀ x a, curl (v · 0) x a = 0 := fun x a => by
        rw [hv0_eq]
        fin_cases a
        · change pderiv 1 (comp 2 (fun _ => 0)) x - pderiv 2 (comp 1 (fun _ => 0)) x = 0
          rw [hcomp0, hcomp0, pderiv_zero_fun, pderiv_zero_fun, sub_self]
        · change pderiv 2 (comp 0 (fun _ => 0)) x - pderiv 0 (comp 2 (fun _ => 0)) x = 0
          rw [hcomp0, hcomp0, pderiv_zero_fun, pderiv_zero_fun, sub_self]
        · change pderiv 0 (comp 1 (fun _ => 0)) x - pderiv 1 (comp 0 (fun _ => 0)) x = 0
          rw [hcomp0, hcomp0, pderiv_zero_fun, pderiv_zero_fun, sub_self]
      simp [E, hcurl0]
    have hEd : ∀ t ∈ Ioo 0 T', ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ (6 * M) * E t + K / R := by
      intro t ht
      have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, lt_trans ht.2 hT'T⟩
      have ht_icc : t ∈ Icc 0 T' := ⟨ht.1.le, ht.2.le⟩
      have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ht_ico
      have hderiv_E : HasDerivAt E (∫ x : E3, F' t x) t := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 T')
          (isOpen_Ioo.mem_nhds ht) ?_ ?_ ?_ ?_ hbndF'_int ?_).2
        · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hvs := contDiff_slice_space hv ⟨hs.1.le, lt_trans hs.2 hT'T⟩
          exact ((hφ_cd.continuous.pow 2).mul
            (continuous_finsetSum _ fun a _ => (contDiff_curl_comp hvs a).continuous.pow 2)).aestronglyMeasurable
        · exact hbndF_int.mono'
            ((hφ_cd.continuous.pow 2).mul
              (continuous_finsetSum _ fun a _ => (contDiff_curl_comp hv_s a).continuous.pow 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall (hF_le_bnd t ht_icc))
        · have hF't_cont : Continuous (F' t) := by
            refine (continuous_const.mul (hφ_cd.continuous.pow 2)).mul
              (continuous_finsetSum _ fun a _ => (contDiff_curl_comp hv_s a).continuous.mul ?_)
            have h1 : ContinuousOn (fun y : E3 => vortRhs v a y t) univ :=
              (hrhs_cont a).comp (f := fun y : E3 => (y, t)) (continuous_id.prodMk continuous_const).continuousOn
                (fun y _ => ⟨trivial, ht_ico⟩)
            exact continuousOn_univ.mp h1
          exact hF't_cont.aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun x s hs => hF'_le_bnd s ⟨hs.1.le, hs.2.le⟩ x
        · refine Filter.Eventually.of_forall fun x s hs => ?_
          have hs_ioo : s ∈ Ioo 0 T := ⟨hs.1, lt_trans hs.2 hT'T⟩
          have hsum : HasDerivAt (fun r => ∑ a : Fin 3, curl (v · r) x a ^ 2)
              (∑ a : Fin 3, 2 * curl (v · s) x a * vortRhs v a x s) s := by
            refine HasDerivAt.fun_sum fun a _ => ?_
            have hd := vorticity_pde hns hdiv hv hp x hs_ioo a
            have hsq := hd.fun_pow 2
            exact hsq.congr_deriv (by dsimp only [vortRhs]; ring)
          have hmul := hsum.const_mul (φ x ^ 2)
          refine hmul.congr_deriv ?_
          dsimp only [F']
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      refine ⟨∫ x : E3, F' t x, hderiv_E, ?_⟩
      let w : Fin 3 → E3 → ℝ := fun a => comp a (curl (v · t))
      let u : Fin 3 → E3 → ℝ := fun a => comp a (v · t)
      have hw_cd : ∀ a : Fin 3, ContDiff ℝ ∞ (w a) := fun a => contDiff_curl_comp hv_s a
      have hu_cd : ∀ a : Fin 3, ContDiff ℝ ∞ (u a) := fun a => contDiff_comp hv_s a
      have Hvisc : ∀ a j : Fin 3,
          ∫ x : E3, (2 * φ x ^ 2 * w a x) * pderiv j (pderiv j (w a)) x ≤
            2 * (Cφ / R) ^ 2 * (4 * B) := fun a j => by
        have hcd1 : ContDiff ℝ 1 (fun x => 2 * φ x ^ 2 * w a x) :=
          ((contDiff_const.mul (hφ_cd.pow 2)).mul (hw_cd a)).of_le (le_infty 1)
        have hcd2 : ContDiff ℝ 1 (pderiv j (w a)) :=
          (contDiff_pderiv_infty (hw_cd a) j).of_le (le_infty 1)
        have hcs12 : HasCompactSupport (fun x => (2 * φ x ^ 2 * w a x) * pderiv j (w a) x) :=
          hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx]
        rw [integral_mul_pderiv_eq_neg hcd1 hcd2 hcs12 j, ← integral_neg]
        have hpt : ∀ x : E3, -(pderiv j (fun y => 2 * φ y ^ 2 * w a y) x * pderiv j (w a) x) ≤
            2 * (Cφ / R) ^ 2 * w a x ^ 2 := fun x => by
          have hpd : pderiv j (fun y => 2 * φ y ^ 2 * w a y) x =
              4 * φ x * pderiv j φ x * w a x + 2 * φ x ^ 2 * pderiv j (w a) x := by
            have h1 := pderiv_mul (f := fun y => 2 * φ y ^ 2) (g := w a)
              ((contDiff_const.mul (hφ_cd.pow 2)).differentiable (by simp) x)
              ((hw_cd a).differentiable (by simp) x) j
            have h2 := pderiv_const_mul (2 : ℝ) ((hφ_cd.pow 2).differentiable (by simp) x) j
            have h3 := pderiv_sq (hφ_cd.differentiable (by simp) x) j
            rw [h1, h2, h3]; ring
          rw [hpd]
          have hgr : pderiv j φ x ^ 2 ≤ (Cφ / R) ^ 2 := by
            simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hCR_nn]; exact hφ_grad j x)
          have hsq : -(4 * φ x * pderiv j φ x * w a x * pderiv j (w a) x +
              2 * φ x ^ 2 * pderiv j (w a) x ^ 2) ≤ 2 * pderiv j φ x ^ 2 * w a x ^ 2 := by
            nlinarith [sq_nonneg (φ x * pderiv j (w a) x + pderiv j φ x * w a x)]
          have hmul : 2 * pderiv j φ x ^ 2 * w a x ^ 2 ≤ 2 * (Cφ / R) ^ 2 * w a x ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          linarith
        have hintL : Integrable (fun x => -(pderiv j (fun y => 2 * φ y ^ 2 * w a y) x * pderiv j (w a) x)) volume := by
          have hcL : Continuous (fun x => -(pderiv j (fun y => 2 * φ y ^ 2 * w a y) x * pderiv j (w a) x)) :=
            ((contDiff_pderiv (n := 0) hcd1 j).continuous.mul hcd2.continuous).neg
          have hcs_pd : HasCompactSupport (pderiv j (fun y => 2 * φ y ^ 2 * w a y)) :=
            hasCompactSupport_pderiv (hasCompactSupport_of_vanish_of_zero hφ_cs fun y hy => by simp [hy]) j
          have hcsL : HasCompactSupport (fun x => -(pderiv j (fun y => 2 * φ y ^ 2 * w a y) x * pderiv j (w a) x)) :=
            hasCompactSupport_of_vanish_of_zero hcs_pd fun x hx => by simp [hx]
          exact hcL.integrable_of_hasCompactSupport hcsL
        have ⟨hint_w, hle_w⟩ := hcurl_L2 t ht_icc a
        calc ∫ x : E3, -(pderiv j (fun y => 2 * φ y ^ 2 * w a y) x * pderiv j (w a) x)
            ≤ ∫ x : E3, 2 * (Cφ / R) ^ 2 * w a x ^ 2 := integral_mono hintL (hint_w.const_mul _) hpt
          _ = 2 * (Cφ / R) ^ 2 * ∫ x : E3, w a x ^ 2 := integral_const_mul _ _
          _ ≤ 2 * (Cφ / R) ^ 2 * (4 * B) := mul_le_mul_of_nonneg_left hle_w (by positivity)
      have Hadv : ∀ a : Fin 3,
          ∫ x : E3, (-(2 * φ x ^ 2 * w a x * ∑ j : Fin 3, u j x * pderiv j (w a) x)) ≤
            (6 * Cφ * M / R) * (4 * B) := fun a => by
        have hsum_eq : (fun x => -(2 * φ x ^ 2 * w a x * ∑ j : Fin 3, u j x * pderiv j (w a) x)) =
            fun x => ∑ j : Fin 3, (-(φ x ^ 2 * u j x) * pderiv j (fun y => w a y ^ 2) x) := by
          ext x
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pderiv_sq ((hw_cd a).differentiable (by simp) x) j]; ring
        rw [hsum_eq]
        have hint_j : ∀ j : Fin 3,
            Integrable (fun x => -(φ x ^ 2 * u j x) * pderiv j (fun y => w a y ^ 2) x) volume := fun j =>
          ((((hφ_cd.continuous.pow 2).mul (hu_cd j).continuous).neg).mul
            (contDiff_pderiv_infty ((hw_cd a).pow 2) j).continuous).integrable_of_hasCompactSupport
              (hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx])
        rw [integral_finsetSum Finset.univ fun j _ => hint_j j]
        have hibp : ∀ j : Fin 3,
            ∫ x : E3, -(φ x ^ 2 * u j x) * pderiv j (fun y => w a y ^ 2) x =
              ∫ x : E3, pderiv j (fun y => φ y ^ 2 * u j y) x * w a x ^ 2 := fun j => by
          have h1 : (fun x => -(φ x ^ 2 * u j x) * pderiv j (fun y => w a y ^ 2) x) =
              fun x => -((φ x ^ 2 * u j x) * pderiv j (fun y => w a y ^ 2) x) := by ext x; ring
          have hcdL : ContDiff ℝ 1 (fun y => φ y ^ 2 * u j y) :=
            ((hφ_cd.pow 2).mul (hu_cd j)).of_le (le_infty 1)
          have hcdR : ContDiff ℝ 1 (fun y => w a y ^ 2) :=
            ((hw_cd a).pow 2).of_le (le_infty 1)
          rw [h1, integral_neg, integral_mul_pderiv_eq_neg hcdL hcdR
            (hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx]) j, neg_neg]
        simp_rw [hibp]
        have hint_r : ∀ j : Fin 3, Integrable (fun x => pderiv j (fun y => φ y ^ 2 * u j y) x * w a x ^ 2) volume := fun j => by
          have hc := (contDiff_pderiv_infty ((hφ_cd.pow 2).mul (hu_cd j)) j).continuous.mul ((hw_cd a).continuous.pow 2)
          have hcs_g : HasCompactSupport (fun y => φ y ^ 2 * u j y) :=
            hasCompactSupport_of_vanish_of_zero hφ_cs fun y hy => by simp [hy]
          have hcs_pd := hasCompactSupport_pderiv hcs_g j
          exact hc.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish_of_zero hcs_pd fun x hx => by simp [hx])
        rw [← integral_finsetSum Finset.univ fun j _ => hint_r j]
        have hpt : ∀ x : E3, (∑ j : Fin 3, pderiv j (fun y => φ y ^ 2 * u j y) x * w a x ^ 2) ≤
            (6 * Cφ * M / R) * w a x ^ 2 := fun x => by
          have hexp : ∑ j : Fin 3, pderiv j (fun y => φ y ^ 2 * u j y) x * w a x ^ 2 =
              (∑ j : Fin 3, 2 * φ x * pderiv j φ x * u j x) * w a x ^ 2 +
              φ x ^ 2 * (∑ j : Fin 3, pderiv j (u j) x) * w a x ^ 2 := by
            have hpd : ∀ j : Fin 3, pderiv j (fun y => φ y ^ 2 * u j y) x =
                2 * φ x * pderiv j φ x * u j x + φ x ^ 2 * pderiv j (u j) x := fun j => by
              have hφ2d : DifferentiableAt ℝ (fun y => φ y ^ 2) x :=
                (hφ_cd.pow 2).differentiable (by simp) x
              rw [pderiv_mul hφ2d ((hu_cd j).differentiable (by simp) x) j,
                pderiv_sq (hφ_cd.differentiable (by simp) x) j]
            simp_rw [hpd, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          have hdiv0 : ∑ j : Fin 3, pderiv j (u j) x = 0 := by
            rw [← divergence_eq_sum_pderiv (hv_s.differentiable (by simp) x)]
            exact hdiv x t ht_ico
          rw [hexp, hdiv0, mul_zero, zero_mul, add_zero]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hterm : ∀ j : Fin 3, 2 * φ x * pderiv j φ x * u j x ≤ 2 * (Cφ / R) * M := fun j => by
            have h1 : |2 * φ x * pderiv j φ x * u j x| ≤ 2 * (Cφ / R) * M := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (hφ_01 x).1]
              have hφle : 2 * φ x ≤ 2 := by linarith [(hφ_01 x).2]
              have h12 : 2 * φ x * |pderiv j φ x| ≤ 2 * (Cφ / R) :=
                mul_le_mul hφle (hφ_grad j x) (abs_nonneg _) (by norm_num)
              exact mul_le_mul h12 ((hsup t ht_icc).1 j x) (abs_nonneg _) (by positivity)
            exact (le_abs_self _).trans h1
          calc ∑ j : Fin 3, 2 * φ x * pderiv j φ x * u j x
              ≤ ∑ _j : Fin 3, 2 * (Cφ / R) * M := Finset.sum_le_sum fun j _ => hterm j
            _ = 6 * Cφ * M / R := by simp [Fin.sum_univ_three]; ring
        have ⟨hint_w, hle_w⟩ := hcurl_L2 t ht_icc a
        calc ∫ x : E3, ∑ j : Fin 3, pderiv j (fun y => φ y ^ 2 * u j y) x * w a x ^ 2
            ≤ ∫ x : E3, (6 * Cφ * M / R) * w a x ^ 2 :=
              integral_mono (integrable_finsetSum Finset.univ fun j _ => hint_r j)
                (hint_w.const_mul _) hpt
          _ = (6 * Cφ * M / R) * ∫ x : E3, w a x ^ 2 := integral_const_mul _ _
          _ ≤ (6 * Cφ * M / R) * (4 * B) := mul_le_mul_of_nonneg_left hle_w (by positivity)
      have Hstr : ∀ x : E3,
          2 * φ x ^ 2 * (∑ a : Fin 3, w a x * ∑ j : Fin 3, w j x * pderiv j (u a) x) ≤
            (6 * M) * (φ x ^ 2 * ∑ a : Fin 3, w a x ^ 2) := fun x => by
        have hinner : ∑ a : Fin 3, w a x * ∑ j : Fin 3, w j x * pderiv j (u a) x ≤
            3 * M * ∑ a : Fin 3, w a x ^ 2 := by
          have hpair : ∀ a j : Fin 3, w a x * (w j x * pderiv j (u a) x) ≤
              M * (w a x ^ 2 + w j x ^ 2) / 2 := fun a j => by
            have h1 : |w a x * w j x * pderiv j (u a) x| ≤ M * (w a x ^ 2 + w j x ^ 2) / 2 := by
              rw [abs_mul, abs_mul]
              have hdu : |pderiv j (u a) x| ≤ M := (hsup t ht_icc).2 j a x
              have ham : |w a x| * |w j x| ≤ (w a x ^ 2 + w j x ^ 2) / 2 := by
                nlinarith [sq_nonneg (|w a x| - |w j x|), sq_abs (w a x), sq_abs (w j x)]
              calc |w a x| * |w j x| * |pderiv j (u a) x|
                  ≤ ((w a x ^ 2 + w j x ^ 2) / 2) * M :=
                    mul_le_mul ham hdu (abs_nonneg _) (by positivity)
                _ = M * (w a x ^ 2 + w j x ^ 2) / 2 := by ring
            have h2 := (le_abs_self (w a x * w j x * pderiv j (u a) x)).trans h1
            linarith
          calc ∑ a : Fin 3, w a x * ∑ j : Fin 3, w j x * pderiv j (u a) x
              = ∑ a : Fin 3, ∑ j : Fin 3, w a x * (w j x * pderiv j (u a) x) := by
                refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
            _ ≤ ∑ a : Fin 3, ∑ j : Fin 3, M * (w a x ^ 2 + w j x ^ 2) / 2 :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => hpair a j
            _ = 3 * M * ∑ a : Fin 3, w a x ^ 2 := by
                simp only [Fin.sum_univ_three]; ring
        have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * φ x ^ 2)
        linarith
      let Tvisc : E3 → ℝ := fun x => ∑ a : Fin 3, ∑ j : Fin 3, (2 * φ x ^ 2 * w a x) * pderiv j (pderiv j (w a)) x
      let Tadv : E3 → ℝ := fun x => ∑ a : Fin 3, -(2 * φ x ^ 2 * w a x * ∑ j : Fin 3, u j x * pderiv j (w a) x)
      let Tstr : E3 → ℝ := fun x => 2 * φ x ^ 2 * ∑ a : Fin 3, w a x * ∑ j : Fin 3, w j x * pderiv j (u a) x
      have hF'_split : F' t = fun x => Tvisc x + Tadv x + Tstr x := by
        ext x
        dsimp only [F', Tvisc, Tadv, Tstr, vortRhs, w, u, comp]
        simp only [Fin.sum_univ_three]; ring
      have hint_visc_aj : ∀ a j : Fin 3,
          Integrable (fun x => (2 * φ x ^ 2 * w a x) * pderiv j (pderiv j (w a)) x) volume := fun a j =>
        (((continuous_const.mul (hφ_cd.continuous.pow 2)).mul (hw_cd a).continuous).mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (hw_cd a) j) j).continuous).integrable_of_hasCompactSupport
            (hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx])
      have hint_adv_a : ∀ a : Fin 3,
          Integrable (fun x => -(2 * φ x ^ 2 * w a x * ∑ j : Fin 3, u j x * pderiv j (w a) x)) volume := fun a =>
        ((((continuous_const.mul (hφ_cd.continuous.pow 2)).mul (hw_cd a).continuous).mul
          (continuous_finsetSum _ fun j _ => (hu_cd j).continuous.mul (contDiff_pderiv_infty (hw_cd a) j).continuous)).neg).integrable_of_hasCompactSupport
            (hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx])
      have hint_visc : Integrable Tvisc volume :=
        integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun j _ => hint_visc_aj a j
      have hint_adv : Integrable Tadv volume :=
        integrable_finsetSum Finset.univ fun a _ => hint_adv_a a
      have hint_va : Integrable (fun x => Tvisc x + Tadv x) volume := hint_visc.add hint_adv
      have hint_str : Integrable Tstr volume :=
        ((continuous_const.mul (hφ_cd.continuous.pow 2)).mul
          (continuous_finsetSum _ fun a _ => (hw_cd a).continuous.mul
            (continuous_finsetSum _ fun j _ => (hw_cd j).continuous.mul (contDiff_pderiv_infty (hu_cd a) j).continuous))).integrable_of_hasCompactSupport
            (hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx])
      have hint_E : Integrable (fun x => φ x ^ 2 * ∑ a : Fin 3, w a x ^ 2) volume :=
        ((hφ_cd.continuous.pow 2).mul (continuous_finsetSum _ fun a _ => (hw_cd a).continuous.pow 2)).integrable_of_hasCompactSupport
          (hasCompactSupport_of_vanish_of_zero hφ_cs fun x hx => by simp [hx])
      rw [hF'_split, integral_add hint_va hint_str, integral_add hint_visc hint_adv]
      have hIvisc : ∫ x : E3, Tvisc x ≤ 72 * (Cφ / R) ^ 2 * B := by
        dsimp only [Tvisc]
        rw [integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun j _ => hint_visc_aj a j]
        calc ∑ a : Fin 3, ∫ x : E3, ∑ j : Fin 3, (2 * φ x ^ 2 * w a x) * pderiv j (pderiv j (w a)) x
            = ∑ a : Fin 3, ∑ j : Fin 3, ∫ x : E3, (2 * φ x ^ 2 * w a x) * pderiv j (pderiv j (w a)) x := by
              refine Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun j _ => hint_visc_aj a j
          _ ≤ ∑ _a : Fin 3, ∑ _j : Fin 3, 2 * (Cφ / R) ^ 2 * (4 * B) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => Hvisc a j
          _ = 72 * (Cφ / R) ^ 2 * B := by simp [Fin.sum_univ_three]; ring
      have hIvisc_R : 72 * (Cφ / R) ^ 2 * B ≤ 72 * Cφ ^ 2 * B / R := by
        have hR2 : 1 / R ^ 2 ≤ 1 / R := by
          rw [div_le_div_iff₀ (by positivity) hR_pos]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 72 * Cφ ^ 2 * B)
        have h1 : 72 * (Cφ / R) ^ 2 * B = 72 * Cφ ^ 2 * B * (1 / R ^ 2) := by ring
        have h2 : 72 * Cφ ^ 2 * B / R = 72 * Cφ ^ 2 * B * (1 / R) := by ring
        linarith
      have hIadv : ∫ x : E3, Tadv x ≤ 72 * Cφ * M * B / R := by
        dsimp only [Tadv]
        rw [integral_finsetSum Finset.univ fun a _ => hint_adv_a a]
        calc ∑ a : Fin 3, ∫ x : E3, -(2 * φ x ^ 2 * w a x * ∑ j : Fin 3, u j x * pderiv j (w a) x)
            ≤ ∑ _a : Fin 3, (6 * Cφ * M / R) * (4 * B) := Finset.sum_le_sum fun a _ => Hadv a
          _ = 72 * Cφ * M * B / R := by simp [Fin.sum_univ_three]; ring
      have hIstr : ∫ x : E3, Tstr x ≤ (6 * M) * E t := by
        calc ∫ x : E3, Tstr x
            ≤ ∫ x : E3, (6 * M) * (φ x ^ 2 * ∑ a : Fin 3, w a x ^ 2) :=
              integral_mono hint_str (hint_E.const_mul (6 * M)) Hstr
          _ = (6 * M) * E t := integral_const_mul _ _
      have hKR : 72 * Cφ ^ 2 * B / R + 72 * Cφ * M * B / R = K / R := by dsimp only [K]; ring
      linarith
    intro t ht
    have hgr := gronwall_linear (α := 6 * M) (β := K / R) hT'0.le (by positivity) (by positivity) hEc hE0 hEd t ht
    have hrw : (K / R) * T' * Real.exp (6 * M * T') = (K * T' * Real.exp (6 * M * T')) / R := by ring
    rwa [hrw] at hgr
  intro t ht x
  have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩
  have hsum_zero : ∑ a : Fin 3, curl (v · t) x a ^ 2 = 0 := by
    refine eq_zero_of_cutoff_integral_le
      (continuous_finsetSum _ fun a _ => (contDiff_curl_comp hv_s a).continuous.pow 2)
      (fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity : (0 : ℝ) ≤ K * T' * Real.exp (6 * M * T'))
      (fun R hR1 => ?_) x
    obtain ⟨φ, hφc, hφcs, hφnn, hφ1, hφb⟩ := hER_bound R hR1
    exact ⟨φ, hφc, hφcs, hφnn, hφ1, hφb t ht⟩
  ext a
  have ha0 : curl (v · t) x a ^ 2 = 0 := by
    have hge : 0 ≤ curl (v · t) x a ^ 2 := sq_nonneg _
    have hle : curl (v · t) x a ^ 2 ≤ ∑ b : Fin 3, curl (v · t) x b ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    linarith
  exact sq_eq_zero_iff.mp ha0

-- Section 4: curl u = 0 ∧ div u = 0 ∧ u ∈ L²(R³) ⟹ u = 0

set_option maxHeartbeats 600000 in
lemma eq_zero_of_curl_zero_div_zero_L2 {u : E3 → E3} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, ∇⬝ u x = 0) (hcurl : ∀ x, curl u x = 0)
    {C : ℝ} (hL2 : eLpNorm u 2 volume ≤ ENNReal.ofReal C) :
    ∀ x : E3, u x = 0 := by
  have hu_c : ∀ a : Fin 3, ContDiff ℝ ∞ (comp a u) := fun a => contDiff_comp hu a
  have hlap0 : ∀ (a : Fin 3) (x : E3), ∑ j : Fin 3, pderiv j (pderiv j (comp a u)) x = 0 := fun a x => by
    have hdiv_fn : (fun y => pderiv 0 (comp 0 u) y + pderiv 1 (comp 1 u) y + pderiv 2 (comp 2 u) y) = fun _ => (0 : ℝ) := by
      ext y
      have h := hdiv y
      rw [divergence_eq_sum_pderiv (hu.differentiable (by simp) y), Fin.sum_univ_three] at h
      exact h
    have hc0_fn : (fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y) = fun _ => (0 : ℝ) := by
      ext y; exact congrArg (fun w : E3 => w 0) (hcurl y)
    have hc1_fn : (fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y) = fun _ => (0 : ℝ) := by
      ext y; exact congrArg (fun w : E3 => w 1) (hcurl y)
    have hc2_fn : (fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y) = fun _ => (0 : ℝ) := by
      ext y; exact congrArg (fun w : E3 => w 2) (hcurl y)
    have hd_div : ∀ i : Fin 3,
        pderiv i (pderiv 0 (comp 0 u)) x + pderiv i (pderiv 1 (comp 1 u)) x + pderiv i (pderiv 2 (comp 2 u)) x = 0 := fun i => by
      have h := congrArg (fun f => pderiv i f x) hdiv_fn
      rw [pderiv_zero_fun] at h
      have hd01 : DifferentiableAt ℝ (fun y => pderiv 0 (comp 0 u) y + pderiv 1 (comp 1 u) y) x :=
        ((contDiff_pderiv_infty (hu_c 0) 0).differentiable (by simp) x).add
          ((contDiff_pderiv_infty (hu_c 1) 1).differentiable (by simp) x)
      rw [pderiv_add hd01 ((contDiff_pderiv_infty (hu_c 2) 2).differentiable (by simp) x),
        pderiv_add ((contDiff_pderiv_infty (hu_c 0) 0).differentiable (by simp) x)
        ((contDiff_pderiv_infty (hu_c 1) 1).differentiable (by simp) x)] at h
      exact h
    have hd_c0 : ∀ i : Fin 3, pderiv i (pderiv 1 (comp 2 u)) x - pderiv i (pderiv 2 (comp 1 u)) x = 0 := fun i => by
      have h := congrArg (fun f => pderiv i f x) hc0_fn
      rw [pderiv_zero_fun, pderiv_sub ((contDiff_pderiv_infty (hu_c 2) 1).differentiable (by simp) x)
        ((contDiff_pderiv_infty (hu_c 1) 2).differentiable (by simp) x)] at h
      exact h
    have hd_c1 : ∀ i : Fin 3, pderiv i (pderiv 2 (comp 0 u)) x - pderiv i (pderiv 0 (comp 2 u)) x = 0 := fun i => by
      have h := congrArg (fun f => pderiv i f x) hc1_fn
      rw [pderiv_zero_fun, pderiv_sub ((contDiff_pderiv_infty (hu_c 0) 2).differentiable (by simp) x)
        ((contDiff_pderiv_infty (hu_c 2) 0).differentiable (by simp) x)] at h
      exact h
    have hd_c2 : ∀ i : Fin 3, pderiv i (pderiv 0 (comp 1 u)) x - pderiv i (pderiv 1 (comp 0 u)) x = 0 := fun i => by
      have h := congrArg (fun f => pderiv i f x) hc2_fn
      rw [pderiv_zero_fun, pderiv_sub ((contDiff_pderiv_infty (hu_c 1) 0).differentiable (by simp) x)
        ((contDiff_pderiv_infty (hu_c 0) 1).differentiable (by simp) x)] at h
      exact h
    have hcm : ∀ i j k : Fin 3, pderiv i (pderiv j (comp k u)) x = pderiv j (pderiv i (comp k u)) x :=
      fun i j k => pderiv_comm ((hu_c k).of_le (le_infty 2)) i j x
    fin_cases a
    · rw [Fin.sum_univ_three]
      change pderiv 0 (pderiv 0 (comp 0 u)) x + pderiv 1 (pderiv 1 (comp 0 u)) x + pderiv 2 (pderiv 2 (comp 0 u)) x = 0
      linarith [hd_div 0, hd_c2 1, hd_c1 2, hcm 0 1 1, hcm 0 2 2]
    · rw [Fin.sum_univ_three]
      change pderiv 0 (pderiv 0 (comp 1 u)) x + pderiv 1 (pderiv 1 (comp 1 u)) x + pderiv 2 (pderiv 2 (comp 1 u)) x = 0
      linarith [hd_div 1, hd_c0 2, hd_c2 0, hcm 1 2 2, hcm 1 0 0]
    · rw [Fin.sum_univ_three]
      change pderiv 0 (pderiv 0 (comp 2 u)) x + pderiv 1 (pderiv 1 (comp 2 u)) x + pderiv 2 (pderiv 2 (comp 2 u)) x = 0
      linarith [hd_div 2, hd_c1 0, hd_c0 1, hcm 2 0 0, hcm 2 1 1]
  have ⟨hint_u, hle_u⟩ := integral_sq_le_of_eLpNorm_le hu.continuous hL2
  obtain ⟨Cφ, hCφ_pos, hcut_fam⟩ := exists_smooth_cutoff
  have hpderiv_zero : ∀ (a j : Fin 3) (x : E3), pderiv j (comp a u) x = 0 := fun a j x => by
    have hsum0 : ∑ i : Fin 3, pderiv i (comp a u) x ^ 2 = 0 := by
      refine eq_zero_of_cutoff_integral_le
        (continuous_finsetSum _ fun i _ => (contDiff_pderiv_infty (hu_c a) i).continuous.pow 2)
        (fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity : (0 : ℝ) ≤ 12 * Cφ ^ 2 * (max C 0) ^ 2) (fun R hR1 => ?_) x
      have hR_pos : 0 < R := by linarith
      have hCR_nn : 0 ≤ Cφ / R := div_nonneg hCφ_pos.le hR_pos.le
      obtain ⟨φ, hφ_cd, hφ_cs, hφ_01, hφ_1, _, hφ_grad⟩ := hcut_fam R hR1
      refine ⟨φ, hφ_cd.continuous, hφ_cs, fun y => (hφ_01 y).1, hφ_1, ?_⟩
      have h0 : ∫ y : E3, φ y ^ 2 * comp a u y * ∑ i : Fin 3, pderiv i (pderiv i (comp a u)) y = 0 := by
        simp_rw [hlap0 a]; simp
      have hint_term : ∀ i : Fin 3,
          Integrable (fun y => (φ y ^ 2 * comp a u y) * pderiv i (pderiv i (comp a u)) y) volume := fun i =>
        (((hφ_cd.continuous.pow 2).mul (hu_c a).continuous).mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (hu_c a) i) i).continuous).integrable_of_hasCompactSupport
            (hasCompactSupport_of_vanish_of_zero hφ_cs fun y hy => by simp [hy])
      have hsplit : (fun y => φ y ^ 2 * comp a u y * ∑ i : Fin 3, pderiv i (pderiv i (comp a u)) y) =
          fun y => ∑ i : Fin 3, (φ y ^ 2 * comp a u y) * pderiv i (pderiv i (comp a u)) y := by
        ext y; rw [Finset.mul_sum]
      rw [hsplit, integral_finsetSum Finset.univ fun i _ => hint_term i] at h0
      have hibp : ∀ i : Fin 3,
          ∫ y : E3, (φ y ^ 2 * comp a u y) * pderiv i (pderiv i (comp a u)) y =
            -∫ y : E3, pderiv i (fun z => φ z ^ 2 * comp a u z) y * pderiv i (comp a u) y := fun i =>
        integral_mul_pderiv_eq_neg (((hφ_cd.pow 2).mul (hu_c a)).of_le (le_infty 1))
          ((contDiff_pderiv_infty (hu_c a) i).of_le (le_infty 1))
          (hasCompactSupport_of_vanish_of_zero hφ_cs fun y hy => by simp [hy]) i
      simp_rw [hibp] at h0
      have hterm_le : ∀ i : Fin 3,
          ∫ y : E3, φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2 ≤
            2 * (Cφ / R) ^ 2 * (max C 0) ^ 2 +
            ∫ y : E3, pderiv i (fun z => φ z ^ 2 * comp a u z) y * pderiv i (comp a u) y := fun i => by
        have hpt : ∀ y : E3,
            φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2 -
            pderiv i (fun z => φ z ^ 2 * comp a u z) y * pderiv i (comp a u) y ≤
            2 * (Cφ / R) ^ 2 * ‖u y‖ ^ 2 := fun y => by
          have hpd : pderiv i (fun z => φ z ^ 2 * comp a u z) y =
              2 * φ y * pderiv i φ y * comp a u y + φ y ^ 2 * pderiv i (comp a u) y := by
            have hφ2d : DifferentiableAt ℝ (fun z => φ z ^ 2) y :=
              (hφ_cd.pow 2).differentiable (by simp) y
            rw [pderiv_mul hφ2d ((hu_c a).differentiable (by simp) y) i,
              pderiv_sq (hφ_cd.differentiable (by simp) y) i]
          rw [hpd]
          have hgr : pderiv i φ y ^ 2 ≤ (Cφ / R) ^ 2 := by
            simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg hCR_nn]; exact hφ_grad i y)
          have hcomp_le : comp a u y ^ 2 ≤ ‖u y‖ ^ 2 := by
            have h := PiLp.norm_apply_le (u y) a
            rw [Real.norm_eq_abs] at h
            simpa [comp, sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using h)
          have hyoung : -φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2 -
              2 * φ y * pderiv i φ y * comp a u y * pderiv i (comp a u) y ≤
              2 * pderiv i φ y ^ 2 * comp a u y ^ 2 := by
            nlinarith [sq_nonneg (φ y * pderiv i (comp a u) y + 2 * pderiv i φ y * comp a u y)]
          have h2 : 2 * pderiv i φ y ^ 2 * comp a u y ^ 2 ≤ 2 * (Cφ / R) ^ 2 * ‖u y‖ ^ 2 := by
            have ha1 : pderiv i φ y ^ 2 * comp a u y ^ 2 ≤ (Cφ / R) ^ 2 * ‖u y‖ ^ 2 :=
              mul_le_mul hgr hcomp_le (sq_nonneg _) (by positivity)
            linarith
          linarith
        have hintA : Integrable (fun y => φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2) volume :=
          (((hφ_cd.continuous.pow 2).mul ((contDiff_pderiv_infty (hu_c a) i).continuous.pow 2)).div_const 2).integrable_of_hasCompactSupport
            (hasCompactSupport_of_vanish_of_zero hφ_cs fun y hy => by simp [hy])
        have hintB : Integrable (fun y => pderiv i (fun z => φ z ^ 2 * comp a u z) y * pderiv i (comp a u) y) volume := by
          have hcs_g : HasCompactSupport (fun z => φ z ^ 2 * comp a u z) :=
            hasCompactSupport_of_vanish_of_zero hφ_cs fun z hz => by simp [hz]
          have hcs_pd := hasCompactSupport_pderiv hcs_g i
          exact ((contDiff_pderiv_infty ((hφ_cd.pow 2).mul (hu_c a)) i).continuous.mul
            (contDiff_pderiv_infty (hu_c a) i).continuous).integrable_of_hasCompactSupport
              (hasCompactSupport_of_vanish_of_zero hcs_pd fun y hy => by simp [hy])
        have hintAB : Integrable (fun y => φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2 -
            pderiv i (fun z => φ z ^ 2 * comp a u z) y * pderiv i (comp a u) y) volume := hintA.sub hintB
        have hint_sub := integral_mono hintAB (hint_u.const_mul (2 * (Cφ / R) ^ 2)) hpt
        rw [integral_sub hintA hintB, integral_const_mul] at hint_sub
        have hle_rhs : 2 * (Cφ / R) ^ 2 * ∫ y : E3, ‖u y‖ ^ 2 ≤ 2 * (Cφ / R) ^ 2 * (max C 0) ^ 2 :=
          mul_le_mul_of_nonneg_left hle_u (by positivity)
        linarith
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hterm_le i
      rw [Finset.sum_add_distrib] at hsum_le
      have hsum_neg : ∑ i : Fin 3, ∫ y : E3, pderiv i (fun z => φ z ^ 2 * comp a u z) y * pderiv i (comp a u) y = 0 := by
        rw [Finset.sum_neg_distrib] at h0; linarith
      rw [hsum_neg, add_zero] at hsum_le
      have hint_i : ∀ i : Fin 3, Integrable (fun y => φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2) volume := fun i =>
        (((hφ_cd.continuous.pow 2).mul ((contDiff_pderiv_infty (hu_c a) i).continuous.pow 2)).div_const 2).integrable_of_hasCompactSupport
          (hasCompactSupport_of_vanish_of_zero hφ_cs fun y hy => by simp [hy])
      rw [← integral_finsetSum Finset.univ fun i _ => hint_i i] at hsum_le
      have hhalf : (fun y => ∑ i : Fin 3, φ y ^ 2 * pderiv i (comp a u) y ^ 2 / 2) =
          fun y => (1 / 2 : ℝ) * (φ y ^ 2 * ∑ i : Fin 3, pderiv i (comp a u) y ^ 2) := by
        ext y; simp only [Fin.sum_univ_three]; ring
      rw [hhalf, integral_const_mul] at hsum_le
      have hconst : ∑ _i : Fin 3, 2 * (Cφ / R) ^ 2 * (max C 0) ^ 2 = 6 * (Cφ / R) ^ 2 * (max C 0) ^ 2 := by
        simp [Fin.sum_univ_three]; ring
      rw [hconst] at hsum_le
      have hR2 : 1 / R ^ 2 ≤ 1 / R := by
        rw [div_le_div_iff₀ (by positivity) hR_pos]; nlinarith
      have hbound : 12 * (Cφ / R) ^ 2 * (max C 0) ^ 2 ≤ 12 * Cφ ^ 2 * (max C 0) ^ 2 / R := by
        have hmul := mul_le_mul_of_nonneg_left hR2 (by positivity : (0 : ℝ) ≤ 12 * Cφ ^ 2 * (max C 0) ^ 2)
        have h1 : 12 * (Cφ / R) ^ 2 * (max C 0) ^ 2 = 12 * Cφ ^ 2 * (max C 0) ^ 2 * (1 / R ^ 2) := by ring
        have h2 : 12 * Cφ ^ 2 * (max C 0) ^ 2 / R = 12 * Cφ ^ 2 * (max C 0) ^ 2 * (1 / R) := by ring
        linarith
      change ∫ y : E3, φ y ^ 2 * ∑ i : Fin 3, pderiv i (comp a u) y ^ 2 ≤ 12 * Cφ ^ 2 * (max C 0) ^ 2 / R
      linarith
    have hj0 : pderiv j (comp a u) x ^ 2 = 0 := by
      have hge : 0 ≤ pderiv j (comp a u) x ^ 2 := sq_nonneg _
      have hle : pderiv j (comp a u) x ^ 2 ≤ ∑ i : Fin 3, pderiv i (comp a u) x ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 3 => pderiv i (comp a u) x ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      linarith
    exact sq_eq_zero_iff.mp hj0
  have hfderiv0 : ∀ x : E3, fderiv ℝ u x = 0 := fun x => by
    ext w a
    rw [fderiv_apply_comp (hu.differentiable (by simp) x) w a]
    simp [hpderiv_zero]
  have hconst : ∀ x : E3, u x = u 0 := fun x =>
    is_const_of_fderiv_eq_zero (hu.differentiable (by simp)) hfderiv0 x 0
  have hu0 : u 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    obtain ⟨L, hL⟩ := exists_nat_gt ((max C 0) ^ 2 / (‖u 0‖ ^ 2) + 1)
    have hL_pos : (0 : ℝ) < (L : ℝ) := lt_trans (by positivity) hL
    let cube : Set E3 := {y : E3 | y 0 ∈ Icc 0 (L : ℝ) ∧ y 1 ∈ Icc 0 1 ∧ y 2 ∈ Icc 0 1}
    have hpre : prod3Equiv ⁻¹' cube = Icc 0 (L : ℝ) ×ˢ (Icc 0 1 ×ˢ Icc 0 1) := by
      ext ⟨a, b, c⟩; exact Iff.rfl
    have hvol_cube : volume cube = ENNReal.ofReal (L : ℝ) := by
      rw [← prod3Equiv_measurePreserving.measure_preimage_emb prod3Equiv.measurableEmbedding cube, hpre,
        Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
        ENNReal.ofReal_one, mul_one, mul_one]
    have hcube_meas : MeasurableSet cube :=
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).measurableSet.inter
        ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).measurableSet.inter
          (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).measurableSet)
    have hcube_int : (L : ℝ) * ‖u 0‖ ^ 2 ≤ ∫ y : E3, ‖u y‖ ^ 2 := by
      calc (L : ℝ) * ‖u 0‖ ^ 2
          = (volume cube).toReal * ‖u 0‖ ^ 2 := by rw [hvol_cube, ENNReal.toReal_ofReal hL_pos.le]
        _ = ∫ _y in cube, ‖u 0‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ = ∫ y in cube, ‖u y‖ ^ 2 := setIntegral_congr_fun hcube_meas fun y _ => by rw [hconst y]
        _ ≤ ∫ y : E3, ‖u y‖ ^ 2 :=
            setIntegral_le_integral hint_u (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hcontra : (L : ℝ) * ‖u 0‖ ^ 2 ≤ (max C 0) ^ 2 := hcube_int.trans hle_u
    have hgt : (max C 0) ^ 2 < (L : ℝ) * ‖u 0‖ ^ 2 := by
      have h1 : (max C 0) ^ 2 / ‖u 0‖ ^ 2 < (L : ℝ) := by linarith
      exact (div_lt_iff₀ hpos).mp h1
    linarith
  intro x
  rw [hconst x, hu0]

-- Final theorem closing H1

theorem ns_r3_zero_data_main :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro T hT _hT1 v p ⟨hns, hdiv, hv0, hv, hp, hHm⟩ _hL3
  refine ⟨0, fun x t ht => ?_⟩
  let T' : ℝ := (t + T) / 2
  have hT'0 : 0 < T' := by dsimp only [T']; linarith [ht.1, ht.2]
  have hT'T : T' < T := by dsimp only [T']; linarith [ht.2]
  have ht_icc : t ∈ Icc 0 T' := ⟨ht.1, by dsimp only [T']; linarith [ht.2]⟩
  have hcurl0 : ∀ y : E3, curl (v · t) y = 0 :=
    curl_eq_zero_on_Icc hT'0 hT'T hns hdiv hv0 hv hp hHm t ht_icc
  obtain ⟨C0, hC0⟩ := hHm 0 T' hT'T
  have hL2 : eLpNorm (v · t) 2 volume ≤ ENNReal.ofReal C0 := by
    have h0_eq : ∀ y : E3, ‖v y t‖ = ‖iteratedFDeriv ℝ 0 (v · t) y‖ := fun y =>
      (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := (v · t)) (x := y)).symm
    have heq : eLpNorm (v · t) 2 volume = eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume :=
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall h0_eq)
    rw [heq]; exact hC0 t ht_icc
  have hv_zero : v x t = 0 :=
    eq_zero_of_curl_zero_div_zero_L2 (contDiff_slice_space hv ht)
      (fun y => hdiv y t ht) hcurl0 hL2 x
  rw [hv_zero, norm_zero]

end
end OMA.P_NS_R3_ZeroData

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_NS_R3_ZeroData.ns_r3_zero_data_main
